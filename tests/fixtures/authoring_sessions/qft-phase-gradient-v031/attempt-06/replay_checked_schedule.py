#!/usr/bin/env python3
"""Check coherent QPE schedules with the audited original-body trace walk."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
import argparse
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import replay

PRELUDE = '''import QleisliKernel.Hierarchical.FourierRoute
import QleisliKernel.Hierarchical.QpeSchedule
import QleisliKernel.Hierarchical.Conditional
import QleisliKernel.Hierarchical.CircuitTraceStream
open QleisliKernel.Hierarchical Artifact
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

def report (name : String) (artifact : Artifact) (request : QpeSchedule.Request)
    (candidate : QpeSchedule.Candidate) : IO Unit := do
  let typing ← match Conditional.checkAll artifact (Array.range (totalNodes artifact)) with
    | .error e => IO.println s!"{name}|typing|{repr e}"; return ()
    | .ok typed => pure typed.state.visits
  let header := QpeSchedule.workCharge artifact request candidate
  if typing + header > Limits.maxVisits then
    IO.println s!"{name}|header|{typing}|{header}"; return ()
  if !QpeSchedule.layout request then
    IO.println s!"{name}|layout"; return ()
  let partWork ← match QpeSchedule.checkParts artifact request candidate
      (Limits.maxVisits-typing-header) (List.range request.phase.size) with
    | .error e => IO.println s!"{name}|power|{typing}|{header}|{repr e}"; return ()
    | .ok parts => pure parts.visits
  let some inverse := QpeSchedule.inverseView artifact request.phase.size candidate.inverseFourier
    | IO.println s!"{name}|inverse-view"; return ()
  let forwardWork ← match FourierRoute.inspect artifact inverse.child request.phase.size
      (Limits.maxVisits-typing-header-partWork) with
    | .error e => IO.println s!"{name}|forward|{typing}|{header}|{partWork}|{repr e}"; return ()
    | .ok forward => pure forward.visits
  let used := typing + header + partWork + forwardWork
  let atoms := QpeSchedule.atoms candidate
  let expected := QpeSchedule.expected request candidate
  let check := fun trace => CircuitTraceStream.inspect artifact atoms artifact.entry.implementation trace
    (Limits.maxVisits-used)
  let visits ← match check expected with
    | .error e => IO.println s!"{name}|trace|{typing}|{header}|{partWork}|{forwardWork}|{used}|{repr e}"; return ()
    | .ok visits => pure visits
  let reference := match CircuitTrace.inspect artifact atoms candidate.traceOrder Limits.maxVisits with
    | .error _ => false
    | .ok state => (state.cache[artifact.entry.implementation]?).bind id == some expected
  let refused := fun trace => match check trace with
    | .error .contract => true | _ => false
  let wrongRoute := {expected with route := expected.route.reverse}
  let wrongEvent := {expected with events := expected.events.modify 0 (fun first =>
    {first with positions := [request.target[0]!]})}
  let wrongOrder := {expected with events := expected.events.swapIfInBounds 0 1}
  IO.println s!"{name}|trace-passed|{typing}|{header}|{partWork}|{forwardWork}|{visits}|{used + visits}|{reference}|{refused wrongRoute}|{refused wrongEvent}|{refused wrongOrder}"
'''


def arguments(graph, n, m):
    definitions = graph['definitions']
    array = replay.render.array
    interface = replay.render.interface
    order, seen, atoms = [], set(), []

    def walk(index):
        body = definitions[index]['body']
        if body['tag'] in {'leaf','control','inverse'}:
            atoms.append(index)
        elif body['tag'] == 'sequence':
            for child in body['children']:
                walk(child)
        elif body['tag'] == 'tensor':
            walk(body['left'])
            walk(body['right'])
        else:
            assert body['tag'] in {'rewire','structural'}, body
        if index not in seen:
            seen.add(index)
            order.append(index)

    root = graph['entry']['implementation']
    walk(root)
    hadamards, powers, inverses, providers, power_orders = [], [], [], set(), []
    for index in atoms:
        body = definitions[index]['body']
        if body['tag'] == 'leaf':
            hadamards.append(index)
        elif body['tag'] == 'inverse':
            inverses.append(index)
        else:
            powers.append(index)
            inside = definitions[body['definition']]['body']
            assert inside['tag'] == 'sequence' and len(inside['children']) == 3, inside
            enter, core, leave = inside['children']
            inner = definitions[core]['body']
            providers.add(inner['definition'] if inner['tag'] == 'repeat' else core)
            power_orders.append([enter,leave])
    assert len(hadamards) == len(powers) == m
    [inverse] = inverses
    [provider] = providers

    def atom(index):
        return f'⟨{index},{interface(definitions[index]["interface"])}⟩'

    contract = definitions[root]['interface']
    before = [axis for port in contract['inputs']['quantum'] for axis in port['axes']]
    after = [axis for port in contract['outputs']['quantum'] for axis in port['axes']]
    route = [before.index(axis) for axis in after]
    request = f'⟨{interface(contract)},{array(reversed(range(n,n+m)))},{array(range(n))},{array(route)},{provider}⟩'
    candidate = f'⟨{array(map(atom,hadamards))},{array(map(atom,powers))},{atom(inverse)},' \
                f'{array(order)},{array(map(array,power_orders))},#[]⟩'
    return f'({request}) ({candidate})'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cli',type=Path,required=True)
    parser.add_argument('--record',type=Path,required=True)
    options = parser.parse_args()
    replay.configure_renderer()
    replay.QPE_WIDTHS = [(1,2),(2,3),(1,4),(2,4),(3,4),(4,4),(1,5),(5,3),(8,2)]
    with TemporaryDirectory(prefix='qleisli-qpe-route-schedule-') as workspace:
        directory = Path(workspace)
        (directory / 'Qlirgo.toml').write_text('schema-version = 2\n[qrate]\nedition = "2026"\n')
        bodies = []
        for case, (name, graph, _, _) in enumerate(replay.qpe_cases(options.cli.resolve(),directory)):
            n, m = map(int,name.removeprefix('qpe-').split('-'))
            args = arguments(graph,n,m)
            bodies.append(f'def case{case} : IO Unit := report "{name}" ({replay.render.artifact(graph)}) {args}\n')
    main_function = 'def main : IO Unit := do\n' + ''.join(f'  case{i}\n' for i in range(len(bodies)))
    driver = PRELUDE + ''.join(bodies) + main_function
    commands, binary = replay.build_and_run(driver)
    transcript = commands[-1]['stdout']
    rows = transcript.splitlines()
    assert len(rows) == len(replay.QPE_WIDTHS)
    for line, (n, m) in zip(rows, replay.QPE_WIDTHS, strict=True):
        (name, outcome, typing, headers, powers, forward, trace, total,
         reference, bad_route, bad_event, bad_order) = line.split('|')
        assert (name, outcome) == (f'qpe-{n}-{m}', 'trace-passed')
        assert sum(map(int, (typing, headers, powers, forward, trace))) == int(total) <= 2_000_000
        assert reference == bad_route == bad_event == bad_order == 'true'
    options.record.write_text(json.dumps({'driver_sha256': sha256(driver.encode()).hexdigest(),
                                          'binary_sha256': binary, 'transcript': transcript}, indent=2) + '\n')
    print(transcript, end='')


if __name__ == '__main__':
    main()
