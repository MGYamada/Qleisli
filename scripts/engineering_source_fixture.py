"""Build small engineering comparisons with repeated source identities.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""
import copy


def source_receipts(artifact, count, size):
    """Bind every receipt to one retained row and keep the root operator."""
    graph = copy.deepcopy(artifact)
    assert not graph['evidence'] and len(graph['programs']) == 1
    program = graph['programs'][0]
    operation = next(op for op in program['operations'] if op['tag'] == 'apply_unitary')
    identity = dict(quantum_inputs=[dict(token=0, wires=[0], shape=dict(bits=1))],
                    classical_inputs=[], operations=[], quantum_outputs=[0], classical_outputs=[],
                    declared_effect='unitary')
    graph['sources'] = [dict(path='a', text='a' * size)]
    graph['programs'] = [identity, copy.deepcopy(identity), program]
    graph['root'] = 2
    for i in range(count):
        graph['evidence'].append(dict(tag='circuit', signature=dict(tag='bit'), implementation=0,
            specification=1, identity=dict(implementation=f'id{i}', specification=f'spec{i}', sources=[0])))
        operation['steps'].append(dict(controls=[], action=dict(
            tag='contract', indices=[0], evidence=i, adjoint=False)))
    return graph
