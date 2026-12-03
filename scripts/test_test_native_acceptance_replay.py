"""Only a versioned, typed outcome can count as an acceptance decision."""
import sys
import unittest
from unittest.mock import patch
from test_native_acceptance_replay import OUTCOME_HEADER, NATIVE_PROTOCOL, coefficient_decisions, decision, run_decision


def frame(*fields):
    return '\t'.join((OUTCOME_HEADER, str(NATIVE_PROTOCOL), *fields)) + '\n'


class NativeReplay(unittest.TestCase):
    def test_acceptance_requires_the_expected_version_and_process_status(self):
        accept = frame('native-accept')
        self.assertEqual(decision(0, accept, False), (True, 'native-accept', None, None))
        for status, output in [(1, accept), (0, accept.strip()), (0, accept + '\n'),
                               (0, accept.replace('\t4\t', '\t3\t'))]:
            with self.subTest(status=status, output=output), self.assertRaises(ValueError):
                decision(status, output, False)

    def test_only_explicit_native_rejections_count(self):
        for code in ('format', 'invalid_ir', 'contract', 'limit', 'decoded_view', 'coefficient_domain'):
            rejection = frame('native-rejection', code, code)
            self.assertEqual(decision(1, rejection, False), (False, 'native-rejection', code, code))
            with self.assertRaises(ValueError):
                decision(101, rejection, False)
        for output in (frame('native-rejection', 'unknown', 'format'),
                       frame('native-rejection', 'version', 'kernel'),
                       frame('unknown', 'contract'), 'error\tcontract\n'):
            with self.subTest(output=output), self.assertRaises(ValueError):
                decision(1, output, False)

    def test_acceptance_is_independent_of_stderr_prose(self):
        rejection = frame('native-rejection', 'clean_workspace', 'contract')
        for message in ('workspace restoration failed', 'different prose', ''):
            output = run_decision(
                [sys.executable, '-c',
                 f'import sys; print({rejection!r}, end=""); sys.stderr.write({message!r}); sys.exit(1)'],
                False,
            )
            self.assertIs(output['accepted'], False)
            self.assertEqual(output['origin'], 'native-rejection')
            self.assertEqual(output['native_code'], 'clean_workspace')
            self.assertEqual(output['stderr'], message)

    def test_process_failure_never_counts_as_rejection(self):
        malformed = run_decision([sys.executable, '-c', 'print("error"); raise SystemExit(1)'], False)
        timeout = run_decision([sys.executable, '-c', 'import time; time.sleep(4)'], False, timeout=0.1)
        for observed, code in ((malformed, 'runner-protocol'), (timeout, 'timeout')):
            self.assertIsNone(observed['accepted'])
            self.assertEqual(observed['origin'], 'infrastructure')
            self.assertEqual(observed['code'], code)
        for code in ('limit', 'format', 'io', 'kernel'):
            self.assertEqual(decision(2, frame('infrastructure', code), False),
                             (None, 'infrastructure', None, code))

    def test_coefficient_replay_requires_both_domains_and_inclusion_for_accepted_pairs(self):
        command = ['runner', 'kernel', 'artifact', 'request']
        for expected in (True, False):
            calls = []

            def run(args, empty):
                self.assertFalse(empty)
                self.assertEqual(args[:1] + args[2:], command)
                calls.append(args[1])
                return dict(accepted=None if args[1] == '--r3-inclusion' else expected)

            with patch('test_native_acceptance_replay.run_decision', side_effect=run):
                result = coefficient_decisions(command, False, expected)
            required = ['--paradigm=R_3', '--paradigm=R_infty']
            if expected:
                required.append('--r3-inclusion')
            self.assertEqual(calls, required)
            self.assertIs(result['matched'], not expected)

    def test_empty_file_bound_is_reviewed_separately(self):
        proposal_bound = frame('proposal-bound', 'limit')
        self.assertEqual(decision(1, proposal_bound, True), (False, 'proposal-bound', None, 'limit'))
        with self.assertRaises(ValueError):
            decision(1, proposal_bound, False)


if __name__ == '__main__':
    unittest.main()
