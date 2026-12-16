"""Small regression and failure tests. Run with python3 -B tests/test_verifier.py."""
import json
from math import comb
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools import integrity as audit


class ProofChecks(unittest.TestCase):
    def test_graph(self):
        order = audit.ordered(audit.ROOT)
        self.assertEqual(len(order), 2106)
        self.assertEqual(order[-1], 'ExactStatement')
        self.assertTrue({'CertifiedSix', 'CertifiedSeven', 'CertifiedRanks',
                         'AllMapsChecked', 'EightSolution'}.issubset(order))

    def test_cycle(self):
        with patch.object(audit, 'DAG', {'A': {'B'}, 'B': {'A'}}):
            with self.assertRaisesRegex(ValueError, 'Invalid dependency'):
                audit.ordered('A')

    def test_failed_checks_are_rejected(self):
        for line in (b'error: failed', b'sorryAx', b'ofReduceBool', b'ofReduceNat',
                     b"'T' depends on axioms: [propext, CustomAssumption]"):
            with self.subTest(line=line), self.assertRaises(ValueError):
                audit.check_log('T', 'build', line)
        with self.assertRaisesRegex(ValueError, 'axiom reports missing'):
            audit.check_log('CertifiedRanks', 'build', b'')

    def test_wrong_replay(self):
        with self.assertRaises(ValueError):
            audit.check_log('ExactStatement', 'replay', b'replaying EightSolution')
        with self.assertRaises(ValueError):
            audit.check_log('ExactStatement', 'fresh', b'replaying ExactStatement')

    def test_stale_dependency(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp) / 'evidence'
            d.mkdir()
            source = audit.HOME / 'evidence'
            record = json.loads((source / 'results.json').read_text())
            record['modules']['ExactStatement']['imports']['EightSolution'] = '0' * 64
            (d / 'results.json').write_text(json.dumps(record))
            for p in source.iterdir():
                if p.name != 'results.json':
                    (d / p.name).symlink_to(p)
            with patch.object(audit, 'HOME', Path(tmp)):
                with self.assertRaisesRegex(ValueError, 'Stale dependency at ExactStatement'):
                    audit.evidence_audit()

    def test_changed_source(self):
        with patch.dict(audit.MODULES['ExactStatement'], sha256='0' * 64):
            with self.assertRaisesRegex(ValueError, 'Source mismatch at ExactStatement'):
                audit.source_audit()

    def test_late_import_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src = root / 'src'
            src.mkdir()
            padded = ('-- ' + 'x' * 99 + '\n') * 250 + 'import HiddenBadModule\n'
            assert len(padded.encode()) > 20000
            (src / 'ExactStatement.lean').write_text(padded)
            (root / 'MathlibModules.txt').write_text('')
            fake_mods = {'ExactStatement': {'sha256': audit.sha(padded.encode()), 'imports': []}}
            fake_dag = {'ExactStatement': set()}
            with patch.object(audit, 'HOME', root), \
                 patch.object(audit, 'MODULES', fake_mods), \
                 patch.object(audit, 'DAG', fake_dag):
                with self.assertRaisesRegex(ValueError, 'Import mismatch at ExactStatement'):
                    audit.source_audit()

    def test_bad_declarations_record_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp) / 'declarations.txt'
            bad.write_text(
                'Inspected 10 local declarations including 2 theorems from 2106 imported modules.\n'
                'No locally declared axioms. All local axiom lists passed.\n'
                'Direct traversal of 26 roots reached 10 constants from 2106 modules.\n'
                'Axioms reached by traversal [Quot.sound, Lean.ofReduceBool, propext]\n'
            )
            with self.assertRaises(ValueError):
                audit.check_declarations_record(bad, 2106)
            bad2 = Path(tmp) / 'declarations2.txt'
            bad2.write_text(
                'Inspected 10 local declarations including 2 theorems from 100 imported modules.\n'
                'No locally declared axioms. All local axiom lists passed.\n'
                'Axioms reached by traversal [propext]\n'
            )
            with self.assertRaisesRegex(ValueError, 'Module count mismatch'):
                audit.check_declarations_record(bad2, 2106)

    def test_numbers(self):
        self.assertEqual(comb(31, 8), 7888725)
        for n, value in [(33, 8031231), (34, 10267479), (35, 13017520), (36, 16376184)]:
            self.assertEqual(comb(n, 8) - comb(n - 3, 8), value)
        self.assertEqual(8031231 - 474, 8030757)
        self.assertEqual(comb(33, 3) * 8031231, 43818396336)
        self.assertEqual(comb(36, 8) - comb(33, 8) + 1 - comb(25, 7), 15895485)


if __name__ == '__main__':
    unittest.main()
