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

    def test_numbers(self):
        self.assertEqual(comb(31, 8), 7888725)
        for n, value in [(33, 8031231), (34, 10267479), (35, 13017520), (36, 16376184)]:
            self.assertEqual(comb(n, 8) - comb(n - 3, 8), value)
        self.assertEqual(8031231 - 474, 8030757)
        self.assertEqual(comb(33, 3) * 8031231, 43818396336)
        self.assertEqual(comb(36, 8) - comb(33, 8) + 1 - comb(25, 7), 15895485)


if __name__ == '__main__':
    unittest.main()
