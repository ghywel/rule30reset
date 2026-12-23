"""Offline checks for the R390 overlay. No live service or database required."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import unittest

import projection as p


class TestProjection(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.scan = Path(tmp.name) / 'last.csv'
        self.scan.write_text('w,M,I,low,high\n65536,712,-24665952,-2304,976\n'
                             '131072,1800,54626448,540,1996\n')
        self.blocks = p.Blocks(self.scan)

    def test_window_and_incomplete_checkpoint(self):
        rows = [dict(n=65536, d=-156680)]
        first = p.series(dict(n=65536, d=-156680), rows, self.blocks)
        self.assertEqual(len(first['measured']), 1)
        self.assertTrue(first['precise'])
        self.assertEqual(first['measured'][0][:2], [65536, -156680])
        # The first occupied height of each block end evaluates I directly.
        for w, value in [(65536, -24665952), (131072, 54626448)]:
            n = (w*1000 + 756)//757
            s = p.series(dict(n=n, d=1234), rows, self.blocks)
            self.assertTrue(s['precise'])
            self.assertEqual(len(s['measured']), 2)
            t, d, m, err = s['measured'][-1]
            self.assertEqual((t, d), (n, 1234))
            self.assertLessEqual(abs(m - value*1000/p.SCALE), err)
            self.assertLessEqual(err, 1)
        self.assertEqual(len(self.blocks.rows), 3)

    def test_recovery(self):
        self.scan.unlink()
        self.assertEqual(p.series(dict(n=0, d=0), [], self.blocks)['measured'], [])
        fallback = p.series(dict(n=100000, d=0), [], self.blocks)
        self.assertFalse(fallback['precise'])
        self.assertIsNone(fallback['measured'][0][3])
        self.scan.write_text('bad data')
        self.assertFalse(p.series(dict(n=100000, d=-100), [], self.blocks)['precise'])
        with patch.object(p, 'curve', side_effect=FileNotFoundError):
            self.assertIn('unavailable', p.panel(dict(n=1, d=1), []))

    def test_horizon_and_turns(self):
        s = p.series(dict(n=p.END+1, d=17), [], self.blocks)
        self.assertEqual(s['measured'][-1][2:], [None, None])
        model = dict(s['curve'])
        self.assertEqual([model[t]>0 for t in p.TURNS], [True, False, True])
        self.assertEqual([model[t]>0 for t in p.PEAKS], [False, True, False, True])
        self.assertEqual(s['curve'][-1], (p.END, 1456900368920544))
        self.assertIn('"now":42', p.panel(dict(n=42, d=64), []))


if __name__ == '__main__':
    unittest.main()
