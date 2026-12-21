import unittest
from itertools import product
from math import comb

import commuting_limit as cl
import real_squares as rs


class RealSquareTests(unittest.TestCase):
    def test_trace_and_phase(self):
        self.assertEqual(set(rs.trace(r) for r in rs.F), {0, 1})
        for w, r, s in product(rs.F, repeat=3):
            self.assertEqual(rs.SIGN[w][r ^ s], rs.SIGN[w][r]*rs.SIGN[w][s])
            if r != s:
                self.assertEqual(rs.SIGN[w][r ^ s], -rs.SIGN[w ^ rs.CUBE[r ^ s]][r ^ s])

    def test_rectangle_partner(self):
        # The partner translates b and c, so checking b=c=0 suffices for the indices.
        for a, r, s in product(rs.F, repeat=3):
            if r == s:
                continue
            h = a ^ r ^ s
            b = rs.CUBE[a ^ r] ^ rs.CUBE[a ^ s]
            c = rs.CUBE[r] ^ rs.CUBE[s]
            old = list(rs.terms(a, 0, 0))
            new = list(rs.terms(h, b, c))
            self.assertEqual(old[r][1:], (new[r][1], new[s][2]))
            self.assertEqual(old[s][1:], (new[s][1], new[r][2]))
            self.assertEqual(old[r][0]*old[s][0], -new[r][0]*new[s][0])

    def test_full_inputs(self):
        self.assertEqual(rs.check(), (32768, 1048576, 32097992696))

    def test_length(self):
        with self.assertRaises(ValueError):
            rs.compose([], [])

    def test_weight_blocks(self):
        self.assertEqual(sorted(cl.WEIGHTS), [k for k in range(1, 64) if k.bit_count() <= 2])
        ranks = cl.top()
        self.assertEqual(len(ranks), 63)
        self.assertEqual(sum(ranks), 6*comb(21, 6))
        for i, r in enumerate(ranks):
            self.assertEqual(r, ranks[2*i % 63])

    def test_low_by_columns(self):
        # Eliminate columns, pivoting first on the largest proper subset.
        pivots = {}
        count = 0
        for n in range(1, 6):
            for mask in cl.columns(n)[0]:
                count += 1
                col = {0}
                for i in cl.bits(mask):
                    col.update({m | i for m in col})
                col.remove(mask)
                while col:
                    p = max(col)
                    if p in pivots:
                        col ^= pivots[p]
                    else:
                        pivots[p] = col
                        break
        self.assertNotIn(0, pivots)
        self.assertEqual(cl.low(), (count, len(pivots), len(pivots)+1))
        self.assertEqual(cl.low(), (2646, 2615, 2616))
