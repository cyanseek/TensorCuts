"""Verify all scores, the numerical bounds, and the three closed forms."""

import unittest
from itertools import combinations
from math import comb

from causal import design, lower_details, triangular
from first_saving import verify


class CausalTests(unittest.TestCase):
    def test_formulas(self):
        for d in range(1, 33):
            for b, q in ((1, 1), (3, 2), (0, 5), (1, 2), (3, 6)):
                floor, plan = design(d, b, q)
                n = comb(d+1, 2)
                expected = n
                if b >= q:
                    expected = (d+1)**2//4
                elif q == 2*b:
                    expected = n - (n - (d+1)**2//4)//2
                self.assertEqual((floor, plan.width), (expected, expected))
                self.assertTrue(verify(triangular(d), b, q, plan))

    def test_even_ratio(self):
        for r in range(1, 6):
            for m in range(1, 7):
                for padding in range(2):
                    d = (r+1)*m + padding - 1
                    expected = comb(d+1, 2) - comb(m, 2) - padding*(m//(r+1))
                    floor, plan = design(d, 2, 4*r)
                    self.assertEqual((floor, plan.width), (expected, expected))
                    self.assertTrue(verify(triangular(d), 2, 4*r, plan))

    def test_cut_search(self):
        for d in range(1, 9):
            for b in range(4):
                for q in range(1, 9):
                    bound = 0
                    for t in range(d+1):
                        cost = b + q - b*t
                        if cost <= 0:
                            continue
                        for cuts in combinations(range(d), t):
                            missed = sum(not any(i <= x <= j for x in cuts)
                                         for i in range(d) for j in range(i, d))
                            bound = max(bound, comb(d+1, 2) - b*missed//cost)
                    self.assertEqual(lower_details(d, b, q)[0], bound)
                    floor, plan = design(d, b, q)
                    self.assertEqual(floor, max(bound, (d+1)**2//4))
                    self.assertLessEqual(floor, plan.width)
                    self.assertTrue(verify(triangular(d), b, q, plan))

    def test_malformed(self):
        for params in ((0, 1, 1), (2, -1, 1), (2, 1, 0), (4.5, 1, 1)):
            with self.assertRaises(ValueError):
                design(*params)
