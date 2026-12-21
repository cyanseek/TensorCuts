"""Regression checks for the eight leaves and the strict boundary."""
import unittest
from fractions import Fraction as Q

from eight import binary_demo, certificate, residual_sign
from recross import boundary, check


class EightCuts(unittest.TestCase):
    def test_scaled_certificates(self):
        for L, n in [(10000, 16967), (10**8, 169630700)]:
            with self.subTest(scale=L):
                _, slack, leaves = certificate(L, n)
                self.assertEqual(len(slack), 7)
                self.assertGreater(min(slack), 0)
                self.assertEqual([leaf.mask for leaf in leaves],
                                 [682, 410, 678, 11882, 20134, 167590, 107866, 1642])
                limits = {42: 13*L//5-1, 26: n-1, 38: 7*L//5-1}
                for m, edges, _ in leaves:
                    cost = sum(edges[i].w for i in boundary(m, edges))
                    self.assertEqual(cost, limits[m % 64])

    def test_integer_factors(self):
        _, _, leaves = certificate()
        self.assertEqual(binary_demo(leaves), {42: 10, 26: 10, 38: 14})

    def test_strict_threshold(self):
        self.assertEqual(residual_sign(Q("1.69630665")), -1)
        self.assertEqual(residual_sign(Q("1.69630666")), 1)
        self.assertEqual(residual_sign(Q("1.700")), 1)
        with self.assertRaises(ValueError):
            certificate(10000, 16963)
        with self.assertRaises(ValueError):
            residual_sign(1.7)

    def test_no_unearned_rounding(self):
        plan, _, _ = certificate()
        with self.assertRaises(ValueError):
            check(plan, {42: 25999, 26: 16965, 38: 13999})
        with self.assertRaises(ValueError):
            check(plan._replace(x=plan.x-1), {42: 25999, 26: 16966, 38: 13999})


if __name__ == '__main__':
    unittest.main()
