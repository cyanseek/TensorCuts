from fractions import Fraction as Q
from itertools import product
import unittest

from profiles import caps, low_cap_example, profile, verify


class IndependentBudgets(unittest.TestCase):
    def test_all_allocations(self):
        for params in product(range(4, 13), repeat=4):
            exps = tuple(Q(i, 4) for i in params)
            mode, cert = profile(exps)
            self.assertTrue(verify(exps, (mode, cert)))
            self.assertEqual(mode == "crossing", sum(i*i for i in params) >= 192)

    def test_same_total(self):
        first, second = (25, 26, 27, 32), (23, 24, 31, 32)
        self.assertEqual(sum(first), sum(second))
        self.assertEqual(max(first), max(second))
        for ns, mode, total in ((first, "separation", 3054),
                                (second, "crossing", 3090)):
            exps = [Q(i, 16) for i in ns]
            self.assertGreater(min(caps(exps)), 2)
            self.assertEqual(sum(caps(exps)), Q(total, 256))
            self.assertEqual(profile(exps)[0], mode)
            self.assertTrue(verify(exps, profile(exps)))

    def test_zero_first_branch(self):
        params = (1, 1, 2, 3)
        mode, cert = profile(params)
        self.assertEqual(cert[0:2], (0, 4))
        self.assertTrue(verify(params, (mode, cert)))
        self.assertTrue(verify(params[::-1], profile(params[::-1])))

    def test_invalid_certificate(self):
        for params in ((1, 1, 1, 1), (2, 2, 2, 2)):
            mode, cert = profile(params)
            for i in range(len(cert)):
                bad = cert[:i]+(cert[i]+1,)+cert[i+1:]
                self.assertFalse(verify(params, (mode, bad)))
        self.assertFalse(verify((2, 1, 1, 1), ("separation", (0, 0, 0, 1))))
        self.assertFalse(verify((2, 1, 1, 1), ("separation", (-1, 1, 1, 0))))
        self.assertFalse(verify((2, 1, 1, 1), ("other", ())))

    def test_premise(self):
        for values in ((1, 1, 1), (1, 1, 1, 0), (1, 1, 1, Q(99, 100))):
            with self.assertRaises(ValueError):
                profile(values)
        for i in range(3, 103):
            h = Q(1, i)
            a, b, c, d = low_cap_example(h)
            self.assertTrue(a == b and b > c >= 1 > d)
            self.assertEqual(12-a-b-c-d, h*(2-3*h))
            self.assertLess(2*a, 10)
        for h in (0, Q(1, 2), 1):
            with self.assertRaises(ValueError):
                low_cap_example(h)


if __name__ == "__main__":
    unittest.main()
