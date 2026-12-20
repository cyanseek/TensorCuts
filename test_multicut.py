"""Independent checks of the finite witnesses in MULTICUT.md."""

from fractions import Fraction as Q
from itertools import permutations, product
from math import comb
import unittest

from multicut import (binary_misses, check_minors, determinant, missing_bound, price_bound,
                      scores, three_fields)


class MulticutTests(unittest.TestCase):
    def test_elimination(self):
        for n in range(4):
            terms = []
            for p in permutations(range(n)):
                sign = (-1)**sum(p[i] > p[j] for i in range(n) for j in range(i+1, n))
                terms.append((sign, [n*i + j for i, j in enumerate(p)]))
            for entries in product(range(-1, 2), repeat=n*n):
                expected = 0
                for sign, ids in terms:
                    value = sign
                    for h in ids:
                        value *= entries[h]
                    expected += value
                self.assertEqual(determinant([entries[n*i:n*i+n] for i in range(n)]),
                                 expected)
        with self.assertRaises(ValueError):
            determinant([[1, 2]])

    def test_all_target_minors(self):
        for k in (1, 2, 3):
            data = scores(k=k)
            counts = check_minors(data, k=k)
            expected = tuple((comb(k, t)*2**(k-1)-(t == 0)) *
                             ((1+2**(k-t))**(2**t)-1) for t in range(k+1))
            self.assertEqual(counts, expected)
        self.assertEqual(sum(counts), 2292)
        self.assertEqual(binary_misses(data), 14)

    def test_no_direct_bank(self):
        data = scores(omit_direct=True)
        self.assertEqual(check_minors(data), (24, 288, 960, 1020))
        self.assertEqual(binary_misses(data), 14)
        self.assertEqual(len(data), 64)
        self.assertNotEqual(data, scores())
        self.assertTrue(missing_bound(256)["exact_ruled_out"])
        self.assertTrue(missing_bound(1024, 1, 1)["error_above_one_sixteenth"])
        self.assertFalse(missing_bound(1024, 8, 1)["error_above_one_sixteenth"])
        self.assertFalse(missing_bound(100)["exact_ruled_out"])

    def test_fail_on_corrupted_score(self):
        table = scores()
        table[(0,)*6] = 0
        with self.assertRaises(ArithmeticError):
            check_minors(table)
        with self.assertRaises(ArithmeticError):
            check_minors(dict.fromkeys(table, 1))

    def test_rational_gaps(self):
        self.assertTrue(price_bound(512)["exact_ruled_out"])
        self.assertFalse(price_bound(400)["exact_ruled_out"])
        self.assertTrue(price_bound(2048, 1, 1)["error_above_one_sixteenth"])
        self.assertFalse(price_bound(2048, 3, 1)["error_above_one_sixteenth"])
        for args in ((0, 0, 1), (10, -1, 1), (5, 0, 0)):
            with self.assertRaises(ValueError):
                price_bound(*args)

    def test_exceptional_cap(self):
        for i, j in product(range(101), range(51)):
            a, c = Q(i, 10), Q(j, 10)
            verdict, cert = three_fields(a, c)
            if verdict == "one bank":
                self.assertGreaterEqual(a, 9)
            elif verdict == "integer crossing":
                u, v, y = cert
                self.assertEqual(u + v, 4)
                self.assertEqual(2*(u+1), a+y)
                self.assertEqual(2*(v+1), 2*y)
                self.assertTrue(0 <= u <= 4 and 0 <= v <= 4 and 0 <= y <= c)
                if a == 0:
                    self.assertEqual((u, v, y), (1, 3, 4))
            else:
                self.assertEqual(verdict, "error tends to one")
                self.assertLess(a, 9)
                self.assertLess(a + 3*c, 12)
                self.assertGreater(1-cert, 0)
                self.assertGreater(1+2*cert, 0)
                for r, s in product((1, -1), repeat=2):
                    price_sq = 3+2*cert*(r+s+r*s)
                    self.assertGreater(price_sq, a if r == s == 1 else c)

    def test_gram_boundary(self):
        self.assertEqual(three_fields(0, 4)[0], "integer crossing")
        self.assertEqual(three_fields(0, Q(3999, 1000))[0], "error tends to one")
        self.assertEqual(three_fields(9, 0)[0], "one bank")
        self.assertEqual(three_fields(3, 3)[0], "integer crossing")
        with self.assertRaises(ValueError):
            three_fields(-1, 0)


if __name__ == "__main__":
    unittest.main()
