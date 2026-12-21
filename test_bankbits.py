import unittest
from fractions import Fraction as F
from itertools import product

from bankbits import _bounded, _entry, _integer, compile_bank, demo, rank


class BankBitsTests(unittest.TestCase):
    def test_unequal_group_sizes(self):
        w = demo()
        self.assertEqual(w["entries"], 256)
        self.assertEqual(w["terms"], 8)
        self.assertEqual(w["bits"], (120, 60))
        self.assertEqual(w["coarse_bits"], 24)
        self.assertEqual(w["packed_ranks"], (2, 2))
        self.assertEqual(w["expanded_widths"], (28, 18))
        self.assertEqual(w["numerator_ranks"], (4, 4))
        self.assertEqual(w["wraps"], 41)
        self.assertEqual(w["changed"], 24)
        self.assertEqual(w["max_packing_error"], F(9, 2**60))
        self.assertEqual(w["max_drift"], F(9, 2**60))
        self.assertEqual(w["drift_bound"], F(25, 2048))

    def test_one_bit_and_exact(self):
        for sizes in [(1, 1), (2, 1), (1, 3), (6, 9)]:
            w = demo(d=3, weight=1, sizes=sizes, q=1, stride=22, t=10)
            self.assertLessEqual(w["max_drift"], w["drift_bound"])
            if sizes == (1, 1):
                self.assertEqual(w["max_packing_error"], 0)
                self.assertEqual(w["max_drift"], 0)

    def test_zero_rectangle(self):
        for d in (None, 1):
            w = compile_bank([[0, 0, 0], [0, 0, 0]], 2, 2, 0, d)
            self.assertEqual((w.rank_in, w.width, w.bound), (0, 0, 0))
            self.assertEqual(w.numerator, [[0]*3]*2)

    def test_factorizations(self):
        for a, b, c, d, e, f in product(range(-1, 2), repeat=6):
            matrix = [[a, b, c], [d, e, f]]
            for transform in (_bounded, _integer):
                left, right = transform(matrix)
                self.assertEqual(len(left), rank(matrix))
                self.assertEqual(len(right), len(left))
                for i, j in product(range(2), range(3)):
                    self.assertEqual(_entry(left, right, i, j), matrix[i][j])

    def test_column_lattice(self):
        # No input column alone is a basis of the integral column group.
        a = [[6, -10, 15], [12, -20, 30]]
        left, right = _integer(a)
        self.assertEqual(len(left), 1)
        self.assertEqual(abs(left[0][0]), 1)
        self.assertEqual([_entry(left, right, 0, j) for j in range(3)], a[0])

    def test_large_signed_odd_grid(self):
        big = 2**600 + 19
        for d in (3, 5, 7, 11, 15):
            a = [[F(x*y, d) for y in (-11, 7, big)] for x in (big, -17, 0)]
            w = compile_bank(a, 3, 12, 4, d)
            self.assertEqual((w.rank_in, w.width), (1, 4))
            self.assertTrue(any(abs(x) > 2**500 for row in w.shifts for x in row))
            for i, j in product(range(3), repeat=2):
                self.assertLessEqual(abs(a[i][j] - w.lift(i, j, 8)), w.bound)

    def test_magnitude_only(self):
        a = [[F(x*y, 3*2**300+7) for y in (1, -2**300, 2**299)]
             for x in (-3, 0, 1)]
        left, right = _bounded(a)
        self.assertEqual(len(left), 1)
        self.assertEqual(max(map(abs, right[0])), 1)
        self.assertEqual(left[0][0], a[0][1])
        w = compile_bank(a, 1, 10, 0)
        self.assertGreater(abs(a[0][1]-w.lift(0, 1, 2)), 0)
        self.assertEqual(w.shifts, [[0]*3]*3)

    def test_many_base_digits(self):
        a = [[F(x*y, 97) for y in (1, -11, 65)]
             for x in (-(2**71+5), 9, 2**70+124)]
        w = compile_bank(a, 2, 4, 72)
        self.assertEqual(w.width, 22)
        self.assertGreater(rank(w.numerator), w.rank_in)
        self.assertLess(abs(w.lift(0, 2, 4) - a[0][2]), w.bound)

    def test_residue_boundary(self):
        # Returning the canonical residue of the coarse table can be wrong.
        x = F(-1, 257)
        w = compile_bank([[x]], 1, 8, 0)
        u, v = x + 2, w.lift(0, 0, 2) + 2
        self.assertLess(abs(u-v), w.bound)
        self.assertEqual(v, 2)
        self.assertGreater(abs(u-(v % 2)), 1)

    def test_bad_inputs(self):
        for matrix, q, t, bits, d in [
            ([], 1, 1, 0, 1), ([[]], 1, 1, 0, 1), ([[0], [0, 1]], 1, 1, 0, 1),
            ([[1]], 0, 1, 0, None), ([[2]], 2, 1, 3, None),
            ([[F(1, 3)]], 1, 2, 1, 3), ([[F(1, 3)]], 1, 2, 1, 2),
            ([[1]], 1, 3, 1, 0), ([[2]], 1, 3, 0, None)
        ]:
            with self.assertRaises(ValueError):
                compile_bank(matrix, q, t, bits, d)
        with self.assertRaises(ValueError):
            demo(stride=2)


if __name__ == "__main__":
    unittest.main()
