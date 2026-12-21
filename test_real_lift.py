import unittest
from itertools import combinations, product
from math import isqrt

from real_lift import Lift, bound, check_level, dimensions, level
from real_tower import add


class LiftTests(unittest.TestCase):
    def test_exact_sizes(self):
        self.assertEqual(dimensions(0), (3, 6, 9))
        self.assertEqual(dimensions(2), (9, 45, 81))
        self.assertEqual(dimensions(3), (17, 153, 289))
        self.assertEqual(dimensions(4), (33, 561, 1089))

    def test_padded_sizes(self):
        for m in range(6, 8193):
            # Worst n for the inequality at this bit length.
            n = 1 << (m-1)
            h, r = bound(n)
            s, start, _ = dimensions(h)
            self.assertLessEqual(start, m)
            self.assertLess(m, dimensions(h+1)[1])
            self.assertEqual(r << s, 1 << (2*m))
            self.assertLess(isqrt(m//2), s)
            self.assertLessEqual(r << isqrt(m//2), 2*n*n)

    def test_displacements(self):
        self.assertEqual([check_level(h) for h in range(4)], [14, 62, 1022, 44])

    def test_multiplication(self):
        # Independent recursion using the two-component product in Lean.
        t = Lift(3)
        def multiply(i, stride, x, y):
            if len(x) == 1:
                z = y[0]
                for _ in range(i):
                    z = t.sq(t.sq(z))
                return (t.mul(x[0], z),)
            a, b, c, d = x[::2], x[1::2], y[::2], y[1::2]
            low = multiply(i, 2*stride, a, c)
            high = add(multiply(i, 2*stride, a, d), multiply(i+stride, 2*stride, b, c))
            return tuple(v for pair in zip(low, high) for v in pair)
        for stride in (1, 2, 4, 8):
            x = tuple(i*i+37 for i in range(8//stride))
            y = tuple(83*i+31 for i in range(8//stride))
            for j in range(1, 9):
                self.assertEqual(t.product(j, stride, x, y), multiply(j, stride, x, y))

    def test_small_pairing(self):
        t = Lift(0)
        seen = set()
        for i, a, j in product(range(8), repeat=3):
            form = ((i,), a, (j,))
            row = [t.term(*form, r) for r in range(8)]
            for _, p, q in row:
                self.assertNotIn((p, q), seen)
                seen.add((p, q))
            for r, s in combinations(range(8), 2):
                other = t.partner(*form, r, s)
                self.assertEqual(t.partner(*other, r, s), form)
                e, p, q = row[r]
                f, u, v = row[s]
                g, p2, v2 = t.term(*other, r)
                h, u2, q2 = t.term(*other, s)
                self.assertEqual((p, q, u, v), (p2, q2, u2, v2))
                self.assertEqual(e*f, -g*h)
        self.assertEqual(len(seen), 64**2)

    def test_larger_pairing(self):
        for height in (1, 2, 3):
            t = Lift(height)
            form = (tuple(range(t.k)), 13, tuple(range(7, 7+t.k)))
            for r in range(1, 19):
                s = r ^ 17
                partner = t.partner(*form, r, s)
                e, p, q = t.term(*form, r)
                f, u, v = t.term(*form, s)
                g, p2, v2 = t.term(*partner, r)
                h, u2, q2 = t.term(*partner, s)
                self.assertEqual((p, q, u, v), (p2, q2, u2, v2))
                self.assertEqual(e*f, -g*h)

    def test_noncommuting(self):
        t = Lift(2)
        x = (0,)*4
        self.assertNotEqual(t.move(t.move(x, 1), 2), t.move(t.move(x, 2), 1))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            level(5)
        with self.assertRaises(ValueError):
            bound(31)
        with self.assertRaises(ValueError):
            Lift(-1)
        t = Lift(2)
        with self.assertRaises(ValueError):
            t.read((0, 0), 1)
        with self.assertRaises(ValueError):
            t.read((0,)*4, t.q)


if __name__ == "__main__":
    unittest.main()
