import unittest
from itertools import combinations, product

from real_tower import Tower, add, check_edges, parameters


class TestRealTower(unittest.TestCase):
    def test_size(self):
        with self.assertRaises(ValueError):
            parameters(0)
        self.assertEqual(parameters(3), (7, 56, 105, 113))
        self.assertEqual(parameters(4), (9, 144, 279, 289))

    def test_integer_bound(self):
        # At each bit length, the left side is fixed and the right side
        # smallest for n = 2**(m-1).
        k = 1
        for m in range(6, 8193):
            if parameters(k+1)[1] <= m:
                k += 1
            s, base, _, _ = parameters(k)
            self.assertLessEqual(base, m)
            self.assertLess(m, parameters(k+1)[1])
            n = 1 << (m-1)
            self.assertLessEqual((1 << (2*m-s))*m*m,
                                 8*n*n*(2*(m.bit_length()-1)+3)**2)

    def test_displacements(self):
        for k in range(1, 5):
            self.assertEqual(check_edges(k), 2*((2 << (2*k))-1))

    def test_no_commutation(self):
        t = Tower(3)
        x = (0,)*t.width
        a = t.move(t.move(x, 1), 2)
        b = t.move(t.move(x, 2), 1)
        self.assertNotEqual(a, b)
        self.assertEqual(a, (19, 23, 4, 7, 20, 16, 16))
        self.assertEqual(b, (19, 23, 4, 7, 20, 38, 32))

    def test_cross_terms(self):
        # Exhaust every partner for k=1, including both index swaps.
        t = Tower(1)
        field = range(t.q)
        seen = set()
        for i, a, j in product(field, repeat=3):
            form = ((i,), a, (j,))
            row = [t.term(*form, r) for r in field]
            for _, p, q in row:
                self.assertNotIn((p, q), seen)
                seen.add((p, q))
            for r, s in combinations(field, 2):
                other = t.partner(*form, r, s)
                self.assertEqual(t.partner(*other, r, s), form)
                e, p, q = row[r]
                f, u, v = row[s]
                g, p2, v2 = t.term(*other, r)
                h, u2, q2 = t.term(*other, s)
                self.assertEqual((p, q, u, v), (p2, q2, u2, v2))
                self.assertEqual(e*f, -g*h)
        self.assertEqual(len(seen), 64**2)

    def test_large_cross_terms(self):
        t = Tower(3)
        form = (tuple(range(7)), 85, tuple(range(16, 23)))
        for r in range(1, t.q):
            s = t.mul(r, 7)
            other = t.partner(*form, r, s)
            e, p, q = t.term(*form, r)
            f, u, v = t.term(*form, s)
            g, p2, v2 = t.term(*other, r)
            h, u2, q2 = t.term(*other, s)
            self.assertEqual((p, q, u, v), (p2, q2, u2, v2))
            self.assertEqual(e*f, -g*h)

    def test_fourier(self):
        # Binary characters on V = K x X for k=1. Dual coordinates use
        # the bit dot product, independently of the field trace pairing.
        t = Tower(1)
        def dot(a, b):
            return (a & b).bit_count() & 1
        support = []
        for x in range(64):
            tail = (x >> 3,)
            w = t.read(tail, 0)[1]
            constraints = [(u | (t.read(tail, u)[0][0] << 3), t.product_sign(u, w))
                           for u in (1, 2, 4)]
            for y in range(64):
                if all(1-2*dot(d, y) == sign for d, sign in constraints):
                    support.append((x, y))
        self.assertEqual(len(support), 512)
        for d, h in product(range(64), repeat=2):
            if (d or h) and not dot(d, h):
                self.assertEqual(sum(1-2*(dot(d,y) ^ dot(x,h))
                                     for x, y in support), 0)

    def test_invalid(self):
        t = Tower(2)
        with self.assertRaises(ValueError):
            t.read((0, 0), 1)
        with self.assertRaises(ValueError):
            t.read((0, 0, 0), 32)
        with self.assertRaises(ValueError):
            t.partner((0, 0, 0), 0, (0, 0, 0), 2, 2)
        with self.assertRaises(ValueError):
            add((1,), (1, 2))


if __name__ == "__main__":
    unittest.main()
