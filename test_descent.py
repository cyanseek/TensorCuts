import unittest
from fractions import Fraction as F
from itertools import product
from math import lcm

from bankbits import _integer
from descent import Half, Projection, certificate, cover, demo, verify


def lattice_oracle(rows, h):
    # Independent check by integral column operations on the scaled generators.
    g = [[F(1)] + [F(0)]*(len(rows[0])-1)]
    g.extend([F(t)*2**h for t in row] for row in rows)
    d = lcm(*(x.denominator for row in g for x in row))
    _, coords = _integer([[int(x*d) for x in col] for col in zip(*g)])
    return all(row[0] % 2 == 0 for row in coords)


class DescentTests(unittest.TestCase):
    def test_real_pair(self):
        self.assertEqual(demo(), dict(
            entries=256, grid_bits=3, half_sites=2, exceptions=16, covers=(1, 4),
            original_ranks=(7, 8), repair_ranks=(1, 4), projected_ranks=(6, 5),
            image_of_one=5985, max_denominator=8, changed_raw=256,
            preserved_readouts=256))

    def test_odd_denominators(self):
        rows = [(F(x, 8*d),) for x, d in
                [(1, 2**701+13), (-3, 2**490+17), (7, 2**800+3)]]
        f = certificate(rows, 3, 230)
        self.assertIsInstance(f, Projection)
        self.assertEqual(f.weights[0] % 2**230, 1)
        self.assertTrue(verify(rows, 3, 230, f))
        self.assertIsInstance(certificate(rows, 2, 230), Half)

    def test_irrational_relations(self):
        # Read (a,b) as a + b*sqrt(2).
        rows = [(F(1, 2**400), 1), (F(1, 2**400)+F(1, 16), 1)]
        for row in rows:
            self.assertIsInstance(certificate([row], 0, 6), Projection)
        out = certificate(rows, 3, 6)
        self.assertIsInstance(out, Half)
        self.assertEqual(len(out.coefficients), 2)
        self.assertTrue(verify(rows, 3, 6, out))
        self.assertIsInstance(certificate(rows, 4, 6), Projection)

    def test_all_basis_directions_needed(self):
        for s in range(2, 9):
            rows = [(0,) + tuple(int(i == j) for j in range(s-1))
                    for i in range(s-1)]
            rows.append((F(1, 2),) + (1,)*(s-1))
            half = certificate(rows, 0, 2)
            self.assertEqual(len(half.coefficients), s)
            for i in range(s):
                self.assertIsInstance(certificate(rows[:i]+rows[i+1:], 0, 2),
                                      Projection)

    def test_elimination_vs_integer_basis(self):
        cases = 0
        for x in product([F(-1, 2), F(0), F(1, 3), F(3, 4)], repeat=6):
            rows = [x[:2], x[2:4], x[4:]]
            for h in (0, 1):
                out = certificate(rows, h, 4)
                self.assertTrue(verify(rows, h, 4, out))
                self.assertEqual(isinstance(out, Half), lattice_oracle(rows, h))
                cases += 1
        self.assertEqual(cases, 8192)

    def test_degenerate_and_out_of_order_pivots(self):
        a = [(0, 0, 1, 1), (0, 0, 2, 2), (F(1, 3), 0, F(-1, 32), F(1, 2))]
        for rows in [a, list(reversed(a)), a+[(F(1, 2), 0, 1, 1)],
                     [(0, 0, 0, 0)], [(1,)]]:
            out = certificate(rows, 0, 13)
            self.assertTrue(verify(rows, 0, 13, out))
            self.assertEqual(isinstance(out, Half), lattice_oracle(rows, 0))

    def test_cert_rejection(self):
        rows = [(F(1, 3), 1), (F(5, 6), 1)]
        for fake in [Half(0, {0: 1, 1: 1}), Half(0, {-1: 1}), Half(F(1, 2), {}),
                     Projection((32, 0)), Projection((1,)), Projection((1, 1)),
                     Projection((1, F(-1, 3))), None]:
            self.assertFalse(verify(rows, 0, 5, fake))
        self.assertTrue(verify(rows, 0, 5, Half(0, {0: -1, 1: 1})))

    def test_covers(self):
        edges = list(product(range(3), repeat=2))
        for mask in range(512):
            support = {e for i, e in enumerate(edges) if mask >> i & 1}
            matching, rows, cols = cover(support)
            want = min(t.bit_count() for t in range(64) if all(
                t >> i & 1 or t >> (3+j) & 1 for i, j in support))
            self.assertEqual(len(matching), want)
            self.assertEqual(len(rows)+len(cols), want)

    def test_bad_inputs(self):
        for rows, h, n in [([], 1, 2), ([()], 0, 4), ([(1,), (2, 3)], 1, 1),
                           ([(1,)], -1, 1), ([(0,)], 0, 0)]:
            with self.assertRaises(ValueError):
                certificate(rows, h, n)
        with self.assertRaises(ValueError):
            Projection((1, 0)).apply([1])


if __name__ == "__main__":
    unittest.main()
