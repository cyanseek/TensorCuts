"""Cross-check the integer certificates with bounded, direct counting."""
from copy import deepcopy
from itertools import product
from math import gcd
import unittest

from replication import balance, realize, threshold, verify


def attainable(cols, dim, bound):
    origin = (0,)*dim
    stack = [origin]
    seen = {origin}
    while stack:
        x = stack.pop()
        for v in cols:
            y = tuple(a+b for a, b in zip(x, v))
            if max(y) <= bound and y not in seen:
                seen.add(y)
                stack.append(y)
    return seen


class Replication(unittest.TestCase):
    def test_exhaustive(self):
        checked = 0
        for dim, limit in [(2, 3), (3, 2)]:
            universe = [a for a in product(range(limit), repeat=dim) if any(a)]
            for use in product([False, True], repeat=len(universe)):
                cols = [a for a, bit in zip(universe, use) if bit]
                cert = balance(cols, dim)
                self.assertTrue(verify(cols, dim, cert))
                seen = attainable(cols, dim, 6)
                found = [k for k in range(1, 7) if (k,)*dim in seen]
                self.assertEqual(cert["feasible"], bool(found))
                if found:
                    self.assertEqual(cert["period"], gcd(*found))
                    active = {i for i, c in enumerate(cols)
                              if any(tuple(k-b for b in c) in seen for k in found)}
                    self.assertEqual({j for j, _, _ in cert["terms"]}, active)
                checked += 1
        self.assertEqual(checked, 384)

    def test_signed_is_not_positive(self):
        # gcd one does not have to be attainable with nonnegative counts.
        cols = [(2,), (3,)]
        p = balance(cols, 1)
        self.assertEqual(p["period"], 1)
        self.assertTrue(any(z < 0 for _, _, z in p["terms"]))
        self.assertNotIn((1,), attainable(cols, 1, 8))

    def test_infeasible(self):
        p = balance([(1, 2)], 2)
        self.assertFalse(p["feasible"])
        self.assertFalse(verify([(1, 2)], 2, dict(p, price=[0, 0])))
        self.assertFalse(verify([(1, 1)], 2, p))

    def test_tamper(self):
        cols = [(2, 0), (0, 3), (0, 3)]
        p = balance(cols, 2)
        self.assertEqual(p["period"], 6)
        for k in ("period", "copies", "modulus"):
            self.assertFalse(verify(cols, 2, dict(p, **{k: p[k]+1})))
        self.assertFalse(verify(cols, 2, dict(p, residues=[0, 0])))
        for index in range(3):
            wrong = deepcopy(p)
            wrong["terms"][0][index] += 1
            self.assertFalse(verify(cols, 2, wrong))
        for invalid in (None, {}, 5, dict(p, terms=[-2]), dict(p, price=[0, 1])):
            self.assertFalse(verify(cols, 2, invalid))

    def test_face(self):
        cols = [(1, 0), (1, 1), (2, 0)]
        p = balance(cols, 2)
        self.assertEqual(p["terms"], [[1, 1, 1]])
        self.assertFalse(verify(cols, 2, dict(p, price=[0, 0])))

    def test_batch(self):
        cols = [(1, 0, 3), (1, 0, 1), (0, 1, 0), (1, 0, 0)]
        p = balance(cols, 3)
        for k in range(threshold(p), threshold(p)+12*p["period"], p["period"]):
            k = max(k, p["period"])
            counts = realize(cols, 3, p, k)
            self.assertTrue(all(x >= 0 for x in counts))
            self.assertEqual([sum(x*v for x, v in zip(counts, row)) for row in zip(*cols)], [k]*3)
        p = balance([(2,), (3,)], 1)
        self.assertIsNone(realize([(2,), (3,)], 1, p, 1))
        with self.assertRaises(ValueError):
            realize([(2,)], 1, balance([(2,)], 1), 3)

    def test_bad_data(self):
        for cols, dim in [([(0, 0)], 2), ([(1,)], 0), ([(-1,)], 1), ([(1, 2)], 1)]:
            with self.assertRaises(ValueError):
                balance(cols, dim)


if __name__ == "__main__":
    unittest.main()
