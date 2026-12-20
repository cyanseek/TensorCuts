"""Small exhaustive comparisons independent of the flow algorithm."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from pathlib import Path
import unittest

from powers import Instance, choose_lengths, density, read_instance, verify_density


def subsets(items):
    for size in range(1, len(items)+1):
        yield from combinations(items, size)


def neighbors(rows, s):
    return set().union(*(set(rows[i]) for i in s))


def cut_value(w, rows):
    return max(F(sum(w[i] for i in s))/len(neighbors(rows, s))
               for s in subsets(range(len(w))))


def lift(w, rows, n):
    words = list(product(range(len(w)), repeat=n))
    weights = [prod(w[i] for i in word) for word in words]
    allowed = [list(product(*(rows[i] for i in word))) for word in words]
    return weights, allowed


def integral(w, rows):
    best = sum(w)
    for assignment in product(*rows):
        counts = {}
        for x, y in zip(w, assignment):
            counts[y] = counts.get(y, 0)+x
        best = min(best, max(counts.values()))
    return best


def fixture(name):
    return read_instance(Path(__file__).with_name(name+".json"))


class Powers(unittest.TestCase):
    def test_all_small_masks(self):
        checked = 0
        for m, n in product(range(1, 4), repeat=2):
            for rows in product(subsets(range(m)), repeat=n):
                for w in product((1, 2), repeat=n):
                    t = Instance(w, m, rows)
                    self.assertEqual(t.rho, cut_value(w, rows))
                    self.assertTrue(verify_density(w, rows, t.rho, t.cut, t.flow))
                    h = [i for i in range(n) if w[i] == max(t.rho, max(w))]
                    tight = set().union(*(set(s) for s in subsets(h)
                                          if len(s) == len(neighbors(rows, s))))
                    self.assertEqual(set(t.tight), tight)
                    self.assertEqual(neighbors(rows, tight), set(t.match.values()))
                    for i, row in zip(t.other, t.reduced):
                        self.assertLessEqual(t.flow[i].keys(), set(row))
                    for s in subsets([i for i in h if i not in tight]):
                        self.assertGreater(len(neighbors(rows, s) & set(t.free)), len(s))
                    checked += 1
        self.assertEqual(checked, 3226)

    def test_second_power(self):
        checked = 0
        for rows in product(subsets(range(2)), repeat=2):
            for w in product((1, 2, 3), repeat=2):
                t = Instance(w, 2, rows)
                weights, allowed = lift(w, rows, 2)
                self.assertEqual(cut_value(weights, allowed), t.rho**2)
                peak = integral(weights, allowed)/t.scale**2
                self.assertLessEqual(1, peak)
                self.assertLessEqual(peak, t.certificate(2)["upper_peak_ratio"])
                checked += 1
        self.assertEqual(checked, 81)

    def test_tampering(self):
        t = fixture("forced")
        def ok(**kw):
            return verify_density(t.weights, t.allowed, kw.get("rho", t.rho),
                                  kw.get("cut", t.cut), kw.get("flow", t.flow))
        self.assertFalse(ok(rho=t.rho+1))
        self.assertFalse(ok(cut=[]))
        self.assertFalse(ok(cut=[0, 0, 1]))
        self.assertFalse(ok(flow=t.flow[:-1]))
        self.assertFalse(ok(flow=[{0: 3}]+t.flow[1:]))
        self.assertFalse(ok(flow=[{1: -1, 2: 4}]+t.flow[1:]))
        self.assertFalse(ok(flow=t.flow[:3]+[{2: 2}]))

    def test_different_scales(self):
        t = Instance([1, 1, 1], 2, [[0], [0, 1], [1]])
        self.assertEqual(t.rho, F(3, 2))
        self.assertEqual(t.certificate(7)["upper_peak_ratio"], 1+F(2, 3)**7)
        u = Instance([4, 1], 3, [[0, 1], [0, 1, 2]])
        self.assertEqual(u.certificate(16)["upper_peak_ratio"], 1+F(1, 2)**16)
        self.assertEqual(Instance([2, 2], 2, [[0], [0, 1]]).certificate(4)
                         ["upper_peak_ratio"], 1)

    def test_anchors(self):
        t = Instance([3, 3, 2, 2, 2], 4, [[3], [0, 1, 2], [0, 1], [0, 1], [0, 1]])
        self.assertEqual(t.tight, (0,))
        self.assertEqual(t.free, (0, 1, 2))
        self.assertEqual(t.strict_bound(128), fixture("forced").strict_bound(128))
        self.assertEqual(t.certificate(128)["upper_peak_ratio"], 2)
        self.assertEqual(integral(t.w, t.allowed), F(4, 3))

    def test_integer_search(self):
        candidates = [(F(1, 4), F(2), F(1, 3)), (F(1, 5), F(6, 5), F(1, 2))]
        beta, lam = F(4, 5), F(3, 7)
        for n in range(1, 30):
            answer = choose_lengths(n, beta, lam, candidates)
            brute = [beta**k+lam**(d-k+1)
                     for k in range(1, n+1) for d in range(k, n+1)
                     for z, s, c in candidates if s**d*c**(n-d) <= z**(k-1)]
            self.assertEqual(answer["excess"], min([F(1)]+brute))

    def test_forced(self):
        t = fixture("forced")
        self.assertEqual(integral(t.w, t.allowed), F(4, 3))
        self.assertEqual(t.flow[0], {2: 3})
        self.assertFalse(t.tight)
        result = t.strict_bound(128)
        self.assertEqual(result["excess"], F(2, 3)**28+F(1, 3)**13)
        self.assertEqual(result["z"], F(1, 15))
        self.assertEqual((result["k"], result["suffix"]), (28, 40))
        self.assertEqual(result["prefix_density"], cut_value([1]+[F(1, 15)]*3, t.allowed))
        self.assertLessEqual(F(6, 5)**40*F(2, 5)**88, F(1, 15)**27)
        self.assertLess(result["excess"], F(1, 80000))
        self.assertLess(t.strict_bound(1024)["excess"], F(1, 10**39))

    def test_locked_envelope(self):
        t = fixture("locked")
        self.assertEqual(t.tight, (0,))
        for n in (1, 2, 3, 10, 128, 1024):
            info = t.certificate(n)
            self.assertEqual(info["lower_peak_ratio"], F(4, 3))
            self.assertEqual(info["upper_peak_ratio"], F(4, 3))
        self.assertIsNone(fixture("forced").locked_peak(10))
        for b, q in [(3, 2), (7, 4), (2, 3), (31, 16), (199, 100)]:
            t = Instance([b]+[min(b-1, q)]*b, q+1, [[q]]+[list(range(q))]*b)
            values = [t.w[1]**i*((b**i+q**i-1)//q**i) for i in range(32)]
            self.assertEqual(t.locked_peak(31)["peak"], max(values))
        self.assertGreater(t.locked_peak(31)["critical_positions"], 1)

    def test_erasure(self):
        t = fixture("ternary")
        self.assertEqual(t.strict_bound(128)["excess"], F(9, 2**21))
        self.assertEqual(t.strict_bound(128)["spreading"], F(1, 2))
        for n in range(1, 42):
            self.assertGreaterEqual(t.certificate(n)["upper_peak_ratio"], 1+F(1, 2**n))

    def test_invalid(self):
        for w, m, rows in [([], 2, []), ([2], 1, [[]]), ([1], 0, [[0]]),
                           ([True], 1, [[0]]), ([0], 1, [[0]]), ([2], 2, [[2]])]:
            with self.assertRaises(ValueError):
                Instance(w, m, rows)
        with self.assertRaises(ValueError):
            density([0], [[1]])
        for n in (0, -1, 2.5):
            with self.assertRaises(ValueError):
                fixture("forced").certificate(n)


if __name__ == "__main__":
    unittest.main()
