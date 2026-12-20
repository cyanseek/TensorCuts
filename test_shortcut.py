"""Independent checks of the shortcut construction."""
from fractions import Fraction as F
from itertools import product
from math import prod
import unittest

from powers import Instance
from shortcut import ACTIONS, SIGNALS, allowed, encode, instance, masses, peak


def enumerate_loads(n, fast, denominator):
    w = masses(F(1, denominator))
    weights = {i: int(w[i]*denominator) for i in w}
    edges = allowed(fast)
    loads = {}
    for word in product(ACTIONS, repeat=n):
        y = encode("".join(word), fast)
        if len(y) != n or any(a not in edges[x] for x, a in zip(word, y)):
            raise AssertionError((word, y))
        loads[y] = loads.get(y, 0)+prod(weights[i] for i in word)
    return loads


def slice_fits(prefixes, fast, limit):
    """Direct search on a helper prefix followed by one binary position."""
    edges = allowed(fast)
    w = {i: int(v*13) for i, v in masses(F(1, 13)).items()}
    jobs = []
    for prefix in prefixes:
        for i in "HALb":
            options = tuple(product(*(edges[j] for j in prefix+i)))
            jobs.append((w[i], options))
    jobs.sort(key=lambda job: (-job[0], len(job[1])))
    loads = {}
    def place(k):
        if k == len(jobs):
            return True
        weight, options = jobs[k]
        for y in options:
            old = loads.get(y, 0)
            if old+weight > limit:
                continue
            loads[y] = old+weight
            if place(k+1):
                return True
            loads[y] = old
        return False
    return place(0)


class Shortcut(unittest.TestCase):
    def test_exhaustive(self):
        for d in (11, 13, 19, 41):
            for fast in (False, True):
                for n in range(1, 6):
                    p = enumerate_loads(n, fast, d)
                    self.assertEqual(len(p), len(SIGNALS)**n)
                    self.assertEqual(sum(p.values()), (6*d-2)**n)
                    self.assertEqual(max(p.values()), peak(n, fast, F(1, d))*d**n)
                    if n >= 3 and fast:
                        self.assertEqual(p["1"*n], d**n+1)
                        self.assertTrue(all(v <= d**n for y, v in p.items() if y != "1"*n))

    def test_one_helper_direct_search(self):
        for fast in (False, True):
            self.assertFalse(slice_fits("uvCD", fast, 13))
            self.assertTrue(slice_fits("uvCD", fast, 14))

    def test_same_margins(self):
        a = Instance(**instance(False))
        b = Instance(**instance(True))
        self.assertEqual(a.weights, b.weights)
        self.assertEqual(a.tight, b.tight)
        self.assertEqual(a.tight, (4, 5, 6, 7))
        self.assertEqual(a.rho, b.rho)
        self.assertEqual(a.rho, 13)
        self.assertEqual([i for i in range(8) if a.allowed[i] != b.allowed[i]], [4])
        self.assertEqual(list(map(len, a.allowed)), list(map(len, b.allowed)))

    def test_special_words(self):
        self.assertEqual(encode("uvb"), "uD1")
        self.assertEqual(encode("uvb", False), "uv1")
        self.assertEqual(encode("Cbb"), "D11")
        self.assertEqual(encode("CHb"), "C01")
        self.assertEqual(encode("DHb"), "C01")
        self.assertEqual(encode("CbH"), "D10")
        self.assertEqual(encode("bvb"), "1D1")
        self.assertEqual(encode("uvH"), "uv1")

    def test_large_lengths(self):
        n = 1024
        self.assertEqual(peak(n, True)-1, F(1, 13**n))
        self.assertEqual(encode("H"*n), "1"*n)
        self.assertEqual(encode("b"*n), "1"*n)
        self.assertEqual(encode("H"*512+"b"*512), "0"*512+"1"*512)
        self.assertEqual(encode("u"+"b"*n), "D"+"1"*n)

    def test_domain(self):
        for q in (0, -1, F(1, 10)):
            with self.assertRaises(ValueError):
                masses(q)
        for word in ("", "xyH"):
            with self.assertRaises(ValueError):
                encode(word)
        with self.assertRaises(ValueError):
            peak(0, False)


if __name__ == "__main__":
    unittest.main()
