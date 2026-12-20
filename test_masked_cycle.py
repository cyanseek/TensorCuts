import json
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod
from pathlib import Path
import re
import unittest

import masked_cycle as m


def replica_optimum(k, a):
    """Split each edge's k jobs between its endpoints, then pack each column."""
    @lru_cache(None)
    def column(slots, h, u, v):
        if slots == 1:
            return h+u*a+v*(1-a)
        return min(max(i+j*a+l*(1-a), column(slots-1, h-i, u-j, v-l))
                   for i, j, l in product(range(h+1), range(u+1), range(v+1)))

    best = 4*k
    for z in product(range(k+1), repeat=6):
        vertices = [(z[0], z[2], z[3]), (k-z[0], z[5], z[4]),
                    (z[1], k-z[2], k-z[4]), (k-z[1], k-z[5], k-z[3])]
        best = min(best, max(column(k, *jobs) for jobs in vertices))
    return best


class Cycle(unittest.TestCase):
    def test_lean_tables_match(self):
        self.assertTrue(m.check_tables())
        file = Path(__file__).with_name("TensorCuts") / "MassTable.lean"
        src = file.read_text(encoding="utf-8")
        for name, n in (("square", 2), ("cube", 3)):
            part = src.split("def "+name+" : Table := [", 1)[1].split("\n]", 1)[0]
            seen = set()
            for y, xs in re.findall(r"\((\d+), (\[[0-9, ]+\])\)", part):
                for x in json.loads(xs):
                    self.assertNotIn(x, seen)
                    seen.add(x)
                    actual = m._base_dest(m._digits(x, 6, n))
                    self.assertEqual(actual, m._digits(int(y), 4, n))
            self.assertEqual(seen, set(range(6**n)))

    def test_aggregate_optimization(self):
        for k in (1, 2, 3, 4):
            for a in (F(1, 7), F(1, 3), F(2, 5), F(1, 2)):
                self.assertEqual(replica_optimum(k, a), m.Policy(k, a).peak(2))

    def test_all_short_words(self):
        count = 0
        cases = [(d, "complete") for d in range(8)] + [(6, "cross"), (6, "split")]
        for d, layout in cases:
            for a in (F(1, 9), F(1, 3), F(7, 20), F(2, 5), F(1, 2)):
                p = m.Policy(d, a, layout)
                weights = p.w+(p.unit,)*d
                masks = [p.allowed(i) for i in range(6+d)]
                for n in (1, 2, 3):
                    loads = Counter()
                    for word in product(range(6+d), repeat=n):
                        y = p.encode(word)
                        count += 1
                        self.assertEqual(len(y), n)
                        self.assertTrue(all(v in masks[x] for x, v in zip(word, y)))
                        loads[y] += prod(weights[x] for x in word)
                    self.assertEqual(len(loads), (4+d)**n)
                    self.assertEqual(sum(loads.values()), ((d+4)*p.unit)**n)
                    self.assertEqual(F(max(loads.values()), p.unit**n), p.peak(n))
                    for y, total in loads.items():
                        self.assertEqual(p.load(y), F(total, p.unit**n))
        self.assertEqual(count, 63320)

    def test_same_degrees(self):
        a, b = m.Policy(6, layout="cross"), m.Policy(6, layout="split")
        def stats(p):
            masks = [p.allowed(i) for i in range(12)]
            return list(map(len, masks)), Counter(v for opts in masks for v in opts)
        self.assertEqual(stats(a), stats(b))
        self.assertEqual(a.peak(1), b.peak(1))
        self.assertEqual(a.guarantee(2, 3), 10_000)
        self.assertEqual(b.guarantee(2, 3), 5_625)

    def test_sampling(self):
        for d, layout, a in [(0, "complete", F(1, 3)), (2, "complete", F(1, 2)),
                             (3, "complete", F(2, 5)), (6, "split", F(1, 3))]:
            p = m.Policy(d, a, layout)
            for n in (1, 2, 3):
                total = Counter()
                for y in product(range(4+d), repeat=n):
                    prob = p.load(y)/(4+d)**n
                    sizes = []
                    p.draw(y, lambda c: sizes.append(c) or 0)
                    for choices in product(*(range(c) for c in sizes)):
                        stream = iter(choices)
                        x = p.draw(y, lambda _: next(stream))
                        self.assertEqual(p.encode(x), y)
                        total[x] += prob/prod(sizes)
                self.assertEqual(len(total), (6+d)**n)
                for x, mass in total.items():
                    self.assertEqual(p.probability(x), mass)

    def test_long_mixed_word(self):
        for layout in ("cross", "split"):
            p = m.Policy(6, F(2, 5), layout)
            for x in ((8, 3, 1, 11, 0, 2, 5)*99, (8, 10, 9)*230 + (5,), (10,)*1024):
                y = p.encode(x)
                self.assertLessEqual(p.load(y), p.peak(len(x)))
                for sampler in (lambda c: 0, lambda c: c-1):
                    self.assertEqual(p.encode(p.draw(y, sampler)), y)

    def test_bad_arguments(self):
        for d, a in ((-1, F(1, 2)), (True, F(1, 3)), (0, 0), (1, F(2, 3))):
            with self.assertRaises(ValueError):
                m.Policy(d, a)
        with self.assertRaises(ValueError):
            m.Policy(4, layout="split")
        p = m.Policy(3)
        for word in ((), (-1,), (9,), (True,)):
            with self.assertRaises(ValueError):
                p.encode(word)
        with self.assertRaises(ValueError):
            p.draw((0,), lambda c: c)


if __name__ == "__main__":
    unittest.main()
