"""Small explicit oracles for compressed scheduling and conditional sampling."""
from collections import Counter
from fractions import Fraction as F
from heapq import heappop, heappush
from itertools import combinations_with_replacement, product
import json
from pathlib import Path
import unittest

from blocks import Paths, Plan, Slice, compile_histogram, verify_plan


def ordinary(hist, r):
    heap = [(0, k) for k in range(r)]
    allocation = {}
    for w, m in sorted(hist.items(), reverse=True):
        counts = [0] * r
        for _ in range(m):
            load, k = heappop(heap)
            counts[k] += 1
            heappush(heap, (load+w, k))
        allocation[w] = counts
    return [load for load, k in sorted(heap, key=lambda x: x[1])], allocation


def all_words(rows, start, k):
    if k == 0:
        yield (), 1
    else:
        for action, (w, target) in enumerate(rows[start]):
            for tail, other in all_words(rows, target, k-1):
                yield (action,) + tail, w*other


def cycle_source(n):
    data = json.loads(Path(__file__).with_name("equal-cycles.json").read_text())
    return Paths(data["rows"], n, data["start"])


class TestBlocks(unittest.TestCase):
    def test_batch_equals_ordinary(self):
        count = 0
        for values in product(range(4), repeat=5):
            hist = {w: m for w, m in zip((1, 2, 3, 5, 11), values) if m}
            if not hist:
                continue
            for r in (1, 2, 3, 4, 5, 8, 21):
                loads, assignments = ordinary(hist, r)
                bands, steps, lower = compile_histogram(hist, r)
                self.assertEqual(loads, [b.load for b in bands for _ in range(b.size)])
                self.assertLessEqual(lower, max(loads))
                self.assertLessEqual(len(bands), len(hist)+1)
                for w, slices in steps.items():
                    each = [0]*r
                    offset = 0
                    for s in slices:
                        self.assertEqual(offset, s.offset)
                        for j in range(s.first, s.stop):
                            each[j] = s.each
                            offset += s.each
                    self.assertEqual(offset, hist[w])
                    self.assertEqual(each, assignments[w])
                count += 1
        self.assertEqual(count, 7161)

    def test_small_optima(self):
        # No greedy assumption in this oracle. Try every assignment.
        for n in range(1, 6):
            for sizes in combinations_with_replacement((1, 2, 3, 4, 6), n):
                for r in range(1, 4):
                    def peak(f):
                        loads = [0]*r
                        for w, j in zip(sizes, f):
                            loads[j] += w
                        return max(loads)
                    opt = min(peak(f) for f in product(range(r), repeat=n))
                    bands, _, lb = compile_histogram(Counter(sizes), r)
                    upper = max(b.load for b in bands)
                    self.assertLessEqual(lb, opt)
                    self.assertLessEqual(opt, upper)
                    if all(b % a == 0 for a, b in zip(sizes, sizes[1:])):
                        self.assertEqual(lb, upper)
                    b = sizes[-1-r] if r < n else 0
                    a = sizes[-1]
                    self.assertLessEqual(r*upper, max(r*a, sum(sizes)+(r-1)*b))
                    base = max(F(a), F(sum(sizes), r))
                    self.assertLessEqual((upper/base - 1)**2,
                                         F(sum(w*w for w in sizes), a*sum(sizes)))

    def test_finite_state_marginals(self):
        # Two actions arriving at the same state are distinct paths. The
        # second source has nontrivial identical products of different edges.
        for source in (cycle_source(5), Paths.iid((1, 2, 3), 4),
                       Paths([[(2, 1), (2, 0)], [(1, 0), (3, 1)]], 5, 1),
                       Paths.iid([1], 0)):
            true_law = dict(all_words(source.rows, source.start, source.length))
            self.assertEqual(source.histogram, Counter(true_law.values()))
            ranks = Counter()
            for word, w in true_law.items():
                self.assertEqual(source.rank(word), (w, ranks[w]))
                self.assertEqual(source.unrank(w, ranks[w]), word)
                ranks[w] += 1
            for r in (1, 2, 5, 9, len(true_law)+4):
                plan = Plan(source, r)
                self.assertTrue(verify_plan(plan))
                public = Counter(plan.signal(k) for k in range(source.total))
                marginal = Counter()
                for h in range(r):
                    self.assertEqual(plan.load(h), public[h])
                    local = Counter(plan.draw(h, u) for u in range(public[h]))
                    for word, count in local.items():
                        self.assertEqual(plan.encode(word), h)
                        self.assertEqual(count, true_law[word])
                    marginal.update(local)
                self.assertEqual(marginal, true_law)

    def test_tensor_power_advantage(self):
        one = Plan(Paths.iid([1, 1, 1], 1), 2)
        two = Plan(Paths.iid([1, 1, 1], 2), 4)
        self.assertEqual(one.report(3)["achieved_lift"], F(9, 4))
        self.assertEqual(two.report(3)["achieved_lift"], 9)
        self.assertEqual(one.upper, one.lower)
        self.assertEqual(two.upper, two.lower)

    def test_equal_cycle_obstruction(self):
        for n in range(3, 45):
            r = 4 * 2**n // 5
            plan = Plan(cycle_source(n), r)
            self.assertEqual(plan.heaviest, 2**n)
            self.assertEqual(plan.lower, plan.upper)
            self.assertEqual(plan.upper, 3 * 2**(n-1))
            self.assertEqual(plan.upper/plan.baseline, F(3*r, 2**(n+1)))

    def test_high_multiplicity(self):
        for n in (12, 32, 64, 128):
            source = Paths.iid([3, 2], n)
            plan = Plan(source, 5**n // 3**n)
            self.assertTrue(verify_plan(plan))
            report = plan.report(3)
            self.assertEqual(report["words"], 2**n)
            self.assertEqual(report["classes"], n+1)
            self.assertLessEqual(report["bands"], n+2)
            self.assertLessEqual(report["slices"], (n+1)*(n+4)//2)
            self.assertEqual(report["collision_ratio"], F(13, 15)**n)
            self.assertLessEqual(report["excess_over_baseline"]**2, F(13, 15)**n)
            if n == 64:
                self.assertLess(report["excess_over_baseline"], F(7, 10**10))
                self.assertEqual((report["bands"], report["slices"]), (66, 1127))
            for h in (0, plan.signals//2, plan.signals-1):
                for k in (0, plan.load(h)//2, plan.load(h)-1):
                    self.assertEqual(plan.encode(plan.draw(h, k)), h)
            for word in ((0,)*n, (1,)*n, (1, 0)*(n//2)):
                self.assertEqual(source.unrank(*source.rank(word)), word)

    def test_divisibility_and_search_gap(self):
        for n in (4, 8, 16, 32):
            s = Paths.iid([4, 2, 1, 1], n)
            for r in (1, 3, 14, 2**n, 7**n):
                plan = Plan(s, r)
                self.assertEqual(plan.lower, plan.upper)
        # LPT is not an exact general optimizer.
        s = Paths.iid([8, 7, 6, 5, 4], 1)
        plan = Plan(s, 2)
        self.assertEqual((plan.lower, plan.upper), (15, 17))
        self.assertFalse(plan.report(3)["optimal"])

    def test_reject_corrupted_plan(self):
        p = Plan(Paths.iid((2, 1), 1), 2)
        p.batches[2] = (Slice(1, 2, 1, 0),)
        with self.assertRaisesRegex(ValueError, "skipped start"):
            verify_plan(p)
        p = Plan(Paths.iid((2, 1), 1), 2)
        p.batches[1] = ()
        with self.assertRaisesRegex(ValueError, "missing or repeated"):
            verify_plan(p)
        p = Plan(Paths.iid((8, 7, 6, 5, 4), 1), 2)
        p.lower = 16  # still below the greedy 17, but false
        with self.assertRaisesRegex(ValueError, "lower-bound"):
            verify_plan(p)
        p = Plan(Paths.iid((1, 2), 3), 4)
        p.paths.histogram[1] += 1
        with self.assertRaisesRegex(ValueError, "multiplicities"):
            verify_plan(p)

    def test_domain(self):
        for rows in ([], [[]], [[(0, 0)]], [[(2, 0)], [(1, 1)]],
                     [[(1, 2)]], [[(False, 0)]], [[(-1, 0)]]):
            with self.assertRaises(ValueError):
                Paths(rows, 2)
        s = Paths.iid([2, 1], 1)
        p = Plan(s, 4)
        for f, args in ((s.unrank, (1, 1)), (s.rank, ((),)), (s.rank, ((2,),)),
                        (p.signal, (3,)), (p.draw, (3, 0)), (p.draw, (1, 1)),
                        (p.report, (1,)), (Plan, (s, 0)), (p.load, (-1,))):
            with self.assertRaises(ValueError):
                f(*args)


if __name__ == "__main__":
    unittest.main()
