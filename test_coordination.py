"""Independent enumerations for the two coordination objectives."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
import unittest

from coordination import compare, evaluate, minimize_load


def partitions(n):
    if not n:
        yield ()
        return
    for prev in partitions(n - 1):
        for k in range(len(prev)):
            yield prev[:k] + (prev[k] + (n-1,),) + prev[k+1:]
        yield prev + ((n-1,),)


def score(weights, groups, d):
    # Direct sum of the mass on the diagonal, independent of evaluate().
    return sum(F(sum(weights[i]**d for i in g),
                 sum(weights[i] for i in g)**(d-1)) for g in groups) / sum(weights)


class TestCoordination(unittest.TestCase):
    def test_exhaustive_partitions(self):
        counts = 0
        for n in range(2, 7):
            all_groups = list(partitions(n))
            for weights in combinations_with_replacement(range(1, 5), n):
                for r in range(1, n+1):
                    choices = [g for g in all_groups if len(g) == r]
                    cap = min(max(sum(weights[i] for i in block) for block in g)
                              for g in choices)
                    pack = minimize_load(weights, r)
                    self.assertEqual(pack.lower, cap)
                    self.assertEqual(pack.upper, cap)
                    for d in (2, 3, 4, 7):
                        c = compare(weights, r, d)
                        self.assertEqual(c["mean_optimal"]["total_agreement"],
                                         max(score(weights, g, d) for g in choices))
                        self.assertEqual(c["lift_candidate"]["minimum_lift"],
                                         F(sum(weights), cap)**(d-1))
                        counts += 1
        self.assertEqual(counts, 4016)

    def test_asymmetric_stochastic_policies(self):
        # H has two equiprobable states. Each agent has the same binary
        # marginal, but independent conditional choices on a 1/6 grid.
        checked = 0
        for s in range(1, 12):
            p = [F(s, 12), 1-F(s, 12)]
            choices = [(F(a, 6), F(s-a, 6)) for a in range(7) if 0 <= s-a <= 6]
            for d in (2, 3, 4):
                for policy in product(choices, repeat=d):
                    diagonal = [sum(self._product(row[h] if i == 0 else 1-row[h]
                                                  for row in policy)
                                    for h in range(2))/2 for i in range(2)]
                    lift = min(diagonal[i]/p[i]**d for i in range(2))
                    self.assertLessEqual(lift, 1/max(p)**(d-1))
                    checked += 1
        self.assertEqual(checked, 8401)

    def test_three_labels_two_signals(self):
        # Enumerate all pairs of rows on a 1/4 grid, then combine *different*
        # agents with common marginals and a nontrivial signal budget.
        rows = [x for x in product(range(5), repeat=3) if sum(x) == 4]
        for a, b in ((1, 1), (1, 2)):
            by_marginal = {}
            for x, y in product(rows, repeat=2):
                p = tuple(a*i + b*j for i, j in zip(x, y))
                if min(p):
                    by_marginal.setdefault(p, []).append((x, y))
            for p, rows_for_p in by_marginal.items():
                for d in (2, 3):
                    optimum = compare(p, 2, d)
                    mean = optimum["mean_optimal"]["total_agreement"]
                    lift = optimum["lift_candidate"]["minimum_lift"]
                    oracle = [F(w, 4*(a+b))**d for w in p]
                    for policy in product(rows_for_p, repeat=d):
                        diag = [F(a*self._product(x[i] for x, y in policy)
                                  + b*self._product(y[i] for x, y in policy),
                                  (a+b)*4**d) for i in range(3)]
                        self.assertLessEqual(sum(diag), mean)
                        self.assertLessEqual(min(z/t for z, t in zip(diag, oracle)), lift)

    @staticmethod
    def _product(xs):
        result = F(1)
        for x in xs:
            result *= x
        return result

    def test_witness_policy(self):
        c = compare([4, 3, 2, 1], 2, 3)
        self.assertEqual(c["mean_optimal"]["total_agreement"], F(1, 2))
        self.assertEqual(c["mean_optimal"]["minimum_lift"], F(25, 9))
        self.assertEqual(c["lift_candidate"]["total_agreement"], F(2, 5))
        self.assertEqual(c["lift_candidate"]["minimum_lift"], 4)
        for case in (c["mean_optimal"], c["lift_candidate"]):
            self.assertEqual(sum(case["signal_law"]), 1)
            for i, p in enumerate([4, 3, 2, 1]):
                self.assertEqual(sum(w * u.get(i, 0)
                                     for w, u in zip(case["signal_law"], case["local_laws"])),
                                 F(p, 10))

    def test_limited_search_does_not_certify_greedy(self):
        weights = [8, 7, 6, 5, 4]
        greedy = minimize_load(weights, 2, 0)
        self.assertEqual((greedy.lower, greedy.upper), (15, 17))
        self.assertFalse(compare(weights, 2, 3, 0)["lift_optimal"])
        self.assertEqual(minimize_load(weights, 2).upper, 15)
        for limit in range(12):
            s = minimize_load(weights, 2, limit)
            self.assertLessEqual(s.lower, 15)
            self.assertLessEqual(15, s.upper)
            self.assertEqual(max(sum(weights[i] for i in g) for g in s.groups), s.upper)

    def test_boundaries(self):
        self.assertEqual(compare([1], 3, 4)["lift_candidate"]["minimum_lift"], 1)
        self.assertEqual(compare([5, 4, 3], 1, 4)["mean_optimal"]["minimum_lift"], 1)
        self.assertEqual(compare([5, 4, 3], 9, 4)["mean_optimal"]["total_agreement"], 1)
        for args in [([], 2, 3), ([1, 0], 1, 2), ([1], 0, 3), ([1], 2, 1)]:
            with self.assertRaises(ValueError):
                compare(*args)
        with self.assertRaises(ValueError):
            evaluate([1, 1], [[0], [0, 1]], 3)


if __name__ == "__main__":
    unittest.main()
