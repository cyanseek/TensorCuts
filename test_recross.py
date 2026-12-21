from collections import Counter
from fractions import Fraction as Q
from itertools import product, permutations
from unittest import TestCase

from coupled import decide, pairings, verify
from recross import (PLAN, LIMITS, SEED, binary_cross, boundary, check,
                     inspect_ports, products, score)


class RecrossTests(TestCase):
    def test_old_rules(self):
        z = tuple(map(Q, ("2.6", "1.705", "1.4", 0)))
        self.assertEqual([a+b for _, a, b in pairings(z)],
                         [Q(319481, 80000), Q(154281, 40000), Q(319481, 80000)])
        for p in permutations(z):
            r = decide(p)
            self.assertEqual(r.kind, "open")
            self.assertTrue(verify(p, r))

    def test_costs(self):
        delta, leaves = check()
        self.assertEqual(delta, (18005, 20234, 11043, 2735558, 458333, 178890))
        self.assertEqual([x.mask % 64 for x in leaves], [42, 26, 38, 26, 42, 42, 38])
        cuts = [boundary(x.mask, x.edges) for x in leaves]
        self.assertEqual(cuts, [(8,), (8,), (8,), (7, 11, 14),
                                (9, 14), (3, 11, 14), (7, 14)])
        self.assertEqual([sum(x.edges[t].w for t in cut)
                          for x, cut in zip(leaves, cuts)],
                         [25999, 17049, 13999, 17049, 25999, 25990, 13999])

    def test_bad_inputs(self):
        for p in (PLAN._replace(i=1), PLAN._replace(i=-1), PLAN._replace(j=3),
                  PLAN._replace(x=19577), PLAN._replace(y=0), PLAN._replace(x=1.2),
                  PLAN._replace(same=22), PLAN._replace(opposite=-1),
                  PLAN._replace(opposite=1 << 8)):
            with self.assertRaises(ValueError):
                check(p)
        for m in LIMITS:
            with self.assertRaises(ValueError):
                check(limits={**LIMITS, m: LIMITS[m]-1})
        with self.assertRaises(ValueError):
            inspect_ports((SEED[0], SEED[0], SEED[2]), 6)
        # A branch with a flipped internal vertex, identical terminal bits.
        t = PLAN.opposite.opposite.same._replace(same=6490 ^ 1024)
        u = PLAN.opposite.opposite._replace(same=t)
        with self.assertRaises(ValueError):
            check(PLAN._replace(opposite=PLAN.opposite._replace(opposite=u)))

    def test_binary_identity(self):
        for a, b, c, d in product(range(2), repeat=4):
            self.assertEqual(binary_cross(a, b, c, d), int(a == b and c == d))

    def test_terminal_on_exposed_edge(self):
        leaf = check()[1][5]
        self.assertEqual(leaf.edges[3].u, (1, 0))
        for i, (_, left, right) in enumerate(products(leaf)):
            self.assertEqual(len(left), 8)
            self.assertEqual(len(right), 8)
            for z, entry in right.items():
                if z[0] != i // 4:
                    self.assertEqual(entry, 0)

    def test_integer_factors(self):
        terms = [t for leaf in check()[1] for t in products(leaf)]
        self.assertEqual(Counter(t[0] for t in terms), {42: 14, 26: 10, 38: 6})
        rows = []
        for z in product(range(2), repeat=6):
            row = [score(t, z) for t in terms]
            self.assertEqual(sum(row), int(z[::2] == z[1::2]))
            self.assertLess(min(row), 0)
            rows.append(row)
        self.assertTrue(all(any(column) for column in zip(*rows)))

    def test_smaller_budget(self):
        caps = (Q("2.6"), Q("1.688"), Q("1.4"), Q(0))
        r = decide(caps)
        self.assertEqual(r.kind, "separation")
        self.assertTrue(verify(caps, r))
        self.assertEqual(r.witness, (Q(243499771, 64000000), Q(12500229, 64000000),
                                     Q(30552, 15625), Q(97895167, 128000000)))
        self.assertEqual(decide((Q("2.6"), Q("1.7"), Q("1.4"), 0)).kind, "open")
