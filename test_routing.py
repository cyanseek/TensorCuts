import copy
import itertools as it
import json
from pathlib import Path
import unittest
from unittest.mock import patch

import routing as r


def all_cuts(layout):
    return min(layout.cost(list(reversed(h))) for h in it.combinations_with_replacement(
        range(layout.b+1), len(layout.gates)+1))


def layouts():
    for b in range(1, 4):
        maps = [list(g) for g in it.product([None, *range(b)], repeat=b)
                if len(set(g)-{None}) == b-g.count(None)]
        for g, u, c in it.product(maps, range(1 << b), range(1 << b)):
            yield r.Layout(b, [u], [c], [g])
        # Repeated bits at one level need different physical wires.
        for d, e in it.product(range(b+1), repeat=2):
            for i, j in it.product(range(b), repeat=2):
                yield r.Layout(b, [1 << i]*3, [1 << j]*2, [d, e], side_bits=1)


class Routing(unittest.TestCase):
    def test_all_small_maps(self):
        count = 0
        for layout in layouts():
            f, heights = layout.cut()
            self.assertEqual(f, all_cuts(layout))
            plan = layout.plan()
            self.assertEqual(plan["heights"], heights)
            self.assertEqual(len(plan["paths"]), f)
            self.assertEqual(len(layout.greedy()["paths"]), f)
            count += 1
        self.assertEqual(count, 2480)

    def test_optimal_decoding(self):
        cases = [
            r.Layout(4, [4, 4], [1, 1], [1, 2]),
            r.Layout(4, [4, 4], [1, 1], [2, 1]),
            r.Layout(3, [6, 7], [2, 1], [[1, 2, 0], [None, 0, 1]], 1),
            r.Layout(3, [6, 7], [], [1], 2),
            r.Layout(3, [4, 4, 4], [7], [1, 1]),
            r.Layout(1, [], [], [], 1),
        ]
        for layout in cases:
            plan = json.loads(json.dumps(layout.greedy()))
            stats = layout.verify(plan)
            hits = 0
            states = set()
            for vals in it.product(range(1 << layout.b), repeat=len(layout.wanted)):
                cache, side = layout.encode(plan, vals)
                self.assertTrue(all(x & mask == x for x, mask in zip(cache, layout.writable)))
                states.add((tuple(cache), tuple(side)))
                decoded = layout.decode(plan, cache, side)
                hits += decoded == [x & mask for x, mask in zip(vals, layout.wanted)]
            self.assertEqual(hits << stats["missing"], 1 << (layout.b*len(layout.wanted)))
            self.assertEqual(len(states), 1 << (layout.u-stats["missing"]))

    def test_moving_cut_and_order(self):
        slow = r.Layout(8, [128], [1], [1]*6)
        self.assertEqual(slow.cut()[0], 0)
        self.assertGreater(min(slow.cost([i]*7) for i in range(9)), 0)
        self.assertEqual(slow.unit_capacity(7), 1)
        self.assertEqual(slow.unit_capacity(10**12), 1)
        self.assertEqual(r.Layout(4, [4, 4], [1, 1], [1, 2]).cut(), (1, [2, 1, 1]))
        self.assertEqual(r.Layout(4, [4, 4], [1, 1], [2, 1]).cut()[0], 2)

    def test_unit_formula(self):
        for b in range(1, 5):
            for u, c in it.product(range(1 << b), repeat=2):
                for s in range(7):
                    layout = r.Layout(b, [u, u], [c], [1]*s)
                    self.assertEqual(layout.unit_capacity(s), layout.cut()[0])

    def test_mixed_shift_formula(self):
        count = 0
        for b in range(1, 7):
            for top in range(b+1):
                wanted = (1 << b)-(1 << (b-top))
                for n, m in [(0, 2), (1, 2), (2, 0), (3, 1), (4, 2), (5, 3), (7, 2)]:
                    for steps in it.product(range(b+1), repeat=3):
                        value = r.high_capacity(b, top, n, m, steps)
                        layout = r.Layout(b, [wanted]*n, [(1 << b)-1]*m, steps)
                        self.assertEqual(value, layout.cut()[0])
                        self.assertEqual(value, len(layout.greedy()["paths"]))
                        count += 1
        self.assertEqual(count, 32725)

    def test_cost_and_single_word_gates(self):
        L = r.Layout(**json.loads(Path(__file__).with_name("nibbles.json").read_text()))
        plan = L.plan()
        vals = [6, 30, 47, 50, 64, 99, 170, 255]
        with patch.object(r, "apply_gate", wraps=r.apply_gate) as step:
            packed = L.encode(plan, vals)
            self.assertEqual(step.call_count, 4)
            self.assertEqual(L.decode(plan, *packed), [x & 240 for x in vals])
        self.assertEqual(r.high_budget(8, 4, 8, 4), dict(shifts=4, total_distance=16))
        self.assertEqual(r.high_budget(8, 4, 8, 4, 3), dict(shifts=4, total_distance=13))
        self.assertIsNone(r.high_budget(8, 4, 9, 4))
        self.assertEqual(r.high_budget(8, 8, 5, 4, 8), dict(shifts=0, total_distance=0))
        self.assertEqual(r.high_capacity(8, 4, 8, 4, [4]*3), 28)
        self.assertEqual(r.high_capacity(8, 4, 8, 4, [7]*4), 20)

    def test_joint_budget(self):
        # Enumerate all bounded schedules through three instructions and
        # compare the minimum attainable distances against the criterion.
        cases = 0
        for b in range(1, 5):
            for t, n, m in it.product(range(b+1), range(1, 5), range(3)):
                wanted = [(1 << b)-(1 << (b-t))]*n
                writable = [(1 << b)-1]*m
                opts = []
                for s in range(4):
                    for ds in it.product(range(b+1), repeat=s):
                        f, _ = r.Layout(b, wanted, writable, ds).cut()
                        opts.append((len(ds), sum(ds), n*t-f))
                for k in range(4):
                    ds = r.high_shifts(b, t, n, m, k)
                    optimum = r.high_budget(b, t, n, m, k)
                    if ds is not None:
                        self.assertEqual(len(ds), optimum["shifts"])
                        self.assertEqual(sum(ds), optimum["total_distance"])
                        L = r.Layout(b, wanted, writable, ds, k)
                        self.assertEqual(L.verify(L.greedy())["missing"], 0)
                    else:
                        self.assertIsNone(optimum)
                    for s in range(4):
                        observed = min((d for c, d, loss in opts if c <= s and loss <= k),
                                       default=None)
                        expected = sum(ds) if ds is not None and len(ds) <= s else None
                        self.assertEqual(observed, expected)
                        cases += 1
        self.assertEqual(cases, 2688)

    def test_certificate_independence_and_tampering(self):
        L = r.Layout(4, [4]*4, [1, 1], [2, 1], 1)
        good = L.plan()
        with patch.object(L, "cut", side_effect=AssertionError), \
                patch.object(L, "_paths", side_effect=AssertionError):
            self.assertEqual(L.verify(good)["missing"], 1)
        bad = []
        for _ in range(9):
            bad.append(copy.deepcopy(good))
        bad[0]["heights"] = [4, 4, 4]
        bad[1]["heights"] = [1, 2, 0]
        bad[2]["paths"].pop()
        bad[3]["side"][0] = bad[3]["paths"][0][0]
        bad[4]["paths"][1][1] = bad[4]["paths"][0][1]
        bad[5]["paths"][0][1] = []
        bad[6]["paths"][0][1][0][0] = -1
        bad[7]["paths"][0][2] = bad[7]["paths"][1][2]
        bad[8]["paths"][0][1][0][2] = True
        for plan in bad:
            with self.assertRaises(ValueError):
                L.verify(plan)
        for gates in [[[0, 0]], [[2, None]], [[1]], [True], [-1], [3]]:
            with self.assertRaises(ValueError):
                r.Layout(2, [3], [3], gates)


if __name__ == "__main__":
    unittest.main()
