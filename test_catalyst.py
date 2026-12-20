"""Finite decision, closed graph constraints and direct placement tests."""
from copy import deepcopy
from itertools import combinations, product
import unittest

from catalyst import columns_for, components, decide, fits, graph, verify
from moduli import batch, instance, minimum_helpers, palette
from powers import Instance
from shortcut import instance as shortcut


def joined(weights, allowed, signals, arcs):
    return Instance(weights+[max(weights)]*len(arcs), signals+len(arcs),
                    allowed+[[signals+j for j in row] for row in arcs])


def graph_case(arcs):
    return joined([13, 5, 5, 1], [[0, 1], [0, 1], [0], [1]], 2, arcs)


def assign(options):
    """Independent unweighted augmenting paths with explicit slot copies."""
    owner = {}
    def visit(i, seen):
        for v in options[i]:
            if v in seen:
                continue
            seen.add(v)
            if v not in owner or visit(owner[v], seen):
                owner[v] = i
                return True
        return False
    return all(visit(i, set()) for i in sorted(range(len(options)), key=lambda x: len(options[x])))


def direct(arcs, n):
    """Enumerate which slots take a full heavy item at capacity 13.

    Each other slot must hold two fives and can also take three ones.
    There is no use of components, periods or price certificates here.
    """
    symbols = range(len(arcs))
    words = list(product(symbols, repeat=n))
    to = {x: set(product(*(arcs[i] for i in x))) for x in words}
    if any(len(z) == 1 for z in to.values()):
        # That prefix needs a whole heavy slot plus two conflicting fixed bits.
        return False
    size = len(words)
    bins = [(y, b) for y in words for b in (0, 1)]
    for light in combinations(bins, size):
        ones = [y for y, bit in light if bit == 1]
        if 3*len(ones) < size or 2*(size-len(ones)) < size:
            continue
        if not assign([[(y, k) for y in ones if y in to[x] for k in range(3)]
                       for x in words]):
            continue
        heavy = set(bins)-set(light)
        if not assign([[(y, b) for y, b in heavy if y in to[x]] for x in words]):
            continue
        if assign([[(y, b, k) for y, b in light if y in to[x] and (not fixed or b == 0)
                    for k in range(2)] for x in words for fixed in (True, False)]):
            return True
    return False


def all_three():
    arcs = [(i, j) for i in range(3) for j in range(3) if i != j]
    for bits in product((0, 1), repeat=6):
        rows = [[i] for i in range(3)]
        for bit, (i, j) in zip(bits, arcs):
            if bit:
                rows[i].append(j)
        yield rows


class Decision(unittest.TestCase):
    def test_64_graphs(self):
        counts = [0, 0, 0]
        for arcs in all_three():
            t = graph_case(arcs)
            answer = decide(t)
            self.assertTrue(verify(t, answer))
            one, two = direct(arcs, 1), direct(arcs, 2)
            self.assertEqual(two, answer["vanishes"])
            self.assertTrue(not one or two)
            counts[0 if one else 1 if two else 2] += 1
        self.assertEqual(counts, [25, 2, 37])

    def test_shortcut(self):
        for fast in (False, True):
            t = Instance(**shortcut(fast))
            data = decide(t)
            self.assertTrue(verify(t, data))
            self.assertEqual(data["vanishes"], fast)
            self.assertEqual(data["sizes"], [1, 1, 2])
            self.assertEqual(data["period"], 1)
            self.assertEqual(data["critical"], [0, 1, 2])
            self.assertFalse(fits(t, t.other))
            self.assertTrue(fits(t, [0, 1, 2]))
            if not fast:
                self.assertEqual(data["blocked_action"], 3)
                self.assertEqual(data["gap_at_least"], "1/13")

    def test_critical(self):
        # The half-weight K4 helper test has period one when labels can
        # repeat within a bin. All labels are critical and one copy fails.
        k4 = [[0, 1], [2, 3], [0, 2], [1, 3], [1, 2], [0, 3]]
        for w in ([2, 2, 1, 1, 1, 1], [5, 5, 2, 2, 2, 2]):
            t = joined(w, k4, 4, [[0, 1], [1, 2], [1, 2]])
            a = decide(t)
            self.assertEqual(a["period"], 1)
            self.assertEqual(a["critical"], list(t.other))
            self.assertFalse(a["vanishes"])
            self.assertIn("critical actions", a["reason"])
            self.assertTrue(decide(joined(w, k4, 4, [[0, 1], [0, 1]]))["vanishes"])

    def test_no_balanced_point(self):
        t = Instance([3, 2, 2, 2], 3, [[2], [0, 1], [0, 1], [0, 1]])
        p = decide(t)
        self.assertEqual(columns_for(t), ([], True))
        self.assertTrue(verify(t, p))
        self.assertFalse(p["vanishes"])
        self.assertEqual(p["reason"], "no balanced repetition")
        # Strictly below full volume, but at most two copies per column.
        t = Instance([8, 3, 3, 3, 3, 3], 3, [[2]]+[[0, 1]]*5)
        p = decide(t)
        self.assertTrue(verify(t, p))
        self.assertFalse(p["full_volume"])
        self.assertFalse(p["certificate"]["feasible"])

    def test_trivial_cases(self):
        for t in [Instance([2, 2], 2, [[0], [1]]), Instance([1, 1], 1, [[0], [0]]),
                  Instance([3, 1], 2, [[0], [1]])]:
            a = decide(t)
            self.assertTrue(a["vanishes"])
            self.assertTrue(verify(t, a))
        t = graph_case([[0], [1, 2], [1, 2]])
        self.assertEqual(decide(t)["reason"], "fixed prefix cannot pack one copy")

    def test_condensation(self):
        self.assertEqual(components({0: [0, 1], 1: [1, 0, 2], 2: [2]}), [[0, 1], [2]])
        # Total number of helpers is even. Two odd components still obstruct.
        p = instance(2, 6)
        p["allowed"][-6:] = [[4, 5, 6, 7]]+[[4, 5, 6]]*2+[[7, 8, 9]]*3
        t = Instance(**p)
        self.assertTrue(all(i in row for i, row in graph(t).items()))
        a = decide(t)
        self.assertEqual(a["period"], 2)
        self.assertEqual(a["sizes"], [3, 3])
        self.assertFalse(a["vanishes"])
        self.assertTrue(verify(t, a))

    def test_proof_checker(self):
        t = graph_case([[0, 1], [1, 2], [2, 0]])
        p = decide(t)
        self.assertTrue(verify(t, p))
        self.assertFalse(verify(t, dict(p, vanishes=False)))
        self.assertFalse(verify(t, dict(p, period=2)))
        self.assertFalse(verify(t, dict(p, critical=[])))
        self.assertFalse(verify(t, dict(p, certificate=None)))
        wrong = deepcopy(p)
        wrong["certificate"]["terms"][0][1] += 1
        self.assertFalse(verify(t, wrong))
        other = graph_case([[0], [1, 2], [1, 2]])
        self.assertFalse(verify(other, p))


class Moduli(unittest.TestCase):
    def test_recover_period(self):
        for d in range(2, 8):
            t = Instance(**instance(d, d, "cycle"))
            a = decide(t)
            self.assertEqual(a["period"], d)
            self.assertEqual(a["columns"], 2*d*d)
            self.assertTrue(a["vanishes"])
            self.assertTrue(verify(t, a))
            if d <= 4:
                for helpers in range(1, 9):
                    u = Instance(**instance(d, helpers))
                    self.assertEqual(decide(u)["vanishes"], minimum_helpers(d, helpers) is not None)
        self.assertFalse(decide(Instance(**instance(2, 4, "private")))["vanishes"])

    def test_explicit_batch(self):
        for d in range(2, 21):
            data = instance(d)
            for copies in (d, 2*d):
                out = batch(d, copies)
                self.assertEqual(len(out), copies*len(data["weights"]))
                loads = [[0]*data["signals"] for _ in range(copies)]
                for i, j in product(range(copies), range(len(data["weights"]))):
                    a, b = out[i, j]
                    self.assertIn(b, data["allowed"][j])
                    self.assertIn(a, range(copies))
                    loads[a][b] += data["weights"][j]
                self.assertEqual(set(x for row in loads for x in row), {sum(palette(d))})

    def test_steps(self):
        for d in range(1, 64):
            for base in range(1, 27):
                r = minimum_helpers(d, base)
                actual = next((k for k in range(7) if base**k % d == 0), None)
                self.assertEqual(r, actual)
        self.assertEqual(minimum_helpers(12, 6), 2)
        with self.assertRaises(ValueError):
            batch(3, 4)
        with self.assertRaises(ValueError):
            instance(1)


if __name__ == "__main__":
    unittest.main()
