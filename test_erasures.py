import itertools as it
from fractions import Fraction as F
from collections import Counter
import unittest

import erasures as e


def small_loads(n, causal):
    # Each wildcard of each input can be a separate choice, except
    # identical observed prefixes share that choice in the causal class.
    rows, ids = [], {}
    for x in it.product("01*", repeat=n):
        fixed = sum(1 << i for i, v in enumerate(x) if v == "1")
        variables = []
        for i, v in enumerate(x):
            if v == "*":
                key = (i, x[:i+1] if causal else x)
                variables.append((i, ids.setdefault(key, len(ids))))
        rows.append((fixed, variables))
    for plan in range(1 << len(ids)):
        counts = [0]*(1 << n)
        for fixed, variables in rows:
            out = fixed
            for i, j in variables:
                out |= ((plan >> j) & 1) << i
            counts[out] += 1 << len(variables)
        yield counts


def prefix_sums(counts):
    return list(it.accumulate(sorted(counts, reverse=True)))


class Erasures(unittest.TestCase):
    def test_entire_laws(self):
        for n in range(1, 11):
            k = 1 << n
            for delay, (name, rule) in enumerate((("online", e.online), ("preview", e.preview))):
                observed = e.loads(n, rule)
                for i, v in enumerate(observed):
                    self.assertEqual(v, e.output_load(format(i, f"0{n}b"), delay))
                opt = e.limits(n)
                self.assertEqual(e.variation(observed), opt[name+"_tv"])
                self.assertEqual(F(max(observed), k*k), opt[name+"_peak"])
                self.assertEqual(sum(observed), k*k)
                if delay:
                    self.assertEqual(Counter(observed), {k-1: k//2, k+1: k//2})
                else:
                    self.assertEqual(sorted(observed), list(range(1, 2*k, 2)))

    def test_every_proper_projection(self):
        n = 7
        observed = e.loads(n, e.preview)
        for subset in range((1 << n)-1):
            marginal = Counter()
            for i, mass in enumerate(observed):
                marginal[i & subset] += mass
            self.assertEqual(set(marginal.values()), {4**n >> subset.bit_count()})

    def test_all_small_policies(self):
        for n, causal, number in [(2, False, 64), (3, True, 8192)]:
            best = prefix_sums(e.loads(n, e.online if causal else e.preview))
            checked = 0
            for actual in small_loads(n, causal):
                candidate = prefix_sums(actual)
                self.assertEqual(candidate[-1], best[-1])
                self.assertTrue(all(b <= c for b, c in zip(best, candidate)))
                checked += 1
            self.assertEqual(checked, number)

    def test_lookahead(self):
        x = "*0*1*10*"
        for limit, rule in enumerate((e.online, e.preview)):
            read = []
            def stream():
                for letter in x:
                    read.append(letter)
                    yield letter
            y = rule(stream())
            for i, v in enumerate(y):
                self.assertEqual(len(read), min(len(x), i+1+limit))
                if x[i] != "*":
                    self.assertEqual(v, x[i])
            self.assertEqual(len(read), len(x))

    def test_one_raw_neighbor(self):
        n = 4
        words = list(it.product(range(3), repeat=n))
        masses = [1 << x.count(2) for x in words]
        masks = [[i for i in range(n) if i != j] for j in range(n)]
        # For every local lookup table, possible neighbor, and coordinate,
        # precompute the bit contribution on each of the 81 inputs.
        table = {}
        for i, j, code in it.product(range(n), range(n), range(8)):
            table[i, j, code] = [
                (x[i] if x[i] != 2 else (code >> x[j] & 1)) << i for x in words]
        hits, checked = 0, 0
        # Every non-balanced map alone forces TV >= 1/8 as checked below.
        for nbr in it.product(*masks):
            for rules in it.product((3, 4), repeat=n):
                cols = [table[i, nbr[i], rules[i]] for i in range(n)]
                counts = [0]*16
                for row, weight in zip(zip(*cols), masses):
                    counts[sum(row)] += weight
                tv = e.variation(counts)
                if tv < F(1, 8):
                    self.assertEqual(tv, F(1, 32))
                    self.assertIsNone(e.affine_witness([[j] for j in nbr]))
                    hits += 1
                checked += 1
        self.assertEqual(checked, 1296)
        self.assertEqual(hits, 96)
        for (i, j, rule), col in table.items():
            if i == j:
                continue
            mass = sum(w for bit, w in zip(col, masses) if bit)
            if rule in (3, 4):
                self.assertEqual(mass, 128)
            else:
                self.assertGreaterEqual(abs(mass-128), 32)

    def test_all_four_vertex_graphs(self):
        n = 4
        edges = [(i, j) for i in range(n) for j in range(n) if i != j]
        for code in range(1 << len(edges)):
            graph = [[] for _ in range(n)]
            for k, (i, j) in enumerate(edges):
                if code >> k & 1:
                    graph[i].append(j)
            cycles = [(0, *p, 0) for p in it.permutations(range(1, n))
                      if all(j in graph[i] for i, j in zip((0, *p), (*p, 0)))]
            read = e.find_cycle(graph)
            self.assertEqual(bool(read), bool(cycles))
            if read:
                self.assertIn(read, [[p[p.index(i)+1] for i in range(n)] for p in cycles])
            subset = e.affine_witness(graph)
            self.assertEqual(subset is None, bool(cycles) and code.bit_count() == n)
            if subset is not None:
                self.assertTrue(0 < len(subset) < n)
                self.assertEqual(e.parity_bias(graph, subset), F(1, 1 << len(subset)))

    def test_affine_moments(self):
        n = 3
        edges = [(i, j) for i in range(n) for j in range(n) if i != j]
        for code in range(1 << len(edges)):
            graph = [[] for _ in range(n)]
            for k, (i, j) in enumerate(edges):
                if code >> k & 1:
                    graph[i].append(j)
            def xor(x):
                return [str(sum(x[j] == "*" for j in graph[i]) % 2) if b == "*" else b
                        for i, b in enumerate(x)]
            counts = e.loads(n, xor)
            for subset in range(1, 1 << n):
                moment = sum((-1)**(subset & y).bit_count()*v for y, v in enumerate(counts))
                positions = [n-i-1 for i in range(n) if subset >> i & 1]
                self.assertEqual(F(abs(moment), 4**n), e.parity_bias(graph, positions))

    def test_two_disjoint_cycles(self):
        for n in range(4, 9):
            k = n//2
            read = list(range(1, k))+[0]+list(range(k+1, n))+[k]
            counts = e.loads(n, lambda x: e.neighbors(x, read))
            expected = F(1, 2 << k)
            if n % 2 == 0:
                expected += F(1, 4 << (2*k))
            self.assertEqual(e.variation(counts), expected)
            self.assertIsNone(e.find_cycle([[j] for j in read]))


if __name__ == "__main__":
    unittest.main()
