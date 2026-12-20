"""Finite certificates for products of action-to-signal eligibility graphs.

Weights are exact. A density cut and a feasible transportation plan
certify the fractional optimum. See POWERS.md for the integral results.
"""
import argparse
from collections import deque
from fractions import Fraction as F
from math import lcm
from pathlib import Path
import json


def _flow(supply, allowed, bound):
    """Integer augmentations after clearing all denominators."""
    scale = lcm(bound.denominator, *(w.denominator for w in supply))
    units = [int(x*scale) for x in supply]
    capacity = int(bound*scale)
    total = sum(units)
    source, sink = -1, -2
    n = len(units)
    graph = {source: {}, sink: {}}

    def edge(u, v, c):
        graph.setdefault(u, {})[v] = c
        graph.setdefault(v, {})[u] = 0

    for i, mass in enumerate(units):
        edge(source, i, mass)
        for j in allowed[i]:
            edge(i, n+j, total+1)
    for j in {v for row in allowed for v in row}:
        edge(n+j, sink, capacity)

    value = 0
    while True:
        prev = {source: None}
        queue = deque([source])
        while queue and sink not in prev:
            u = queue.popleft()
            for v, cap in graph[u].items():
                if cap and v not in prev:
                    queue.append(v)
                    prev[v] = u
        if sink not in prev:
            break
        v, delta = sink, total
        while v != source:
            u = prev[v]
            delta = min(delta, graph[u][v])
            v = u
        value += delta
        v = sink
        while v != source:
            u = prev[v]
            graph[u][v] -= delta
            graph[v][u] += delta
            v = u

    if value < total:
        return None, tuple(i for i in range(n) if i in prev)
    plan = [{j: F(graph[n+j][i], scale) for j in row if graph[n+j][i]}
            for i, row in enumerate(allowed)]
    return plan, ()


def neighborhood(allowed, subset):
    return {v for i in subset for v in allowed[i]}


def verify_density(weights, allowed, rho, cut, plan):
    """Check the optimal fractional peak using only the two witnesses."""
    if not cut or len(set(cut)) != len(cut) or not set(cut) <= set(range(len(weights))):
        return False
    if len(plan) != len(weights) or len(allowed) != len(weights):
        return False
    if rho*len(neighborhood(allowed, cut)) != sum(weights[i] for i in cut):
        return False
    load = {}
    for w, ok, row in zip(weights, allowed, plan):
        if sum(row.values()) != w or not row.keys() <= set(ok):
            return False
        for j, amount in row.items():
            if amount < 0:
                return False
            load[j] = load.get(j, 0)+amount
    return all(v <= rho for v in load.values())


def density(weights, allowed):
    """Maximize weight(S)/|neighbors(S)|. Rows and weights are nonempty."""
    if (not weights or len(weights) != len(allowed) or not all(allowed)
            or any(w <= 0 for w in weights)):
        raise ValueError("need positive weights and one nonempty neighbor set per action")
    subset = tuple(range(len(weights)))
    while True:
        amount = sum(weights[i] for i in subset)
        rho = F(amount)/len(neighborhood(allowed, subset))
        plan, larger = _flow(weights, allowed, rho)
        if plan is not None:
            if not verify_density(weights, allowed, rho, subset, plan):
                raise ArithmeticError("failed transportation certificate")
            return rho, subset, plan
        subset = larger


def choose_lengths(n, beta, spreading, candidates):
    """Best of the given exact (z, suffix sum, prefix density) triples.

    For each k, take the longest admissible suffix. The test uses integers
    only and the maximizing suffix length never increases as k increases.
    """
    best = dict(excess=F(1), k=0)
    for z, total, c in candidates:
        if not (0 < z < 1 and 0 < c < 1 <= total):
            raise ValueError("invalid reservation parameters")
        den = lcm(total.denominator, c.denominator)
        top, bottom = int(total*den), int(c*den)
        d = n
        left, right = top**n, den**n
        for k in range(1, n+1):
            while d >= k and left > right:
                left = left//top*bottom
                d -= 1
            if d < k:
                break
            gap = beta**k + spreading**(d-k+1)
            if gap < best["excess"]:
                best = dict(k=k, suffix=d, z=z, suffix_sum=total, prefix_density=c,
                            good_positions=d-k+1, excess=gap)
            left *= z.denominator
            right *= z.numerator
    return best


class Instance:
    def __init__(self, weights, signals, allowed):
        if type(signals) is not int or signals <= 0:
            raise ValueError("need a positive number of signals")
        if not weights or any(type(w) is not int or w <= 0 for w in weights):
            raise ValueError("use positive integer weights with a common denominator")
        if len(allowed) != len(weights) or not all(allowed):
            raise ValueError("each action needs at least one common signal")
        for row in allowed:
            if any(type(v) is not int or not 0 <= v < signals for v in row):
                raise ValueError("signal outside alphabet")
        self.allowed = tuple(tuple(sorted(set(row))) for row in allowed)
        self.signals = signals
        self.weights = tuple(weights)
        self.rho, self.cut, self.flow = density(self.weights, self.allowed)
        self.atom = max(self.weights)
        self.scale = F(max(self.atom, self.rho))
        self.w = tuple(x/self.scale for x in self.weights)
        self.heavy = tuple(i for i, w in enumerate(self.w) if w == 1)
        self.tight, self.match = self._core()
        used = set(self.match.values())
        self.other = tuple(i for i in range(len(self.w)) if i not in self.match)
        self.free = tuple(i for i in range(signals) if i not in used)
        self.reduced = tuple(tuple(j for j in self.allowed[i] if j not in used)
                             for i in self.other)
        if not all(self.reduced):
            raise ArithmeticError("a residual action lost its full neighborhood")

    def _core(self):
        if not self.heavy:
            return (), {}
        plan, _ = _flow([1]*len(self.heavy), [self.allowed[i] for i in self.heavy], F(1))
        match = {i: next(iter(row)) for i, row in zip(self.heavy, plan)}
        if len(set(match.values())) != len(self.heavy):
            raise ArithmeticError("invalid integral unit assignment")
        while True:
            cols = set(match.values())
            keep = {i: v for i, v in match.items() if set(self.allowed[i]) <= cols}
            if len(keep) == len(match):
                return tuple(keep), keep
            match = keep

    def strict_bound(self, length):
        """Bound for the residual graph after removing the tight part.

        Applies to the entire graph exactly when tight is empty. The
        normalized weights and fractional plan retain their original scale.
        """
        _length(length)
        if not self.other:
            return dict(case="empty residual", excess=F(0))
        subset = set(self.other)
        large = [i for i in self.heavy if i in subset]
        light = [i for i in self.other if self.w[i] < 1]
        if not large:
            beta = max(self.w[i] for i in light)
            return dict(case="all light", beta=beta, excess=beta**length)
        if not light:
            return dict(case="units", excess=F(0))
        rows = dict(zip(self.other, self.reduced))
        gamma, _, _ = density([1]*len(large), [rows[i] for i in large])
        beta = max(self.w[i] for i in light)
        good = {j for i in large for j in self.flow[i]}
        # Re-send using a new conditional plan for each occupied letter.
        # Its load is measured against the original scaled incoming mass.
        def spread(j):
            incoming = [i for i in self.other if j in self.flow[i]]
            return density([self.flow[i][j]/self.scale for i in incoming],
                           [rows[i] for i in incoming])[0]

        lam = max(spread(j) for j in good)
        if gamma >= 1 or lam >= 1 or not good <= set(self.free):
            raise ArithmeticError("invalid strict expansion certificate")
        # Include a universal choice and a finite grid. No optimality claim
        # is made for the grid, or for the original choice of transport.
        z0 = (1-gamma)/(2*len(light))
        zs = {z0, *(F(1, 2**i) for i in range(1, 9)), *(F(1, i) for i in range(3, 17))}
        candidates = []
        for z in sorted(zs):
            costs = [F(1) if self.w[i] == 1 else z for i in self.other]
            cap = density(costs, self.reduced)[0]
            if cap < 1:
                candidates.append((z, sum(costs), cap))
        best = choose_lengths(length, beta, lam, candidates)
        return dict(case="strict", gamma=gamma, beta=beta, spreading=lam, **best)

    def locked_peak(self, length):
        """Exact envelope for private units and a common uniform residual."""
        _length(length)
        if (not self.tight or not self.other or any(len(self.allowed[i]) != 1 for i in self.tight)
                or any(self.allowed[i] != self.free for i in self.other)
                or len({self.w[i] for i in self.other}) != 1):
            return None
        b, q = len(self.other), len(self.free)
        beta = self.w[self.other[0]]
        ratio, where = F(1), 0
        for j in range(1, length+1):
            copies = (b**j + q**j - 1)//(q**j)
            value = beta**j*copies
            if value > ratio:
                ratio, where = value, j
            if ratio >= 1+beta**(j+1):
                break
        return dict(peak=ratio, critical_positions=where, checked_through=j)

    def certificate(self, length):
        """Unconditional bounds, including the constant-factor fallback."""
        _length(length)
        core = self.strict_bound(length)
        excess = (F(min(self.rho, self.atom))/self.scale)**length
        if not self.tight:
            excess = min(excess, core["excess"])
        elif not self.other:
            excess = F(0)
        exact = self.locked_peak(length)
        lower, upper = (exact["peak"], exact["peak"]) if exact else (F(1), 1+excess)
        return dict(length=length, max_weight=self.atom, density=self.rho,
                    density_subset=self.cut, normalized_by=self.scale,
                    heavy=self.heavy, tight=self.tight, tight_signals=sorted(self.match.values()),
                    residual_actions=self.other, residual_only=core,
                    lower_peak_ratio=lower, upper_peak_ratio=upper, locked=exact)


def _length(n):
    if type(n) is not int or n < 1:
        raise ValueError("positive block length required")


def read_instance(path):
    return Instance(**json.loads(Path(path).read_text(encoding="utf-8")))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("instance")
    ap.add_argument("--length", type=int, default=128)
    ap.add_argument("--flow", action="store_true")
    args = ap.parse_args()
    instance = read_instance(args.instance)
    result = instance.certificate(args.length)
    if args.flow:
        result["transport"] = instance.flow
    print(json.dumps(result, indent=2, default=str))


if __name__ == "__main__":
    main()
