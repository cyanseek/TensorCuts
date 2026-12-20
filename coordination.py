"""Exact arithmetic for agreement with a finite shared signal.

No third-party packages. Labels use their zero-based positions in the input.
See COORDINATION.md for the objective, theorem, and proof boundaries.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from heapq import heapify, heappop, heappush
from itertools import chain
import argparse
import json


def _positive(n, name):
    if type(n) is not int or n < 1:
        raise ValueError(f"{name} must be a positive integer")


def _check(weights, signals, agents):
    if not weights:
        raise ValueError("supply a nonempty list of weights")
    for x in weights:
        _positive(x, "each weight")
    _positive(signals, "signals")
    _positive(agents, "agents")
    if agents < 2:
        raise ValueError("at least two agents required")


def _lpt(weights, order, r):
    """Graham's longest-processing-time-first rule with stable ties."""
    heap = [(0, j) for j in range(r)]
    heapify(heap)
    groups = [[] for _ in heap]
    for i in order:
        load, j = heappop(heap)
        groups[j].append(i)
        heappush(heap, (load + weights[i], j))
    return groups, max(heap)[0]


@dataclass(frozen=True)
class Packing:
    groups: tuple
    lower: int
    upper: int
    states: int

    @property
    def optimal(self):
        return self.lower == self.upper


def minimize_load(weights, signals, state_limit=100_000):
    """Sandwich the optimum in integer weight units. Zero states means LPT only.

    Search strictly better schedules by depth-first branch and bound.
    Equal load multisets have the same possible completions. A state budget
    affects proof of optimality only. The returned policy always works.
    """
    _check(weights, signals, 2)
    if type(state_limit) is not int or state_limit < 0:
        raise ValueError("state_limit must be a nonnegative integer")
    n = len(weights)
    r = min(signals, n)
    order = sorted(range(n), key=lambda i: -weights[i])
    best, upper = _lpt(weights, order, r)
    lower = max((sum(weights) + r - 1) // r,
                max((j // r + 1) * weights[i] for j, i in enumerate(order)))
    if lower == upper or state_limit == 0:
        return Packing(tuple(map(tuple, best)), lower, upper, 0)

    # The stack stores the current partial assignment, not a copy per node.
    loads = [0] * r
    choice = [-1] * n
    seen = set()
    stack = []
    depth = 0
    while lower < upper:
        if depth == n:
            upper = max(loads)
            best = [[] for _ in loads]
            for i, j in zip(order, choice):
                best[j].append(i)
        elif len(stack) == depth:
            key = tuple(sorted(loads))
            if key in seen:
                stack.append([])
            else:
                if len(seen) == state_limit:
                    break
                seen.add(key)
                representative = {loads[j]: j for j in reversed(range(r))}
                stack.append([representative[x] for x in sorted(representative, reverse=True)])
        advanced = False
        if depth < n:
            while stack[depth]:
                j = stack[depth].pop()
                w = weights[order[depth]]
                if loads[j] + w < upper:
                    loads[j] += w
                    choice[depth] = j
                    depth += 1
                    advanced = True
                    break
        if advanced:
            continue
        if depth < n:
            stack.pop()
        if depth == 0:
            lower = upper
            break
        depth -= 1
        loads[choice[depth]] -= weights[order[depth]]
    return Packing(tuple(tuple(g) for g in best if g), lower, upper, len(seen))


def evaluate(weights, groups, agents):
    """Exact signal law, conditional label laws, and agreement for a partition."""
    _check(weights, len(groups), agents)
    if any(not g for g in groups) or sorted(chain.from_iterable(groups)) != list(range(len(weights))):
        raise ValueError("groups must partition all labels into nonempty sets")
    total = sum(weights)
    mass = [sum(weights[i] for i in group) for group in groups]
    conditional = [{i: F(weights[i], m) for i in g} for m, g in zip(mass, groups)]
    given = [F(0)] * len(weights)
    for row in conditional:
        for i, x in row.items():
            given[i] = x ** (agents - 1)
    return dict(groups=groups, signal_law=[F(m, total) for m in mass],
                local_laws=conditional, conditional_agreement=given,
                total_agreement=sum(F(w, total) * a for w, a in zip(weights, given)),
                minimum_lift=F(total, max(mass)) ** (agents - 1))


def compare(weights, signals, agents, state_limit=100_000):
    """Compare mean-optimal and worst-relative-agreement policies."""
    _check(weights, signals, agents)
    order = sorted(range(len(weights)), key=lambda i: -weights[i])
    k = min(signals, len(weights)) - 1
    grouped = [[i] for i in order[:k]] + [order[k:]]
    pack = minimize_load(weights, signals, state_limit)
    return dict(mean_optimal=evaluate(weights, grouped, agents),
                lift_candidate=evaluate(weights, pack.groups, agents),
                lift_optimum_upper_bound=F(sum(weights), pack.lower) ** (agents - 1),
                lift_optimal=pack.optimal, search_states=pack.states)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("weights", nargs="+", type=int)
    parser.add_argument("--signals", type=int, required=True)
    parser.add_argument("--agents", type=int, required=True)
    parser.add_argument("--states", type=int, default=100_000,
                        help="maximum branch-and-bound states, 0 for greedy only")
    args = parser.parse_args()
    print(json.dumps(compare(args.weights, args.signals, args.agents, args.states),
                     indent=2, default=str))
