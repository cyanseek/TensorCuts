"""Exact coordination using r equiprobable public signals.

Use --labels N for the closed form with a uniform marginal. For general
integer weights supply --weights instead, with an optional rational --spill.
See UNIFORM.md for the threshold, proof, and restrictions.
"""
import argparse
from bisect import bisect_right
from collections import deque
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import accumulate
import json
from math import lcm

from coordination import minimize_load


def _nat(n, start=1):
    if type(n) is not int or n < start:
        raise ValueError(f"expected an integer >= {start}")
    return n


def _index(i, limit):
    if _nat(i, 0) >= limit:
        raise ValueError("index outside the specified range")
    return i


def uniform_optimum(labels, signals, agents):
    """Best minimum probability of all agents drawing a specified label."""
    n, r, d = _nat(labels), _nat(signals), _nat(agents, 2)
    s, m = divmod(r, n)
    if m == 0:
        return F(1, n)
    a = F(1, (n+m-1)//m)
    b = F(m, n)-a
    return (s + a**d + b**d)/r


def _parts(weights, signals):
    if not weights:
        raise ValueError("supply positive integer weights")
    total = sum(_nat(w) for w in weights)
    r = _nat(signals)
    p = tuple(F(w, total) for w in weights)
    whole = tuple(int(r*x) for x in p)
    rest = tuple(r*x-a for x, a in zip(p, whole))
    return p, whole, rest


@dataclass(frozen=True)
class SignalPlan:
    """Run-length encoded pure rows followed by the remaining sparse rows."""
    p: tuple
    whole: tuple
    partial: tuple
    spill: F

    @property
    def signals(self):
        return sum(self.whole)+len(self.partial)

    @property
    def denominator(self):
        """One private draw uniform on this many values suffices."""
        return lcm(*(x.denominator for row in self.partial for _, x in row))

    def row(self, signal):
        _index(signal, self.signals)
        ends = list(accumulate(self.whole))
        if signal < ends[-1]:
            return ((bisect_right(ends, signal), F(1)),)
        return self.partial[signal-ends[-1]]

    def draw(self, signal, ticket):
        v = self.denominator
        _index(ticket, v)
        for i, prob in self.row(signal):
            size = prob.numerator * (v//prob.denominator)
            if ticket < size:
                return i
            ticket -= size
        raise AssertionError("private interval mismatch")

    def diagonal(self, agents):
        d = _nat(agents)
        values = [F(k) for k in self.whole]
        for row in self.partial:
            for i, x in row:
                values[i] += x**d
        r = self.signals
        return tuple(x/r for x in values)

    def targets(self, agents):
        d = _nat(agents, 2)
        r, b = self.signals, self.spill
        return tuple((s + ((x-b)**d + b**d if x else 0))/r
                     for p, s in zip(self.p, self.whole) for x in [r*p-s])

    def report(self, agents, rows=False):
        d = _nat(agents, 2)
        diag = self.diagonal(d)
        target = self.targets(d)
        out = dict(status="feasible", labels=len(self.p), signals=self.signals,
                   spill=self.spill, private_values=self.denominator,
                   target_met=all(z >= t for z, t in zip(diag, target)),
                   total_agreement=sum(diag), minimum_diagonal=min(diag),
                   minimum_conditional=min(x/p for x, p in zip(diag, self.p)),
                   minimum_lift=min(x/(p**d) for x, p in zip(diag, self.p)))
        if len(set(self.p)) == 1:
            out["uniform_optimum_diagonal"] = uniform_optimum(len(self.p), self.signals, d)
        if rows:
            out.update(pure_rows_per_label=self.whole, remaining_rows=self.partial,
                       diagonal=diag, required_diagonal=target)
        return out


def _realize(p, whole, rest, b, groups):
    """Route each spill as a unit. An underfull row can pass on its overshoot."""
    m = int(sum(rest))
    if m != len(groups) or any(not g for g in groups):
        raise ValueError("need exactly one nonempty group per remaining row")
    rows = [{i: rest[i] for i in g} for g in groups]
    packets = deque()
    for group, row in zip(groups, rows):
        excess = sum(row.values())-1
        for i in group:
            if excess <= 0:
                break
            piece = min(excess, b)
            if piece:
                row[i] -= piece
                excess -= piece
                packets.append((i, piece))
        if excess > 0:
            raise ValueError("overfilled group")
    for group, row in zip(groups, rows):
        deficit = 1-sum(row.values())
        while deficit > 0:
            i, piece = packets.popleft()
            row[i] = piece
            deficit -= piece
        if deficit < 0:
            # The incoming packet is kept intact. Use a home label for
            # the transfer to a later underfull row.
            j = group[0]
            row[j] += deficit
            packets.appendleft((j, -deficit))
    plan = SignalPlan(p, whole, tuple(tuple(sorted(row.items())) for row in rows), b)
    if (packets or plan.diagonal(1) != p or
            any(sum(row.values()) != 1 or min(row.values()) <= 0 for row in rows)):
        raise AssertionError("mass conservation failed")
    return plan


def uniform_plan(labels, signals):
    """One strategy optimal simultaneously for every number of agents >= 2."""
    n, r = _nat(labels), _nat(signals)
    p, whole, rest = _parts([1]*n, r)
    m = r % n
    b = F(m, n)-F(1, (n+m-1)//m) if m else F(0)
    groups = [list(range(i, n, m)) for i in range(m)]
    return _realize(p, whole, rest, b, groups)


def threshold_plan(weights, signals, spill=0, state_limit=100_000):
    """Return (status, plan) for exact common-spill targets.

    Inconclusive means that a bounded discrete search has left a gap.
    Only an integer or a Fraction is accepted for the spill parameter.
    """
    if type(spill) not in (int, F):
        raise ValueError("use an integer or Fraction for spill")
    b = F(spill)
    _nat(state_limit, 0)
    p, whole, rest = _parts(weights, signals)
    ids = [i for i, x in enumerate(rest) if x]
    if b < 0 or any(rest[i] < 2*b for i in ids):
        raise ValueError("require 0 <= 2*spill <= each positive residual")
    if not ids:
        return "feasible", _realize(p, whole, rest, b, [])
    m = signals - sum(whole)
    demands = [rest[i]-b for i in ids]
    scale = lcm(*(x.denominator for x in demands))
    sizes = [int(x*scale) for x in demands]
    bounds = minimize_load(sizes, m, 0)
    if bounds.lower <= scale < bounds.upper and state_limit:
        bounds = minimize_load(sizes, m, state_limit)
    if bounds.lower > scale:
        return "infeasible", None
    if bounds.upper > scale:
        return "inconclusive", None
    groups = [[ids[j] for j in g] for g in bounds.groups]
    while len(groups) < m:
        groups.append([next(g for g in groups if len(g) > 1).pop()])
    return "feasible", _realize(p, whole, rest, b, groups)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    law = parser.add_mutually_exclusive_group(required=True)
    law.add_argument("--labels", type=int)
    law.add_argument("--weights", type=int, nargs="+")
    parser.add_argument("--signals", type=int, required=True)
    parser.add_argument("--agents", type=int, default=3)
    parser.add_argument("--spill", type=F)
    parser.add_argument("--states", type=int, default=100_000)
    parser.add_argument("--rows", action="store_true", help="include sparse conditional rows")
    args = parser.parse_args()
    _nat(args.agents, 2)
    if args.labels is not None:
        if args.spill is not None:
            parser.error("use --weights for a custom spill threshold")
        plan = uniform_plan(args.labels, args.signals)
        status = "feasible"
    else:
        status, plan = threshold_plan(args.weights, args.signals, args.spill or 0, args.states)
    result = plan.report(args.agents, args.rows) if plan else {"status": status}
    print(json.dumps(result, default=str, indent=2))
