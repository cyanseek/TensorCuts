"""Decide if exact crossed lookup can save a product. Standard library only.

The sparse dictionaries are two actual lists of factors. The left one
stores integers scaled by 2**b. A missing dictionary entry means zero.
"""

import argparse
from dataclasses import dataclass
from itertools import product


def validate(mask, b, q):
    if type(b) is not int or type(q) is not int or b < 0 or q < 1:
        raise ValueError("require b >= 0 and q >= 1, both integers")
    if not mask or not mask[0] or any(len(r) != len(mask[0]) for r in mask):
        raise ValueError("expect a nonempty rectangular array")
    if any(c not in "01" for row in mask for c in row):
        raise ValueError("mask entries must be 0 or 1")


def edges(mask):
    return [(i, j) for i, row in enumerate(mask)
            for j, bit in enumerate(row) if bit == "1"]


@dataclass
class Plan:
    width: int
    left: dict
    right: dict
    reason: str
    levels: dict | None = None

    def raw_scaled(self, i, j, k, l):
        a = self.left.get((i, l), {})
        d = self.right.get((k, j), {})
        return sum(x * d.get(t, 0) for t, x in a.items())


def assemble(mask, b, groups, reason, levels=None):
    """Use disjoint chains (ordered edges, stride in bits).

    A length-n chain uses n-1 real products. Remaining edges use one
    product each. The caller supplies chains and verify checks the scores.
    """
    scale = 1 << b
    left, right = {}, {}
    width = 0
    for chain, stride in groups:
        if len(chain) < 2 or not 0 <= stride <= b:
            raise ValueError("invalid chain")
        step = 1 << stride
        for p in chain:
            if p in left or mask[p[0]][p[1]] != "1":
                raise ValueError("chains must be disjoint and supported")
            left[p], right[p] = {}, {}
        n = len(chain)
        for r, p in enumerate(chain[:-1]):
            left[p][width] = scale
            left[chain[r+1]][width] = -(scale // step)
            right[p][width] = 1
            right[chain[-1]][width] = -(step ** (n-1-r))
            width += 1
    for p in edges(mask):
        if p not in left:
            left[p] = {width: scale}
            right[p] = {width: 1}
            width += 1
    return Plan(width, left, right, reason, levels)


def first_saving(mask, b, q):
    """Return a saving or a full-rank certificate, including zero support."""
    validate(mask, b, q)
    reps = {}
    for i, row in enumerate(mask):
        fields = frozenset(j for j, bit in enumerate(row) if bit == "1")
        if fields:
            reps.setdefault(fields, i)
    ordered = sorted(reps, key=lambda a: (-len(a), reps[a]))
    for a, c in zip(ordered, ordered[1:]):
        if not c <= a:
            pair = [(reps[a], min(a - c)), (reps[c], min(c - a))]
            return assemble(mask, b, [(pair, 0)], "incomparable rows")
    if b * (len(ordered) - 1) >= q:
        length = (q + b - 1) // b + 1
        selected = ordered[:length]
        chain = [(reps[a], min(a - c)) for a, c in zip(selected, selected[1:])]
        chain.append((reps[selected[-1]], min(selected[-1])))
        return assemble(mask, b, [(chain, b)], "fractional chain")
    labels = {fields: t for t, fields in enumerate(ordered)}
    pools = [frozenset(j for j, c in enumerate(r) if c == "1") for r in mask]
    levels = {p: labels[pools[p[0]]] for p in edges(mask)}
    return assemble(mask, b, [], "full rank forced", levels)


def verify(mask, b, q, plan):
    """Check the claimed first saving or lower bound without classifying rows."""
    validate(mask, b, q)
    support = set(edges(mask))
    if type(plan.width) is not int or not 0 <= plan.width <= len(support):
        return False
    for bank in (plan.left, plan.right):
        if set(bank) != support:
            return False
        if any(type(t) is not int or not 0 <= t < plan.width or type(x) is not int
               for a in bank.values() for t, x in a.items()):
            return False
    if plan.width == len(support):
        lev = plan.levels
        if lev is None or set(lev) != support:
            return False
        if any(type(x) is not int or x < 0 or b*x >= q for x in lev.values()):
            return False
        if any(mask[p[0]][z[1]] == "0" and lev[p] <= lev[z]
               for p, z in product(support, repeat=2)):
            return False
    modulus = 1 << (b+q)
    for i, j in support:
        for k, l in product(range(len(mask)), range(len(mask[0]))):
            y = (1 << b) if (i, j) == (k, l) else 0
            if plan.raw_scaled(i, j, k, l) % modulus != y:
                return False
    return True


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mask", nargs="*", default=["1111", "0111", "0011", "0001"])
    p.add_argument("--b", type=int, default=1)
    p.add_argument("--q", type=int, default=3)
    a = p.parse_args()
    try:
        plan = first_saving(a.mask, a.b, a.q)
    except ValueError as exc:
        p.error(str(exc))
    if not verify(a.mask, a.b, a.q, plan):
        raise ArithmeticError("certificate failed")
    print("supported queries:", len(edges(a.mask)))
    print("certified width:", plan.width)
    print("reason:", plan.reason)
    print("all supported queries and candidates verified")


if __name__ == "__main__":
    main()
