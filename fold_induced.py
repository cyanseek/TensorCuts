"""Fold a crossed lookup bank and check every nonzero product exactly."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product

from fold import Layout, layout
from induced import check, make_bank


def compressed(bits=(1,)*6, low=4, high=5, cap=16, q=1, sparse=False):
    d, edges = make_bank(bits, low, high)
    stats = check(d, edges)
    v = stats["colors"]
    spec = layout(d, q, (v,), (cap,))
    if sparse:
        # The higher digit interactions are multiples of the modulus.
        # At most one negative shift of each size occurs per fixed l.
        spec = Layout(q, max(q, (d*stats["degree"]).bit_length()), spec.length)
    S = spec.scale
    columns = defaultdict(list)
    for (i, j), c in edges.items():
        group, digit = divmod(c, spec.length)
        columns[group].append((i, j, digit))
    digits = [[0]*u + [1] for u in range(spec.length)]
    left = [spec.pack(t) for t in digits]
    right = [spec.pack(t, True) for t in digits]
    error, sq = Counter(), Counter()
    total = positive = 0
    for terms in columns.values():
        for (i, l, a), (k, j, b) in product(terms, repeat=2):
            total += 1
            raw = left[a] * right[b] % (spec.modulus*S)
            base = S * (a == b)
            if (i, j) in edges and base != S * (i == k and j == l):
                raise ArithmeticError("incorrect base hit")
            spill = raw-base
            expected = S // (spec.radix**(b-a)) if a < b else 0
            if spill != expected:
                raise ArithmeticError("incorrect shifted digit")
            if spill:
                error[i, j] += spill
                sq[i, j] += spill**2
                positive += 1
    worst = Fraction(max(error.values(), default=0), S)
    bound = Fraction(stats["degree"], spec.radix - 1)
    if not worst <= bound <= Fraction(1, d):
        raise ArithmeticError("row bound violated")
    return dict(d=d, original=v, width=len(columns), q=q, stride=spec.stride,
                bits=spec.stride*(spec.length-1), products=total,
                fractional_hits=positive, max_row_tail=worst, tail_bound=bound,
                supported_loss=Fraction(sum(sq[e] for e in edges), len(edges)*S**2))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--cap", type=int, default=16)
    parser.add_argument("--q", type=int, default=1)
    parser.add_argument("--sparse", action="store_true")
    for key, value in compressed(**vars(parser.parse_args())).items():
        print(key, value)
