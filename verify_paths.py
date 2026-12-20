"""Exhaust the finite path table with independent integer lower bounds."""

from argparse import ArgumentParser
from math import comb

from causal import certificate, design, path_data, triangular
from first_saving import verify


def cut_floor(d, k):
    """Minimum missed count via DP over positive block sizes, for each cut count."""
    z = d+1
    cost = {0: 0}
    savings = comb(z, 2)
    for t in range(min(k, d)+1):
        cost = {n: min(value + comb(n-i, 2) for i, value in cost.items() if i < n)
                for n in range(t+1, z+1)}
        savings = min(savings, cost[z]//(k+1-t))
    return comb(z, 2) - savings


def check(all_scores=False):
    data = path_data()
    used = set()
    total = paths = tables = 0
    for d in range(1, 33):
        for k in range(1, d+1):
            total += 1
            lower = cut_floor(d, k)
            bound, base = design(d, 1, k, formula_only=True)
            if bound != lower or base.width < lower:
                raise ArithmeticError((d, k, bound, lower, base.width))
            if base.width > lower:
                witness = certificate(d, k, lower, data)
                if not witness:
                    raise ArithmeticError(f"no witness at {(d, k)}")
                used.add(f"{d},{k}")
                paths += len(witness)
            floor, plan = design(d, 1, k)
            if plan.width != floor or floor != lower:
                raise ArithmeticError(f"width mismatch at {(d, k)}")
            if all_scores:
                if not verify(triangular(d), 1, k, plan):
                    raise ArithmeticError(f"incorrect score at {(d, k)}")
                tables += 1
    if used != set(data):
        raise ArithmeticError("unmatched certificates")
    return total, len(used), paths, tables


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--all-scores", action="store_true",
                        help="evaluate all supported queries against all candidates")
    print("cases, supplied witnesses, paths, full score tables:",
          check(parser.parse_args().all_scores))
