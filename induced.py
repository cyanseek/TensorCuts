"""An induced-matching bank for correlated queries on a discrete torus.

Run without flags for a 64 by 64 query set. Each color is a single
product. The checker enumerates all ordered pairs of same-color
edges, which lists all nonzero scores including the false positives.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product


def squared(x, y):
    return sum((a - b)**2 for a, b in zip(x, y))


def lift(x, y, sides):
    """Nearest representative of y to x, keeping an ordinary tie."""
    return tuple(b if 2 * abs(b - a) <= c else b + (c if a > b else -c)
                 for a, b, c in zip(x, y, sides))


def make_bank(bits, low, high):
    if not bits or min(bits) < 1 or low < 0 or low > high:
        raise ValueError("positive bit lengths and 0 <= low <= high required")
    sides = tuple(1 << b for b in bits)
    labels = list(product(*(range(c) for c in sides)))
    buckets = defaultdict(list)
    for i, x in enumerate(labels):
        for j, y in enumerate(labels):
            z = lift(x, y, sides)
            if low <= squared(x, z) <= high:
                buckets[tuple(a+b for a, b in zip(x, z))].append((i, j))
    edges = {}
    offset = 0
    for group in buckets.values():
        colors = []
        for i, j in group:
            for color, used in enumerate(colors):
                if all(squared(labels[i], labels[k]) > high-low for k in used):
                    break
            else:
                color = len(colors)
                colors.append([])
            colors[color].append(i)
            edges[i, j] = offset + color
        offset += len(colors)
    if not edges:
        raise ValueError("the shell is empty")
    return len(labels), edges


def score(edges, i, j, k, l):
    """Sum of C[i,l] D[j,k] over all colors, with no modular wrap."""
    return int((i, l) in edges and edges[i, l] == edges.get((k, j)))


def check(d, edges):
    if not edges or any(not (0 <= i < d and 0 <= j < d) for i, j in edges):
        raise ValueError("need a nonempty subset of the square")
    by_color = defaultdict(list)
    for edge, color in edges.items():
        by_color[color].append(edge)
    left = Counter(i for i, _ in edges)
    right = Counter(j for _, j in edges)
    degree = len(edges) // d
    if any(left[i] != degree or right[i] != degree for i in range(d)):
        raise ValueError("marginals must be uniform")
    hits = Counter()
    for matching in by_color.values():
        for (i, l), (k, j) in product(matching, repeat=2):
            hits[i, j] += 1
            if (i, j) in edges and (i, j) != (k, l):
                raise ArithmeticError("false positive on a supported query")
    if any(hits[e] != 1 for e in edges):
        raise ArithmeticError("a supported query lacks its unique hit")
    # Each unsupported row misses the target and has hits[i,j] false positives.
    bad = d*d - len(edges)
    false = hits.total() - len(edges)
    uniform_loss = Fraction(bad + false, d*d)
    return dict(d=d, supported=len(edges), degree=degree, colors=len(by_color),
                density=Fraction(degree, d), supported_loss=0,
                nonzero_scores=hits.total(), outside_false_positives=false,
                uniform_loss=uniform_loss, full_support_loss=uniform_loss/(d*d))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bits", nargs="+", type=int, default=[1]*6)
    parser.add_argument("--band", nargs=2, type=int, default=[4, 5])
    args = parser.parse_args()
    for key, val in check(*make_bank(args.bits, *args.band)).items():
        print(key, val)
