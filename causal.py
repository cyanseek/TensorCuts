"""Exact crossed-bank designs for triangular masks and general bit lower bounds."""

from argparse import ArgumentParser
import json
from pathlib import Path
from itertools import combinations
from math import comb

from first_saving import assemble, verify


def triangular(d):
    if type(d) is not int or d < 1:
        raise ValueError("length must be a positive integer")
    return ["0"*i + "1"*(d-i) for i in range(d)]


def lower_details(d, b, q):
    """Return (width floor, cuts, missed, bits per saved rank).

    The return is a rigorous lower bound. Its attainability is checked
    separately by constructing actual factor lists.
    """
    if any(type(x) is not int for x in (d, b, q)) or min(d, q) < 1 or b < 0:
        raise ValueError("expect positive d,q and nonnegative b")
    n = comb(d+1, 2)
    if not b:
        return n, 0, n, q
    best = (0, 0, 0, 0)
    for t in range(min(d, (q+b-1)//b)+1):
        a = q + b - b*t
        m, k = divmod(d+1, t+1)
        missed = (t+1)*comb(m, 2) + k*m
        lower = n - b*missed//a
        if lower > best[0]:
            best = lower, t, missed, a
    return best


def _chain(nodes):
    return [(a, b-1) for a, b in zip(nodes, nodes[1:])]


def middle_pairs(d):
    """Match intervals not crossing the center to distinct crossing intervals."""
    n = (d+1)//2
    m = d+1-n
    for a, c in combinations(range(m), 2):
        yield _chain([a, c, m+n-1-a])
    for a, c in combinations(range(n), 2):
        yield _chain([n-1-c, m+a, m+c])


def alternating(d, r):
    """Paths of 2r+1 intervals through r+1 blocks, possibly with padding."""
    m, u = divmod(d+1, r+1)
    extra = u == 1
    for a, c in combinations(range(m), 2):
        nodes = [t*m+x for t in range(r+1) for x in (a, c)]
        if extra and c == a+1 and c % (r+1) != 0 and c < m//(r+1)*(r+1):
            # In the last block replace this internal edge to free it
            # for a path entering along the horizontal edges.
            nodes[-1] = (r+1)*m
        yield _chain(nodes)
    if extra:
        for a in range(0, m-r, r+1):
            nodes = [t*m+a for t in range(r)]
            nodes.extend(r*m+a+j for j in range(r+1))
            nodes.append((r+1)*m)
            yield _chain(nodes)


def staggered(d, r):
    """Construct 2r+1-edge paths in all balanced block partitions.

    The last u blocks have M+1 vertices. In each such block replace
    the old unit edges with edges to the new vertex. This frees all
    M unit steps and every transition dropping the residue by one.
    """
    s = r + 1
    m, u = divmod(d+1, s)
    small = s-u

    def vertex(j, x):
        return j*m + max(0, j-small) + x

    for x, y in combinations(range(m), 2):
        nodes = []
        for j in range(s):
            end = m if j >= small and y == x+1 else y
            nodes.extend((vertex(j, x), vertex(j, end)))
        yield _chain(nodes)

    full, tail = divmod(m, s)
    for chunk in range(full+1):
        start = chunk*s
        width = s if chunk < full else tail
        count = max(0, width+u-s)
        for i in range(count):
            x = start+i
            nodes = [vertex(j, x) for j in range(small)]
            for j in range(u):
                steps = width if j == i else int(j >= count)
                nodes.extend(vertex(small+j, x+h) for h in range(steps+1))
                x += steps-1
            yield _chain(nodes)


def certificate(d, ratio, bound, data):
    """Check increasing paths for one case independently of the search."""
    nodes = data.get(f"{d},{ratio}")
    if nodes is None:
        return []
    if type(nodes) is not list or len(nodes) != comb(d+1, 2)-bound:
        raise ValueError("incorrect number of paths")
    used = set()
    for path in nodes:
        if (type(path) is not list or len(path) != ratio+2
                or any(type(x) is not int or not 0 <= x <= d for x in path)):
            raise ValueError("bad path length or endpoint")
        for x, y in zip(path, path[1:]):
            if x >= y or (x, y) in used:
                raise ValueError("non-increasing path or shared edge")
            used.add((x, y))
    return [_chain(path) for path in nodes]


def path_data():
    return json.loads(Path(__file__).with_name("paths.json").read_text(encoding="ascii"))


def design(d, b, q, *, formula_only=False):
    """Return the lower bound and a witness. No optimality claim if they differ."""
    bound = max(lower_details(d, b, q)[0], (d+1)**2//4)
    mask = triangular(d)
    singletons = comb(d+1, 2)
    candidates = []
    if b >= q:
        candidates.append(("middle pairs", list(middle_pairs(d))))
    elif b and b*(d-1) >= q:
        span = (q + b - 1)//b
        r = (span+1)//2
        candidates.append(("alternating", list(alternating(d, r))))
        if (d+1) % (r+1) > 1:
            candidates.append(("staggered", list(staggered(d, r))))
        candidates.append(("consecutive", [_chain(list(range(span+2)))]))
    name, chosen = max(candidates, key=lambda x: len(x[1]), default=("direct", []))
    if (not formula_only and b and q % b == 0 and d <= 32
            and singletons-len(chosen) > bound):
        chosen = certificate(d, q//b, bound, path_data())
        if not chosen:
            raise ValueError("missing finite path certificate")
        name = "certified paths"
    plan = assemble(mask, b, [(c, b) for c in chosen], name)
    if not bound <= plan.width <= singletons:
        raise ArithmeticError("inconsistent width bounds")
    if plan.width == singletons:
        # Required by the first-saving verifier for the direct design.
        plan.levels = {(i, j): i for i in range(d) for j in range(i, d)}
    return bound, plan


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--d", type=int, default=15)
    parser.add_argument("--b", type=int, default=1)
    parser.add_argument("--q", type=int, default=2)
    parser.add_argument("--formula-only", action="store_true",
                        help="omit the optional precomputed path certificates")
    a = parser.parse_args()
    try:
        bound, plan = design(a.d, a.b, a.q, formula_only=a.formula_only)
    except ValueError as exc:
        parser.error(str(exc))
    if not verify(triangular(a.d), a.b, a.q, plan):
        raise ArithmeticError("full-score verification failed")
    print("supported queries:", comb(a.d+1, 2))
    print("lower bound:", bound)
    print("verified construction:", plan.width, plan.reason)
    print("unresolved width gap:", plan.width-bound)


if __name__ == "__main__":
    main()
