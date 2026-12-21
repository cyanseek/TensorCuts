"""Re-cross internal edges in a three-field equality network.

The integer exponent certificate and the binary factor example are
separate checks. Neither requires a numerical optimizer.
"""
from collections import Counter, defaultdict
from itertools import product
from typing import NamedTuple


class Edge(NamedTuple):
    # A port records its vertex and its local argument number.
    u: tuple
    v: tuple
    w: int


class Fork(NamedTuple):
    i: int
    j: int
    x: int
    y: int
    same: object
    opposite: object


class Leaf(NamedTuple):
    mask: int
    edges: tuple
    roles: tuple


SEED = tuple(Edge((i, 0), (i+1, 0), 10000) for i in (0, 2, 4))
LIMITS = {42: 25999, 26: 17049, 38: 13999}
NAMES = {42: "+++", 26: "++-", 38: "+-+"}

PLAN = Fork(0, 1, 19578, 4089,
            Fork(2, 5, 25999, 17049, 682, 410),
            Fork(2, 5, 13999, 6122, 678,
                 Fork(0, 5, 8550, 12770,
                      Fork(3, 8, 4410, 15999, 6490, 4714),
                      Fork(8, 10, 3220, 9910, 10858, 8870))))


def color(mask, v):
    return (mask >> v) & 1


def boundary(mask, edges):
    return tuple(i for i, (u, v, _) in enumerate(edges)
                 if color(mask, u[0]) != color(mask, v[0]))


def inspect_ports(edges, n):
    seen = Counter(t for edge in edges for t in edge[:2])
    want = Counter((v, h) for v in range(n) for h in range(1 if v < 6 else 3))
    if seen != want or any(w <= 0 for _, _, w in edges):
        raise ValueError("bad ports or edge weights")


def replace(edges, n, i, j, flip, z):
    (a, b, p), (c, d, q) = edges[i], edges[j]
    if flip:
        c, d = d, c
    out = list(edges)
    out[i] = Edge(a, (n, 0), p)
    out[j] = Edge(c, (n, 1), q)
    out += [Edge(b, (n+1, 0), p), Edge(d, (n+1, 1), q),
            Edge((n, 2), (n+1, 2), z)]
    return tuple(out)


def check(plan=PLAN, limits=None, *, seed=SEED):
    """Return all strictly positive squared slacks and the certified leaves."""
    if limits is None:
        limits = LIMITS
    slacks, leaves = [], []

    def visit(p, edges, roles):
        n = 6 + len(roles)
        inspect_ports(edges, n)
        if type(p) is int:
            if not (0 <= p < 2**n and p % 64 in NAMES and p % 64 in limits):
                raise ValueError("bad terminal split")
            weight = sum(edges[i].w for i in boundary(p, edges))
            if weight > limits[p % 64]:
                raise ValueError("leaf exceeds its cap")
            leaves.append(Leaf(p, edges, roles))
            return
        if not isinstance(p, Fork) or any(type(a) is not int for a in p[:4]):
            raise ValueError("bad fork")
        i, j, x, y = p[:4]
        if not (0 <= i < len(edges) and 0 <= j < len(edges) and i != j):
            raise ValueError("bad wire indices")
        delta = x*x + y*y - 2*(edges[i].w**2 + edges[j].w**2)
        if min(x, y, delta) <= 0:
            raise ValueError("need two positive outputs with strict slack")
        slacks.append(delta)
        visit(p.same, replace(edges, n, i, j, False, x), roles + (0, 1))
        visit(p.opposite, replace(edges, n, i, j, True, y), roles + (2, 3))

    visit(plan, seed, ())
    return tuple(slacks), tuple(leaves)


# These local integer tables operate on three bits (i,j,h). The h=1
# channels add and subtract the same constant, keeping both channels live.
def vertex(role, i, j, h):
    if h == 1:
        return -1 if role == 2 else 1
    return j-i if role < 2 else int(i == j)


def binary_cross(a, b, c, d):
    return sum(vertex(0, a, c, h)*vertex(1, b, d, h)
               + vertex(2, a, d, h)*vertex(3, b, c, h) for h in (0, 1))


def side_table(leaf, bit):
    """Sum only the internal variables on this side, keeping the cut open."""
    m, edges, roles = leaf
    indices = [v for v in range(6+len(roles)) if color(m, v) == bit]
    exposed = boundary(m, edges)
    ports = {p: i for i, e in enumerate(edges) for p in e[:2] if p[0] in indices}
    incident = sorted(set(ports.values()))
    table = defaultdict(int)
    for values in product(range(2), repeat=len(incident)):
        data = dict(zip(incident, values))
        value = 1
        for v in indices:
            if v >= 6:
                value *= vertex(roles[v-6], *(data[ports[v, j]] for j in range(3)))
        terminal = tuple(data[ports[v, 0]] for v in indices if v < 6)
        label = tuple(data[i] for i in exposed)
        table[label, terminal] += value
    # A cut edge may touch a terminal directly. Incompatible values
    # of that terminal and the exposed label have coefficient zero.
    return dict(table)


def products(leaf):
    left, right = side_table(leaf, 0), side_table(leaf, 1)
    n = len(boundary(leaf.mask, leaf.edges))
    for label in product(range(2), repeat=n):
        yield (leaf.mask % 64,
               {z: left.get((label, z), 0) for z in product(range(2), repeat=3)},
               {z: right.get((label, z), 0) for z in product(range(2), repeat=3)})


def score(term, z):
    m, left, right = term
    return (left[tuple(z[i] for i in range(6) if not color(m, i))] *
            right[tuple(z[i] for i in range(6) if color(m, i))])


def demo():
    slacks, leaves = check()
    print("squared slacks:", slacks)
    terms = []
    for leaf in leaves:
        cut = boundary(leaf.mask, leaf.edges)
        cost = sum(leaf.edges[i].w for i in cut)
        print(NAMES[leaf.mask % 64], leaf.mask, cut, cost)
        terms.extend(products(leaf))
    print("binary products:", {NAMES[k]: n for k, n in Counter(t[0] for t in terms).items()})
    for z in product(range(2), repeat=6):
        val = sum(score(t, z) for t in terms)
        if val != int(z[::2] == z[1::2]):
            raise ArithmeticError("binary reconstruction failed")
    print("verified all 64 binary entries")


if __name__ == "__main__":
    demo()
