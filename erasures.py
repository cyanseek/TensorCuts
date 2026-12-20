"""Deterministic binary erasure completion, with exact integer probabilities.

Inputs contain '0', '1' or '*'. Visible bits each have probability 1/4
and '*' has probability 1/2, independently at each position. See ERASURES.md.
"""
import argparse
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json


def _check(x):
    if not x or any(c not in "01*" for c in x):
        raise ValueError("provide a nonempty word over 0, 1 and *")


def online(symbols, initial=1):
    """An iterator that consumes only the next available input."""
    if initial not in (0, 1):
        raise ValueError("initial flag must be a bit")
    prev = initial
    for c in symbols:
        if c not in ("0", "1", "*"):
            raise ValueError("expected 0, 1 or *")
        yield str(prev) if c == "*" else c
        prev = int(c == "*")


def preview(symbols):
    """One-symbol lookahead and one saved flag to close the cycle."""
    stream = iter(symbols)
    cur = next(stream, None)
    if cur is None:
        return
    first = int(cur == "*")
    for nxt in stream:
        if cur not in ("0", "1", "*"):
            raise ValueError("expected 0, 1 or *")
        yield str(int(nxt == "*")) if cur == "*" else cur
        cur = nxt
    if cur not in ("0", "1", "*"):
        raise ValueError("expected 0, 1 or *")
    yield str(first) if cur == "*" else cur


def output_load(y, delay):
    """Integer numerator of P(Y=y) over 4**len(y)."""
    if not y or any(c not in "01" for c in y):
        raise ValueError("nonempty binary output required")
    if delay == 1:
        return (1 << len(y)) + (-1)**y.count("0")
    if delay != 0:
        raise ValueError("delay must be 0 or 1")
    a, b = 0, 1
    for bit in y:
        a, b = a+b, 2*(a if bit == "0" else b)
    return a+b


def limits(n):
    if type(n) is not int or n <= 0:
        raise ValueError("positive block length required")
    size = 1 << n
    return dict(length=n, online_tv=F(1, 4), online_peak=F(2*size-1, size**2),
                preview_tv=F(1, 2*size), preview_peak=F(size+1, size**2))


def loads(n, rule):
    """Literal small-block check, enumerating every observable input."""
    if type(n) is not int or n <= 0:
        raise ValueError("positive block length required")
    result = [0]*(1 << n)
    for x in product("01*", repeat=n):
        y = "".join(rule("".join(x)))
        if len(y) != n or any(b not in "01" or a not in ("*", b) for a, b in zip(x, y)):
            raise ValueError("not a valid completion")
        result[int(y, 2)] += 1 << x.count("*")
    return result


def variation(counts):
    """Total variation from uniform, returned as an exact fraction."""
    k, total = len(counts), sum(counts)
    return F(sum(abs(k*c-total) for c in counts), 2*k*total)


def neighbors(x, read):
    """Fill each hole using whether its designated neighbor was erased."""
    _check(x)
    if len(read) != len(x) or any(type(j) is not int or not 0 <= j < len(x) for j in read):
        raise ValueError("one valid neighbor per position required")
    return "".join(str(int(x[j] == "*")) if c == "*" else c for c, j in zip(x, read))


def _graph(rows):
    n = len(rows)
    if n < 2:
        raise ValueError("the graph problem uses at least two vertices")
    graph = []
    for i, row in enumerate(rows):
        if any(type(j) is not int or j < 0 or j >= n or j == i for j in row):
            raise ValueError("expected a directed graph with no self-loops")
        graph.append(tuple(sorted(set(row))))
    return graph


def find_cycle(rows):
    """Find a neighbor per position attaining the unrestricted optimum.

    Exact exponential search for small directed graphs. For two and three
    positions this function still solves the cycle problem. The single-raw-
    neighbor hardness gap in the text is stated for n >= 4.
    """
    g = _graph(rows)
    n = len(g)

    @lru_cache(None)
    def visit(i, seen):
        if seen == (1 << n)-1:
            return () if 0 in g[i] else None
        for j in g[i]:
            if not seen >> j & 1:
                tail = visit(j, seen | (1 << j))
                if tail is not None:
                    return (j, *tail)
        return None

    rest = visit(0, 1)
    if rest is None:
        return None
    dest = [None]*n
    for u, v in zip((0, *rest), (*rest, 0)):
        dest[u] = v
    return dest


def parity_bias(rows, subset):
    """Absolute sign moment for XORs of the listed mask flags."""
    g = _graph(rows)
    s = frozenset(subset)
    if not s or not s <= set(range(len(g))):
        raise ValueError("need a nonempty subset")
    odd = set()
    for i in s:
        odd.symmetric_difference_update(g[i])
    return F(0) if odd-s else F(1, 1 << len(s))


def affine_witness(rows):
    """Return a biased proper subset, or None for an optimal dependency cycle."""
    g = _graph(rows)
    n = len(g)
    vertices = set(range(n))
    incoming = [[] for _ in g]
    for i, row in enumerate(g):
        for j in row:
            incoming[j].append(i)
    for j, pred in enumerate(incoming):
        if not len(pred) % 2:
            return sorted(vertices-{j})
    # Following one incoming edge must eventually close a cycle.
    path, pos, v = [], {}, 0
    while v not in pos:
        pos[v] = len(path)
        path.append(v)
        v = incoming[v][0]
    cycle = path[pos[v]:][::-1]
    # Shorten it along directed chords until induced.
    while True:
        pos = {v: i for i, v in enumerate(cycle)}
        chord = next(((i, pos[w]) for i, v in enumerate(cycle) for w in g[v]
                      if w in pos and w != cycle[(i+1) % len(cycle)]), None)
        if chord is None:
            break
        i, j = chord
        cycle = cycle[j:i+1] if j < i else cycle[j:] + cycle[:i+1]
    return sorted(vertices-set(cycle)) if len(cycle) < n else None


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("word", nargs="?", default="0*1**01*")
    ap.add_argument("--enumerate", action="store_true", help="check all 3^n inputs")
    args = ap.parse_args()
    _check(args.word)
    n = len(args.word)
    result = limits(n)
    for delay, (name, rule) in enumerate((("online", online), ("preview", preview))):
        y = "".join(rule(args.word))
        result[name] = y
        result[name+"_output_probability"] = F(output_load(y, delay), 4**n)
        if args.enumerate:
            actual = loads(n, rule)
            expected = [output_load(format(i, f"0{n}b"), delay) for i in range(1 << n)]
            if actual != expected or variation(actual) != result[name+"_tv"]:
                raise ArithmeticError("distribution check failed")
    if args.enumerate:
        result["checked_inputs_per_rule"] = 3**n
    print(json.dumps(result, indent=2, default=str))


if __name__ == "__main__":
    main()
