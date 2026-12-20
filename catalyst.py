"""Decide whether the normalized integral peak tends to one.

This is a finite, potentially exponential decision procedure. It never
forms a power graph. See DECISION.md for the proof and the scope.
"""
import argparse
from functools import lru_cache
import json
from pathlib import Path

from moduli import instance as family, minimum_helpers
from powers import Instance, read_instance
from replication import balance, threshold, verify as verify_counts


def graph(t):
    """Identify tight outputs with their matched unit inputs."""
    inv = {v: i for i, v in t.match.items()}
    return {i: tuple(inv[j] for j in t.allowed[i]) for i in t.tight}


def components(arcs):
    reach = {}
    for i in arcs:
        seen = {i}
        stack = [i]
        while stack:
            for j in arcs[stack.pop()]:
                if j not in seen:
                    seen.add(j)
                    stack.append(j)
        reach[i] = seen
    remaining = set(arcs)
    result = []
    while remaining:
        i = min(remaining)
        block = sorted(j for j in reach[i] if i in reach[j])
        result.append(block)
        remaining.difference_update(block)
    return result


def _contents(items, capacity, full):
    """Count vectors on a single signal, allowing repeated labels."""
    if not items:
        if not full or not capacity:
            yield ()
        return
    first, rest = items[0], items[1:]
    if full and not rest:
        if capacity % first == 0:
            yield (capacity//first,)
        return
    for x in range(capacity//first+1):
        for tail in _contents(rest, capacity-x*first, full):
            yield (x,)+tail


def columns_for(t):
    """A column is one chosen signal followed by its action multiplicities."""
    if not t.tight:
        raise ValueError("the empty tight set needs no repetition test")
    q = len(t.free)
    full = sum(t.weights[i] for i in t.other) == t.atom*q
    columns = []
    for j, v in enumerate(t.free):
        eligible = [a for a, row in enumerate(t.reduced) if v in row]
        items = [t.weights[t.other[a]] for a in eligible]
        for counts in _contents(items, t.atom, full):
            col = [0]*(q+len(t.other))
            col[j] = 1
            for a, n in zip(eligible, counts):
                col[q+a] = n
            columns.append(tuple(col))
    return columns, full


def fits(t, indices):
    """One-copy membership, using at most one of each requested action."""
    rows = dict(zip(t.other, t.reduced))
    items = sorted(indices, key=lambda i: (len(rows[i]), -t.weights[i], i))
    pos = {j: v for v, j in enumerate(t.free)}

    @lru_cache(maxsize=None)
    def search(a, room):
        if a == len(items):
            return True
        i = items[a]
        for j in rows[i]:
            v = pos[j]
            if room[v] >= t.weights[i]:
                smaller = room[:v]+(room[v]-t.weights[i],)+room[v+1:]
                if search(a+1, smaller):
                    return True
        return False

    return search(0, (t.atom,)*len(t.free))


def decide(t, proof=None):
    """Compute a certificate or check a supplied one for the numerical part."""
    result = dict(tight=list(t.tight), free_signals=list(t.free), residual=list(t.other))

    def finish(ok, reason):
        result.update(vanishes=ok, reason=reason)
        if not ok:
            result["gap_at_least"] = str(1/t.scale)
        return result

    if not t.tight:
        return finish(True, "strict expansion")
    if not t.other:
        return finish(True, "unit matching")
    arcs = graph(t)
    parts = components(arcs)
    sizes = [len(s) for s in parts]
    single = {s[0] for s in parts if len(s) == 1}
    slow = sorted(i for i in single if set(arcs[i]) <= single)
    sinks = sorted(i for i in single if len(arcs[i]) == 1)
    cols, full = columns_for(t)
    dim = len(t.free)+len(t.other)
    cert = balance(cols, dim) if proof is None else proof
    if not verify_counts(cols, dim, cert):
        raise ValueError("invalid count certificate")
    result.update(components=parts, sizes=sizes, singletons=sorted(single),
                  singleton_sinks=sinks, only_singleton_neighbors=slow,
                  full_volume=full, columns=len(cols), certificate=cert)
    if not cert["feasible"]:
        return finish(False, "no balanced repetition")
    period = cert["period"]
    prices = cert["price"][len(t.free):]
    critical = [i for i, c in zip(t.other, prices) if full or c < 0]
    result.update(period=period, critical=critical, free_copy_threshold=threshold(cert))
    bad = [i for i, d in enumerate(sizes) if minimum_helpers(period, d) is None]
    if bad:
        result["incompatible_components"] = bad
        return finish(False, "incompatible component size")
    if sinks:
        ok = fits(t, t.other)
        return finish(ok, "one copy fits" if ok else "fixed prefix cannot pack one copy")
    if single:
        if not fits(t, critical):
            return finish(False, "critical actions cannot stay at a singleton prefix")
        if slow:
            for i in t.other:
                if i not in critical and not fits(t, critical+[i]):
                    result["blocked_action"] = i
                    return finish(False, "one-step destinations lack room beside critical actions")
    return finish(True, "all finite conditions pass")


def verify(t, record):
    """Check all fields with no optimization of the configuration program."""
    if not isinstance(record, dict):
        return False
    if t.tight and t.other and record.get("certificate") is None:
        return False
    try:
        expected = decide(t, record.get("certificate"))
        return json.dumps(record, sort_keys=True) == json.dumps(expected, sort_keys=True)
    except (ValueError, KeyError, TypeError):
        return False


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    source = ap.add_mutually_exclusive_group(required=True)
    source.add_argument("file", nargs="?")
    source.add_argument("--family", type=int)
    ap.add_argument("--helpers", type=int, default=2)
    ap.add_argument("--mode", choices=["complete", "cycle", "private"], default="complete")
    output = ap.add_mutually_exclusive_group()
    output.add_argument("--proof", action="store_true", help="include integer certificate")
    output.add_argument("--check", type=Path, help="check JSON previously printed with --proof")
    args = ap.parse_args()
    t = (read_instance(args.file) if args.file is not None else
         Instance(**family(args.family, args.helpers, args.mode)))
    if args.check:
        import sys
        raw = sys.stdin.read() if str(args.check) == "-" else args.check.read_text(encoding="utf-8-sig")
        record = json.loads(raw)
        if not verify(t, record):
            raise SystemExit("invalid certificate or mismatched problem")
        print("verified")
        return
    result = decide(t)
    if not args.proof:
        result.pop("certificate", None)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
