"""Compile a finite-state path law to a shared signal without listing the paths.

Each row is a sequence of (positive integer weight, next state) pairs.
The row sums must coincide. An action is its zero-based position in a row.
Use a uniform integer ticket in [0, total) for signal(), and independent
uniform tickets in [0, load(signal)) for draw(). See BLOCKS.md.
"""
import argparse
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import groupby
import json
from math import gcd


def _int(x, minimum=0):
    if type(x) is not int or x < minimum:
        raise ValueError(f"expected integer >= {minimum}")
    return x


def _index(i, size):
    if _int(i) >= size:
        raise ValueError(f"index must be less than {size}")
    return i


def ceildiv(x, y):
    return -(-x // y)


class Paths:
    """Suffix multiplicity tables, with exact rank and unrank within each mass."""

    def __init__(self, rows, length, start=0):
        self.rows = tuple(tuple((w, t) for w, t in row) for row in rows)
        self.length = _int(length)
        self.start = _index(start, len(self.rows))
        self.denominator = sum(_int(w, 1) for w, _ in self.rows[start])
        if not self.denominator:
            raise ValueError("empty row")
        for row in self.rows:
            if sum(_int(w, 1) for w, _ in row) != self.denominator:
                raise ValueError("all rows must have a common total")
            for _, target in row:
                _index(target, len(self.rows))
        self.total = self.denominator**length
        self.suffix = [tuple({1: 1} for _ in self.rows)]
        for _ in range(length):
            prev = self.suffix[-1]
            layer = []
            for row in self.rows:
                dist = Counter()
                for w, t in row:
                    for v, count in prev[t].items():
                        dist[w*v] += count
                layer.append(dict(dist))
            self.suffix.append(tuple(layer))
        self.histogram = self.suffix[length][start]

    @classmethod
    def iid(cls, weights, length):
        return cls([[(w, 0) for w in weights]], length)

    def _count(self, remaining, target, weight, edge):
        q, r = divmod(weight, edge)
        return 0 if r else self.suffix[remaining][target].get(q, 0)

    def unrank(self, weight, rank):
        """The zero-based rank is among paths of this exact integer weight."""
        _index(rank, self.histogram.get(_int(weight, 1), 0))
        state, word = self.start, []
        for left in reversed(range(self.length)):
            for choice, (edge, target) in enumerate(self.rows[state]):
                count = self._count(left, target, weight, edge)
                if rank < count:
                    word.append(choice)
                    weight //= edge
                    state = target
                    break
                rank -= count
            else:
                raise AssertionError("suffix table mismatch")
        return tuple(word)

    def rank(self, word):
        if len(word) != self.length:
            raise ValueError("wrong word length")
        state, weight = self.start, 1
        for choice in word:
            row = self.rows[state]
            edge, state = row[_index(choice, len(row))]
            weight *= edge
        state, left_weight, index = self.start, weight, 0
        for left, choice in zip(reversed(range(self.length)), word):
            row = self.rows[state]
            for edge, target in row[:choice]:
                index += self._count(left, target, left_weight, edge)
            edge, state = row[choice]
            left_weight //= edge
        return weight, index


@dataclass(frozen=True)
class Band:
    first: int
    stop: int
    load: int

    @property
    def size(self):
        return self.stop - self.first


@dataclass(frozen=True)
class Slice:
    """Consecutive ranks of one weight allocated to consecutive signals."""
    first: int
    stop: int
    each: int
    offset: int


def _batch(bands, weight, count):
    """Merge future starts (load + k*weight, signal) without expanding them."""
    # First consume complete quotient levels. Each active signal contributes
    # one start per level, ordered inside it by residue and then signal ID.
    ordered = sorted(bands, key=lambda b: b.load // weight)
    remaining, active, level = count, 0, 0
    for q, group in groupby(ordered, key=lambda b: b.load // weight):
        cost = (q-level) * active
        if cost > remaining:
            break
        remaining -= cost
        level = q
        active += sum(b.size for b in group)
    whole, last = divmod(remaining, active)
    level += whole
    extras = {}
    eligible = [b for b in bands if b.load // weight <= level]
    for b in sorted(eligible, key=lambda b: (b.load % weight, b.first)):
        if not last:
            break
        extras[b.first] = min(last, b.size)
        last -= extras[b.first]

    # Equal-weight jobs may be named in recipient order. Only one band
    # can be split by the partially consumed level.
    new, slices, offset = [], [], 0
    for b in bands:
        base = max(0, level - b.load // weight)
        cut = b.first + extras.get(b.first, 0)
        for lo, hi, each in ((b.first, cut, base+1), (cut, b.stop, base)):
            if lo == hi:
                continue
            new.append(Band(lo, hi, b.load + weight*each))
            if each:
                slices.append(Slice(lo, hi, each, offset))
                offset += each * (hi-lo)
    if last or offset != count or len(new) > len(bands)+1:
        raise AssertionError("batch conservation failed")
    return new, tuple(slices)


def compile_histogram(histogram, signals):
    """One stage per distinct job weight, even for huge multiplicities."""
    _int(signals, 1)
    if not histogram:
        raise ValueError("empty histogram")
    for w, m in histogram.items():
        _int(w, 1)
        _int(m, 1)
    bands = [Band(0, signals, 0)]
    batches = {}
    lower = seen = prefix = divisor = 0
    for w, m in sorted(histogram.items(), reverse=True):
        seen += m
        prefix += w*m
        divisor = gcd(divisor, w)
        lower = max(lower, w*ceildiv(seen, signals),
                    divisor*ceildiv(prefix, signals*divisor))
        bands, batches[w] = _batch(bands, w, m)
    # Each bin of weight L contains at most floor(L/v) whole units of
    # size v even if every job is rounded down separately.
    for v in histogram:
        units = sum((w//v)*m for w, m in histogram.items())
        lower = max(lower, v*ceildiv(units, signals))
    return tuple(bands), batches, lower


class Plan:
    """An exact sampler for a feasible grouping, with bounds on optimality."""

    def __init__(self, paths, signals):
        self.paths = paths
        self.signals = signals
        hist = paths.histogram
        self.bands, self.batches, self.lower = compile_histogram(hist, signals)
        self.upper = max(b.load for b in self.bands)
        self.heaviest = max(hist)
        self.baseline = max(F(self.heaviest), F(paths.total, signals))
        self.collision_ratio = F(sum(w*w*m for w, m in hist.items()),
                                 self.heaviest * paths.total)
        self.next_weight = 0
        seen = 0
        for w in self.batches:
            seen += hist[w]
            if seen > signals:
                self.next_weight = w
                break
        if (sum(b.size*b.load for b in self.bands) != paths.total
                or self.lower > self.upper):
            raise AssertionError("inconsistent mass or certificate")

    def load(self, signal):
        _index(signal, self.signals)
        return next(b.load for b in self.bands if signal < b.stop)

    def signal(self, ticket):
        """Select a shared signal. Uniform tickets give its designed law."""
        _index(ticket, self.paths.total)
        for b in self.bands:
            mass = b.size*b.load
            if ticket < mass:
                return b.first + ticket//b.load
            ticket -= mass
        raise AssertionError("signal interval mismatch")

    def encode(self, word):
        """Find the group of a specific valid word."""
        weight, rank = self.paths.rank(word)
        for s in self.batches[weight]:
            if rank < s.offset + (s.stop-s.first)*s.each:
                return s.first + (rank-s.offset)//s.each
        raise AssertionError("rank interval mismatch")

    def draw(self, signal, ticket):
        """Conditional sampler. Agents use independent uniform tickets."""
        _index(ticket, self.load(signal))
        for w, slices in self.batches.items():
            for s in slices:
                if s.first <= signal < s.stop:
                    if ticket < s.each*w:
                        rank = s.offset + (signal-s.first)*s.each + ticket//w
                        return self.paths.unrank(w, rank)
                    ticket -= s.each*w
                    break
        raise AssertionError("ticket interval mismatch")

    def report(self, agents):
        q = _int(agents, 2)-1
        total = self.paths.total
        return dict(words=sum(self.paths.histogram.values()),
                    signals=self.signals, classes=len(self.batches),
                    bands=len(self.bands), slices=sum(map(len, self.batches.values())),
                    total_weight=total, largest_word_weight=self.heaviest,
                    next_weight=self.next_weight, lower_weight=self.lower,
                    achieved_weight=self.upper, optimal=self.lower == self.upper,
                    excess_over_baseline=self.upper/self.baseline-1,
                    collision_ratio=self.collision_ratio,
                    achieved_lift=F(total, self.upper)**q,
                    optimum_lift_upper_bound=F(total, self.lower)**q)


def verify_plan(plan):
    """Check the compressed trace without invoking the scheduling algorithm.

    Recompute path multiplicities forwards. Then verify rank intervals,
    the exact LPT order of selected versus unselected starts, final masses,
    and an integer witness for the lower bound. Raise on any discrepancy.
    """
    source = plan.paths
    dist = {(source.start, 1): 1}
    for _ in range(source.length):
        nxt = Counter()
        for (state, value), count in dist.items():
            for edge, target in source.rows[state]:
                nxt[target, value*edge] += count
        dist = nxt
    hist = Counter()
    for (_, w), count in dist.items():
        hist[w] += count
    if (hist != source.histogram or list(plan.batches) != sorted(hist, reverse=True)
            or sum(w*c for w, c in hist.items()) != source.total):
        raise ValueError("incorrect word multiplicities")

    r = _int(plan.signals, 1)
    bands = plan.bands
    edges = {0: 0}
    right = 0
    for j, b in enumerate(bands):
        if _int(b.first) != right or _int(b.stop) <= right:
            raise ValueError("bands do not partition the signals")
        right = b.stop
        edges[right] = j+1
    if right != r or len(bands) > len(hist)+1:
        raise ValueError("unexpected band count or coverage")

    loads = [0]*len(bands)
    units, divisor = set(hist), 0
    for w, slices in plan.batches.items():
        take = [0]*len(bands)
        offset = end = 0
        for s in slices:
            if (_int(s.first) < end or s.first not in edges or s.stop not in edges
                    or _int(s.stop) <= s.first or _int(s.offset) != offset):
                raise ValueError("bad rank or signal interval")
            for j in range(edges[s.first], edges[s.stop]):
                take[j] = _int(s.each, 1)
            offset += (s.stop-s.first)*s.each
            end = s.stop
        if offset != hist[w]:
            raise ValueError("missing or repeated words")
        last = max((x + w*(m-1), b.stop-1)
                   for b, x, m in zip(bands, loads, take) if m)
        loads = [x+w*m for x, m in zip(loads, take)]
        first_unused = min((x, b.first) for b, x in zip(bands, loads))
        if last >= first_unused:
            raise ValueError("a skipped start precedes a selected start")
        divisor = gcd(divisor, w)
        units.add(divisor)
    if loads != [_int(b.load) for b in bands] or max(loads) != plan.upper:
        raise ValueError("final load mismatch")
    below = _int(plan.lower, 1)-1
    if not any(sum((w//v)*m for w, m in hist.items()) > r*(below//v) for v in units):
        raise ValueError("missing lower-bound witness")
    return True


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    model = parser.add_mutually_exclusive_group(required=True)
    model.add_argument("--iid", type=int, nargs="+", metavar="WEIGHT")
    model.add_argument("--source", help="JSON with rows and optional start")
    parser.add_argument("--length", type=int, required=True)
    parser.add_argument("--signals", type=int, required=True)
    parser.add_argument("--agents", type=int, default=3)
    args = parser.parse_args()
    if args.iid is not None:
        paths = Paths.iid(args.iid, args.length)
    else:
        with open(args.source, encoding="utf-8") as stream:
            source = json.load(stream)
        paths = Paths(source["rows"], args.length, source.get("start", 0))
    plan = Plan(paths, args.signals)
    checked = verify_plan(plan)
    print(json.dumps(dict(plan.report(args.agents), trace_checked=checked),
                     default=str, indent=2))
