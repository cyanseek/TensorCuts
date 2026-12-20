"""An exact policy for a continuum of masked coordination problems.

See MASKS.md. Every construction uses local blocks of size at most
three. No enumeration of the full path space is needed to run a policy.
"""
import argparse
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, prod
import json

ALLOWED = ((0, 1), (2, 3), (0, 2), (0, 3), (1, 2), (1, 3))
_SINGLE = (0, 2, 0, 3, 1, 3)

# Indexed by the base-6 input word, most significant digit first.
# Destinations are base-4 words with the same length.
_PAIR = (
     5,  6,  2,  3,  2,  1,  9, 11, 12, 12, 14, 15,  8, 10,  0,  0, 10,  3,
     1, 15,  0,  0, 13,  3,  8,  7,  4,  4, 10,  7, 13, 14,  4,  4, 13,  7,
)
_TRIPLE = (
     1,  3,  4, 19,  5,  5, 28, 14, 30, 31, 10, 15, 16, 27,  8,  8,  2, 25,
    13, 18, 12,  0, 30, 19, 20, 23, 20,  7, 25, 21, 13,  7, 22, 15, 29, 31,
    49, 54, 32, 35, 50, 39, 40, 43, 62, 60, 62, 41, 57, 58, 56, 59, 33, 33,
    45, 34, 34, 51, 33, 51, 52, 42, 38, 55, 38, 55, 61, 47, 52, 47, 38, 55,
    36, 35,  2,  0, 37, 37, 44, 10, 46, 44, 46, 11,  0, 42, 34, 32,  2,  9,
    33, 46, 34, 15, 45, 45,  9,  6,  8,  8, 41,  9, 12, 38,  6, 39, 45, 45,
     4,  6, 52, 48,  2, 53,  9, 58, 12, 59, 57, 11,  0, 11, 48, 56,  2, 57,
    12, 63, 48, 15, 61, 63,  8, 11, 56, 56, 53, 53, 61, 63,  6,  7, 61,  7,
    37, 22, 18, 16, 21, 17, 24, 26, 42, 47, 29, 31, 25, 27, 26, 32, 25, 41,
    44, 46, 32, 32, 17, 17, 36, 39, 36, 27, 41, 41, 21, 22, 36, 39, 29, 29,
    17, 23, 50, 51, 53, 19, 60, 59, 24, 56, 26, 29, 48, 18, 26, 51, 25, 51,
    16, 50, 48, 48, 30, 63, 24, 55, 56, 27, 57, 21, 53, 63, 20, 20, 30, 21,
)

# External copy index comes first. Write (copy, action) to
# (copy, vertex). A row corresponds to one of the six base actions.
_TWO = (
    ((0, 0), (0, 1)), ((0, 2), (0, 3)), ((1, 0), (1, 2)),
    ((1, 0), (1, 3)), ((1, 1), (1, 2)), ((1, 1), (1, 3)),
)
_THREE = (
    ((1, 0), (2, 0), (2, 1)), ((1, 2), (2, 2), (2, 3)),
    ((0, 0), (0, 2), (0, 2)), ((0, 0), (0, 3), (1, 3)),
    ((0, 1), (1, 1), (1, 1)), ((0, 1), (0, 3), (1, 3)),
)


def _digits(value, base, length):
    digits = []
    for _ in range(length):
        value, d = divmod(value, base)
        digits.append(d)
    if value:
        raise ValueError("word does not fit")
    return tuple(reversed(digits))


def _code(word, base):
    x = 0
    for i in word:
        x = base*x+i
    return x


def _base_dest(word):
    table = {1: _SINGLE, 2: _PAIR, 3: _TRIPLE}[len(word)]
    return _digits(table[_code(word, 6)], 4, len(word))


@lru_cache(None)
def _fibers(kind):
    groups = {}
    if kind > 0:
        rows = ((x, _base_dest(x)) for x in product(range(6), repeat=kind))
    else:
        table = _TWO if kind == -2 else _THREE
        rows = (((c, i), table[i][c]) for c in range(-kind) for i in range(6))
    for x, y in rows:
        groups.setdefault(y, []).append(x)
    return groups


def check_tables():
    """Verify masks and integer coefficients, without evaluating at sample weights."""
    for n in (2, 3):
        loads = [[0]*(n+1) for _ in range(4**n)]
        for word in product(range(6), repeat=n):
            y = _base_dest(word)
            if any(v not in ALLOWED[i] for i, v in zip(word, y)):
                raise ValueError("incompatible action")
            heavy = sum(i < 2 for i in word)
            small = sum(i in (2, 5) for i in word)
            for j in range(heavy+1):
                loads[_code(y, 4)][small+j] += comb(heavy, j)
        if any(row != [comb(n, j) for j in range(n+1)] for row in loads):
            raise ValueError("incorrect polynomial")
    for k, table in ((2, _TWO), (3, _THREE)):
        for i, row in enumerate(table):
            if len(row) != k or any(not 0 <= c < k or v not in ALLOWED[i] for c, v in row):
                raise ValueError("incompatible copy")
        groups = _fibers(-k)
        if len(groups) != 4*k:
            raise ValueError("missing slot")
        for fiber in groups.values():
            labels = [i for _, i in fiber]
            if len(labels) == 1 and labels[0] < 2:
                continue
            if len(labels) != 2 or min(labels) < 2:
                raise ValueError("wrong light count")
            if k == 2 and sum(i in (2, 5) for i in labels) != 1:
                raise ValueError("expected complementary pair")
    return True


class Policy:
    """Each base symbol has label 0..5 and each extra symbol starts at 6.

    Corresponding signal letters are 0..3 and 4..d+3. A broadcast word
    selects a fiber. Given that word the agents sample independently.
    """
    def __init__(self, extra, a=F(1, 3), layout="complete"):
        if type(extra) is not int or extra < 0:
            raise ValueError("extra must be a nonnegative integer")
        a = F(a)
        if not 0 < a <= F(1, 2):
            raise ValueError("require 0 < a <= 1/2")
        if layout not in ("complete", "cross", "split"):
            raise ValueError("unknown mask")
        if layout != "complete" and extra != 6:
            raise ValueError("the matched layouts use six extra actions")
        self.layout = layout
        self.d = extra
        self.a = a
        one, small = a.denominator, a.numerator
        self.w = (one, one, small, one-small, one-small, small)
        self.unit = one

    def _check(self, word, base):
        if not word or any(type(x) is not int or not 0 <= x < base+self.d for x in word):
            raise ValueError("bad or empty word")

    def allowed(self, i):
        """All signal letters compatible with one action."""
        self._check((i,), 6)
        if i < 6:
            return ALLOWED[i]
        j = i-6
        if self.layout == "cross":
            return (4+j, 4+(j ^ 1), 4+(j+2) % 6)
        if self.layout == "split":
            start = 4+3*(j//3)
            return tuple(range(start, start+3))
        return tuple(range(4, 4+self.d))

    def peak(self, n):
        """Optimal maximum load after dividing by the whole-word mean."""
        if type(n) is not int or n < 1:
            raise ValueError("positive length required")
        if n == 1 or self.d == 1:
            return 1+self.a
        if self.layout != "split" and not self.d % 2:
            return F(1)
        return 1+min(self.a, 1-2*self.a)

    def guarantee(self, n, agents):
        if type(agents) is not int or agents < 2:
            raise ValueError("need at least two agents")
        return ((4+self.d)**n/self.peak(n))**(agents-1)

    def _plans(self, word, base):
        self._check(word, base)
        core = [i for i, x in enumerate(word) if x < base]
        if len(core) == 1 and len(word) > 1 and self.d >= 2:
            j = 0 if core[0] != 0 else 1
            c = word[j]-base
            if self.layout == "split" or (self.d % 2 and c >= self.d-3):
                if self.a <= F(1, 3):
                    yield 1, tuple(core), 0
                else:
                    start = 3*(c//3) if self.layout == "split" else self.d-3
                    yield -3, (j, core[0]), start
            else:
                yield -2, (j, core[0]), c//2*2
            return
        start = 0
        if len(core) % 2:
            start = min(len(core), 3)
            yield start, tuple(core[:start]), 0
        for j in range(start, len(core), 2):
            yield 2, tuple(core[j:j+2]), 0

    def encode(self, word):
        signal = [i-2 for i in word]
        for kind, inds, start in self._plans(word, 6):
            if kind > 0:
                for i, v in zip(inds, _base_dest(tuple(word[i] for i in inds))):
                    signal[i] = v
            else:
                i, j = inds
                table = _TWO if kind == -2 else _THREE
                c, v = table[word[j]][word[i]-6-start]
                signal[i], signal[j] = 4+start+c, v
        return tuple(signal)

    def _groups(self, signal):
        for kind, inds, start in self._plans(signal, 4):
            if kind > 0:
                key = tuple(signal[i] for i in inds)
                group = [(x, prod(self.w[s] for s in x)) for x in _fibers(kind)[key]]
            else:
                i, j = inds
                key = (signal[i]-4-start, signal[j])
                group = [((6+start+c, s), self.unit*self.w[s]) for c, s in _fibers(kind)[key]]
            yield inds, group

    def load(self, signal):
        """Signal mass divided by the uniform signal mass."""
        result = F(1)
        for inds, group in self._groups(signal):
            result *= F(sum(w for _, w in group), self.unit**len(inds))
        return result

    def probability(self, word):
        self._check(word, 6)
        return prod(F(self.w[i] if i < 6 else self.unit, self.unit*(self.d+4)) for i in word)

    def draw(self, signal, randbelow):
        """Use an independent uniform-integer sampler for every call."""
        word = [v+2 for v in signal]
        for inds, group in self._groups(signal):
            total = sum(w for _, w in group)
            u = randbelow(total)
            if type(u) is not int or not 0 <= u < total:
                raise ValueError("out-of-range random integer")
            for x, w in group:
                if u < w:
                    for i, t in zip(inds, x):
                        word[i] = t
                    break
                u -= w
        return tuple(word)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--extra", type=int, default=3)
    ap.add_argument("--layout", choices=("complete", "cross", "split"), default="complete")
    ap.add_argument("--a", type=F, default=F(1, 3))
    ap.add_argument("--length", type=int, default=2)
    ap.add_argument("--agents", type=int, default=3)
    ap.add_argument("--word", nargs="+", type=int)
    args = ap.parse_args()
    policy = Policy(args.extra, args.a, args.layout)
    n = args.length
    peak = policy.peak(n)
    result = dict(layout=policy.layout, length=n, verified_blocks=check_tables(), peak_over_mean=str(peak),
                  peak_probability=str(peak/(4+args.extra)**n),
                  optimal_min_lift=str(policy.guarantee(n, args.agents)))
    if args.word:
        if len(args.word) != n:
            ap.error("word must have length --length")
        y = policy.encode(args.word)
        mass = policy.load(y)/(4+args.extra)**n
        result.update(signal=y, signal_probability=str(mass),
                      conditional_action_probability=str(policy.probability(args.word)/mass))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
