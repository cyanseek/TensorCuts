"""A one-edge change with identical one- and two-step optimum.

Symbols H,A,L,b use outputs 0,1. Helper symbols u,v,C,D use outputs
with the same names. No power graph is built to encode one word.
"""
import argparse
from fractions import Fraction as F
import json
from math import prod

ACTIONS = "HALbuvCD"
SIGNALS = "01uvCD"


def allowed(fast):
    return dict(zip(ACTIONS, ("01", "01", "0", "1", "uD" if fast else "uv",
                              "vD", "CD", "CD")))


def masses(q):
    q = F(q)
    if not 0 < q <= F(1, 11):
        raise ValueError("q must be in (0, 1/11]")
    h = (1-3*q)/2
    return dict(zip(ACTIONS, (F(1), h, h, q, F(1), F(1), F(1), F(1))))


def instance(fast, q=F(1, 13)):
    from math import lcm
    m = masses(q)
    sizes = lcm(*(v.denominator for v in m.values()))
    edges = allowed(fast)
    return dict(weights=[int(sizes*m[i]) for i in ACTIONS], signals=len(SIGNALS),
                allowed=[[SIGNALS.index(j) for j in edges[i]] for i in ACTIONS])


def peak(n, fast, q=F(1, 13)):
    if type(n) is not int or n < 1:
        raise ValueError("positive length required")
    q = masses(q)["b"]
    return 1+q**(n if fast and n >= 3 else 1)


def _binary(word):
    """Balanced binary split. Divert the two mixed exceptional words."""
    n = len(word)
    if n == 1:
        return "1" if word in "Hb" else "0"
    r, s = n//2, n-n//2
    if word == "H"*r+"b"*s:
        return "0"*r+"1"*s
    if word == "b"*r+"H"*s:
        return "1"*r+"0"*s
    return _binary(word[:r])+_binary(word[r:])


def _pair(t, x):
    """A C,D pair of prefixes, excluding any extra incoming b."""
    if x == "H":
        return "C1" if t == "C" else "D0"
    return "C0" if x == "L" else "D1"


def _one_action(t, x):
    """Two helpers and one binary-output action."""
    if all(c in "uv" for c in t):
        if x == "b":
            # Each block with exactly one core letter gets one extra b.
            return ("D"+t[1] if t[0] == t[1] else t[0]+"D")+"1"
        return t+_binary(x)
    a = 0 if t[0] in "CD" else 1
    u, y = _pair(t[a], x)
    return t[:a]+u+t[a+1:]+y


def _one_helper(t, word):
    """One helper and two or more binary-output actions."""
    n = len(word)
    if t in "uv":
        if word == "b"*n:
            return "D"+"1"*n
        return t+_binary(word)
    s = n-1
    if word == "H"+"b"*s:
        return "C0"+"1"*s
    if t == "C" and word == "b"+"H"*s:
        return "D1"+"0"*s
    return _pair(t, word[0])+_binary(word[1:])


def encode(word, fast=True):
    """Return one eligible output of the simultaneous optimal policy."""
    if not word or any(x not in ACTIONS for x in word):
        raise ValueError("use a nonempty word over "+ACTIONS)
    loc = [i for i, x in enumerate(word) if x in "HALb"]
    aux = [i for i, x in enumerate(word) if x in "uvCD"]
    if not loc:
        return word
    x = "".join(word[i] for i in loc)
    if not fast or len(word) < 3 or not aux:
        places = loc
        code = _binary(x)
    elif len(loc) == 1:
        places = aux[:2]+loc
        code = _one_action(word[aux[0]]+word[aux[1]], x)
    else:
        places = aux[:1]+loc
        code = _one_helper(word[aux[0]], x)
    output = list(word)
    for i, c in zip(places, code):
        output[i] = c
    return "".join(output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--slow", action="store_true")
    parser.add_argument("--q", type=F, default=F(1, 13))
    args = parser.parse_args()
    fast = not args.slow
    output = encode(args.word, fast)
    law = masses(args.q)
    n = len(output)
    total = sum(law.values())**n
    p = peak(n, fast, args.q)
    print(json.dumps(dict(word=args.word, output=output, peak=str(p),
                          probability=str(prod(law[i] for i in args.word)/total),
                          worst_lift_three_agents=str((total/p)**2)), indent=2))


if __name__ == "__main__":
    main()
