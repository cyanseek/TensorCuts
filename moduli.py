"""Eligibility graphs with a prescribed repetition period."""
import argparse
import json


def palette(d):
    """Integer sizes. A full light slot contains one of every color."""
    if type(d) is not int or d < 2:
        raise ValueError("the period must be an integer at least two")
    radix = d+1
    leading = d*radix**(d-1)
    return [leading+radix**i for i in range(d)]


def instance(d, helpers=0, mode="complete"):
    """Two halves and one swap per color, with optional unit helpers."""
    colors = palette(d)
    if type(helpers) is not int or helpers < 0 or mode not in ("complete", "cycle", "private"):
        raise ValueError("invalid set of helpers")
    size = sum(colors)
    left, right = list(range(d)), list(range(d, 2*d))
    weights = [size]*(2*d-2)
    allowed = [left]*(d-1)+[right]*(d-1)
    for j, mass in enumerate(colors):
        weights.extend((mass, mass))
        allowed.extend((left[1:]+[right[j]], [0]+right[:j]+right[j+1:]))
    extra = list(range(2*d, 2*d+helpers))
    for i, v in enumerate(extra):
        weights.append(size)
        if mode == "complete":
            allowed.append(extra)
        elif mode == "cycle":
            allowed.append(sorted({v, extra[(i+1) % helpers]}))
        else:
            allowed.append([v])
    return dict(weights=weights, signals=2*d+helpers, allowed=allowed)


def minimum_helpers(d, alphabet):
    """Smallest r with d dividing alphabet**r, or None if impossible."""
    from math import gcd
    if type(d) is not int or d < 1 or type(alphabet) is not int or alphabet < 1:
        raise ValueError("positive integers required")
    r = 0
    while d != 1:
        divisor = gcd(d, alphabet)
        if divisor == 1:
            return None
        d //= divisor
        r += 1
    return r


def batch(d, copies):
    """Map each (input copy, action) to (output copy, signal).

    Copies may be permuted independently for each action. All occupied
    slots have exact capacity, including with multiple repetitions.
    """
    palette(d)
    if type(copies) is not int or copies < 1 or copies % d:
        raise ValueError("need a positive multiple of the period")
    out = {}
    for start in range(0, copies, d):
        for t in range(d):
            for side in range(2):
                for a in range(d-1):
                    out[start+t, side*(d-1)+a] = start+a+1, d*side+t
            for j in range(d):
                action = 2*(d-1)+2*j
                out[start+t, action] = start, d+j if t == 0 else t
                out[start+t, action+1] = start, 0 if t == j else d+t
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("period", type=int)
    ap.add_argument("--helpers", type=int, default=0)
    ap.add_argument("--mode", choices=["complete", "cycle", "private"], default="complete")
    args = ap.parse_args()
    print(json.dumps(instance(args.period, args.helpers, args.mode), indent=2))


if __name__ == "__main__":
    main()
