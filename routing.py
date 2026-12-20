"""Certify and execute optimal bit layouts for a fixed list of word operations.

Only downward bit transports are metered. See ROUTING.md for the circuit
model, the threshold dual and a closed form for high-word compression.
"""
import argparse
from collections import deque
import json
from pathlib import Path


def natural(x, limit=None):
    if type(x) is not int or x < 0 or (limit is not None and x > limit):
        raise ValueError("integer outside allowed range")
    return x


def positions(masks):
    return [(idx, p) for idx, mask in enumerate(masks)
            for p in range(mask.bit_length()) if mask >> p & 1]


def operation(bits, spec):
    """Source to destination map. An integer is a logical right shift."""
    if type(spec) is int:
        d = natural(spec, bits)
        return [p-d if p >= d else None for p in range(bits)]
    if type(spec) is not list or len(spec) != bits:
        raise ValueError("a bit map needs one entry per source position")
    used = [natural(q, bits-1) for q in spec if q is not None]
    if len(used) != len(set(used)):
        raise ValueError("duplicate destination in a bit map")
    return spec[:]


class Layout:
    def __init__(self, bits, wanted, writable, gates=(), side_bits=0):
        self.b = natural(bits)
        if not self.b:
            raise ValueError("word width must be positive")
        self.wanted = [natural(w, (1 << bits)-1) for w in wanted]
        self.writable = [natural(w, (1 << bits)-1) for w in writable]
        self.gates = [operation(bits, g) for g in gates]
        self.k = natural(side_bits)
        self.inputs, self.outputs = positions(self.wanted), positions(self.writable)
        self.u, self.c = len(self.inputs), len(self.outputs)

    def cost(self, heights):
        """Direct certificate check, independent of the optimization."""
        if type(heights) is not list or len(heights) != len(self.gates)+1:
            raise ValueError("need one threshold at each time")
        for h in heights:
            natural(h, self.b)
        value = sum(p < heights[0] for _, p in self.inputs)
        for i, j, g in zip(heights, heights[1:], self.gates):
            if j > i:
                raise ValueError("thresholds may only decrease")
            value += sum(q is not None and q < j for q in g[i:])
        return value + sum(p >= heights[-1] for _, p in self.outputs)

    def _counts(self):
        """Input counts below and output counts at or above each height."""
        below, above = [0]*(self.b+1), [self.c]+[0]*self.b
        for _, p in self.inputs:
            below[p+1] += 1
        for _, p in self.outputs:
            above[p+1] -= 1
        for h in range(1, self.b+1):
            below[h] += below[h-1]
            above[h] += above[h-1]
        return below, above

    def cut(self):
        """Minimum threshold cost in O((S+1) B^2 + U + C) time."""
        prev, above = self._counts()
        history = []
        for g in self.gates:
            parent, nxt = [], []
            for j in range(self.b+1):
                cross, best = 0, (prev[-1], self.b)
                for i in range(self.b-1, j-1, -1):
                    cross += g[i] is not None and g[i] < j
                    best = min(best, (prev[i]+cross, i))
                parent.append(best[1])
                nxt.append(best[0])
            history.append(parent)
            prev = nxt
        cost, h = min((v+above[h], h) for h, v in enumerate(prev))
        path = [h]
        for parent in reversed(history):
            path.append(parent[path[-1]])
        return cost, path[::-1]

    def unit_capacity(self, steps):
        """Closed form if the gate list is replaced by steps unit shifts."""
        natural(steps)
        below, above = self._counts()
        best = min(self.u, self.c)
        for i in range(1, self.b):
            for j in range(1, i+1):
                best = min(best, below[i]+above[j]+max(0, steps-i+j))
        return best

    def _paths(self):
        source, sink, net = -1, -2, _Flow()
        for w, p in self.inputs:
            net.add(source, p, 1, (w, p))
        for a in range(len(self.gates)+1):
            off = a*self.b
            for p in range(self.b-1):
                net.add(off+p, off+p+1, self.u+1)
            if a == len(self.gates):
                break
            for p, q in enumerate(self.gates[a]):
                net.add(off+p, off+self.b+p, self.u+1)
                if q is not None and q < p:
                    net.add(off+p, off+self.b+q, 1, (a, p, q))
        for w, p in self.outputs:
            net.add(off+p, sink, 1, (w, p))
        return net.routes(source, sink)

    def plan(self):
        """Optimize twice and return a primal/dual certificate."""
        f, heights = self.cut()
        paths = self._paths()
        used = {tuple(row[0]) for row in paths}
        side = [list(pos) for pos in self.inputs if pos not in used][:self.k]
        if len(paths) != f:
            raise ArithmeticError("flow disagrees with threshold optimization")
        result = dict(heights=heights, paths=paths, side=side)
        self.verify(result)
        return result


    def greedy(self):
        """Online routes, then one backward pass for a matching threshold cut.

        During the forward pass, future gates and writable masks are unused
        until reached. Each token lives at its lowest accessible position.
        A level mask supports a predecessor query in one Python integer.
        """
        stacks = [[] for _ in range(self.b)]
        active = 0
        for w, p in self.inputs:
            stacks[p].append([[w, p], []])
            active |= 1 << p

        def take(p, q):
            nonlocal active
            above = active & ((1 << (p+1))-1)
            r = above.bit_length()-1
            if r <= q:
                return r, None
            token = stacks[r].pop()
            if not stacks[r]:
                active ^= 1 << r
            return r, token

        history = []
        for a, g in enumerate(self.gates):
            moves = []
            reverse = [None]*self.b
            for p, q in enumerate(g):
                if q is not None and q < p:
                    reverse[q] = p
            for q, p in enumerate(reverse):
                if p is None:
                    continue
                r, token = take(p, q)
                moves.append((p, q, r))
                if token is not None:
                    token[1].append([a, p, q])
                    stacks[q].append(token)
                    active |= 1 << q
            history.append(moves)
        moves, paths = [], []
        for w, p in self.outputs:
            r, token = take(p, -1)
            moves.append((p, -1, r))
            if token is not None:
                paths.append([*token, [w, p]])
        history.append(moves)

        # Only a saturated source prefix raises the backward threshold.
        h, heights = 0, []
        for moves in reversed(history):
            for p, q, r in reversed(moves):
                if q < h <= p and r < h:
                    h = p+1
            heights.append(h)
        used = {tuple(start) for start, _, _ in paths}
        side = [list(pos) for pos in self.inputs if pos not in used][:self.k]
        result = dict(heights=heights[::-1], paths=paths, side=side)
        self.verify(result)
        return result

    def verify(self, plan):
        """No solver needed. Match feasible routes to a cut of equal cost."""
        def take(pool, pair):
            if type(pair) is not list or len(pair) != 2:
                raise ValueError("expected [word, position]")
            key = tuple(map(natural, pair))
            if key not in pool:
                raise ValueError("unavailable or repeated bit")
            pool.remove(key)
            return key[1]

        paths, side = plan["paths"], plan["side"]
        f = self.cost(plan["heights"])
        if f != len(paths) or len(side) != min(self.u-f, self.k):
            raise ValueError("cut and number of paths must certify optimality")
        src, dst, used = set(self.inputs), set(self.outputs), set()
        for start, hops, end in paths:
            pos, last = take(src, start), -1
            for a, p, q in hops:
                natural(a, len(self.gates)-1)
                natural(p, self.b-1)
                natural(q, self.b-1)
                if a <= last or p < pos or self.gates[a][p] != q:
                    raise ValueError("invalid transition")
                if (a, p) in used:
                    raise ValueError("a gate input bit is used twice")
                used.add((a, p))
                pos, last = q, a
            if take(dst, end) < pos:
                raise ValueError("unpaid downward move")
        for start in side:
            take(src, start)
        return dict(wanted=self.u, writable=self.c, routable=f,
                    side_used=len(side), missing=len(src),
                    perfect_side_bits=self.u-f,
                    optimal_all_correct=f"2^(-{len(src)})" if src else "1")

    def encode(self, plan, values):
        """Use masked temporaries and a single assembled word per gate."""
        self.verify(plan)
        if len(values) != len(self.wanted):
            raise ValueError("wrong number of input words")
        for value in values:
            natural(value, (1 << self.b)-1)
        temp, at, events = [], [], [[] for _ in self.gates]
        for r, ((w, bit), hops, _) in enumerate(plan["paths"]):
            temp.append(values[w] & (1 << bit))
            at.append(bit)
            for a, p, q in hops:
                events[a].append((r, p, q))
        for g, batch in zip(self.gates, events):
            word = 0
            for r, p, _ in batch:
                word |= temp[r] << (p-at[r])
            # This one application is the metered bit permutation.
            result = apply_gate(g, word)
            for r, _, q in batch:
                temp[r], at[r] = result & (1 << q), q
        cache = [0]*len(self.writable)
        for r, (_, _, (w, p)) in enumerate(plan["paths"]):
            cache[w] |= temp[r] << (p-at[r])
        side = [(values[w] >> p) & 1 for w, p in plan["side"]]
        return cache, side

    def decode(self, plan, cache, side):
        """Unrestricted reader. Untransmitted bits are guessed zero."""
        self.verify(plan)
        if len(side) != len(plan["side"]) or len(cache) != len(self.writable):
            raise ValueError("wrong storage dimensions")
        answer = [0]*len(self.wanted)
        for (w, p), _, (i, q) in plan["paths"]:
            answer[w] |= (cache[i] >> q & 1) << p
        for (w, p), b in zip(plan["side"], side):
            answer[w] |= natural(b, 1) << p
        return answer


def apply_gate(g, word):
    return sum(((word >> p) & 1) << q
               for p, q in enumerate(g) if q is not None)


class _Flow:
    """Integral residual augmentation, then decompose positive flow."""
    def __init__(self):
        self.graph = {}

    def add(self, u, v, cap, tag=None):
        out = self.graph.setdefault(u, [])
        back = self.graph.setdefault(v, [])
        # Destination, index of reverse arc, residual, original, path label.
        out.append([v, len(back), cap, cap, tag])
        back.append([u, len(out)-1, 0, 0, None])

    def routes(self, s, t):
        g = self.graph
        count = 0
        while True:
            prev = {s: None}
            queue = deque([s])
            while queue and t not in prev:
                u = queue.popleft()
                for edge in g.get(u, ()):
                    v = edge[0]
                    if edge[2] and v not in prev:
                        prev[v] = u, edge
                        queue.append(v)
            if t not in prev:
                break
            v = t
            while v != s:
                u, edge = prev[v]
                edge[2] -= 1
                g[v][edge[1]][2] += 1
                v = u
            count += 1

        paths = []
        for _ in range(count):
            u, tags = s, []
            while u != t:
                edge = next(e for e in g[u] if e[3] > e[2])
                edge[2] += 1
                if edge[4] is not None:
                    tags.append(list(edge[4]))
                u = edge[0]
            paths.append([tags[0], tags[1:-1], tags[-1]])
        return paths


def high_capacity(bits, top, n, m, shifts):
    """All n high fields, m full words. No side bits in this count."""
    if not natural(bits):
        raise ValueError("word width must be positive")
    natural(top, bits)
    natural(n)
    natural(m)
    gain = sum(min(d, bits-d, top, bits-top)
               for d in (natural(x, bits) for x in shifts))
    return min(n*top, m*bits, m*top+gain)


def high_budget(bits, top, n, m, side_bits=0):
    """Minimum shift count and total distance. None means impossible."""
    f = high_capacity(bits, top, n, m, ())
    missing = max(0, n*top-f-natural(side_bits))
    if n*top > m*bits+side_bits:
        return None
    width = min(top, bits-top)
    return dict(shifts=(missing+width-1)//width if missing else 0,
                total_distance=missing)


def high_shifts(bits, top, n, m, side_bits=0):
    """An optimal schedule attaining both minima. None means impossible."""
    budget = high_budget(bits, top, n, m, side_bits)
    if budget is None:
        return None
    if not budget["shifts"]:
        return []
    width = min(top, bits-top)
    whole, rest = divmod(budget["total_distance"], width)
    return [width]*whole + ([rest] if rest else [])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("layout", type=Path)
    parser.add_argument("--plan", action="store_true", help="print an optimal certificate")
    parser.add_argument("--verify", type=Path, help="check a saved certificate without solving")
    parser.add_argument("--flow", action="store_true", help="use flow and threshold DP instead of greedy")
    parser.add_argument("--values", nargs="+", type=int, help="run the packing program")
    args = parser.parse_args()
    layout = Layout(**json.loads(args.layout.read_text(encoding="utf8")))
    plan = (json.loads(args.verify.read_text(encoding="utf-8-sig"))
            if args.verify else (layout.plan() if args.flow else layout.greedy()))
    result = layout.verify(plan)
    if args.plan:
        print(json.dumps(plan))
        return
    if args.values:
        cache, side = layout.encode(plan, args.values)
        decoded = layout.decode(plan, cache, side)
        result.update(cache=cache, side=side, decoded_masked=decoded,
                      correct=decoded == [x & w for x, w in zip(args.values, layout.wanted)])
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
