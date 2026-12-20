# How many right shifts does lossless packing need?

[中文](ROUTING.zh.md) · [Run the planner](routing.py) · [Optimality in Lean](TensorCuts/Greedy.lean)

Eight bytes arrive. Keep each high nibble, in four bytes total. Count whole-word right shifts. Allow arbitrarily many temporary words and any operations preserving equality of low bits, including multiplication modulo 256, masking and left shifts.

**Four right shifts are necessary and sufficient.** With three, even the best nonlinear encoder can recover the whole table on only $1/16$ of uniform inputs. Four shifts by **seven** bits are worse than three by four. With four shifts by **four**, a simple implementation writes

```python
cache = [(x[i] & 240) | (x[i+4] >> 4) for i in range(4)]
```

This asks for **all** fields. The [attention result](RETRIEVAL.md) asks for a single random address under a different write restriction. Its $17/32$ does not give the all-fields accuracy here.

## Precise model

* Positions in a $B$-bit word are $0,\ldots,B-1$, low to high. The $U$ selected input bits are independent fair bits. All other bits can be fixed or independent of the selected vector. A decoder may be arbitrary.
* A free operation preserves every low prefix. For every $h$, equal inputs modulo $2^h$ in each argument imply equal outputs modulo $2^h$. Retaining earlier words is free. This allows nonlinear Boolean logic from positions at or below an output position. Mask, promote by left shift and combine to realize any such function.
* There is a fixed sequence of $S$ one-word operations. Operation $a$ maps source positions $p$ to distinct positions $\pi_a(p)$, possibly dropping some positions. Unfilled bits are zero. A right shift by $d$ has $\pi(p)=p-d$ for $p\ge d$. Inputs to that operation can be freely assembled **once** from earlier words. No data-dependent schedule, variable shifts, secret selection of writable locations or uncounted feedback from the reader.
* The encoder finally writes to a fixed mask of $C$ output slots. One auxiliary message of $k$ arbitrary bits may also reach the reader. Its bits may depend on all inputs. This measures specified instructions, ignoring the cost of prefix-preserving gates and workspace. It gives no running-time bound for a real implementation.

Low-prefix agreement is a divisibility constraint. Following that constraint through a sequence of exceptions makes it possible to measure exactly when stored precision starts carrying useful information. This is a finite application of the cut viewpoint described in the [background](README.md#background).

## A sharp capacity and an online layout

Call $F$ the maximum number of selected bits that can be delivered directly, before the side message. Then even **nonlinear** encoders have optimal whole-table success

$$
2^{\min(U,F+k)-U}.
$$

Here is an online algorithm for $F$. Each input bit starts as a token at its physical position. For each operation process the pairs $p\mapsto q$ in **increasing destination order**. Find the highest current token at position $r\le p$. If it exists and $r>q$, move it to $q$. Otherwise do nothing. Process each writable position $p$ as a wire to a new bottom level $-1$. The tokens there are the delivered bits. No choice during a word operation needs the future operations or the future writable mask.

**Why a whole operation suffices.** A moved token ends at or below every later destination of this operation. It will never be picked again in that operation. Use a mask and a left shift for each selected token, combine at its distinct source position, apply the operation once and mask out the results. A bit's higher old copy is redundant because we can always promote the lower copy.

**Why general coding cannot improve this.** For the proof number physical position $p$ as level $p+1$, reserving level zero for the reader. Let $v(h)$ count tokens at levels at most $h$. Initially these are exactly the input bits accessible at $h$. Maintain the following statement for every allowed computation. For each $h$, its entire view at $h$ can be determined by a message with at most $2^{v(h)}$ values. The message may differ with $h$.

A wire with source level $s$ and destination level $d$ leaves this bound unchanged for $h<d$ or $h\ge s$. Otherwise use either the old view at $h$ plus one bit, or the old view at $s$. Hence the new exponent can be

$$
v'(h)=\min(v(h)+1,v(s)),\qquad d\le h<s.
$$

This reasoning even permits successive reads during a block. The simultaneous greedy placement realizes **all** these updated exponents. A token enters the prefix at $h$ exactly if an eligible token was above $h$, equivalent to $v(s)>v(h)$. Thus at most $2^F$ distinct reader states are possible, and each side bit at most doubles this. Each state can decode just one full vector correctly. Sending uncovered bits directly in the side message and guessing the rest zero attains the bound. Conditioning on unrelated bits or independent random coins preserves the bound. The same proof works for any finite alphabet of size $a>0$ with $a$ replacing $2$ and one symbol per wire.

## A short independently checkable certificate

Let $U_{<i}$ count requested bits strictly below physical position $i$, and $C_{\ge j}$ count writable positions at or above $j$, with multiplicity across words. Then

$$
F=\min_{B\ge h_0\ge\cdots\ge h_S\ge0}
\left[ U_{<h_0} + C_{\ge h_S}
+ \sum_{a=1}^S \#\{p\ge h_{a-1}:\pi_a(p)<h_a\}\right].
$$

Only defined destinations are counted. Give the reader the selected inputs below $h_0$, the indicated crossing bits and the final outputs at or above $h_S$. The other inputs are fixed in this argument. At each step the reader knows the old low prefix and the only new bits needed to continue at the smaller threshold. This proves the bound for any threshold sequence.

To recover a matching sequence, trace the greedy counts backward starting at level zero after the output wires. At a wire with $d\le h<s$, raise $h$ to $s$ if there was no token in $(h,s]$ just before the wire. In this case $v'(h)=v(s)$ and no bit is paid. Otherwise pay one, keep $h$ and use $v'(h)=v(h)+1$. All other cases leave $h$ unchanged. Within one block retain only the thresholds before and after the block. Every crossing in the displayed formula was paid during the backward scan because the intermediate thresholds lie between those two endpoints. Thus collapsing cannot increase cost. The upper bound already proved prevents any decrease below $F$. The output block gives the term $C_{\ge h_S}$. Verifying routes plus a matching threshold sequence needs no solver.

The alternative `--flow` algorithm uses one node per time and position. Unbounded arcs go up one position or persist into the next time. Each downward wire adds a unit arc to its destination at the next time. The source supplies one unit per input bit, the sink accepts one per writable slot. A finite cut avoids unbounded arcs, so its source side is an upper interval at each time with nonincreasing thresholds. Integral paths compile to the same masked operations. This gives a separate implementation via [flow decomposition and cuts](https://courses.csail.mit.edu/6.854/21/Scribe/s6-maxflow/s6-maxflow.html). A threshold dynamic program, also in `--flow`, tries every pair of adjacent thresholds, using suffix sums to count crossings in $O((S+1)B^2+U+C)$ time after reading the instance.

### Where static cuts fail

One bit at position 7 needs to reach position 0. Six right shifts by one cannot do this, despite every constant threshold allowing at least one bit. Use thresholds $7,6,\ldots,1$ to certify capacity zero. In general for $S$ unit shifts the only charge for an interior threshold is one when it stays put. With endpoints $i\ge j$ there are at most $i-j$ decreases, and this bound is attainable up to $S$. Therefore

$$
F=\min\left(U,C,\min_{1\le j\le i<B}
\left[U_{<i}+C_{\ge j}+(S-i+j)_+\right]\right).
$$

For $S=0$ the extra pairs $j<i$ cannot improve a constant threshold. For $B=1$ ignore the empty minimum.

Even order matters with masks. Two four-bit words each contribute bit 2 to two writable slots at position 0. Distances $[1,2]$ give capacity one by thresholds $[2,1,1]$. Distances $[2,1]$ give two. First combine the two bits at 2 and 3, shift to 0 and 1, save bit 0, then shift bit 1 to 0.

## Closed form for arbitrary shift distances and full writable words

Take $n$ inputs, request the top $t$ bits of each, and store $m$ full words. Write $\ell=B-t$. For logical shifts by $0\le d_a\le B$ define $g_a=\min(t,\ell,d_a,B-d_a)$. Then

$$
\boxed{F=\min\left(nt,\ mB,\ mt+\sum_a g_a\right).}
$$

Order disappears in this case. Right rotations give the same answer since their wrapping arcs move only upward. A shift by the full width means a zero word.

**Proof.** Constant thresholds $B,0,\ell$ give the three upper bounds. If $n\le m$ direct copies suffice. Otherwise choose integers $0\le v_a\le g_a$ with

$$
R=\sum_a v_a=\min((n-m)t,m\ell,\sum_a g_a).
$$

Consider any sequence of thresholds. Put $x=(\ell-h_S)_+$ and $y=(h_0-\ell)_+$. The input and output terms together are at least $mt+mx+(n-m)y$ since $(h_S-\ell)_+\le y$. At a step from $i$ to $j$, the crossing count is

$$
r=\max(0,\min(j,B-i,d_a-(i-j),B-d_a)).
$$

Split $i-j=\delta_a+\epsilon_a$ at $\ell$, with $\delta_a$ the part below $\ell$ and $\epsilon_a$ the part above. Their sums are at most $x,y$ respectively. Define

$$
L(v,D,z,u)=\max(v-(D-z),\min(v,u)).
$$

By the formula for $r$,

$$
v_a-r\le L(v_a,\ell,x,\delta_a)+L(v_a,t,y,\epsilon_a).
$$

Indeed $j\ge\ell-x$, $B-i\ge t-y$, $v_a\le B-d_a,d_a$, and $\min(v_a,i-j)$ is bounded by the two truncated pieces added together.

**Integer counting step.** If $0\le v_a\le D$, $\sum v_a\le MD$, $M$ is a nonnegative integer, $\sum u_a\le z\le D$ and $u_a\ge0$, then $\sum L(v_a,D,z,u_a)\le Mz$. Let $A$ be the indices taking the first term of the maximum. If $|A|<M$, their total is at most $|A|z$ and all other terms together contribute at most $z$. If $|A|\ge M$, use $\sum v_a-|A|(D-z)\le Mz$.

Apply this twice with $(D,M)=(\ell,m)$ and $(t,n-m)$. Total loss is at most $mx+(n-m)y$, so the cut costs at least $mt+R$. This proves equality.

**Minimum budget.** With $k$ unrestricted side bits, full recovery requires $nt\le mB+k$. Under that condition define $D=(nt-mt-k)_+$. For $0<t<B$ the minimum number of right shifts is $\lceil D/\min(t,\ell)\rceil$ and the minimum total distance is $D$. Both are attained together by taking full chunks of size $\min(t,\ell)$ and a last remainder if needed. At $t=0$ or $t=B$ the capacity condition alone suffices and no shift is needed.

### A shorter proof used in Lean

For clarity about the formalization, here is a second proof of the moving-cut lower bound. Write $i=h_0$, $j=h_S$, $K=\min(j,B-i)$, $g=\sum g_a$ and $r$ for the total number of crossings. Consider any path with these endpoints. For either $D=\ell$ or $D=t$, let $M$ count the steps whose toll is at least $K$. Then

$$
MK\le r,\qquad g\le r+M(D-K)_++(i-j).
$$

Each counted step loses at most $(D-K)_+$. For an uncounted step the loss is at most its threshold drop, by the toll formula. Indeed the two local endpoint widths are at least $K$ and $B-d_a\ge g_a$. The drops telescope. These are the [charge inequalities](TensorCuts/Mixed.lean).

Suppose $0<m<n$, since an empty store or direct copying settles the other cases. Use $x=(\ell-j)_+$ and $y=(i-\ell)_+$ as above, so $i-j\le x+y$.

* If $K=j$, take $D=\ell$. For $M\ge m$, the crossings cover $mj$ and the final slots contribute $m(B-j)$, totaling at least $mB$. Otherwise $g-r\le (m-1)x+x+y\le mx+(n-m)y$.
* If $K=B-i$, take $D=t$. For $M\ge n-m$, crossings cover $(n-m)(B-i)$. Together with the endpoint bound $mt+mx+(n-m)y$ this reaches $nt$. Otherwise $g-r\le(n-m-1)y+x+y\le mx+(n-m)y$.

In either remaining case the endpoint bound gives total cost at least $mt+g$. These alternatives prove the minimum formula.

Write $s$ for a limit on the number of instructions and $L$ for a limit on total distance. [`shift_budget`](TensorCuts/ShiftBudget.lean) proves that **some lossless program fits both limits** exactly when

$$
nt\le mB+k,\qquad
nt\le mt+k+L,\qquad
nt\le mt+k+s\min(t,\ell).
$$

[`byte_budget`](TensorCuts/ShiftBudget.lean) specializes this to the original eight bytes with no side bits. The feasible region is exactly $s\ge4$ and $L\ge16$. With three side bits, four instructions still suffice and are necessary, but total distance drops to 13.

```python
from routing import high_shifts
assert high_shifts(8, 4, 8, 4, side_bits=3) == [4, 4, 4, 1]
```

## Run and verify

```sh
python routing.py nibbles.json --values 6 30 47 50 64 99 170 255
python routing.py nibbles.json --flow
python routing.py nibbles.json --plan > plan.json
python routing.py nibbles.json --verify plan.json
python -m unittest test_routing
```

[Example input](nibbles.json) uses ordinary integer masks for `wanted` and `writable`. A gate is a nonnegative shift distance or an array mapping each source position to its destination, with `null` for a dropped bit. A certificate contains the thresholds, the paths `[source, hops, target]` and the source bits sent via the side message. An endpoint is `[word, position]` and a hop is `[operation, source_position, destination_position]`, all zero-based. The example returns the masked bytes `[0,16,32,48,64,96,160,240]`. Two optimal encodings may use different physical layouts.

[Tests](test_routing.py) compare the online algorithm, integral flow, threshold DP and exhaustive threshold search on 2,480 small instances. They check the mixed-distance formula on 32,725 instances, compare 2,688 joint budgets with exhaustive short schedules, try malformed certificates, and exhaust the inputs of small encoders. The Python default keeps stacks by level and a bit mask of occupied levels. After reading the masks, the forward and reverse scans take $O(U+C+SB)$ operations when a $B$-bit mask and a highest-set-bit query cost one operation. Python big integers have width-dependent costs.

## Verification scope and context

[Routing.lean](TensorCuts/Routing.lean) proves the upper bound for all programs in the finite-alphabet model. [Greedy.lean](TensorCuts/Greedy.lean) constructs a legal simultaneous program and proves equality. [Packing.lean](TensorCuts/Packing.lean) builds the shift and store blocks and checks the nibble and order examples in the kernel. [Threshold.lean](TensorCuts/Threshold.lean) proves the dual for one simultaneous operation. [ShiftCount.lean](TensorCuts/ShiftCount.lean), [Mixed.lean](TensorCuts/Mixed.lean) and [ShiftBudget.lean](TensorCuts/ShiftBudget.lean) prove the mixed-distance closed form for logical shifts, the side-bit criterion and the joint budget from the program model. The unit-shift simplification for arbitrary masks, equivalence with physical masked operations, rotations, the backward Python certificate algorithm and the Python code itself are outside Lean. [Audit](Audit.lean).

The bit-selection literature also uses word permutations. Section 5 of [*Minimal indices for predecessor search*](https://hpi.de/friedrich/docs/publications/2015/InCo.pdf) counts word operations for selecting and permuting bits of a word. Here the metric is the exact number of retained symbols under prescribed downward operations and unrestricted prefix computation. The time-expanded graph is a standard device in [flows over time](https://www3.math.tu-berlin.de/combi/MDS/summerschool11-material/flows_over_time_bereinigt.pdf). No priority claim is made.
