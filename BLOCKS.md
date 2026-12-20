# Coordinating entire paths with one shared signal

[中文](BLOCKS.zh.md) · [One-step model](COORDINATION.md) · [Schedule bound](TensorCuts/Balance.lean) · [Product theorem](TensorCuts/Product.lean) · [Sampler](blocks.py)

**When does grouping long action sequences remove the cost of indivisible outcomes?** For a finite, strongly connected source with some branching, the answer, uniformly over all signal budgets, depends on whether its cycles have different geometric mean transition probabilities. We give a finite bound, the dichotomy, and a way to schedule and sample paths without listing them.

For a small illustration, take three equally likely actions, two possible signal values and three agents. The optimal worst-label lift is $9/4$. Two independent repetitions give a worst-word lift of $81/16$. A single four-valued signal for both steps can do better. Partition the nine words into groups of sizes 3, 2, 2, 2. The optimal lift is **9** since every partition has a group of size at least three. Each agent still has the exact uniform two-step law.

## Two reproducible examples

```sh
python blocks.py --iid 3 2 --length 64 --signals 157877403574267
python blocks.py --source equal-cycles.json --length 40 --signals 879609302220
python -m unittest -v test_blocks
```

| Source | Number of paths | Weight classes | Signal bands | Excess of the constructed peak over the baseline | Optimum certified? |
|---|---:|---:|---:|---:|---|
| Independent 3:2 choices, length 64 | 18,446,744,073,709,551,616 | 65 | 66 | $6.861\times 10^{-10}$ | No |
| Two states, equal cycle means, length 40 | 1,466,015,503,701 | 2 | 3 | about 20% | Yes |

Excess is a ratio minus one. The baseline is the larger of the heaviest word probability and the average load. The first certificate verifies a feasible schedule with a small gap. The second proves no schedule can remove the gap. All arithmetic in the commands is integral or rational. The rows model specified probability laws. They are not measurements of a trained system.

## Model

A word $x$ is a length-$n$ action sequence of positive probability $P(x)$, possibly dependent across time. Each of $d=q+1\ge2$ agents must have the exact **whole-word** marginal $P$. The joint law is a mixture of at most $r\ge1$ product laws over agents. The common signal's distribution is designable. Agents can use different conditional laws and independent private randomness. This is a block problem with no new external observations mid-block. It does not impose online decision constraints.

By the [finite-signal theorem](COORDINATION.md), the best worst-word ratio of all agents producing $x$ to the independent probability $P(x)^d$ is $C_*^{-q}$, where $C_*$ is the least possible maximum group probability when every word goes into one of $r$ groups. Choosing the group according to its mass and then sampling within it realizes this value. This reduction is exact even when the candidate policies need not be groupings.

## 1. A bound uniform in the budget

Sort the word probabilities in decreasing order. Write $a$ for the largest, $b$ for the $(r+1)$-st largest (zero if absent), $c=\sum_x P(x)^2$ and $A=\max(a,1/r)$. Assign words in this order to a least loaded group, the classical longest-processing-time-first rule (LPT). Let $C_G$ be its peak load. Then

$$
A\le C_*\le C_G\le\max\left(a,\frac{1+(r-1)b}{r}\right)
\le A\left(1+\sqrt{c/a}\right).
$$

The lower bounds are immediate from a single word and from the sum of all group masses. For the upper bound, consider the last word entering a peak group. If the group was empty before, its load is at most $a$. Otherwise every group was occupied. This word has mass $z\le b$, and the lightest load at that moment was at most $(1-z)/r$. Thus the new load is at most $(1+(r-1)b)/r$. Finally $rb^2\le c$ and $rA^2\ge a$, so $b/A\le\sqrt{c/a}$.

For independent coordinates with largest masses $a_t$ and sums of squares $c_t$, the ratio $c/a$ factors as $\prod_t(c_t/a_t)$. In particular for an iid law $p$, put $\alpha=\max_i p_i$ and $\eta=(\sum_i p_i^2)/\alpha$. Then

$$
0\le C_G/A-1\le\eta^{n/2},\qquad A=\max(\alpha^n,1/r).
$$

Here $\eta<1$ for every law nonuniform on its support, since $\sum_i p_i^2<\alpha\sum_i p_i$. The estimate applies even near $r=\alpha^{-n}$. At any fixed $q$, the achieved worst-word lift is at least $(1+\eta^{n/2})^{-q}$ times the optimum. The finite bound also certifies exact optimality whenever $1+(r-1)b\le ra$. For a uniform law on $k$ labels the exact answer instead uses $C_*=\lceil k^n/r\rceil/k^n$ by counting.

[Lean](TensorCuts/Balance.lean) proves existence of an LPT trace, its bound for every tie choice, and the second-moment guarantee for general policies. [Product.lean](TensorCuts/Product.lean) proves the factorization bounds and resulting policy guarantee for products of possibly different laws, the iid specialization, and strictness of the base under a positive mass gap.

## 2. A cycle criterion for dependent paths

Fix a finite strongly connected directed graph with at least one branching state. Parallel edges represent distinct actions. Each outgoing edge $e:s\to t$ has a fixed positive probability $p_e$ and each row sums to one. Start at a fixed state. Actions must uniquely identify outgoing edges from the current state, so a valid action sequence determines its path. A hidden-state model in which several paths produce one word would require a different proof.

Let $a_n,c_n,A_{n,r},C_*(n,r),C_G(n,r)$ be the preceding quantities for length $n$. Define the geometric mean on a directed cycle $Z$ as $(\prod_{e\in Z}p_e)^{1/|Z|}$.

**Dichotomy.**

* If two cycles have different geometric means, there are source-dependent $K>0$ and $0<\theta<1$ such that for all $n,r$,
  $0\le C_G(n,r)/A_{n,r}-1\le K\theta^n$.
* If all cycle means agree, there are a constant $\varepsilon>0$ and budgets $r_n$ such that $C_*(n,r_n)/A_{n,r_n}\ge1+\varepsilon$ for every sufficiently large $n$.

Consequently the relative gap of the **optimal** peak to the elementary baseline tends to zero uniformly over budgets precisely in the first case. The distinction concerns finite multiplicative error. A rate alone can hide it.

### Proof

Let $\mu$ be the maximum cycle geometric mean, attained on a simple cycle. Any closed walk decomposes into simple cycles. We have $0<\mu<1$, since a cycle of probability one would form a closed deterministic component, contrary to strong connectivity and branching. Choose a vertex $o$ on a maximizing cycle and set

$$
h(s)=\max_{\pi:s\to o}\ \prod_{e\in\pi}(p_e/\mu).
$$

Include the empty path at $o$. Erasing a closed walk never reduces this product, so the maximum is positive, finite and attained. Let $h_-,h_+$ be the smallest and largest values. For $e:s\to t$ define $\lambda_e=p_e h(t)/(\mu h(s))$. Prepending the edge to an optimal path gives $\lambda_e\le1$. A maximizing path to $o$ followed by repetitions of the maximizing cycle gives an infinite path with all factors one, since they telescope and $h(o)=1$.

For a path starting at $s_0$ and ending at $s_n$ we have

$$
P(x)=\mu^n \frac{h(s_0)}{h(s_n)}\prod_{e\text{ along }x}\lambda_e,\qquad
\mu^n\frac{h(s_0)}{h_+}\le a_n\le\mu^n\frac{h(s_0)}{h_-}.
$$

If cycle means differ, a submaximal cycle contains an edge $e_0$ with $\lambda_{e_0}<1$. Put $m=|V|$ and $p_-=\min_e p_e$. From any state, a simple path to the tail of $e_0$ followed by that edge takes at most $m$ steps. Conditional on any past, the chance of seeing $e_0$ in the next $m$ steps is at least $p_-^m$. The conditional expectation of the product of the next $m$ factors is therefore at most $\beta=1-(1-\lambda_{e_0})p_-^m<1$. Iterating over disjoint blocks and bounding leftover factors by one gives

$$
\frac{c_n}{a_n}=\frac{\mathbb E_{X\sim P}[P(X)]}{a_n}
\le\frac{h_+}{h_-}\beta^{\lfloor n/m\rfloor}.
$$

Section 1 now gives the claimed exponential estimate.

If all cycle means agree, every edge lies on a cycle and every cycle has product of its $\lambda$ factors equal to one. All edges are tight. Every normalized mass $P(x)/a_n$ is a ratio of two entries of $h$, hence belongs to a fixed finite set with minimum at least $h_-/h_+>0$. The possible normalized group loads in $[1,2]$ belong to a fixed finite set $S$, since each such sum uses at most $2h_+/h_-$ terms.

Choose $t\in(1,2)$ outside $S$ and let $r_n=\lfloor1/(ta_n)\rfloor$. Since $a_n\to0$, these budgets are positive eventually, and $A_{n,r_n}/a_n=1/(r_na_n)$ tends to $t$ from at least $t$. Any peak at least this average, in units of $a_n$, is bounded below by the smallest member of $(S\cup\{2\})\cap(t,2]$. This number is strictly larger than $t$. The ratio is therefore bounded away from one, proving the second case.

### A nonuniform example with a persistent gap

In [equal-cycles.json](equal-cycles.json), from state 0 stay with probability $1/2$ or go to state 1 via either of two actions with probability $1/4$ each. From 1 return to 0 with certainty. Start at 0. This graph is strongly connected and aperiodic. Both the loop and every two-step excursion have geometric mean $1/2$.

The word probabilities are $2^{-n}$ and $2^{-(n+1)}$, determined by the final state. For $n\ge3$ choose $r_n=\lfloor4\cdot 2^n/5\rfloor$. The average is strictly above $2^{-n}$ and at most $3\cdot2^{-(n+1)}$. All group loads are multiples of $2^{-(n+1)}$. Hence the peak is at least $3\cdot2^{-(n+1)}$. This is achievable. The number of heavier words is $(2^{n+1}+(-1)^n)/3$, from the recursion $u_0=u_1=1$ and $u_{n+2}=u_{n+1}+2u_n$. It is at most $r_n$. Place them separately and fill the remaining capacity with half-sized words. The optimal peak divided by the baseline tends to $6/5$.

## 3. How to compile and check the schedule

[blocks.py](blocks.py) accepts positive integral edge weights with common row total $D$. A word has probability equal to its integer product weight divided by $W=D^n$. Rational rows can use a common denominator. The program requires no connectivity assumption for a finite schedule.

**Count suffixes.** For each remaining length and state tabulate the number of suffixes at each integer weight. Start with one empty suffix of weight one. For an edge of weight $u$, add the destination counts at $v$ to the current counts at $uv$. With $k$ distinct edge weights, length $j$ has at most $\binom{j+k-1}{k-1}$ different products, from the possible exponent vectors. The tables also give lexicographic rank and unrank within one weight. At each position use the counts of completions for each possible first edge.

**Batch identical weights.** Initially $r$ empty groups occupy one contiguous interval of IDs, called a band. For $m$ words of the same weight $w$ and current group loads $L_j$, LPT chooses the first $m$ pairs in the sorted union

$$
\left\{(L_j+iw,j):0\le j<r,\quad i=0,1,\ldots\right\}.
$$

This follows by induction since taking one pair exposes the next in the same progression. Order pairs lexicographically. Divide the first coordinate by $w$ into a quotient and a residue. Group $j$ contributes one pair per quotient level starting at $\lfloor L_j/w\rfloor$, always with the same residue. Consume whole levels by counting active groups, adding bands as their first quotient is reached. Inside the final level take a prefix in order of residue then ID.

All groups in a band have identical starting loads. At most one band is cut by the final prefix. After $t$ distinct weights there are at most $t+1$ bands. Within one weight, name words in order of their recipient IDs, recording for each slice the first ID, exclusive stop ID, number per group and starting rank. Relabeling equal weights preserves the loads. At most $t(t+3)/2$ slices suffice in total. Sorting bands at each step takes $O(t^2\log(t+1))$ arithmetic and comparison operations in all. Counts, ranks, loads and IDs have polynomial bit length in $n$, the source encoding and $\log(r+1)$. For a fixed source the tables and schedule are polynomial in these parameters. Many distinct transition probabilities can still make the tables large.

**Check the result independently.** `verify_plan` recomputes word counts by a forward pass. It checks that slice ranks cover each weight exactly once, and tracks loads on the final bands. In one batch let $m_j$ be the number allocated to group $j$. Check

$$
\max_{j:m_j>0}(L_j+(m_j-1)w,j)
<\min_j(L_j+m_jw,j)
$$

in lexicographic order. Each side uses just the endpoints of constant bands. The check says every selected start precedes every skipped start. With the correct total it certifies the batch without rerunning the level algorithm.

**Certify an obstruction.** For any positive integer unit $v$, split each weight $w$ into $\lfloor w/v\rfloor$ whole units and a remainder. A bin of weight at most $M$ accommodates at most $\lfloor M/v\rfloor$ such units, so

$$
M\ge v\left\lceil\frac{\sum_w m(w)\lfloor w/v\rfloor}{r}\right\rceil,
$$

where $m(w)$ denotes the multiplicity. Also, among the first $j$ jobs at least $\lceil j/r\rceil$ share a bin, and for a prefix of total $S$ whose weights have gcd $g$ some bin has prefix load at least $g\lceil S/(rg)\rceil$. The unit test at the last prefix weight or at $g$ dominates these respective bounds. The checker requires an explicit unit among weights and prefix gcds excluding `lower_weight - 1`. When the lower bound meets `achieved_weight` the result is exact.

If each weight divides the preceding one, LPT is exact here. When a job of weight $w$ is placed, all earlier loads are multiples of $w$. Including this job let the prefix total be $S$. The old minimum is at most $(S-w)/r$, so the new load is at most $w\lceil S/(rw)\rceil$. This is a prefix lower bound for every final schedule. The same bound for the job creating the peak proves optimality. For general inputs the program reports both ends of the interval.

### Use the sampler

```python
from blocks import Paths, Plan, verify_plan

source = Paths.iid([3, 2], 64)
plan = Plan(source, 157877403574267)
assert verify_plan(plan)
h = plan.signal(source.total // 2)           # deterministic example ticket
word = plan.draw(h, plan.load(h) // 3)
assert plan.encode(word) == h
assert source.unrank(*source.rank(word)) == word
```

For actual sampling, the public sampler takes a uniform integer in $[0,W)$ and broadcasts **only** the resulting group ID. Each agent supplies its own independent uniform integer in $[0,L_h)$ to `draw`. A word of weight $w$ receives exactly $w$ tickets within its group. Its marginal probability is $(L_h/W)(w/L_h)=w/W$. The public ticket is internal to the sampler. The model charges the number of distinct broadcast values. It does not require an equiprobable public signal.

## Verification and related work

Sections 2 and 3 are written proofs. The implementation, path indexing, schedule checker and cycle criterion are outside the Lean development. [Tests](test_blocks.py) compare 7,161 compressed schedules with explicit heap allocation by class and signal, bracket exact small-instance optima, enumerate all tickets on small sources, and reject corrupted schedules. The displayed large instances use compressed checks.

The one-step coordination objective leads to classical [LPT scheduling](https://fanchung.ucsd.edu/ron/papers/69_02_multiprocessing.pdf). Related algorithmic settings include [high-multiplicity scheduling](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ISAAC.2020.18) and [packing divisible sizes](https://www.sciencedirect.com/science/article/pii/0885064X87900094). For a deterministic aggregation to $r$ outputs the order-infinity Rényi divergence from uniform is $\log(rC)$ at peak $C$. [Yu and Tan, Theorem 10](https://arxiv.org/pdf/1805.12451) treats the corresponding iid intrinsic randomness rates. The equal-cycle case has the endpoint form familiar from [maximum entropy walks](https://motion.me.ucsb.edu/pdf/2017b-gjb.pdf). Here the question is uniform multiplicative error for all finite budgets and a compact sampler for the corresponding multi-agent policy. No claim of priority is made.
