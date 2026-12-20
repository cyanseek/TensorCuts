# When can long blocks remove a scheduling loss?

[中文](POWERS.zh.md) · [Exact-arithmetic bounds](powers.py) · [Lean prices and transport](TensorCuts/Transport.lean) · [Lean prefix and suffix bounds](TensorCuts/Reserve.lean)

Choose one eligible signal for each action. Minimize the maximum mass sent to a signal. On blocks the actions, their masses and the eligibility relation all form products. A scheduler can use the **entire input word** to select the output word. This models restricted assignment with repeated structure, or optimal worst-case [multi-agent agreement](MASKS.md) under action masks.

## An edge that every optimal fractional plan ignores

Take weights $(3,2,2,2)$ and three signals. Each weight-2 action can use signals 0 and 1. The weight-3 action can use all three (`forced.json`) or only signal 2 (`locked.json`). Both systems have the same optimal fractional plans. The three light actions alone fill 0 and 1 at peak 3. The heavy action must send everything to signal 2 even when it has extra choices.

The following peaks are divided by $3^n$. The fractional optimum is 1 in both systems.

| Eligibility of the heavy action | One step | 128 steps | Limit |
|---|---:|---:|---:|
| All three signals | 4/3 | strictly above 1 and at most $1+0.000012362$ | 1 |
| Signal 2 alone | 4/3 | 4/3 | 4/3 |

In the first system equality with 1 is impossible at **every** positive finite length. The $3^n$ all-light words must use the $2^n$ binary outputs. Their mass saturates these outputs and equal counts would be required. In the second system the exact formula below gives 4/3. The two extra edges change the limiting overhead even though deleting them preserves the full set of optimal fractional plans at one step. In fact, adding just one of them suffices for convergence.

For three agents with independent private randomness and a designable public signal law, the best worst-action lift equals $9^n/P_n^2$, where $P_n$ is the table's normalized peak. The second system always reaches $9/16$ of the fractional benchmark. The first exceeds **99.9975%** of it at length 128. This is a guarantee for a finite model with noncausal block policies.

```sh
python powers.py forced.json --length 128 --flow
python powers.py locked.json --length 128
python powers.py ternary.json --length 128
python -m unittest test_powers
```

## Statement

Let $I,J$ be nonempty finite alphabets, $p_i>0$, and $\Gamma(i)\subseteq J$ nonempty. Inputs $x\in I^n$ have mass $\prod_t p_{x_t}$. A feasible output $y$ has $y_t\in\Gamma(x_t)$ for every $t$. Write $C_n$ for the minimum peak when each input chooses one output. Put

$$
a=\max_i p_i,\qquad
\rho=\max_{\varnothing\ne S\subseteq I}\frac{\sum_{i\in S}p_i}{|\Gamma(S)|},
\qquad A=\max(a,\rho),\qquad P_n=C_n/A^n.
$$

**Dichotomy.** Either $P_n-1=O(e^{-cn})$ for some $c>0$, or $P_n\ge 1+\eta$ for some $\eta>0$ at **every** positive length. The following condition distinguishes the two.

Scale $w_i=p_i/A$. Call $H=\{i:w_i=1\}$ the unit actions. Let $T$ be the union of all $S\subseteq H$ with $|\Gamma(S)|=|S|$. Put $P=\Gamma(T), B=I\setminus T, Q=J\setminus P$.

* If $T=\varnothing$, convergence is exponential.
* Otherwise convergence holds exactly when for **some finite $r\ge 0$** the inputs $T^r\times B$ can be packed into $P^r\times Q$ with peak at most 1 and the given coordinatewise eligibility. Each $(x,b)$ weighs $w_b$. This includes the empty residual case. Call such an arrangement a catalyst.

For integer weights in the second case, failure of the condition implies $P_n\ge 1+1/a$ for every $n$. Existence at some $r$ is a structural condition. The `powers.py` bounds do not search unbounded powers. [A finite test](DECISION.md) decides the existence condition from the original graph.

## Lower bound and rounding

A fractional plan for one letter consists of nonnegative masses $F_{ij}$ supported on allowed edges with row sums $p_i$ and column sums at most $\rho$. It exists by max-flow/min-cut. Give the source arcs capacities $p_i$, the allowed arcs more than the total mass and the sink arcs capacities $\rho$. Every cut has capacity at least the total by the definition of $\rho$. Conversely, the product of a maximizing subset with itself $n$ times forces peak at least $\rho^n$, even allowing arbitrary splitting. The product plan attains this bound. An indivisible heaviest word also forces $a^n$.

For any finite fractional allocation, one can round with additional load on each column bounded by the heaviest split job. On each alternating cycle of positive entries add and subtract the same amount, stopping when a subtracted entry vanishes. The margins are unchanged. Repeat until the support is a forest. Root each component with edges at a column. Keep each degree-one job where it is. Each remaining job has a child column, so assign it to one such child. No column is chosen by two such jobs. This proves the additive bound and preserves initially unsplit jobs. For the broader scheduling context see [Shmoys and Tardos, 1993](https://www.cs.cornell.edu/people/eva/Approx.Algorithm.Generalized.Assignment.Prob.pdf).

Consequently

$$
1\le P_n\le (a/A)^n+(\rho/A)^n.
$$

Only $a=\rho$ needs more work. From now on $F$ denotes a plan for $w$ with column sums at most 1.

## Strict expansion of the units

Assume $|\Gamma(S)|>|S|$ for every nonempty $S\subseteq H$. If all actions are units use Hall's theorem. If none are units the rounding loss is at most $(\max_i w_i)^n$. Suppose both types occur. Let $\beta=\max_{i\notin H}w_i<1$.

**A finite bound.** Set $v_i=1$ for units and $z$ otherwise, for some $0<z<1$. Write $s=\sum_i v_i$ and let $c$ denote the maximum neighborhood density for weights $v_i$. We may arrange $c<1$. Indeed, the density $\gamma$ of just the units with weight 1 is strictly below 1, and $c\le\gamma+|I\setminus H|z$.

Call $y$ good if $F_{iy}>0$ for some unit $i$. For each good $y$, reassign incoming masses $F_{iy}$, over the original choices $\Gamma(i)$, with smallest possible fractional peak $\lambda_y$. Let $\lambda=\max_{\text{good }y}\lambda_y$. Then $\lambda<1$. Each good column receives positive mass from a row with at least two choices, so even uniform redistribution of each row across its choices delivers strictly less than 1 to every column. For other columns use any feasible redistribution with peak at most 1.

For integers $1\le k\le d\le n$, put $m=n-d$. We claim

$$
s^d c^m\le z^{k-1}
\quad\Longrightarrow\quad
P_n\le 1+\lambda^{d-k+1}+\beta^k.
$$

1. **Reserve prefixes.** Call an input large if it has fewer than $k$ light letters. Use a plan of peak $c$ for $v$, dividing each row by $v_i$ to get conditional probabilities $R_{ij}$. Each large input distributes one count over output prefixes by $\prod_{t\le m} R_{x_t y_t}$. Its full auxiliary weight $\prod_t v_{x_t}$ is at least $z^{k-1}$. Multiplying counts by these weights and summing over **all** words bounds each prefix total by $s^d c^m$. Thus the unweighted count of large words assigned fractionally to each prefix is at most 1. Hall gives an injection of large inputs into eligible prefixes, including when distinct inputs have the same input prefix.
2. **Choose suffixes.** At each unit position of the remaining $d$ letters use a signal of positive $F$-mass for that action. Use any eligible signal elsewhere. Each reserved output now has at least $d-k+1$ good suffix letters. Place its large input there, with load at most 1.
3. **Displace the smaller inputs.** Start with their part of $F^{\otimes n}$. Remove their traffic from every reserved output. Re-send the removed mass just once, keeping its output prefix. At each suffix position use the redistribution for the old output letter, conditional on the original input letter. For an old letter $y$ and new letter $z'$ these probabilities $D(i,y,z')$ obey $\sum_i F_{iy}D(i,y,z')\le\lambda$ when $y$ is good, and at most 1 otherwise. For any destination, the mass re-sent from a single reserved output is at most $\lambda^{d-k+1}$ by summing over all inputs and factoring the product. The prefix factor is at most 1. Distinct reserved outputs have disjoint destination prefixes. A return to the original output is included in this bound. The load including the large inputs is at most $1+\lambda^{d-k+1}$.
4. **Round** the smaller inputs alone. Each weighs at most $\beta^k$, proving the claim.

With $d=2k$ and $k=\lfloor\epsilon n\rfloor$, the premise holds eventually for sufficiently small fixed $\epsilon>0$. In fact the logarithm of the ratio of the two sides divided by $n$ tends to $2\epsilon\log s+(1-2\epsilon)\log c-\epsilon\log z$, which is negative near zero. This proves exponential convergence. No slack in the original transport of the units was assumed.

For `forced.json` use $z=1/15$, $s=6/5$, $c=2/5$, $k=28$, $d=40$. Split each light row equally across 0 and 1 for the auxiliary plan. The heavy row sends $3/10,3/10,2/5$. Thus $c=2/5$ by total mass. The original unit sends everything to 2, giving $\lambda=1/3$. The checks are

$$
(6/5)^{40}(2/5)^{88}\le (1/15)^{27},\qquad
P_{128}-1\le (2/3)^{28}+(1/3)^{13}
=\frac{282784363}{22876792454961}.
$$

## Tight units and the catalyst criterion

Every subset of units has at least as many neighbors by the plan $F$. Submodularity of $|\Gamma(S)|-|S|$ makes unions of tight subsets tight. Therefore $T$ matches perfectly to $P$ and fills $P$ in every plan. All other rows can be restricted to $Q$. The residual unit subsets expand strictly there, since any new equality would enlarge $T$.

Suppose $T$ is nonempty. In a packing of peak less than 2, all $T^n$ inputs occupy distinct outputs in $P^n$ and exhaust them. If $B$ is empty we are done. Otherwise let $\eta>0$ be at most 1, the smallest $w_b$ for $b\in B$, and the smallest positive excess over 1 of any sum of $B$ weights with repetitions. This last minimum exists because only finitely many sums are at most 2 and some sum lies in $(1,2]$. With integer $p$ one can take $\eta=1/a$ since $A=a$ here.

At peak below $1+\eta$, the inputs $T^{n-1}\times B$ cannot join an output already occupied by a unit. They therefore use $P^{n-1}\times Q$. Their own loads must be at most 1 by the choice of $\eta$. This is a catalyst with $r=n-1$. Failure of the catalyst condition forces the uniform gap.

Conversely fix a catalyst with $r$ helper positions. Partition input words by the set of positions with letters from $B$. If there are $j$ such positions with $(r+1)j\le n$, group each with $r$ distinct unused $T$ positions, and take the product of the catalyst assignments. Match the remaining units. If $(r+1)j>n$, apply strict expansion on the $j$ residual positions and match the rest. The peak in the latter case is $1+O(e^{-c'j})$ for some $c'>0$. Different patterns use disjoint output sets by the $P,Q$ split. This gives the claimed exponential bound in $n$.

## Exact envelope with private unit signals

Suppose $T$ is nonempty, each unit in $T$ has a private signal as its only choice, and all $b>0$ residual actions have equal mass $\beta$ and exactly the same $q>0$ free signals as choices. Then

$$
P_n=\max_{0\le j\le n} \beta^j\left\lceil(b/q)^j\right\rceil .
$$

Fix the positions of the $j$ residual actions and the specific unit letters elsewhere. The $b^j$ equal jobs are free on exactly $q^j$ outputs and every such block of outputs is disjoint from the others. Equalize counts up to one. For `locked.json`, $b/q=3/2$ and $\beta=2/3$. Lengths 1 and 2 in the maximum both give $4/3$, while $j\ge 3$ gives at most $1+(2/3)^3<4/3$.

## Verification and limits

* [Transport.lean](TensorCuts/Transport.lean) proves fractional exactness at all powers given a feasible plan and matching cut, plus the fractional-to-injective Hall step. [Reserve.lean](TensorCuts/Reserve.lean) proves the weighted prefix test and the single-output product estimate for re-sending with a redistribution depending on both the old letter and the input. The forest rounding, assembly and catalyst equivalence above are written proofs.
* [powers.py](powers.py) takes positive integer weights and zero-based allowed sets. Clear a common denominator first. A violated min-cut strictly increases the trial density. An explicit plan and equality cut verify the final value. To find $T$, match the units and repeatedly remove rows having a neighbor outside the matched columns of the current rows. Every tight subset survives and the remainder is tight.
* The bound searches a finite grid of $z$ values including $(1-\gamma)/(2|I\setminus H|)$. For each $k$ it takes the largest feasible $d$. The left side increases with $d$ and the right side decreases with $k$. The grid yields a valid upper bound, with no claim of optimality. `residual_only` applies after removing the tight rows and columns. The top-level bounds apply to the original graph.
* [Tests](test_powers.py) compare all cuts and tight sets in 3,226 systems, check 81 second powers by direct enumeration, and cross-check the integer search. The erasure input `ternary.json` also admits the sharper [one-symbol lookahead construction](ERASURES.md). The asymptotic guarantee here permits full block dependence.
