# Coordinating independent samplers with a finite shared signal

[中文](COORDINATION.zh.md) · [Lean](TensorCuts/Signals.lean) · [Exact solver](coordination.py) · [Tests](test_coordination.py)

Suppose three agents should each select four actions with probabilities 40%, 30%, 20% and 10%. They can draw a common signal with two possible values. How much agreement can this buy if **every agent must keep the original action frequencies**? Always choosing the most frequent action would violate this constraint.

| Objective optimized | Groups of action weights | Signal probabilities | Total agreement | Agreement given the first agent chose the rarest action | Worst lift over independence |
|---|---|---|---:|---:|---:|
| Total agreement | {4}, {3, 2, 1} | 0.4, 0.6 | 50% | 1/36 | 25/9 |
| Worst lift | {4, 1}, {3, 2} | 0.5, 0.5 | 40% | 1/25 | 4 |

Both rows attain their stated optima. Each agent receives the same group name and samples independently from the action law restricted to that group. **Worst lift** asks how much more likely each all-equal outcome becomes relative to independent sampling. A fourfold lift can still give a rare action only 4% conditional agreement.

```sh
python coordination.py 4 3 2 1 --signals 2 --agents 3
python -m unittest -v test_coordination
```

## Model and results

Let $d=q+1\ge 2$ agents output labels from a set of size $n$. All have the same prescribed marginal $p_1\ge\cdots\ge p_n>0$, summing to one. Drop zero-probability labels first. A common random variable $H$ has at most $r\ge1$ values and a **designable** law $w$. Given $H=h$ the agents sample independently with potentially different laws $u_{jhi}$. Thus the joint probability tensor is a sum of at most $r$ nonnegative product terms. Its diagonal entries and marginal constraints are

$$
D_i=\sum_h w_h\prod_{j=1}^d u_{jhi},\qquad
\sum_h w_h u_{jhi}=p_i\quad\text{for all }i,j.
$$

Equivalently this places a bound on nonnegative CP rank. To see the converse, normalize each nonzero factor in each nonnegative product term to sum to one and absorb the product of its normalizers into the weight. The weights then sum to one. Shared observations, extra communication, correlated private coins, or a prescribed signal law change the problem.

**Theorem 1.** For an assignment $f$ of labels to signal values put $m_h=\sum_{i:f(i)=h}p_i$ and $C_*=\min_f\max_h m_h$. Then

$$
\max_{w,u}\min_i\frac{D_i}{p_i^d}=C_*^{-q}.
$$

**Theorem 2.** With $k=\min(r,n)$ the best total agreement is

$$
\max_{w,u}\sum_iD_i=\sum_{i<k}p_i+
\frac{\sum_{i\ge k}p_i^d}{(\sum_{i\ge k}p_i)^q}.
$$

For $d\ge3$ and $r\le n$ **every** maximizer of total agreement uses the same grouping up to ties and signal renaming. It isolates each of the $r-1$ largest masses and pools the rest. The grouping works simultaneously for every subset of at least two agents, so an average over random participating subsets independent of all draws has the same optimizer.

### Proof of Theorem 1

One direction is constructive. Give signal $h$ probability $m_h$ and each agent conditional mass $p_i/m_h$ on its group's labels. Zero-weight signals can use arbitrary laws. Summing gives the required marginal. Each diagonal entry is $p_i(p_i/m_{f(i)})^q$, proving attainability.

For necessity, suppose every lift is at least $C^{-q}$ for some $C>0$. Let $v_{hi}$ be the average conditional mass of label $i$ across the last $q$ agents. The arithmetic–geometric mean inequality and the first marginal give

$$
p_i^{q+1}/C^q\le D_i\le
\sum_h w_h u_{1hi}v_{hi}^{q}
\le p_i\max_h v_{hi}^q.
$$

Assign $i$ to any maximizing signal. Then $p_i\le C v_{f(i),i}$. Each row of $v$ sums to one, so every assigned load is at most $C$. This yields the exact threshold equivalence in [`agreement_iff_packing`](TensorCuts/Signals.lean). The argument bounds arbitrary asymmetric policies.

**Computational consequence.** With positive integer input weights normalized to $p$ and a rational capacity $C$, feasibility is strongly NP-complete even for fixed $d\ge2$. An assignment is a polynomial certificate despite the real policy parameters. For [3-Partition](https://hardness.mit.edu/drafts/2026-02-16.pdf#page=140), divide the $3r$ input weights of total $rB$ by $rB$ and ask for capacity $1/r$. Every bin must have weight $B$. The strict interval $(B/4,B/2)$ forces exactly three items per bin. This is precisely the equal-machine makespan problem in probability units.

### Proof of Theorem 2

**Reduction to a partition.** At each signal average the $d$ conditional laws and apply AM–GM directly to their product. The resulting common conditional law preserves the marginals and weakly increases every $D_i$. Equality of the total requires all the laws to coincide at every positive-weight signal, including coordinates that vanish.

Write $x_{hi}=w_h u_{hi}$ for the common law. Columns sum to $p_i$ and the objective is $\sum_h F(x_h)$, where

$$
F(x)=\frac{\sum_i x_i^{q+1}}{(\sum_i x_i)^q},\qquad F(0)=0.
$$

This function is convex and homogeneous of degree one. Indeed, when adding nonzero rows, their normalized sum is the weighted average of the normalized rows with weights proportional to their masses. Apply convexity of $\sum_i y_i^{q+1}$ and multiply by the combined mass. Equality requires identical normalized rows by strict convexity.

Independently for each $i$, send its entire mass to a row with probabilities $x_{hi}/p_i$. The expected hard matrix is $x$. By convexity at least one hard assignment is as good. Splitting a positive group into two nonempty groups strictly improves the score because their normalized rows have disjoint supports. Thus we can use exactly $k$ groups.

**All maximizers when $r\le n$.** Equality in the random assignment argument requires that every possible nonzero version of each hard row have the same normalized distribution. If label $i$ can choose two rows and some other label can choose one of these, hold that other choice fixed and vary $i$. The normalized row changes, a contradiction. Hence every row touched by a split label serves that label alone. Merge such duplicate rows. If any merge occurred or a row was unused, there are fewer than $r$ groups, so some group could be split for a strict improvement. Every maximizing policy must therefore come from a hard partition.

**Which groups?** Take a largest mass $a$. If it shares a group with a nonempty collection $T$ and there is another group $B$, replace those two groups by $\{a\}$ and $B\cup T$. Let $t,s$ be the mass and the $(q+1)$-power sum of $T$, and $b,v$ those of $B$. The gain from isolating $a$ and the cost of moving $T$ are

$$
L=a-\frac{a^{q+1}+s}{(a+t)^q},\qquad
R=\frac{v}{b^q}-\frac{v+s}{(b+t)^q}.
$$

* For $b\le a$, use $v\le b^{q+1}$. Then $R\le H(b)$ where
  $H(x)=t\sum_{j=1}^q(x/(x+t))^j-s/(x+t)^q$.
  Summing the geometric progression gives $H(a)=L$ and each term is increasing for $x>0$.
* For $b\ge a$, use $v\le a^q b$. Then
  $R\le a^q[b^{1-q}-(b+t)^{1-q}]+(a^qt-s)/(b+t)^q$.
  The first term is nonincreasing, as is seen by differentiation. The second is nonincreasing since $s\le a^qt$. Substitution of $b=a$ gives $L$.

Thus $R\le L$. Isolate a largest label and recurse on the other groups, stopping at one group. This gives the stated value. For $q>1$ the first term in the second case strictly decreases. Equality in an exchange requires $b=a$ and $v=b^{q+1}$, so $B$ was already a singleton of mass $a$. Therefore in an optimal partition there is always a singleton largest label as long as two or more groups remain. Repeating this proves the classification up to ties. The strict conclusion need not hold for $q=1$. For example all partitions of a uniform law into $r$ nonempty groups tie at $r/n$ for two agents.

## A cost that grows without bound

For uniform labels, $D_i/p_i$ is the probability the other agents all follow the first one given its choice of $i$. Maximizing the worst such probability is equivalent to maximizing worst lift because the common multiplier is constant. The best value is $\lceil n/r\rceil^{-q}$ by Theorem 1. For $r\le n$ and $d\ge3$ **every** total-agreement maximizer attains only $(n-r+1)^{-q}$ in that metric. Their ratio grows without bound, for example at $n=2r$ as $r$ grows. With 100 labels, 50 signal values and three agents the two values are $1/4$ and $1/2601$.

## What the code certifies

[`coordination.py`](coordination.py) uses integer weights $a_i$ sorted in nonincreasing order and exact fractions. For $W=\sum_i a_i$ it brackets $WC_*$ from below by the maximum of $\lceil W/r\rceil$ and $\lceil j/r\rceil a_j$ over one-based $j$. The latter bound follows by placing the first $j$ items. At least one bin must contain $\lceil j/r\rceil$ of them. The upper bound starts from [longest processing time first](https://fanchung.ucsd.edu/ron/papers/69_02_multiprocessing.pdf). Branch and bound explores strictly smaller maximum loads, storing each distinct sorted load vector once. Its sum fixes the number of processed items since weights are positive. Future placements depend only on that vector up to permutation.

With `--states 0` only the greedy schedule and the lower bounds are used. At any budget, `lift_candidate` is feasible, `lift_optimum_upper_bound` bounds the best possible lift, and `lift_optimal` means the gap has closed. The search can be exponential. For weights 8, 7, 6, 5, 4 and two signals, the greedy schedule has maximum weight 17 while the optimum is 15.

* [Lean](TensorCuts/Signals.lean) proves the real-valued threshold equivalence, the validity of the constructed policy and its exact diagonal for arbitrary finite types. The first agent is separate and `J` indexes the other $q$ agents. [Audit](Audit.lean) prints the axioms.
* Theorem 2, the optimizer classification, computational complexity and the program correctness arguments above are written proofs.
* [Tests](test_coordination.py) compare both objectives to exhaustive partition optima for 4,016 parameter combinations including $d=2,3,4,7$. They also check the bounds on grids of asymmetric stochastic policies with two and three labels. These finite checks are separate from the general proofs.

## Context and limits

The shared index in [*Arithmetic tensor geometry*](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026) motivates asking what one index buys across several outputs. This problem uses a nonnegative real mixture and probability normalization. The proofs are elementary and make no use of a divisibility assumption. For background on common randomness and product decompositions see [multipartite correlation complexity](https://arxiv.org/abs/1405.6015).

For two agents the partition step of Theorem 2 is the weighted categorical $k$-means result of [Curtin et al., Theorem 4.1](https://proceedings.mlr.press/v108/curtin20a/curtin20a.pdf). A group's within-cluster squared error for one-hot observations is its mass minus its squared-mass sum divided by its mass. See also the clustering interpretation of [low-rank transport, Section 5.2](https://arxiv.org/abs/2205.12365). Minimizing the largest aggregate mass is equivalent to maximizing the min-entropy of a deterministic aggregation, related to [Rényi entropy under aggregation](https://arxiv.org/abs/1812.03324). No priority claim is made.

The results give benchmarks for decentralized sampling at a fixed context. They assume a common alphabet, matching marginal laws and conditional independence. They give no guarantee about a learned controller, returns in an environment, or the number of unbiased random bits needed to sample an arbitrary signal law.
