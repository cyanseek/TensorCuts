# What can exactly uniform public randomness coordinate?

[中文](UNIFORM.zh.md) · [Lean converse](TensorCuts/Uniform.lean) · [Construct a sampler](uniform_signal.py) · [Tests](test_uniform_signal.py)

One draw of $B$ fair public bits yields exactly $r=2^B$ equally likely values. How well can several agents synchronize their outputs if they must all preserve the same categorical law? The restriction to equal weights changes the optimum. Even three uniform actions separate this model from a [freely chosen signal law](COORDINATION.md).

| Three agents, three uniform actions | 2 public values | 3 public values | 4 public values |
|---|---:|---:|---:|
| Best worst-action conditional agreement with a designable law | 1/4 | 1 | 1 |
| With exactly equiprobable values | 7/36 | 1 | 7/9 |

Here conditional agreement is the probability the other two agents choose the same action given one agent's choice, minimized over that choice. Going from three equiprobable states to four can hurt because four cannot be divided into three equal parts. Multiplying the number of states by an integer can never hurt. Just group them into equally sized copies of the old states.

## Setup

There are $d\ge2$ agents with common prescribed marginal $p_i>0$, $\sum_i p_i=1$, on $n$ labels. They see the same uniform state $h$ among $r$ values, then use independent private randomness. They may have different conditional laws $u_{jhi}$. There is no restriction on private precision in the converse. Define

$$
D_i=\Pr(\text{all choose }i)=\frac1r\sum_h\prod_{j=1}^d u_{jhi}.
$$

Every row of each agent's matrix sums to one and column $i$ sums to $rp_i$. Write $rp_i=s_i+x_i$ with $s_i$ integral and $0\le x_i<1$. Put $m=\sum_i x_i=r-\sum_i s_i$. It is an integer.

## 1. Closed form for uniform labels

For $p_i=1/n$, divide $r=ns+m$, $0\le m<n$. If $m=0$ the agents can agree perfectly by giving each label $s$ states. Otherwise set

$$
x=m/n,\qquad K=\lceil n/m\rceil,\qquad a=1/K,\qquad b=x-a.
$$

Then

$$
\boxed{\displaystyle
\max \min_i D_i=\frac{s+a^d+b^d}{r}.}
$$

Multiply this by $n$ for the best minimum conditional agreement, or by $n^d$ for the best minimum lift over independent sampling. One strategy attains the formula for every $d\ge2$ simultaneously.

For five actions and three fair public bits, $r=8$, $s=1$, $m=3$, $a=1/2$ and $b=1/10$. Give five states to the five individual labels. On the other three use these rows, identically but independently for every agent.

| Public state | Label 0 | Label 1 | Label 2 | Label 3 | Label 4 |
|---|---:|---:|---:|---:|---:|
| 5 | 1/2 | 0 | 0 | 1/2 | 0 |
| 6 | 0 | 1/2 | 0 | 0 | 1/2 |
| 7 | 1/10 | 1/10 | 3/5 | 1/10 | 1/10 |

Every column totals $8/5$ including its pure state. For $d=3$, the optimal worst-action conditional agreement is $563/800$. This construction uses an independent uniform choice among ten private tickets per agent. Generate these exactly by rejection sampling if only private fair bits are available. A fixed number of private fair bits cannot give exact probability $1/5$ with eight uniform public states.

## 2. An exact threshold test for general marginals

Use one common spill allowance $b\ge0$ satisfying $2b\le x_i$ for every positive residual. The target for each label is

$$
rD_i\ge
\begin{cases}
s_i & x_i=0,\\
s_i+(x_i-b)^d+b^d & x_i>0.
\end{cases}
$$

**Theorem.** These targets are simultaneously feasible if and only if the positive residuals, with item sizes $x_i-b$, fit into $m$ unit bins without splitting. At $b=0$ these are the individual upper bounds for every label. For general $p$ the test concerns the displayed thresholds. Different objectives such as maximizing the minimum raw diagonal may require different targets.

### Necessity even for asymmetric policies

For each state take the average of the agents' conditional laws, giving a matrix $u$ with row sums one and column sums $rp_i$. By AM–GM every column has $\sum_h u_{hi}^d\ge rD_i$. Thus using this one conditional law independently for all agents weakly improves all coordinates.

For an integral column, $z^d\le z$ on $[0,1]$ with equality only at zero or one. Meeting the target forces this column to occupy $s_i$ pure rows. Remove these columns and rows. For a remaining column, the largest $s_i+1$ entries must sum to at least $s_i+x_i-b$, and strictly more if its threshold is beaten strictly.

To see this, sort the column in decreasing order. If that partial sum is at most $s_i+x_i-b$, the vector with $s_i$ ones, followed by $x_i-b,b$ and zeros, majorizes the column. Pad either vector with zeros if needed. Earlier partial sums are bounded by the entry cap one, and all later sums by the total. The column's power sum is therefore at most the threshold, strictly less when the critical partial sum is strictly smaller. Indeed for sorted vectors $v$ majorizing $u$ the convex tangent inequality gives

$$
\sum_j(v_j^d-u_j^d)\ \ge\
\sum_j d u_j^{d-1}(v_j-u_j)\ \ge\ 0.
$$

The last inequality follows by summation by parts from nonnegative prefix sums of $v-u$, zero total, and nonincreasing coefficients. The first is strict for distinct vectors. Concentrating all residual mass into a single entry gives the individual upper bound at $b=0$.

For each remaining label $i$ mark its $s_i+1$ largest rows. Link labels that mark a common row. In a connected component $S$ of labels, the union of marked rows has size at most $1+\sum_{i\in S}s_i$. Start with one label and add labels along a spanning tree. Each new label shares at least one marked row with its predecessors. On the other hand, that union contains selected mass at least

$$
\sum_{i\in S} s_i+\sum_{i\in S}(x_i-b)>\sum_{i\in S}s_i.
$$

Each row holds one unit. Integrality forces **exactly** $1+\sum_{i\in S}s_i$ rows, so $\sum_{i\in S}(x_i-b)\le1$. Components use disjoint marked rows. Counting them, including the previously removed pure rows in the budget, gives at most $m$ components. These are the required bins.

The argument explains why splitting the nominal integer parts of nonintegral columns cannot evade the packing obstruction. It also allows column-dependent spill values in the necessary condition. For a label strictly beating its threshold the component must accommodate strictly more than its stated demand.

### Sufficiency by routing whole pieces

Allocate $s_i$ pure rows to each label. If $m=0$ we are done. Otherwise start with a packing of the demands $x_i-b$ into $m$ bins. Ensure no bin is empty by moving individual items out of nonsingleton bins as needed. There are more than $m$ positive residuals since each is less than one.

1. Initially place the full residual $x_i$ in its assigned home row. For each row above one, remove mass until its total is one, taking at most $b$ from each home label in a single piece. This is possible by the packing inequality. Queue the pieces.
2. Process underfull rows in any order. Give the current row whole queued pieces until its total first reaches or exceeds one. If it overshoots by $u$, remove exactly $u$ from one **home** label of this row and enqueue that new piece. The overshoot is at most $b$, and the home label has mass at least $2b$.
3. The queued mass always equals the sum of remaining deficits after each processed row, so the final row finishes exactly and no piece remains. Each label transfers at most once. It has residual entries $x_i-u,u$ with $0\le u\le b$, whose $d$-th powers sum to at least $(x_i-b)^d+b^d$ by monotonicity on $[0,x_i/2]$.

All rows now sum to one and each column has the correct total. Use this matrix for every agent with independent private samples. If all residuals and $b$ are multiples of $1/L$, the construction stays on this grid, so $L$ equiprobable private tickets suffice whenever the thresholds are feasible over the reals.

### Complete the uniform formula

When $m>0$ the choice $K=\lceil n/m\rceil$ gives $1/K\le x\le2/K$ and hence $0\le b\le x/2$. Allocate the labels as evenly as possible to the $m$ bins. At most $K$ labels of demand $1/K$ go to each bin, proving attainability. If all labels strictly beat the formula, each component would contain at most $K-1$ labels by the strict version of the necessity proof. This would require $n\le m(K-1)$, contradicting the ceiling definition.

### Why a common allowance matters

For different $b_i$, necessity alone may be insufficient. Let $r=3$, $s_i=0$ and take

$$
x=(0.9,0.6,0.8,0.7),\qquad b=(0.45,0.05,0,0).
$$

These correspond to $p=x/3$. Demands $0.45,0.55,0.8,0.7$ fit in three bins. Yet the last two labels must occur in single separate rows, leaving capacities $0.2,0.3$ in those rows. The first two must therefore mark the third row, filling it exactly with $0.45,0.55$. The first label's remaining $0.45$ has to be split. Its power sum is strictly less than $2(0.45)^d$. Symmetrization shows the same impossibility for asymmetric agents.

## 3. Implementation and evidence

```sh
python uniform_signal.py --labels 5 --signals 8 --agents 3 --rows
python uniform_signal.py --weights 18 17 5 --signals 4 --spill 1/10 --rows
python uniform_signal.py --weights 18 17 5 --signals 4 --spill 9/100
python -m unittest -v test_uniform_signal
```

In the last two instances $rp=(1.8,1.7,0.5)$. Two residual bins must hold three items. The two smallest demands sum to $1.2-2b$, so $b<0.1$ is impossible. At $b=0.1$ the rows after the two pure states are $(0.8,0.1,0.1)$ and $(0,0.6,0.4)$. The threshold is exact.

[`uniform_signal.py`](uniform_signal.py) stores consecutive deterministic states as counts. `uniform_optimum` evaluates the uniform-label formula without building any rows. `uniform_plan` returns a sampler. `plan.draw(h,t)` takes a public state numbered from zero and a private integer in `range(plan.denominator)`, both uniform and independent. Each agent uses a separate private ticket at the same state.

For general integer weights `threshold_plan` scales the rational demands to integers and calls the [bounded packing solver](coordination.py). `feasible` gives a construction, `infeasible` means a lower bound excludes the threshold, and `inconclusive` leaves an unresolved search gap. The decision problem is strongly NP-complete even for $b=0$. Normalize a [3-Partition instance](https://hardness.mit.edu/drafts/2026-02-16.pdf#page=140) of total $rB$ by that total. All $s_i$ vanish and each item has size equal to the original weight divided by $B$. A feasible grouping is a polynomial certificate.

**Formal coverage.** [PowerTail](TensorCuts/PowerTail.lean) proves both concentration implications using tangent inequalities. [Components](TensorCuts/Components.lean) proves the conversion from overlaps to a packing. [Uniform](TensorCuts/Uniform.lean) proves the real-valued converse for different conditional samplers and the uniform-label upper bound (`uniform_upper`) under the displayed arithmetic conditions. The general Lean statement allows arbitrary positive demands and nonnegative tails. An integer column of mass $s_i>0$ can use integer part $s_i-1$, demand one and tail zero. The full construction, its grid property, the ceiling substitution and implementation are justified in writing.

[Tests](test_uniform_signal.py) optimize over 360,930 joint choices of local matrices across six finite grids, allowing every agent to choose a different matrix. They match the uniform formula. Another 732 grid-aligned threshold checks compare the general decision procedure to enumeration of three-column matrices. These are finite cross-checks, separate from the proofs.

**Related work.** The joint law of a public state and one output is a coupling with fixed marginals. [Kovačević, Stanojević and Šenk](https://arxiv.org/abs/1303.3235) study entropy of couplings. [Compton et al.](https://proceedings.mlr.press/v206/compton23a.html) give approximation guarantees for minimum-entropy coupling. The objective here uses a separate constraint on each output column and an exact common public law. No claim of priority or of performance in a trained policy is made.
