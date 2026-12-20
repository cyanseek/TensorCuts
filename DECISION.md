# A finite test for vanishing loss in product scheduling

[中文](DECISION.zh.md) · [Decision procedure](catalyst.py) · [Integer certificates](replication.py) · [Instances with any period](moduli.py) · [Lean](TensorCuts/Period.lean)

Can arbitrarily long blocks make an indivisible allocation as efficient as its two elementary lower bounds? The [gap dichotomy](POWERS.md) reduces this to a packing problem with **some number** of helper coordinates. Here we remove that unbounded quantifier. The test uses one-letter data. It takes account of both divisibility and edges between strong components.

### Try it

```sh
python catalyst.py --family 3 --helpers 6 --mode cycle
python catalyst.py --family 3 --helpers 2
python catalyst.py --family 3 --helpers 6 --mode cycle --proof | python catalyst.py --family 3 --helpers 6 --mode cycle --check -
python catalyst.py forced.json
python catalyst.py locked.json
python -m unittest test_catalyst test_replication
```

The first two commands have the same residual jobs and repetition period 3. A directed six-cycle with loops works. Two fully connected helper letters fail, giving a gap at least $1/165$ at every length. The third command checks the numerical certificate using only integer equalities, inequalities and congruences, then checks the graph conditions. A [different pair of examples](SHORTCUT.md) has period **one** and equal component sizes, yet different answers.

Input files use the [same format](forced.json) as [powers.py](powers.py). The implementation accepts positive integer weights, allowing rational weights after scaling. The decision is exact, with potentially exponential cost. It does not compute a shortest helper block in general. `free_copy_threshold` is sufficient for the numerical problem with freely interchangeable copies. It does not bound the number of helper coordinates in a restricted graph.

## Problem and finite test

Use the notation of [Powers](POWERS.md). The input and output alphabets are finite, positive input weights multiply across coordinates and eligibility must hold separately at every coordinate. Each whole input word must choose one output word. Divide the optimal peak by $A^n$, where $A$ is the larger of the largest atom and the fractional optimum at length one. Write the result as $P_n$.

Compute the maximal tight set $T$ of unit inputs after scaling. Its neighbors $P$ have the same cardinality. Write $B,Q$ for the remaining inputs and outputs. If either $T$ or $B$ is empty, $P_n\to1$. Otherwise fix any perfect matching from $T$ to $P$. Identify matched vertices. We get a directed graph $G$ on $T$ with a loop at each vertex. An arc means that the source helper can use the matched output of the target helper.

A **prefix** is a word of length $r$ over $T$. There is one job $(x,b)$ of weight $w_b$ for every prefix $x$ and every $b\in B$. It must be sent to $(y,j)$ where $x_i\to y_i$ in $G$ at every coordinate and $j\in Q$ is allowed for $b$. We seek load at most 1 at each such output. This is exactly the catalyst of [Powers](POWERS.md).

For each $j\in Q$, enumerate all vectors $v\in\mathbb N^B$ of eligible job counts that fit in one bin of capacity 1 at $j$. **Repetitions are allowed** because the copies come from different prefixes. Form one column $a=(e_j,v)$ per choice, where $e_j$ is the coordinate vector in $\mathbb N^Q$. Write $M$ for the resulting matrix, and $\mathbf 1$ for the all-ones vector on $Q\sqcup B$. Define

$$
\mathcal L=\{k\ge1:\ Mx=k\mathbf 1,\ x\text{ a nonnegative integer vector}\}.
$$

This is packing $k$ copies of each label into $k$ copies of each bin with no restrictions between the copies. The program may discard nonfull configurations when the total weight is $|Q|$, since all bins must then be full.

If $\mathcal L$ is nonempty, let $g=\gcd\mathcal L$. Call a label **critical** if it cannot be supplied in surplus while still covering one of every label on average. Precisely, take nonnegative real mixtures of configurations separately at each bin, of total coefficient one per bin. Among mixtures with every label total at least one, a critical label always has total one. Let $U$ be the set of critical labels. Write $J(S)$ if one copy of each label of $S\subseteq B$ fits together in one copy of $Q$.

Let $S$ be the set of vertices lying in singleton strongly connected components of $G$. Let $D$ consist of the vertices in $S$ whose **immediate** out-neighbors are all in $S$.

**Theorem.** For nonempty $T,B$, the limit $P_n\to1$ holds exactly when all of the following conditions pass.

1. $\mathcal L$ is nonempty.
2. Every prime factor of $g$ divides the size of **every** strongly connected component of $G$.
3. If some singleton component is a sink, $J(B)$ holds.
4. If $S\ne\varnothing$, $J(U)$ holds.
5. If $D\ne\varnothing$, then $J(U\cup\{b\})$ holds for each $b\notin U$ separately.

On success a catalyst exists for every sufficiently large $r$, and the loss goes to zero exponentially. On failure the loss is bounded below by a fixed positive number at all positive block lengths. For integer weights the bound $1/\max_i p_i$ suffices. The answer is independent of the chosen perfect matching, by equivalence to the original problem.

## Why the arithmetic part is finite

Feasibility of $Mx=\mathbf1$, $x\ge0$, is equivalent to $\mathcal L\ne\varnothing$ by rationality and clearing denominators. A negative certificate is a price vector $p$ with $p^T M\ge0$ and $p^T\mathbf1<0$.

For a feasible instance let $F$ be the set of columns positive in at least one feasible solution. Average finitely many rational solutions and clear denominators. This gives integers $u\ge0,K>0$ with $Mu=K\mathbf1$ and support exactly $F$. There is a price vector $p$ satisfying

$$
p^T\mathbf1=0,\qquad p^Ta=0\ (a\in F),\qquad p^Ta>0\ (a\notin F).
$$

Indeed, maximize the sum of the coefficients of columns outside $F$ subject to the same equations. The value is zero. An optimal dual vector has the required inequalities and equality on $F$ by the positive solution. [Linear programming duality](https://courses.csail.mit.edu/6.854/18/Notes/n12-duality.html) also gives the negative certificate. The implementation repeatedly maximizes the total on unseen columns until that maximum is zero.

Write $p=(h,-c)$. With the full list of columns, removing a copy of label $b$ from an active configuration gives another feasible column, so $c_b\ge0$. Here $h_j$ bounds the total $c$-price at bin $j$, with $\sum_j h_j=\sum_b c_b$. Hence $c_b>0$ forces criticality. Conversely if $c_b=0$, that reduced configuration is also active. Increase its multiplicity of $b$ back by one in a small positive fraction of the mixture, obtaining surplus. Thus $U=\{b:c_b>0\}$. In the full-volume optimization use $h_j=1,c_b=w_b$ for the critical set, making every label critical, independently of the prices for the reduced column list.

On $F$, find the smallest positive integer $g$ for which $Mz=g\mathbf1$ has a **signed** integer solution. Elementary integer column operations give an independent basis of the integer column span. Express $\mathbf1$ in that basis. The least common multiple of the coordinate denominators is $g$.

Here is a check requiring no trust in the column reduction. In addition to $z$, provide residues $v$ and modulus $m>0$ with

$$
v^T a\equiv0\pmod m \quad(a\in F),\qquad
m/\gcd(m,|v^T\mathbf1|)=g.
$$

Such a functional exists. If the coordinates of $\mathbf1$ in the basis are $b_i/g$, the gcd of the $b_i$ together with $g$ is 1. Choose integer coefficients $d_i$ with $\sum d_i b_i\equiv1\bmod g$. Prescribe values $d_i$ on the basis columns, extend linearly over the rationals and clear denominators by $m$. This gives $v$. Any feasible $k$ is supported on $F$ by the prices, so $g\mid k$.

Conversely write $k/g=aK+t$ with $0\le t<K$. For such a multiple, $g a u+t z$ realizes $k\mathbf1$ and is nonnegative for all sufficiently large $k$. Its counts on $F$ grow at least linearly in $k$. The explicit bound $K^2g\sum_i |z_i|$ suffices for nonnegativity. This proves that the signed period equals $\gcd\mathcal L$ and that every sufficiently large multiple occurs. [Lean verifies the certificate implications](TensorCuts/Period.lean).

We will also use a surplus version. At every sufficiently large multiple $L$ of $g$, assign $L$ configurations to each bin. We can arrange total count $L$ for each critical label and at least $(1+\delta)L$ for every other label, with a fixed $\delta>0$. Start with the preceding positive counts. For each noncritical $b$, change a small linear number of its active reduced configurations back to configurations containing the extra $b$. Use disjoint copies, possible since there are only finitely many labels. Bundle one configuration per bin arbitrarily into each of $L$ packages.

## Necessity

If $r=0$ works, $J(B)$ holds, $g=1$ and all the conditions follow. Suppose a positive $r$ works.

For every nonempty forward-closed vertex set $Z$, jobs with prefixes in $Z^r$ stay inside $Z^r$. Discard other jobs. Hence $|Z|^r\in\mathcal L$, including for $Z=T$. Every prime dividing $g$ divides $|Z|$. The forward closure of a component and that closure with the component removed are both forward-closed, counting the empty set as size zero. Taking the difference proves condition 2. A singleton sink gives a fixed prefix, proving condition 3.

At each prefix the sum of the $c$-prices sent is $\sum_b c_b$. The price received is at most $\sum_j h_j$, the same number. Equality of the totals forces equality separately at every prefix. Give components increasing integer levels in a topological order and add levels across positions. Price times level cannot decrease, and its sum is conserved. Every job with positive price therefore stays in the same component at every coordinate.

A prefix in $S^r$ must consequently keep one copy of every label in $U$. This gives condition 4. A prefix made by repeating any letter of $D$ can send jobs only to $S^r$. For each noncritical label its destination must accommodate that label together with $U$, proving condition 5.

## Sufficiency

If $J(B)$ holds use the identity at every prefix. Otherwise there is no singleton sink. We give a construction for every sufficiently large $r$. All constants below may depend on the one-letter instance. If $S$ is empty, skip the handling of prefixes with few nonsingleton letters.

### 1. Where the exceptional prefixes send jobs

Write $C=T\setminus S$ and $E=S\setminus D$. A prefix is **large** if at least $\alpha r$ positions lie in $C$, and **small** otherwise. Here $\alpha>0$ is a sufficiently small constant. The critical jobs at each small prefix stay there. Condition 4 allows this.

Every nonempty subset of $S$ expands strictly into $T$, since loops keep the subset and some arc must leave it. Otherwise that closed subset would contain a singleton sink. For the same reason every nonempty subset of $D$ expands strictly into $S$. By fractional Hall there are row-stochastic transition matrices on these two sets, following the arcs, with every column sum at most some $\gamma<1$. Omit an empty domain. We can ensure that each letter of $E$ sends probability at least $\eta>0$ to $C$ in the $S$ transition. Mix in a sufficiently small fixed amount of any such choice at those rows, preserving the strict column bounds.

Use the following counting estimate twice. Apply one of these transitions on its domain and use the identity off it. Among input words with at most $\theta r$ letters off the domain, the sum of transition probabilities to any particular output word is at most

$$
\left[z^{-\theta}(\gamma+z)\right]^r,\qquad 0<z<1.
$$

Give each off-domain input letter weight $z$, sum over all inputs, and factor the product. The identity contributes at most $z$ to each weighted column, and every included word has weight at least $z^{\theta r}$. Fix $z$ with $\gamma+z<1$. The bound decays exponentially for sufficiently small $\theta>0$.

Choose $\tau>0$ small and then $0<\alpha<\eta\tau/2$ small enough that the estimate decays for $\theta=\tau+\alpha$ and for $\theta=\alpha$. Also take $\tau+\alpha<1$. If $S$ is empty any $0<\alpha<1$ suffices.

* Small prefixes with fewer than $\tau r$ letters from $E$ have fewer than $(\tau+\alpha)r$ letters outside $D$. Use the $D$ transition. It preserves the number of $C$ positions. Even after counting one job for every noncritical label the resulting column sums are below 1 for large $r$. Hall assigns those jobs to **distinct small prefixes**. Each destination can add its single extra job by condition 5. If $D$ is empty this class of sources is empty.
* The other small prefixes have at least $\tau r$ letters from $E$. Use the $S$ transition. The expected number of $C$ letters in the output is at least $\eta\tau r$. The probability of a large output is therefore at least $\eta\tau-\alpha>0$, since the count never exceeds $r$. Condition each such row on a large output. The resulting kernel $R$ has row sums one, and column sums exponentially small by the estimate for $\theta=\alpha$ divided by a constant. These rows will be used only for noncritical jobs.

### 2. Distributing packages inside large components

Partition large prefixes by the ordered list of their strong components. Each block has size $L$ equal to the product of the component sizes, at least $2^{\alpha r}$. If $S\ne\varnothing$, condition 2 gives $g=1$. Otherwise each component size contains every prime divisor of $g$, so $g\mid L$ for large $r$. Use the $L$ packages constructed above in each block.

For each component take a doubly stochastic matrix positive exactly on its internal arcs. Such a matrix is an average of the identity and permutations given by directed cycles, one cycle covering each nonloop edge. A singleton uses the identity. In nonsingleton components every row has at least two positive entries. Let $\lambda<1$ bound their largest entry and $a>0$ bound all positive entries from below. Let $W$ be the blockwise product of these matrices. Its rows and columns sum to one.

Independently in each block, assign the packages by a uniform permutation. Write $v_{yb}$ for the number of slots of label $b$ in the package at $y$. We need simultaneous concentration for these probability vectors on the large destinations:

* every row $W_x$,
* every such row with one output coordinate fixed to any letter of that component, using the original product on the other coordinates,
* every row of $R$, even when its support crosses many blocks.

All their maximum atoms are exponentially small. For the first two kinds they are bounded by $\lambda^{\alpha r-1}$, and for the last kind by its maximum column sum. For a fixed vector $p$ and label $b$, the mean of $\sum_y p_y v_{yb}$ is 1 on critical labels and at least $1+\delta$ on the others.

Here is a direct bound for sampling without replacement. Write $M_0\ge1$ for a constant bounding every package count. Expose all positions in decreasing order of $p_y$. In the conditional expectation martingale, the increment at a position is the observed count minus its current block mean, multiplied by the current weight minus the **average of the remaining weights in that block**. The last increment in a block is zero. Its absolute value is bounded by $M_0 p_y$ by the chosen order. Thus [Azuma–Hoeffding](https://www.cs.cmu.edu/~avrim/Randalgs11/lectures/lect0321.pdf) bounds the probability of deviation greater than $\epsilon=r^{-2}$ by

$$
2\exp\left(-\frac{\epsilon^2}{2M_0^2\max_y p_y}\right).
$$

The failure probability is doubly exponentially small in $r$ and there are only exponentially many tests. Fix an assignment passing all of them.

### 3. Filling the slots integrally

For a noncritical label, combine the rows of $W$ and $R$. For each source row $p$ send unit mass proportionally to $p_y v_{yb}$. Its normalizing sum is at least $1+\delta-\epsilon$. The total received at $y$ is at most $v_{yb}(1+o(1))/(1+\delta-\epsilon)\le v_{yb}$, since the columns of $W$ sum to one and those of $R$ are exponentially small. Hall's theorem, duplicating a destination for each slot, gives an integral assignment.

For a critical label fix a large block of size $L$. There are exactly $L$ slots. Use the matrix $W_{xy}v_{yb}$. Its column sums are $v_{yb}$ and each row sum is within $\epsilon$ of one. We prove Hall in the direction from slots to inputs. Given a subset $Y$ of destinations, let $A$ be all inputs with a positive transition to some member of $Y$. The row total on $A$ exceeds $|A|$ by at most

$$
\epsilon\,\min(|A|,|A^c|),
$$

using the exact total $L$ for the second bound. We need at least this much mass going from $A$ to $Y^c$.

Join two input prefixes if they differ in one coordinate along an internal arc in either direction. For any $x\in A$ with such a neighbor $x'\notin A$, choose a letter reachable from both in that coordinate. One endpoint of the arc works by reflexivity. Fix that output letter and vary the other coordinates according to the row for $x$. Every resulting output with positive probability is also reachable from $x'$, hence outside $Y$. By the one-coordinate test this accounts for at least $a(1-\epsilon)$ mass from $x$.

There are at least $\min(|A|,|A^c|)/(2r|T|^2)$ such inner boundary points. To see this, connect each ordered pair in $A\times A^c$ by changing coordinates in order, using fixed simple paths in the undirected component graphs. Record the last vertex inside $A$ at the first crossing, the coordinate, both original endpoint letters there, and the unused letters of the pair elsewhere. At earlier coordinates the recorded vertex already has the final letter, and at later ones it still has the initial letter. Thus the record reconstructs the pair. There are at most $r|T|^2 L$ records per boundary point. Use $|A||A^c|\ge L\min(|A|,|A^c|)/2$.

For large $r$ the leakage is at least the required row excess since $\epsilon=r^{-2}$. Therefore $\sum_{y\in Y}v_{yb}\le |A|$. This suffices for every subset of slots by taking its set of destinations. Hall fills all critical slots. [Lean checks the row-excess, crossing-count and matching implications](TensorCuts/Leak.lean).

Finally use the bin placements in each package for the labels assigned to its slots. Unused slots may be discarded. Each assigned job respects both the helper arcs and its bin constraint. Together with the small prefixes this gives a catalyst and completes the proof.

## Every period occurs

Here is a family with $\mathcal L=d\mathbb N_{>0}$ for **each** $d\ge2$. Create two halves of $d$ signals each, called $L_i,R_i$ for $0\le i<d$. Each half has $d-1$ unit jobs allowed everywhere in that half. For each color $i$ create two light jobs. Their two allowed sets are the two halves after exchanging $L_0$ and $R_i$. Both jobs of a color have the same weight. The light weights sum to one when counted **once per color**.

Choose the following integer sizes and divide by the sum of the $d$ sizes:

$$
m=d+1,\qquad H=d\,m^{d-1},\qquad s_i=H+m^i.
$$

A full bin of lights contains exactly one job of each color, even if replicas of the same job are available. Indeed $\sum_i m^i<H$, so $d+1$ lights are too many. At most $d-1$ lights weigh at most $(d-1)(H+m^{d-1})<dH$. With exactly $d$ lights, base-$m$ digits have no carries and force one of each.

The total load is $2d$, and the unit jobs expand strictly. For $k$ copies, every bin must be full. Write $r_v$ for the number of slots at signal $v$ filled by lights. The left and right sums each equal $k$. For every $i$ the left sum after the swap also equals $k$, because the corresponding light job occurs $k$ times. Hence $r_{R_i}=r_{L_0}$ for every $i$, and $k=d\,r_{L_0}$. Conversely for a multiple of $d$, leave $k/d$ light slots at each signal. Fill each with all colors and use the rest for unit jobs. This also proves fractional feasibility by averaging. [Lean checks the size and swap equations](TensorCuts/Palette.lean). [An explicit assignment](moduli.py) realizes every multiple.

Add a disjoint set of $a$ unit helpers, each eligible for all $a$ helper signals. The minimum helper length is the least $r$ with $d\mid a^r$, if one exists. If the helper graph is any reflexive strongly connected graph of size $a$, existence still holds precisely when every prime factor of $d$ divides $a$, by the theorem. This last assertion does not give the minimum length for a sparse graph.

### Scope and related work

The four-signal case is related to the [two-weight graph-balancing example](https://arxiv.org/abs/2608.13318) discussed in [Masks](MASKS.md). [Wu's result on unbounded denominators](https://aixiv.online/abs/2612.02328) concerns the conventional restricted-assignment configuration LP with **sets** of jobs. Here one bin can receive several copies of one label, and the question concerns powers of an additional eligibility graph. For example, in the equal-light four-signal case the multiset period can already be one despite failure at one copy. The argument does not assert priority or an improved approximation ratio for general restricted assignment.

[Period.lean](TensorCuts/Period.lean), [Leak.lean](TensorCuts/Leak.lean) and [Palette.lean](TensorCuts/Palette.lean) cover the indicated implications. The component decomposition, concentration and full synthesis above are written proofs. [Tests](test_catalyst.py) cover all 64 reflexive graphs on three helpers for the four-job example, independent searches at one and two helper positions, the two shortcut instances, the prescribed periods and explicit batches. [Certificate tests](test_replication.py) compare 384 small column systems to direct enumeration and reject altered witnesses. The Python implementation and the complete theorem have not been end-to-end verified in Lean.
