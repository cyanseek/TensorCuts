# Near-uniform queries can defeat the two-bank lookup lower bound

[中文](INDUCED.zh.md) · [Construction](induced.py) · [Tests](test_induced.py) · [Index](README.md)

**A bound on the largest query probability cannot replace independence.** This gives a negative answer to the question about individual query probabilities in [P. Feng, §20.1, p. 133](https://arxiv.org/pdf/2612.21913#page=133). The proof combines an induced matching decomposition with the crossed pairing of the retrieval bank.

## Statement

For every sufficiently large $d=2^n$ there is a query law $\pi$ with both marginals exactly uniform,

$$
\max_{i,j}\pi_{ij}=(1+o(1))/d^2,\qquad
\operatorname{TV}(\pi,\mathrm{Unif})=o(1),
$$

and a single table that is **exact on every supported query**. Its first bank is zero, its second width is $v=d^{1+o(1)}$, and its scores are binary even before decoding. One integer bit and no fractional bits suffice. There are also **full-support** laws with the same marginal and asymptotic guarantees and loss tending to zero.

In particular this works with both caps $\lfloor d^{6/5}\rfloor$ for large $d$. The exponent pair is strictly inside the circle because $2(6/5)^2<4$. For every fixed $C>1$ the pointwise bound $C/d^2$ holds eventually. At $C=1$ it forces uniformity.

## What is being predicted?

Use [Feng (14.1) and §18.4](https://arxiv.org/pdf/2612.21913#page=120). The query is $(i,j)$ and the candidate is $(k,l)$. The score and the loss are

$$
X_{ijkl}=\sum_{a=1}^m A^a_{ij}B^a_{kl}+\sum_{t=1}^v C^t_{il}D^t_{jk},
\qquad Y_{ijkl}=[i=k][j=l],
$$

$$
L_\pi(U)=\sum_{i,j}\pi_{ij}\sum_{k,l}|U_{ijkl}-Y_{ijkl}|^2.
$$

Here $X$ is on the $2^{-b}$ grid and $U-X$ is entrywise divisible by $2^q$. We take $U=X$ with the fixed unsigned decoder. The zero output costs one. Each row is checked on **all** candidates, including candidates outside the query support.

## From colors to scores

Let $E$ be a bipartite graph on the two copies of the alphabet. Color its edges so each color is an induced matching. Distinct edges of one color have distinct endpoints and neither cross edge belongs to $E$, even in a different color. Use one product per color,

$$
C^t_{il}=[(i,l)\in E_t],\qquad D^t_{jk}=[(k,j)\in E_t].
$$

An entry is one precisely when $(i,l)$ and $(k,j)$ are edges of the same color. No entry exceeds one because edge colors are unique. When $(i,j)\in E$, the induced condition forces these two edges to coincide. Thus $k=i$ and $l=j$. The matching candidate always scores one, from the unique color of $(i,j)$. This proves exactness on the uniform law on $E$.

An ordinary matching alone would fail. In a complete $2\times2$ graph, coloring the two diagonal edges alike makes a false positive on an off-diagonal query.

The graph ingredient has a precedent in [Alon, Moitra and Sudakov, *Nearly Complete Graphs Decomposable into Large Induced Matchings and their Applications*, §2](https://arxiv.org/pdf/1111.0253#page=4). Their dense graphs already suffice for a pointwise counterexample by taking the bipartite double cover and splitting each matching into two orientations. We give the details of a regular version for every dyadic alphabet to obtain uniform marginals as well.

## A regular construction

Let $k=\max(1,\lfloor(\log_2 n)/16\rfloor)$ and $t=\lceil n/k\rceil$. Split the $n$ bits into $t$ blocks of $k$ bits except possibly a shorter last block. Read the blocks as coordinates on a product of cyclic groups of orders $c_a$ with $\prod_a c_a=d$ and $c_a\le c=2^k$. Represent each coordinate by an integer from zero to $c_a-1$.

For two labels $x,y$, let $D(x,y)$ be the sum of squared shortest cyclic differences. Under independent uniform labels the summands are independent and each is at most $c^2$. Write $\mu=\mathbb E D$ and $w=c^2 t^{2/3}$. Keep the edge $(x,y)$ when

$$
\mu-w\le D(x,y)\le\mu+w.
$$

The missing fraction is at most $tc^4/w^2=t^{-1/3}$ by Chebyshev. Translation invariance makes both degrees constant. Write $p=|E|/d^2$. Uniform sampling on $E$ gives both uniform marginals, maximum mass $1/(p d^2)$, and total variation $1-p$ from uniform. Its mutual information in bits is just $\log_2(1/p)$, also tending to zero.

### Coloring the shell

For each edge choose a nearest integer lift $z$ of $y$ coordinatewise relative to $x$, breaking ties by retaining the original coordinate if possible. Thus $D(x,y)=\lVert x-z\rVert^2$. First group by the ordinary integer vector $s=x+z$. Each coordinate of $s$ has at most $3c_a$ possibilities, so there are at most $3^t d$ groups.

Within a group, greedily give different colors to edges whose left endpoints have squared **ordinary** distance at most $2w$. Use disjoint color sets in different groups. If $(x,y),(x',y')$ have the same color and are distinct, then $x+z=x'+z'$ and $\lVert x-x'\rVert^2>2w$. The midpoint identity gives

$$
D(x,y')\le\lVert x-z'\rVert^2
=\tfrac12(\lVert x-z\rVert^2+\lVert x'-z'\rVert^2)-\lVert x-x'\rVert^2
<\mu-w.
$$

The same bound holds with the endpoints interchanged. Neither cross edge is present. This also excludes any shared endpoint.

At fixed $s$, each left endpoint occurs at most once, since $z=s-x$ determines $y$. A neighbor within squared distance $2w$ differs in at most $r=\lfloor2w\rfloor$ coordinates. The greedy color count per group is at most

$$
\sum_{h=0}^{\min(r,t)}\binom{t}{h}(c-1)^h \le (r+1)(tc)^r .
$$

Here $c\le n^{1/16}$ for large $n$, $t=O(n/\log n)$ and $r=O(n^{1/8+2/3})$. Hence $t=o(n)$ and $r\log(tc)=o(n)$. The total is at most $d\,2^{o(n)}$. Each color has size at most $d$, so it also takes at least $pd$ colors. This proves the width claim.

## Full support and the cost of exceptional rows

For a missing query each color contributes at most one hit, and at most $d$ colors touch the left endpoint. Its desired score is absent and all its hits are false positives. Thus every row has loss at most $d+1$. Replace $\pi$ by

$$
\pi'=(1-d^{-2})\pi+d^{-2}\mathrm{Unif}.
$$

Every query now has positive probability. The loss is at most $(d+1)/d^2$. In fact if $r_t=|E_t|$, the **uniform** loss before reweighting is exactly

$$
\frac{d^2-|E|+\sum_t r_t(r_t-1)}{d^2}.
$$

Each ordered pair of distinct same-color edges creates a different false positive. By Cauchy–Schwarz the displayed loss grows as $d^{1-o(1)}$ for the construction. This is compatible with the uniform lower bound. The row losses have no dimension-independent bound. With any fixed row-loss cap $K$, changing the law could change loss by at most $K\operatorname{TV}(\pi,\mathrm{Unif})$.

## The smallest possible common width exponent

For any laws with $\max\pi_{ij}\le C/d^2$ for a fixed $C$, if $b/q$ stays bounded and $m+v=o(d)$, the optimal loss tends to one. This is the converse at the exponent level when the law may be chosen favorably.

Indeed suppose the loss is at most $1-\eta$, $0<\eta<1$. The queries with squared row error at most $1-\eta/2$ have mass at least $\eta/(2-\eta)$, by the nonnegativity of loss. Some fixed $i$ therefore has at least $\eta d/(C(2-\eta))$ such second labels, say the set $J$. Set $k=i$ and restrict $j,l$ to $J$. The target is an identity of size $N=|J|$. Each product from **either** bank has matrix rank at most one there. The restricted relative norm error is at most $a=\sqrt{1-\eta/2}<1$. By the [determinant bound used in Feng §14.2](https://arxiv.org/pdf/2612.21913#page=95),

$$
\frac{m+v}{N}\ge(1-a^2)\frac{q-\log_2(1+a)}{q+b}.
$$

This stays positive, a contradiction. Hence common-width exponent one is attainable and no smaller exponent permits a fixed improvement. This leaves the precise subpolynomial factor undetermined.

## Checks and scope

```sh
python induced.py
python induced.py --bits 2 2 2 --band 3 6
python -m unittest -v test_induced
```

For six binary coordinates and distances 4 or 5, $d=64$, the 1,344 edges give degree 21 and use 144 colors. There are 12,480 false positives outside the support and none inside. The losses under the supported, uniform and full-support mixture laws are respectively $0$, $119/32$ and $119/131072$. The code lists all nonzero scores by ordered edge pairs. The tests also enumerate the entire four-index table on smaller tori.

The proof is written and the finite tests use exact arithmetic. No general tensor lower bound is needed for the counterexample. The common-width converse invokes the cited one-matrix bound. This is a statement about a query distribution in a fixed bilinear model. It gives no inference-time or storage guarantee for a trained model and makes no priority claim.
