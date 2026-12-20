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

## The precision tradeoff when the law may be chosen

Fix $C>1$ and allow any sequence of query laws with $\max\pi_{ij}\le C/d^2$. If both width caps are $\lfloor d^a\rfloor$ for $a\ge0$, then the **least exponent for some such law** that permits any fixed gain over loss one is

$$
\gamma_{\rm favorable}(a)=\max(0,1-a),\qquad 1+b/q=d^{\gamma+o(1)}.
$$

For the lower bound keep $b/q$ in the displayed determinant inequality. It gives $(m+v)(1+b/q)\ge c(C,\eta)d$ since $1-\log_2(1+\sqrt{1-\eta/2})>0$. Also $\gamma\ge0$.

For attainability, [fold the product list](PRECISION.md) of the crossed bank into groups of size $L=\lceil v/\lfloor d^a\rfloor\rceil$. Apply the transformation to the **entire binary score table**, including its false positives. It changes each row by at most $1/d$ in absolute sum. The width cap holds with $L\le d^{\max(0,1-a)+o(1)}$ and stride $O(q+\log d)$. This works even at fixed $q=1$. Pad the precision if needed. On the support the squared row loss is at most $1/d^2$. Elsewhere it is at most $(\sqrt{d+1}+1/d)^2$ by the triangle inequality. Hence even the full-support mixture above has loss tending to zero. Its two marginals stay uniform. This does **not** determine the [uniform-query exponent](PRECISION.md).

### A shorter stride for matchings

For a fixed candidate only one ordered pair of colors can contribute. Within a group of radix $H=2^s$ a negative shift by $h$ contributes precisely $H^{-h}$, a positive shift vanishes modulo $2^q$ for $s\ge q$, and a zero shift gives the original hit. For each fixed $l$ the left color is determined. For each shift the right color then determines at most one $k$ since its edges form a matching. If the degree is $r$, at most $r$ choices of $l$ occur. Thus the absolute row tail is at most $r/(H-1)$ and its squared Euclidean norm at most $r/(H^2-1)$. Taking $H-1\ge dr$ suffices for the same row guarantee.

```sh
python fold_induced.py
python fold_induced.py --sparse
```

At $d=64$ and $q=1$, grouping 144 channels into 16 reduces the required fractional bits for these two sufficient designs from 208 to 88 when using the matching bound. The [program](fold_induced.py) checks 114,688 products, of which 50,432 give nonzero tails. In the shorter design the maximum absolute row tail is about $0.005860$, and the supported mean squared row loss is about $3.82818\cdot10^{-7}$. These are design costs and exact-arithmetic measurements rounded for display. Minimality of the finite bit counts is open.

## Lean verification

* [Induced.lean](TensorCuts/Induced.lean) proves exact scores on supported queries, the total loss identity (equivalently, total loss plus $d^2$ equals $\sum_t r_t^2$ plus twice the missing count), the midpoint argument, and the composition with general width folding.
* [Shell.lean](TensorCuts/Shell.lean) constructs the lifts, greedy coloring, and midpoint code. For an integer band of width $R$ it uses the bound $3^t d(1+\sum_a c_a)^R$. To count a ball, permit $R$ edits each changing one coordinate or doing nothing. This also has the required exponent.
* [Torus.lean](TensorCuts/Torus.lean) proves the finite variance bound by swapping one coordinate between two copies. The theorem `TensorCuts.Induced.regular_lookup` produces a regular support of degree $r$ with $(d-r)w^2\le td c^4$, a bank with $R\le2w$, zero supported loss and at most $d+1$ loss per row. The general finite parameters are a positive-alphabet product, a common coordinate-size bound $c$ and any real $w\ge0$. [Audit](Audit.lean) lists the statements.

[The finite common-width converse](DETERMINANT.md) is formalized through the weighted inequality in [QueryBound.lean](TensorCuts/QueryBound.lean). The asymptotic parameter choice and limits, mixture bounds and shorter-stride refinement are written arguments. The counterexample itself needs no general tensor lower bound. This is a statement about a query distribution in a fixed bilinear model. It gives no inference-time or storage guarantee for a trained model and makes no priority claim.
