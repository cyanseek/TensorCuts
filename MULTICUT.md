# What does one missing pairing cost in three-field lookup?

[中文](MULTICUT.zh.md) · [Rank tests](RANKTESTS.md) · [Exact arithmetic](multicut.py) · [Tests](test_multicut.py)

A query has three fields and an address has their three counterparts. A product reads one terminal from each pair on one side and the remaining terminals on the other. There are four possible splits. If all four are available, the sharp common width exponent is $\sqrt3$. **Removing any one raises the exponent to 2.** In particular, at total width $\lfloor d^{9/5}\rfloor$ all four suffice for exact integer lookup for large $d$, while even the best modular score table using only three has relative error tending to one at bounded fractional-to-integer bit ratio. The latter conclusion holds for every allocation of that total.

More generally, give one designated bank exponent $a$ and the other three exponent $c$ apiece. In the exponent convention below the exact success region is

$$
\boxed{\qquad a\ge3\quad\text{or}\quad a^2+3c^2\ge12.\qquad}
$$

The lower bounds use the written arithmetic tensor geometry theorems. The construction uses the integral shifted crossing theorem. We give the reductions and calculations below. Neither the external theorems nor the complete asymptotic argument are formalized here.

[Compare two allocations](PROFILES.md) on the same four splits at exactly $d^2$ total width. One retrieves exactly. For bounded $b/q$ the other has optimal relative error tending to one. For four exponents each at least 1, the sharp threshold is 12 for their sum of squares.

[Shortlist recall](SHORTLIST.md) is also limited. Use any three splits on three fields, at most $d^{1.8+o(1)}$ products per bank, $d^{o(1)}$ total bits and at most $d^{0.1+o(1)}$ wrong candidates per query on average. Listing nonzero modular scores gives recall at most $d^{-0.05+o(1)}$. [Finite Lean reduction](TensorCuts/ListChannels.lean) · [Build and check the factors](shortlist.py)

## Model and baseline

For fixed $k$, set $d=2^n$. Write $z_{i,+}=x_i$ and $z_{i,-}=y_i$ for query and candidate labels from $[d]$. Set $z_s=(z_{i,s_i})_{i=1}^k$ for a sign vector $s$ considered up to global reversal. With allowed signs $B$, define

$$
Y(x,y)=\prod_{i=1}^k [x_i=y_i],\qquad
X(x,y)=\sum_{s\in B}\sum_{h=1}^{m_s} A_{s,h}(z_s)\,B_{s,h}(z_{-s}).
$$

Each $h$ is shared only by the two factors in its bank. Both factors can be arbitrary real tables. We require $X\in2^{-b}\mathbb Z$ and $U-X\in2^q\mathbb Z$ entrywise, with integers $b\ge0,q\ge1$. We minimize $\epsilon=\|Y-U\|_F/d^{k/2}$ over the factors and even over all representatives $U$. Returning zero has error 1. An exact integer construction works with $b=0$ and unsigned decoding at every $q$. Width measures products, with no charge for the sizes of the factor tables. No training, intermediate rounding, latency or parameter count is modeled.

An exponent cap $\rho_s$ allows $m_s\le d^{\rho_s+o(1)}$. A missing bank has exactly zero terms. We distinguish it from exponent zero. At a boundary we allow subpolynomial overhead. We do not assert that exactly $\lfloor d^{\rho_s}\rfloor$ terms always suffice there.

* [Rossman and Zhu](https://doi.org/10.4230/LIPIcs.ITCS.2026.113) use partial-transpose rank. Here each bank is a matrix of rank at most $m_s$ after the appropriate partial transpose.
* [Sra, Theorems 1.1 and 3.2, `4](https://hexagonmath.org/pdf/2611.01066v1#page=5) gives the exact all-cuts exponent, including unequal field sizes, conditional on the cited price and crossing results. His weights are field sizes. That total-rank threshold alone does not rule out three banks of exponent $9/5>\sqrt3$.
* [Feng, ``14.3–14.6 and 20.1](https://arxiv.org/pdf/2612.21913#page=96) proves a two-field modular threshold, gives a simultaneous rank test example and asks how to place several competing branches. Fixing a matched field in the three-bank example leaves both orientations of the remaining two fields. Their sharp common exponent $\sqrt2$ is smaller than $9/5$. The condition below keeps the sign of **every** bank in one placement, then uses Feng's fixed-modulus amplification.
* The distinction studied here is a separate budget for each split, including deletion, under simultaneous size and divisibility errors. A [single choice of integer factors](RANKTESTS.md) already passes all raw coordinate-submatrix rank tests at width $d$ per remaining bank. This does not fit the scores.

## A placement criterion for any fixed set of allowed splits

Take unit vectors $u_i$ in a real Euclidean space. Set $v_s=\sum_i s_i u_i$. If

$$
\|v_s\|>\rho_s\quad\text{for every allowed }s, \tag{1}
$$

then the optimal relative error tends to one for $1+b/q=d^{o(1)}$. Equivalently one can seek a positive semidefinite matrix $G$ with diagonal 1 and $s^{\mathsf T}Gs>\rho_s^2$ for every allowed $s$. A rank bound on $G$ limits the placement dimension. For fields of sizes $2^{n\lambda_i+o(n)}$ use vectors of lengths $\lambda_i>0$ instead and normalize by the square root of the product of the sizes.

**Price gap.** Put the terminals at $\pm u_i$. Each target equality is a wire of dimension $d$ and length 2. Its price is $2n$. Gathering all terminals at 0 also costs exactly $w=2kn$, so every tensor on these legs has price at most $w$. For bank $s$, send its two sets of inputs to hubs $\pm t e_s$, where $e_s=v_s/\|v_s\|$. Join the hubs by its channel index. Contracting the two factors at these hubs gives price at most

$$
2n\sum_i\|s_i u_i-t e_s\|+2t\log_2 m_s .
$$

Ignore zero banks. At $t=0$ the bound is $w$. Its leading derivative divided by $2n$ is $\rho_s-\|v_s\|$ or smaller. Since $B$ is finite, (1) gives a common fixed positive price saving $g n$ for all large $n$. For unequal sizes place the terminals at the unit directions of the vectors and weight each spoke by its own log size. Repeated sites can be grouped. The hub sites have only scalar outputs and may be dropped before adding the banks.

Write $P$ for the supremum of the ordinary log spectral values at these sites. The sum costs at most $\Delta\log_2|B|$ over the largest term, with $\Delta$ the price of a single binary label shared by all terminals. Sending one bit to each terminal from 0 gives $\Delta\le2k$. Thus the gap $\Lambda=w-P(X)$ grows linearly in $n$. Here and below the sum and product estimates apply to each compatible price before taking the supremum.

**What the arithmetic step adds.** A gap for exact linear maps alone does not control $U$. Use [Arithmetic tensor geometry, Theorem 5.8](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1274-L1281) for the dimension and [Theorem 8.1](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2031-L2064) for $Y=X+G_0+L$, where $G_0=U-X$ and $L=Y-U$. Gathering bounds even the unrestricted divisible correction by $w$ in price. Both excess costs therefore vanish. With $\alpha=\log_2(1+3\epsilon)$, $\beta=b/(b+q)$ and $\theta=1-\beta-\alpha$, this gives, when $\theta>0$,

$$
\theta\Lambda\le\Delta H_2(\theta,\alpha,\beta). \tag{2}
$$

$H_2$ is Shannon entropy in bits. Without this comparison the geometric argument here stops at exact computation over a field.

For completeness, apply the [power argument of Feng, Lemma 14.3b](https://arxiv.org/pdf/2612.21913#page=100) with $V=Y-G_0$. In $r$ copies use main term $Z_r=V^{\otimes r}-L^{\otimes r}$. The other two terms are $Y^{\otimes r}-V^{\otimes r}$ and $L^{\otimes r}$. The first is still divisible by $2^q$, and $Z_r$ has at most $rb$ fractional bits. Telescoping $V-L=X$ gives $r$ terms, each containing $X$ once. The other factors cost at most $w$ each by gathering. Hence $rw-P(Z_r)\ge\Lambda-\Delta\log_2 r$. Assume $\epsilon\le1-\eta$ along a subsequence for some $\eta>0$. Take $r=n^2$, $t=q/(rb+q)$ and $u=\log_2(1+3\epsilon^r)/t$. Then $u\to0$. Apply (2) to the powers and divide by $t$ to get

$$
(1-u)(\Lambda-\Delta\log_2 r)
 \le\Delta\left(H_2(t,1-t)/t+H_2(u,1-u)\right)
 \le\Delta(\log_2(e/t)+1).
$$

The right side is $o(n)$, a contradiction. An identically zero main term cannot help because every target 1 is at least distance 1 from a multiple of $2^q$. This argument also works if $\limsup \log_2(1+b/q)/n<\liminf\Lambda/(n\Delta)$.

**Optimality within the two-hub price calculation.** Allow arbitrary terminal locations $a_i,b_i$ and arbitrary hubs $p,q'$ for one bank. Take $u_i$ to be the unit direction of $a_i-b_i$ (any unit vector if they coincide). For the two terminals $l_i,r_i$ in the order chosen by $s$, projecting $l_i-r_i$ onto $s_i u_i$ gives

$$
\sum_i\|a_i-b_i\|
 \le\sum_i(\|l_i-p\|+\|r_i-q'\|)+\|p-q'\|\|v_s\|.
$$

If $\rho_s\ge\|v_s\|$, the network cost with this cap cannot undercut the target at leading order. Thus (1) exactly captures the strict placement test for this network bound, including off-center placements. Failure of (1) alone is not an algorithm.

In the plane, three unit directions admit signs giving norm at most 1. Reverse some vectors and order them in a semicircle. If the extreme angles differ by $2h\le\pi$, their sum is $2\cos h$ times a middle direction $e$. The remaining vector has dot product at least $\cos h$ with $e$. Subtract it and square to get at most 1. So **even the best planar placement in this test** cannot exclude four banks at exponent $3/2$. Three perpendicular axes give length $\sqrt3$ for every sign and do exclude them. This dimension comparison concerns the stated two-hub construction.

## Exact budgets for three fields

Label the exceptional sign $+++$. Permuting terminals within pairs allows this choice. For $a<3$ and $a^2+3c^2<12$ choose

$$
(a^2-3)/6 < z < \min\{1,(3-c^2)/2\}.
$$

The Gram matrix with diagonal 1 and all other entries $z$ is positive definite since $-1/2<z<1$. The squared lengths are $3+6z$ for the exceptional sign and $3-2z$ for all others. Criterion (1) applies. For a genuinely absent exceptional bank the other three reach squared length 4 at $z=-1/2$, the planar regular hexagon of terminals.

For the upper bound use [shifted crossing, Theorem 4.1](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/curvature.tex#L19-L40) and its [integer construction](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/crossing-appendix.tex). Two independent equality wires of exponents $p,r>0$ can be replaced by a sum over the two orientations, with positive squared width exponents $u,v$ satisfying $u+v=2(p^2+r^2)$. Take shift $(u-v)/2$. A width exponent $w$ means a shared index of size at most $d^{w+o(1)}$. For a larger required input by a subexponential factor, take the first construction size covering both input dimensions and restrict both ends of each wire. That size divided by $n$ tends to one by the positive rates. At the second crossing one may pad a smaller intermediate alphabet to the specified rate.

If $a\ge3$, just enumerate all $d^3$ matches there. Otherwise set

$$
y=(12-a^2)/3\le c^2,\qquad U=(a^2+y)/2-1,\qquad V=y-1 .
$$

Then $U+V=4$, $1\le U<4$ and $0<V\le3$. Cross the first two wires with squared exponents $(U,V)$ for equal and opposite signs. Each term has a shared intermediate index. Cross this index with the third wire, using

| Signs on the first two fields | Squared output caps | Sum |
|---|---|---|
| Equal | $a^2,y$ | $2(U+1)$ |
| Opposite | $y,y$ | $2(V+1)$ |

The old left factor contracts with the new left factor over the old index, and the same holds on the right. Each resulting factor sees one terminal per pair. No cross-bank sharing of an intermediate index is required. When $a=0$, $U=1$ and $y=4$. Use the opposite orientation alone on this second crossing, enumerating the two input labels at total exponent $1+1=2$. This uses **zero** products at $+++$. This proves both the stated boundary and the missing-bank claim.

For exactly two allowed signs, orient one as $+++$ and the other as $++-$. The first two fields may be bundled into one label of size $d^2$. For caps $a,c<3$, the same argument gives the boundary $a^2+c^2=10$. Indeed a vector of length 2 and one of length 1 have squared sum and difference $5\pm4z$, and the converse uses one shifted crossing. If a squared cap vanishes and their sum is at least 10, the other exponent is already at least 3. With one bank the threshold is 3 by flattening for the construction and aligned unit vectors for the lower bound.

| Available banks | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|
| Sharp common exponent for three equal fields | $3$ | $\sqrt5$ | $2$ | $\sqrt3$ |

## Finite checks

Here the exponents are literal upper caps, with no hidden overhead. The bits below count the size of the alphabet, not a table materialized in memory.

* **Three banks, exponent $9/5$.** Choose the three directions at angles $120^\circ$ and drop $+++$. For each other bank put its hubs at radius $1/8$ along its signed sum. Its normalized price is at most $2(7/8)+4\sqrt{57}/8+9/20<6-1/40$. The hexagon has $\Delta=3$, so $\Lambda>n/40-24/5$.
* **Four banks, exponent $3/2$.** Use three orthogonal directions and hubs at $\pm s/16$. The corresponding price is at most $(6\sqrt{227}+3\sqrt3)/16<6-1/40$. With $\Delta\le6$ we have $\Lambda>n/40-12$.

At zero error $X$ is integral regardless of the allowed $b$. Apply (2) with $b=0$ to rule out positive gaps. For $b\le q$ and $\epsilon\le1/16$, we have $\alpha<1/4$ and $\theta>1/4$, while entropy is at most $\log_2 3<8/5$. Substitution gives the following conservative certificates.

| Banks and exponent | Exact impossible already at | Relative error $>1/16$ for $b\le q$ already at |
|---|---:|---:|
| Three at $9/5$ | $n=256$ | $n=1024$ |
| Four at $3/2$ | $n=512$ | $n=2048$ |

```sh
python multicut.py
python -m unittest test_multicut
```

These computations check the finite price arithmetic and a small rank example. The asymptotic performance difference follows from the proof. The results do not settle arbitrary independent caps, general nonlinear attention, or the precision exponent at growing polynomial bit ratios.

## Machine-checked part of the argument

[Placement.lean](TensorCuts/Placement.lean) proves the two-way placement criterion with arbitrary terminal positions for equal alphabet sizes. It also gives a quantitative version. Write $D_s=\|v_s\|$. For $D_s>\rho_s$ take the first hub at $(D_s-\rho_s)v_s/(kD_s)$ and the other at its negative. The saving in price per bit is at least

$$
(D_s-\rho_s)^2/k.
$$

This follows by bounding twice the length of each spoke from a unit vector $u$ by $2-2\langle u,p\rangle+\|p\|^2$, using $(\|u-p\|-1)^2\ge0$, then summing and substituting the proposed hub $p$.

[ThreeFields.lean](TensorCuts/ThreeFields.lean) verifies the strict separation region for the exceptional bank, the missing split limit, and the two successive width allocations. [Plane.lean](TensorCuts/Plane.lean) checks that the planar test fails even at cap one, while three-dimensional placements succeed at $3/2$. Its proof expands the determinant of the Gram matrix of the three unit directions. If all four signed sums had norm greater than one, the determinant would be positive. Three planar vectors have determinant zero. [Audit.lean](Audit.lean) lists the checked declarations. The spectral comparison, shifted crossing identity, amplification, and the general rank-test argument remain written mathematical inputs or proofs.
