# Same total width, opposite retrieval limits

[中文](PROFILES.zh.md) · [Three-field model](MULTICUT.md) · [Lean](TensorCuts/Profile.lean) · [Run the comparison](profiles.py)

[Independent budgets](COUPLED.md) may go below one. The boundary is sharp whenever two caps agree. With four distinct caps the [checker](coupled.py) gives an allocation, a geometric obstruction or a certificate that neither method decides the case.

Use all four splits of three equal fields, in order $+++,\ ++-,\ +-+,\ +--$. Give each of the first three banks $\lfloor d^{r_i}\rfloor$ channels, and put **the remainder of exactly $d^2$ channels** in the last bank. For sufficiently large $d$ this last width has exponent 2.

| Exponents, including the last bank | Sum of squared exponents | Limit at bounded $b/q$ |
|---|---:|---|
| $(25,26,27,32)/16$ | $1527/128$ | Best relative error tends to 1 |
| $(23,24,31,32)/16$ | $1545/128$ | Exact with integers for all sufficiently large alphabets |

Both lists sum to $110/16$, have maximum 2 and have every exponent strictly above $\sqrt2$. The all-banks total-rank exponent of [Sra](https://hexagonmath.org/pdf/2611.01066v1#page=5) is $\sqrt3<2$. Fixing one matched pair and applying [Feng's two-field theorem](https://arxiv.org/pdf/2612.21913#page=97) leaves both orientations above their common threshold. Even [all raw coordinate-submatrix rank tests at once](RANKTESTS.md) can pass at these widths.

## The boundary

Let $A,B,C,D$ denote the **squares** of the four exponent caps, each at least 1. Write $S=A+B+C+D$. In the $d^{r_i+o(1)}$ convention of [the main proof](MULTICUT.md), the following alternatives are sharp.

* If $S<12$, optimal relative error tends to one when $1+b/q=d^{o(1)}$.
* If $S\ge12$, exact integer lookup is attainable within the exponent caps.

For $S>12$ and all caps strictly above 1, decrease every exponent slightly while retaining both hypotheses. The remaining slack absorbs the subpolynomial overhead, proving sufficiency also for the literal allocation in the second example.

### Why the first allocation fails

Let $\delta=(12-S)/4>0$, and for each of the four signs $s$ let $p_s=(A_s-1+\delta)/8$, with $A_s$ the corresponding squared cap. These numbers are positive and sum to 1. Give wire $i$ the unit direction $u_i=(\sqrt{p_s}s_i)_s$. For a sign $t$, its dot product with itself is 3 and with every other listed sign has absolute value 1. Consequently

$$
\Big\|\sum_i t_i u_i\Big\|^2
 =\sum_s p_s(t\cdot s)^2=1+8p_t=A_t+\delta.
$$

All four inequalities are strict at once, so [the placement and two-error argument](MULTICUT.md) applies. Conversely the four squared norms of signed sums of three unit vectors always add to 12 by cancellation of cross terms. The geometry certificate cannot extend to $S\ge12$. This calculation alone would not prove attainability.

### Why the other allocation succeeds

Cross the first two equality wires, assigning squared exponents $U,V$ to equal and opposite signs, with

$$
U=\min\{4,(A+B)/2-1\},\qquad V=4-U.
$$

Both are nonnegative. From $S\ge12$ we get $2(U+1)\le A+B$ and $2(V+1)\le C+D$. Cross each resulting intermediate wire with the third field. For the first use squared caps $x=\min(A,2U+1)$ and $y=2(U+1)-x$. Then $1\le x\le A$, $1\le y\le B$. Do the same with $V,C,D$. The [integral shifted crossing theorem](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/curvature.tex#L19-L40) applies to these positive splits. When $U=0$ or $V=0$, skip that entire subtree. The other first-stage exponent is 2 and direct enumeration of the first two labels supplies that orientation. The contraction and padding details are in [the three-field proof](MULTICUT.md).

### The floor 1 is sharp as a uniform hypothesis

For $0<h<1/2$ use exponents

$$
\big(\sqrt{5-h^2},\sqrt{5-h^2},1+h,1-2h\big).
$$

Their squared sum is $12-2h+3h^2<12$. Yet the first crossing can spend squared exponents $4-h^2$ and $h^2$. In the first branch cross with the third label at equal squared exponents $5-h^2$. In the second branch enumerate both labels on one orientation at exponent $h+1$, omitting the last bank. This is exact. As $h$ decreases to zero, the fourth cap approaches 1 from below. Thus no smaller common floor makes the sum-of-squares test universally valid, even when only one bank is below 1.

## Evidence and scope

```sh
python profiles.py
python profiles.py 25/16 26/16 27/16 2
python -m unittest test_profiles
```

[Profile.lean](TensorCuts/Profile.lean) verifies the sign construction, the necessary squared sum, the complementary crossing allocation and their exact alternative. [Placement.lean](TensorCuts/Placement.lean) proves the conversion from strict signed lengths to wire savings. [Tests](test_profiles.py) recompute the dot products or check both levels of the allocation for $9^4=6,561$ rational profiles, reject altered certificates, and check 100 members of the counterexample family. They check arithmetic. The transfer of price to modular error and the existence of the integer crossings rely on the external results stated in [MULTICUT.md](MULTICUT.md). The allocation compares product counts only.
