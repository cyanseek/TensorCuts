# Four separate budgets for three-field retrieval

[中文](COUPLED.zh.md) · [Model and external inputs](MULTICUT.md) · [Simpler rule above exponent one](PROFILES.md) · [Rational checker](coupled.py)

**Whenever any two of the four exponent caps agree, the boundary is sharp, even with caps below one.** For four different caps we can test both methods exactly and report when neither decides the problem.

[Crossing internal edges again](RECROSS.md) resolves a profile beyond both tests here, $(2.6,1.705,1.4,0)$, with no fourth bank. The label `open` below refers only to the two methods compared in this note.

Use [three equal fields](MULTICUT.md) of size $d=2^n$. Write $a,b,c,e$ for the width exponent caps on $+++,\ ++-,\ +-+,\ +--$. The first bank may use $d^{a+o(1)}$ products and likewise for the others. An exponent of zero still permits subpolynomial width. Attainment at a boundary refers to exponents, with no guarantee for the exact rounded powers.

| Exponent caps | Conclusion |
|---|---|
| $(2.2,2.2,1.3,0.5)$ | Optimal relative error tends to one for $1+b_{\rm frac}/q=d^{o(1)}$ |
| $(2.2,2.2,1.4,0.5)$ | Exact over the integers, at the exponent boundary |
| $(2.6,1.7,1.4,0.6)$ | Neither two-hub pricing nor the two-stage crossing schedule decides this case |

Here $b_{\rm frac}$ counts fractional bits in the final score, and $2^q$ is the modulus. Both of the first two profiles have squared sum below 12. The extra 0.1 in the third bank lets it enumerate a whole intermediate wire together with the last field.

## When do two stages suffice?

Define the maximum **squared** intermediate exponent supported by a final pair of caps as

$$
T(a,b)=\max\left\{ \max(0,a-1,b-1)^2,\ \frac{a^2+b^2}{2}-1\right\}.
$$

First cross the first two equality wires, giving equal and opposite orientations. Let the squared exponents of the intermediate indices be $X,Y\ge0$ with $X+Y=4$. At a zero allocation drop that branch and enumerate both labels in the other at exponent 2. Otherwise use the [integral shifted crossing theorem](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/curvature.tex#L19-L40).

Combine the first intermediate wire with the third field. For $X>0$ we can enumerate on one of its two final orientations at exponent $1+\sqrt X$, or split $2(X+1)$ into two positive squared exponents. If $a^2+b^2\ge2(X+1)$ and $a,b>0$, scale both squares down in proportion. If one cap is zero, the other is at least $\sqrt{2(X+1)}\ge1+\sqrt X$, so enumeration works. Thus this step fits exactly for $X\le T(a,b)$. Apply the same rule to the second branch.

The two-stage schedule therefore fits exactly when

$$
T(a,b)+T(c,e)\ge4. \tag{1}
$$

Take $X=\min(4,T(a,b))$. All permutations are allowed. Flipping the last two fields independently acts transitively on the four signs. Permuting the three fields gives every permutation of the three signs other than $+++$ while fixing it. Together these realize all 24 permutations. Only three pairings need to be tested.

## A sharp alternative with two equal caps

Put the equal pair first, so $a=b$ and $T(a,a)=\max(0,a^2-1)$. If (1) fails, take

$$
T(a,a)<X<4-T(c,e),\quad Y=4-X,\quad
u=(\sqrt X/2,\sqrt Y/2,0),\quad v=(\sqrt X/2,-\sqrt Y/2,0).
$$

Use $w=(0,t,\sqrt{1-t^2})$ as the last unit direction. The first two signed sums have squared lengths $X+1>a^2$. The other two have squared lengths $Y+1\pm2\sqrt Y\,t$. Since $Y>T(c,e)$, we have $c,e<1+\sqrt Y$ and $c^2+e^2<2(Y+1)$. The open interval cut out by the two remaining inequalities intersects $(-1,1)$, giving one $t$ that works simultaneously.

With all four inequalities strict, the [pricing and two-error argument](MULTICUT.md) gives optimal relative error tending to one. The length calculation alone says nothing about wraparound with ordinary errors. The transfer uses Theorems 5.8 and 8.1 of arithmetic tensor geometry and Feng's fixed-modulus amplification.

For instance, with $a=b=2.2$ and $e=0.5$, the first capacity is $3.84$, leaving $0.16$ to cover. At $c=1.3$ the remaining capacity is only $0.09$. At $c=1.4$ it is exactly $0.16$, enough to enumerate an intermediate exponent of $0.4$ together with the third label of exponent 1.

## Testing every Euclidean placement with four distinct caps

Sort and denote the **squared** caps by $A\ge B\ge C\ge D$. For unit directions $u,v,w$, write

$$
X=\|u+v\|^2,\quad Y=\|u-v\|^2=4-X,\quad
r=2\langle u+v,w\rangle,\quad s=2\langle u-v,w\rangle.
$$

The directions $u+v$ and $u-v$ are orthogonal, but both projections must come from the same $w$. For $0<X<4$ strict separation is equivalent to

$$
A<X+1+r,\quad B<X+1-r,\quad C<Y+1+s,\quad D<Y+1-s,\qquad
\frac{r^2}{4X}+\frac{s^2}{4Y}\le1. \tag{2}
$$

For the converse use $u,v$ as above, set the first coordinates of $w$ to $r/(2\sqrt X),s/(2\sqrt Y)$ and use the third to reach length one. If originally $X$ or $Y$ vanishes, strict inequalities persist under a small perturbation making $v$ noncollinear with $u$, adding a dimension if necessary.

If any pairing passes (1), we already have an integer construction. Otherwise write

$$
L=\max(0,(A+B)/2-1),\quad H=\min(4,5-(C+D)/2),\quad
P=\max(0,A-1),\quad R=\max(0,C-1).
$$

We have $L<H$. For $L<X<H$ the first four constraints of (2) give two open intervals. Sorting makes the infima of the absolute offsets $(P-X)_+$ and $(R-Y)_+$. Minimize

$$
F(X)=\frac{(P-X)_+^2}{4X}+\frac{(R-Y)_+^2}{4Y}
$$

on the closed interval, using one-sided limits. Clamp $4P/(P+R)$ to $[L,H]$ to get a minimizer $X_*$, clamping 2 instead when $P+R=0$. Indeed, with $\alpha=(P-X)_+/(2X)$ and $\beta=(R-Y)_+/(2Y)$, the derivative is $\beta(\beta+1)-\alpha(\alpha+1)$. It is nonpositive to the left of the unclamped point and nonnegative to its right.

If $F(X_*)<1$, approach this point from the interior and take offsets just above their infima to get a rational witness for (2). If $F(X_*)\ge1$, the following certificate rules out strict separation without asking the verifier to minimize a function.

## Certifying the limits of both methods

Write $Q_i$ for the four squared signed lengths. For any $\alpha,\beta,k$, set $p=k-\alpha^2,\ z=k-\beta^2$. Expansion gives

$$
\begin{aligned}
&(p+\alpha)Q_1+(p-\alpha)Q_2+(z+\beta)Q_3+(z-\beta)Q_4\\
&\quad+2\|w-\alpha(u+v)-\beta(u-v)\|^2=2(p+z+4k+1).
\end{aligned}
$$

If $p\ge|\alpha|,\ z\ge|\beta|,\ p+z>0$ and the weighted sum with $A,B,C,D$ in place of the $Q_i$ already reaches the right side, there can be no strict separation.

The checker uses $\alpha,\beta$ at the minimizer and $k=\max(\alpha^2+\alpha,\beta^2+\beta)$. If $p>\alpha$ the derivative is positive, forcing $X_*=L$. Similarly $z>\beta$ forces $X_*=H$. Both denominators are positive here when $F\ge1$. Sorting gives $X_*>0$, and $Y=0$ would require $R=0$ and $A<9$, giving $F<1$. Thus $p>\alpha$ implies $A+B=2(X_*+1)$ and $z>\beta$ implies $C+D=2(Y+1)$. Substituting these relations where needed, the weighted sum of caps minus the right side is exactly $2(F(X_*)-1)$. This gives a certificate whenever the minimum is at least one.

For $(2.6,1.7,1.4,0.6)$ the capacity sums of **all three pairings equal $797/200=3.985<4$**. A smaller certificate can be checked by hand

$$
\|4u-3v-2w\|^2+10Q_1+9Q_2+7Q_3=107.
$$

The first three caps alone require $10A+9B+7C=107.33$. Even arbitrary dimensions and asymmetric endpoints cannot give a strict gap by [this two-hub pricing rule](MULTICUT.md). None of the three two-stage schedules works either. The optimal retrieval error in this example is still undetermined.

## Reproduction

```sh
python coupled.py
python coupled.py 13/5 17/10 7/5 3/5
python -m unittest test_coupled
```

The [checker](coupled.py) works over fractions. It reports the three capacity sums, a permutation of input indices and a witness. `crossing` gives $X,Y$, `separation` gives $X,Y,r,s$, and `open` gives $\alpha,\beta,k$. The [tests](test_coupled.py) check all 46,376 unordered profiles on $0,0.1,\ldots,3$. There are 25,031 schedules, 21,324 geometric separations and 21 profiles beyond the two methods. Further checks cover all 24 permutations of selected examples, degenerate cases, distances of $10^{-40}$ from a boundary and altered certificates. These counts refer to budget profiles only.

[Coupled.lean](TensorCuts/Coupled.lean) checks (1), the necessary conditions and the exact alternative with two equal caps. [Projection.lean](TensorCuts/Projection.lean) checks the nondegenerate projection test (2) in both directions and the explicit counterexample. [Dual.lean](TensorCuts/Dual.lean) verifies the weighted identity and exclusion test in arbitrary dimension. Minimization, perturbation and relabeling are argued in the text. The integer tensor construction and transfer to modular error rely on the external results in [the main proof](MULTICUT.md).
