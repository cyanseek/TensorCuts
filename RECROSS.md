# Reusing internal wires beats two-stage fusion for three-bank lookup

[中文](RECROSS.zh.md) · [Model](MULTICUT.md) · [Previous test](COUPLED.md) · [Integer checker and actual factors](recross.py) · [Final Lean theorem](TensorCuts/WholeWidths.lean)

Allow the first and third banks $\lfloor d^{2.6}\rfloor$ and $\lfloor d^{1.4}\rfloor$ products. Omit the fourth bank. How wide must the second bank be? Here $b$ is its width exponent and $d$ is the alphabet size per field.

| Second exponent | Result |
|---|---|
| $1.688$ | Even the optimal relative error tends to one under the precision condition below |
| $1.700$ | Feasible by the later [eight-leaf construction](EIGHT.md), which reaches $1.696307$ |
| $1.705$ | **Exact integer lookup within all three rounded budgets for every sufficiently large integer $d$** |
| $\sqrt{2.92}\approx1.708801$ | Lowest exponent available to the earlier two-stage schedule, with subpolynomial overhead allowed at equality |

The numerical difference is small, but it separates two construction methods. **Fusing any two wires and then fusing each outcome with the third can miss feasible allocations.** Instead, keep the locations of the old wires. Re-cross an external segment with an internal segment inside the problematic summand. Seven leaves then fit the three budgets. No fractional bits are needed.

## Model and comparisons

Number the terminals $0,\ldots,5$ in the order $x_1,y_1,x_2,y_2,x_3,y_3$. Compute

$$
Y=\prod_{j=1}^3[x_j=y_j].
$$

Each left factor sees one endpoint of each pair, the right factor the other three. Use $+$ for $x_j$ on the left and $-$ for $y_j$. The allowed banks are $A=+++$, $B=++-$ and $C=+-+$. Width counts products in a bank. Signed integers and cancellation are allowed.

* [Sra, Theorems 1.1 and 3.2](https://hexagonmath.org/pdf/2611.01066v1#page=5) treats total rank when all splits are available. [Pokutta's balanced fusion](https://lemmata.iol.berlin/energy-shell-crossings/) gives one rank index per transversal cut. [Houlberg, Theorem 1](https://aixiv.online/pdf/2612.06598#page=1) treats real and complex approximation at a common or total rank budget, with and without a cancellation bound. Here the cuts have different individual budgets and one is absent.
* The [two-stage capacity](COUPLED.md) is $T(a,b)=\max\{(a-1)_+^2,(b-1)_+^2,(a^2+b^2)/2-1\}$. Even granting the fourth bank exponent zero, allowing subpolynomial width, yields the three sums $319481/80000,\ 154281/40000,\ 319481/80000$ at $(2.6,1.705,1.4,0)$. All fall short of 4. Increasing $1.705$ to $\sqrt{2.92}$ first brings the first and third sums to 4. Monotonicity and strict increase near that point exclude every smaller value for this schedule alone.
* [Strict geometric separation](COUPLED.md) also fails at $1.705$. Run `python coupled.py 2.6 1.705 1.4 0` for a dual certificate. At $1.688$, equation (2) admits

$$
X=\frac{243499771}{64000000},\quad Y'=4-X,\qquad
r=\frac{30552}{15625},\quad s=\frac{97895167}{128000000}.
$$

Here $r^2/(4X)+s^2/(4Y')<1$ and $X+1\pm r,Y'+1\pm s$ strictly exceed their respective squared caps. For $d=2^n$ let the final scores lie on $2^{-b_{\rm frac}}\mathbb Z$ and allow arbitrary representatives modulo $2^q$. If $q\ge1$ and $1+b_{\rm frac}/q=d^{o(1)}$, the [multi-cut obstruction](MULTICUT.md) forces optimal relative error to tend to one. This uses Theorems 5.8 and 8.1 of *Arithmetic tensor geometry* and [Feng's fixed-modulus amplification in Section 14](https://arxiv.org/pdf/2612.21913#page=100). Dropping the arithmetic comparison would only obstruct exact field computations in that proof. The construction below uses the integral crossing theorem independently.

## A crossing inside a network

Fix an integer base $K$. An edge of weight $p$ carries at most $K^p$ labels. Start with $(0,1),(2,3),(4,5)$, all of weight 10000. Pad smaller alphabets. For edges $(a,b),(c,d)$ of positive integer weights $p,q$, choose positive integer bounds $x,y$ with

$$
2(p^2+q^2)<x^2+y^2.
$$

For all sufficiently large $K$ replace the two edges by the sum of two graphs. In the first, connect $a,c$ to fresh vertex $n$ and $b,d$ to vertex $n+1$, joining the two new vertices with weight $x$. For the second, exchange $c,d$ and use weight $y$. The four outer segments keep their old weights.

This follows from the [shifted crossing theorem 4.1](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/curvature.tex#L19-L40) and its [integral proof](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/crossing-appendix.tex). Increase $p,q$ slightly, preserving strict slack. Scale $x,y$ down by a common factor to reach equality with the new input weights. Use construction index $\lceil\log_2 K\rceil$. Input slack ensures sufficient dimensions and output slack absorbs subexponential overhead. Restrict both ends of each input to the desired range. Finitely many calls share a sufficiently large threshold.

To use the rule inside an existing network, open the two shared indices. The crossing preserves the product of the two equalities entrywise. Multiply by every other factor and sum the opened indices. **The four outer segments remain available.** We can select them again, paying only for edges crossing the eventual leaf cut.

## Six forks and seven leaves

Number edges from zero. For selected slots $i,j$ write $(a,n),(c,n)$ back into these slots, then append $(b,n+1),(d,n+1),(n,n+1)$ in that order. Exchange $c,d$ first for the opposite outcome. In a path, 0 means the first outcome and 1 the opposite. Work independently inside each branch.

| Path so far | Slots | Input weights | Output weights | Squared output sum minus twice squared input sum |
|---|---|---|---|---:|
| Root | 0, 1 | 10000, 10000 | 19578, 4089 | 18005 |
| 0 | 2, 5 | 10000, 19578 | 25999, 17049 | 20234 |
| 1 | 2, 5 | 10000, 4089 | 13999, 6122 | 11043 |
| 11 | 0, 5 | 10000, 4089 | 8550, 12770 | 2735558 |
| 110 | 3, 8 | 10000, 6122 | 4410, 15999 | 458333 |
| 111 | 8, 10 | 6122, 4089 | 3220, 9910 | 178890 |

A direct output on path 11 would need the missing fourth bank. Instead, its edge 0 goes from terminal 0 to vertex 6, and edge 5 goes from vertex 7 to vertex 8 carrying an index of the very first crossing. Cross them. The two resulting graphs use different final edge pairs.

Bit $i$ of the leaf mask assigns vertex $i$ to the left for 0 and to the right for 1. Low six bits 42, 26 and 38 encode $A,B,C$. Open the edges joining different colors. For every tuple of exposed labels the remaining sums on the two sides separate, giving one product.

| Path | Mask | Exposed edges | Bank | Weight sum |
|---|---:|---|---|---:|
| 00 | 682 | 8 | A | 25999 |
| 01 | 410 | 8 | B | 17049 |
| 10 | 678 | 8 | C | 13999 |
| 1100 | 6490 | 7, 11, 14 | B | 17049 |
| 1101 | 4714 | 9, 14 | A | 25999 |
| 1110 | 10858 | 3, 11, 14 | A | 25990 |
| 1111 | 8870 | 7, 14 | C | 13999 |

The totals are at most $3K^{25999},2K^{17049},2K^{13999}$. Take the smallest integer $K$ with $K^{10000}\ge d$, so $K^{10000}\le 2^{10000}d$. One unit of spare weight per bank absorbs the constants. Put $U=2^{10000}$ and take $K\ge3U^3$. For a bank with maximum weight $a$, leaf count $t$ and desired exponent $s/r\in\{13/5,341/200,7/5\}$ we have $(a+1)r=10000s$ and $s\le3r$. Hence

$$
(tK^a)^r U^s\le(tK^a U^3)^r\le K^{10000s}\le d^s U^s.
$$

Integer counts satisfy the rounded caps. This conservative argument does not identify the first useful dimension.

## Verification and scope

```sh
python recross.py
python coupled.py 2.6 1.705 1.4 0
python coupled.py 2.6 1.688 1.4 0
python -m unittest test_recross
lake build TensorCuts
lake env lean Audit.lean
```

The [binary example](recross.py) uses the same wiring with two labels per edge. Let $\varepsilon_{ij}=j-i$ on bits. Then $[a=b][c=d]=\varepsilon_{ac}\varepsilon_{bd}+[a=d][b=c]$. Add and subtract one constant product in the two outcomes to exercise both channels. The seven contractions yield 14, 10 and 6 nonzero products. They reconstruct all 64 entries. All 56 target zeros use signed cancellation. This checks the wiring and factors separately from asymptotic widths. [Tests](test_recross.py) reject invalid edges, altered internal colors and insufficient caps.

[Lean theorem `all_large`](TensorCuts/WholeWidths.lean) assumes [`ShiftedLaw`](TensorCuts/ValidPlan.lean) for two wires and derives integer factorizations meeting the three actual caps for every sufficiently large integer $d$. It includes the [local integer identity](TensorCuts/ForkIdentity.lean), [insertion into a remaining graph](TensorCuts/WireStep.lean), [factorization and contraction](TensorCuts/CutFactors.lean), [certificate](TensorCuts/Recross.lean), [recursive wiring](TensorCuts/ValidPlan.lean), [collection of terms](TensorCuts/ThreeBanks.lean) and rounding. The external crossing theorem, spectral comparison and its asymptotic application remain outside this formalization. Optimality, training effects, memory usage and runtime are unsettled.
