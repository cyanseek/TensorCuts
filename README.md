# TensorCuts

[中文说明](README.zh.md) · [Register bound](PROOF.md) · [Coordination](COORDINATION.md) · [Lean audit](Audit.lean)

Finite limits on what several outputs can share. The notes pair mathematical specifications with standard-library Python examples. Links to Lean proofs mark the formalized results.

## How large can the gap between two multiplication ranks be?

[Exact answer for every exponent and dimension](FIXED.md) gives an integer formula over every field. At $n=2$ and $\dim V^2=10{,}000$ the maximum action rank is **273,106**. The formula also characterizes the pairs of first and penultimate positive-degree entries of level Hilbert functions at fixed socle degree. [Compute the maximum and a witness](fixed_extremum.py) · [Tests](test_fixed_extremum.py)

[First failure at seven](EXTREMAL.md) gives the exact maximum of $s=\dim(V/\operatorname{Ann}_V V^n)$ at each $h=\dim V^n$ when $n$ may vary. It is $h$ through six and $2+\lfloor h^2/8\rfloor$ thereafter. The proof determines the first exponent attaining the maximum, describes the equality tensors and gives the minimum penultimate entry of a level Hilbert function at prescribed embedding dimension. [Exact checks](test_extremal.py)

[Mixed products over any field](MIXED.md) determines the leading term of the largest possible $\dim(V/\operatorname{Ann}_V V^n)$ at prescribed $h=\dim V^n$ for each fixed $n\ge2$. It grows as $h^{2-1/n}$ with an explicit coefficient. For $n=2$ the coefficient is $2/(3\sqrt6)$. This quantifies the failure of [Bergman’s Question 23](https://math.berkeley.edu/~gbergman/papers/Eggert.pdf#page=16). [Compute finite bounds](mixed_power.py)

[Intermediate powers](LAYERS.md) gives a complementary result for associative algebras over any field. If every nonzero $u$ in $U$ has $u^k\ne0$, then $\dim U^j\ge\dim U$ for $1\le j<k$. Two matrix flattenings give a sharp storage bound for the independent layers of the square-composition construction. Both notes give written proofs.

## How many real squares suffice?

[The graded-algebra construction](LIFT.md) saves **more than every fixed power of the logarithm**. For $n\ge32$ two sums of $n$ real squares multiply to a sum of at most $4n^2\,2^{-\sqrt{(\log_2 n)/2}}$ squares of bilinear forms with coefficients in $\{0,1,-1\}$. A fixed exponent below 2 remains open here. [Lean theorem for all sizes](TensorCuts/RealLift.lean) · [Compute a term](real_lift.py)

[A uniform real bound](TOWER.md) uses $O(n^2(\log\log n)^2/(\log n)^2)$ squares of signed bilinear forms. The saving grows faster than the logarithm in the Hurwitz–Radon block bound. The construction allows noncommuting involutions and gives a real parity representation as a corollary. [Lean construction](TensorCuts/RealTower.lean) · [Lean bound for all $n\ge32$](TensorCuts/RealBound.lean) · [Compute individual terms](real_tower.py)

[A real bilinear identity](SQUARES.md) composes two sums of 1,024 squares using 32,768 squares. Each form combines 32 signed monomials. In the specified family of commuting binary shifts with character signs this group size is optimal, even with more inputs. [Lean identity](TensorCuts/RealSquares.lean) · [Generate the forms](real_squares.py) · [Finite obstruction](commuting_limit.py)

## How small can a parity representation be?

[Hrubeš's CCC 2024 Problem 1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol300-ccc2024/LIPIcs.CCC.2024.12/LIPIcs.CCC.2024.12.pdf#page=9) asks for exponent $1/2$ over the complex numbers. Assuming the Euclidean price theorem, [a rectangular two-cut reduction](PARITYBOUND.md) forces at least $(\sqrt5-1)/2\approx 0.618034$. It also applies to asymmetric matrices. The note gives a separate error bound under arithmetic tensor geometry. [Lean reduction](TensorCuts/ParityBound.lean) · [Checks](test_parity_bound.py)

## What is one missing split worth?

A query and a candidate address each have three fields of size $d=2^n$. Each product sees one endpoint of each pair on each side, giving four possible splits. [Dropping any one](MULTICUT.md) raises the critical common width exponent for exact lookup from $\sqrt3$ to 2. At the same total width $\lfloor d^{9/5}\rfloor$, all four allow exact integer lookup for large $d$. Any three face the following bounds.

| Metric | Upper bound with any three | Exact table with four | Checks |
|---|---:|---:|---|
| [Squared-error gain over zero](RATE.md) | $d^{-0.2+o(1)}$ | 1 | [One-bit Lean](TensorCuts/OneBit.lean) · [More bits](TensorCuts/WideGain.lean) · [Finite bound](finite_rate.py) |
| [Sampling success from direct probabilities](WEIGHTED.md) | $d^{-0.1+o(1)}$ | 1 | [Lean](TensorCuts/WeightedChannels.lean) · [Check](weighted.py) |
| [Recall of nonzero candidate lists](SHORTLIST.md) | $d^{-0.05+o(1)}$ | 1 | [Lean](TensorCuts/ListChannels.lean) · [Actual factors](shortlist.py) |

The first two rows assume $1+b/q=d^{o(1)}$ for $b$ fractional bits and $q\ge1$ integer bits. The last assumes $b+q=d^{o(1)}$ and at most $d^{0.1+o(1)}$ wrong candidates per row on average. Lists use the support of the modular scores directly. An extra softmax or top-k operation changes the model. See [external inputs and prior bounds](MULTICUT.md). Lean covers the finite reductions. The asymptotic conclusions rely on the cited spectral theorems.

With all four splits at [exactly the same total width $d^2$](PROFILES.md), one allocation retrieves exactly while another has optimal relative error tending to one for bounded $b/q$. When all exponents are at least 1, the sharp threshold is 12 for their sum of squares. [Independent budgets](COUPLED.md) can go below 1, with a sharp boundary whenever two caps coincide. For four distinct caps the [checker](coupled.py) certifies a construction, a geometric obstruction or failure of both methods.

What can rank tests miss? At width just $d$ per surviving bank, [one set of factors passes all coordinate-submatrix rank tests](RANKTESTS.md) on the raw scores.

**The second exponent can go below 1.700.** [Eight leaves](EIGHT.md) achieve $2.6,1.696307,1.4$ for exact integer lookup within the rounded budgets for every sufficiently large integer alphabet. The [earlier seven leaves](RECROSS.md) achieved $1.705$ in the middle. Two-stage fusion requires at least $\sqrt{2.92}\approx1.708801$. Given integral shifted crossing, [Lean](TensorCuts/Eight.lean) verifies the new wiring, factors and rounding. The threshold derived for these eight masks only applies to this construction.

```sh
python recross.py
python eight.py
python gain_rate.py
python finite_rate.py
python coupled.py
```

## When can an exact crossed lookup save its first product?

[Exact widths through length 32](PATHS.md) for every positive integral ratio $q/b$ follow from a cut bound and 2,008 supplemental paths. [Verify all 528 cases](verify_paths.py).

[Exact widths for causal queries](CAUSAL.md) cover every length for $q\le b$ or $q=2b$. An [extension to all even ratios](STAGGERED.md) gives exact widths also at $q=4b$. At length 16 the 136 supported queries need exactly 72, 104 or 123 products in these three regimes. [Lean proofs](TensorCuts/Causal.lean) · [Check a design](causal.py)

On a causal mask of length $d$, saving even one product is possible **exactly when** $b(d-1)\ge q$. All rectangular masks admit a [complete first-saving test](FIRST.md). [Lean proof](TensorCuts/Nested.lean) · [Construct actual factors](first_saving.py)

```sh
python first_saving.py
```

## Can nearly uniform queries evade a retrieval lower bound?

For joint probabilities bounded by $C/d^2$, the gain over a zero table is at most $3C(1+b/q)(m/t+vt)/d$ for **every** $1\le t\le d$. [Linear gain bound and sharper constant](GAIN.md) · [Lean proof](TensorCuts/BlockGain.lean) · [Calculate a bound](gain.py)

[Finite rank bounds in Lean](DETERMINANT.md) connect a register's scale and modulus to the number of products required under bounded query weights or a low-rank mask.

**Yes.** Both marginals can be uniform and the maximum query probability $(1+o(1))/d^2$, yet one crossed bank of width $d^{1+o(1)}$ is exact on the support. Giving every query positive mass still permits loss tending to zero. This answers the pointwise-probability question in [Feng, Section 20.1](https://arxiv.org/pdf/2612.21913#page=133). [Counterexample and sharp favorable-law precision exponent](INDUCED.md) · [Regular construction in Lean](TensorCuts/Torus.lean) · [Finite checks](test_induced.py)

```sh
python induced.py
python fold_induced.py --sparse
```

A contrasting law keeps precisely the odd binary inner products. For a sublinear number of fractional bits the entire uniform-query lower-bound region survives, subject to the cited uniform theorem. For a single crossed bank the favorable-mask precision exponent is $\max(0,2-\tau-a)$ at mask lift rank $d^{\tau+o(1)}$ and width $d^a$. [Reduction and sharp tradeoff](SCREEN.md) · [Parity formula in Lean](TensorCuts/Parity.lean) · [Certificate validation](TensorCuts/LiftCert.lean)

```sh
python screen.py --parity 6 --bits 2
python screen.py --shell --bits 2
```

## Precision for two-bank modular lookup

With $q=2$ and both widths $\lfloor d^{6/5}\rfloor$, **$\sqrt2-6/5\approx0.214214$ suffices** as the precision exponent, down from the $0.8$ construction listed in [Feng, §20.1](https://arxiv.org/pdf/2612.21913#page=133). Even the worst query's absolute sum error vanishes. The minimum exponent remains open. [Proof and unequal widths](PRECISION.md) · [Finite transformation in Lean](TensorCuts/Banks.lean) · [Exact finite checks](test_fold.py)

**If the sum and just one bank are on the grid, the exponent is sharp.** It also governs a bound on pre-reduction magnitudes, even with unlimited real precision. The [two-bank threshold](BANKBITS.md) is $(\rho_1+\gamma_1)^2+(\rho_2+\gamma_2)^2=4$, where each bank independently pays for its magnitude or its common denominator. [Lean converse](TensorCuts/BitBudget.lean) · [Lean construction](TensorCuts/MixedPacking.lean)

**If only the total is on the grid**, any lasting gain below that exponent forces a large matching of [exceptional entries](DESCENT.md) in at least one cut. Arbitrary odd denominator factors are free. A separate integer-relation certificate handles irrational cancellation. [Lean transfer](TensorCuts/Descent.lean) · [Examples](descent.py)

```sh
python fold.py
python bankbits.py
python descent.py
```

## High-bit retrieval in a softmax head

**Four bytes can hold eight high nibbles. Does the write arithmetic matter?** With fixed binary position keys, eight uniform input bytes and four byte registers, the best random-address accuracy for high-nibble retrieval is **17/32** if each write is an integer polynomial modulo 256. Right-shifting and repacking achieves 1. The difference survives arbitrary decoders.

```sh
python retrieval.py
```

[Exact model and proof](RETRIEVAL.md) · [Lean from softmax to 17/32](TensorCuts/Attention.lean) · [Extra information needed](TensorCuts/Side.lean)

### How many shifts recover every field?

Count one-word right shifts. Masking, left shifts and all low-prefix-preserving operations are free. **Four shifts are necessary and sufficient** for lossless packing in the example above. Three can recover the whole table on at most 1/16 of uniform inputs. [General formula and certificates](ROUTING.md) · [Lean optimum over nonlinear programs](TensorCuts/Greedy.lean) · [Exact joint budget in Lean](TensorCuts/ShiftBudget.lean)

```sh
python routing.py nibbles.json --values 6 30 47 50 64 99 170 255
```

## Completing masked bits in a stream

Can a deterministic rule keep every visible bit and balance the completed words? For independent holes with probability 1/2 and fair visible bits, the best total variation from uniform is **1/4** with immediate output and **$2^{-n-1}$** with one symbol of lookahead. [Proof and local read graphs](ERASURES.md) · [Convex optimality](TensorCuts/ConvexLoad.lean) · [Exact distances in Lean](TensorCuts/Variation.lean)

```sh
python erasures.py --enumerate "0*1**01*"
```

## Coordination with limited shared randomness

**How can several agents agree while keeping the prescribed frequency of every action?** With three agents, action weights 4, 3, 2, 1 and two shared signal values, the best total agreement is 50%. A different strategy raises the rarest action's conditional agreement from 1/36 to 1/25 while total agreement drops to 40%.

```sh
python coordination.py 4 3 2 1 --signals 2 --agents 3
```

[Worst relative agreement](TensorCuts/Signals.lean) reduces exactly to scheduling on identical machines, even for unequal conditional strategies. [Derivation, mean optimum and equality cases](COORDINATION.md) includes the written proof and the scope of formal verification.

### Which actions are available?

In two systems with identical frequencies and identical local choice counts, the optimal worst lift for three agents over two steps is 10,000 in one and 5,625 in the other. [Exact formulas at every length](MASKS.md) · [Agent-specific masks in Lean](TensorCuts/Masks.lean) · [Polynomial certificates](TensorCuts/MassTable.lean)

```sh
python masked_cycle.py --extra 6 --layout cross --word 2 7
python masked_cycle.py --extra 6 --layout split --word 2 7
```

### Can longer blocks remove the loss?

The normalized peak overhead either vanishes exponentially or stays bounded away from zero at every length. In two systems with **identical one-step optimal fractional plans**, the overhead after 128 steps is at most 0.001237% in one and exactly 1/3 in the other. [Dichotomy and finite bounds](POWERS.md) · [Lean transport](TensorCuts/Transport.lean) · [Lean reservation estimates](TensorCuts/Reserve.lean)

```sh
python powers.py forced.json --length 128
python powers.py locked.json --length 128
```

Redirect a single edge and even the first two optimal peaks can stay identical. From step three the excess is $13^{-n}$ in one graph and $1/13$ in the other. [Exact solution at every length](SHORTCUT.md) · [Recursive code in Lean](TensorCuts/Binary.lean) · [One-way obstruction in Lean](TensorCuts/Obstruction.lean)

```sh
python shortcut.py uvb
python shortcut.py uvb --slow
```

### A finite decision from the one-step graph

Does the excess go to zero? The [finite test](DECISION.md) combines divisibility, component sizes and the ability of certain labels to share a bin. The examples below have the same numerical period of 3. Six helpers on a cycle suffice, but two fully connected helpers leave a gap of at least 1/165 at every length. [Integer certificates](replication.py) · [Eventual divisibility in Lean](TensorCuts/Period.lean) · [Matching bound](TensorCuts/Leak.lean)

```sh
python catalyst.py --family 3 --helpers 6 --mode cycle
python catalyst.py --family 3 --helpers 2
```

### Fixed public bits

If the shared signal must be **uniform**, arithmetic restrictions change the answer. With five uniform actions, three agents, and three fair public bits, the best worst-action conditional agreement is 563/800. [Exact formula and general threshold test](UNIFORM.md) · [Lean converse](TensorCuts/Uniform.lean)

```sh
python uniform_signal.py --labels 5 --signals 8 --agents 3 --rows
```

### Coordinate a block of actions

[Path scheduling and cycle criterion](BLOCKS.md) covers dependent actions from a finite-state model and independent choices with unequal probabilities. The sampler preserves each agent's full path law. For the 64-step example it schedules $2^{64}$ words with 65 distinct weights and 66 bands of signal IDs.

```sh
python blocks.py --iid 3 2 --length 64 --signals 157877403574267
python blocks.py --source equal-cycles.json --length 40 --signals 879609302220
```

The [schedule bound](TensorCuts/Balance.lean) and [product guarantee](TensorCuts/Product.lean) are checked in Lean. The cycle criterion and compact algorithm have written proofs and executable tests.

## Quantized reconstruction

**Can a bank of wrapping integer registers retain enough information to reconstruct a quantized signal?** Count the states that remain when some input bits are fixed. A register can lose several bits at once when its surviving coefficients share a power of two.

For example, take two unsigned 2-bit inputs and store

```text
z₀ = y mod 2
z₁ = (2x + y) mod 8
```

The bank advertises 16 states for 16 input pairs. But for even y, the first register is constant and the second is even. Eight inputs compete for four states. This excludes **every decoder** for the output specification below. Widening just the first register to two bits suffices. [Both claims in Lean](TensorCuts/Repair.lean).

### Check a design

Python 3.10 or later, standard library only.

```sh
python check.py alias.json
python -m unittest -v
```

The example reports a one-bit deficit. The stride exponents are `[0, 1]`, meaning all x and even y. The remaining registers expose at most `[0, 2]` bits. The error test passes in order `[0, 1]`.

Use [alias.json](alias.json) as a template. Inputs start at zero. A tap is the signed integer multiplier on an input before the register wraps. For input widths $b_i$, register widths $w_k$, tap matrix $C$, positive integer scales $D_i$ and signed integer residual matrix $E$, the specification is

$$
z_k = \left(\sum_j C_{kj} x_j\right)\bmod 2^{w_k},\qquad
f_i(z) \equiv D_i x_i + \sum_j E_{ij} x_j \pmod{D_i 2^{b_i}}.
$$

The output must hold for every input. The decoder can be nonlinear and may read all registers. Omit both `scales` and `error` for exact reconstruction with unit scales and zero residual. With the supplied file the target is $(4x+y,4y+2x)$ modulo 16.

* **impossible** gives a box on which the requested outputs separate more inputs than the registers can distinguish. Even changing the decoder cannot fix this.
* **inconclusive** leaves feasibility open. The search maximizes the capacity deficit first, then tests error separation on one maximizing box. It may miss another useful box. Identical registers can also hide dependencies that the per-register counts miss.

This model covers integer accumulation followed by modular wrap. Saturation, floating-point rounding, data-dependent routing and side information require their own arguments.

## Reproduce the proofs

Use the Lean toolchain in [lean-toolchain](lean-toolchain) with the pinned Mathlib revision. From a fresh checkout with Elan installed, fetch the dependencies and run

```sh
lake exe cache get
lake build TensorCuts
lake env lean Audit.lean
```

[Separation](TensorCuts/Separation.lean) proves the two-error separation criterion for arbitrary finite encoders. [Registers](TensorCuts/Registers.lean) proves the strided capacity inequality. [Example](TensorCuts/Example.lean) excludes a family for all integer radices greater than one. [Repair](TensorCuts/Repair.lean) proves failure and repair of the small instance. The Python search and its matching reduction have a [written proof](PROOF.md) and independent brute-force tests. Lean checks the mathematical bound and the concrete example.

## Background

The motivating idea in [OpenAI, *Arithmetic tensor geometry*](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026) is to keep ordinary size and divisibility separate when comparing a shared index across a cut. Here a digit must survive both a divisible wrap and bounded variation of the ordinary residual. Our finite counting proof does not invoke the preprint's asymptotic comparison theorem. [Related work and precise differences](PROOF.md#related-work).
