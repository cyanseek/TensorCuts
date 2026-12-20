# What do wrapping arithmetic writes lose in an attention cache?

[中文](RETRIEVAL.zh.md) · [End-to-end Lean bound](TensorCuts/Attention.lean) · [Exact calculator](retrieval.py) · [Tests](test_retrieval.py)

Eight unsigned bytes are available when a cache is written. Later a query asks for the high four bits of the integer obtained by rounding one scalar softmax output. The keys are fixed position codes and the query can address any one of the eight positions. There are 32 requested bits in total and four bytes of storage. Is that enough?

| Write rule | Best success on a uniformly random address | Best chance of reading the whole table correctly |
|---|---:|---:|
| Integer polynomial in the bytes, reduced modulo 256 in each of four registers | **17/32** | **1/65,536** |
| Shift each value right four bits and pack two nibbles per register | 1 | 1 |

The input high nibbles are independent and uniform. The low nibbles can be fixed arbitrarily or sampled independently of the high ones. Both rows use the same amount of final memory and allow any decoder. In the first row even an arbitrary extra message must carry at least 16 bits to restore perfect retrieval. For a different target, the single most significant bit, the best success is 3/4 and one additional arbitrary bit raises the optimum to 27/32.

```sh
python retrieval.py
python retrieval.py --addresses 5 --bits 10 --top 4 --widths 10 9 8 7 6
python -m unittest -v test_retrieval
```

These are finite benchmarks for a specified class of write circuits. The exact statements do not cover arbitrary KV quantizers or measure the performance of a trained model.

## 1. The attention test

Give address $i$ a distinct signed binary key $k_i\in\{-1,1\}^D$, with $D=\max(1,\lceil\log_2 n\rceil)$ and the bits of $i=0,\dots,n-1$ as its code. The query is $c(\log 2)\sqrt D\,k_i$ with natural logarithm and positive integer $c$. Standard scaled dot products give the logits $s_{ij}=c(\log 2)\langle k_i,k_j\rangle$. For scalar values $X_j\in[0,2^B-1]$ the answer is

$$
Y_i=\frac{\sum_j e^{s_{ij}}X_j}{\sum_j e^{s_{ij}}},\qquad
e^{s_{ij}-s_{ii}}=2^{-2c\,\mathrm{dist}(k_i,k_j)}
$$

where the distance counts differing signs. For $j\ne i$ this ratio is at most $2^{-2c}$. Thus $|Y_i-X_i|\le(2^B-1)(n-1)2^{-2c}$. More generally a logit gap of at least $\log R$ with $R>2(2^B-1)(n-1)$ suffices to make $\lfloor Y_i+1/2\rfloor=X_i$. This is a bound on the ordinary real error.

For $B=n=c=8$ the worst absolute error is exactly $3285700116735/281487861809153$, approximately 0.011673. To compute it, set the addressed value to zero and every other value to 255. For any fixed row, extremality follows from linearity and the signs of the coefficients of $Y_i-X_i$. The largest relative off-target mass for these binary addresses occurs at address zero. To see it, clear one set bit of the query index and pair possible keys differing at that bit. A complete pair has unchanged total weight. If only one member is present, it has a zero in that position because the addresses form an initial integer interval, so the weight increases. Iterating proves the claim even if $n$ is not a power of two. [The code](retrieval.py) evaluates the normalized softmax by integer ratios.

## 2. The arithmetic model

Write $B=\ell+t$ and

$$
X_i=A_i+2^\ell U_i,\qquad
0\le A_i<2^\ell,\qquad 0\le U_i<2^t.
$$

The $U_i$ are independent uniform integers and independent of the vector $A$. We want bits of the $U_i$. There are $m$ registers. Register $j$ has width $w_j\le\min(B,2\ell)$ and holds $P_j(X)\bmod 2^{w_j}$ for any polynomial with integer coefficients. This includes any fixed circuit built from signed constants, input values, additions and multiplications, with arbitrary reuse and full-width wrapping. There is no constraint on degree or computation by the reader. The same full-width intermediate result can feed several narrower final registers.

The query is independent of the data and arrives after the memory has been written. It may request any subset of the high-word bits, possibly across several positions. For each query, consider a score that depends only on the indicators of correct predicted bits and can only increase when additional predictions become correct. This includes exact match, weighted bit accuracy and passing a Hamming error threshold. We allow an extra input-dependent message with at most $L$ values, also chosen **before** the query. Randomness independent of the input and query can be fixed and averaged.

**Theorem.** For any such query distribution and score, an optimal writer can assign registers to distinct input positions and store $X_i\bmod 2^{w_j}$ directly. The side encoder, if any, only needs the remaining unknown high-word bits. The optimal matching may depend on the score and query distribution.

A matched register reveals exactly the low $e_j=(w_j-\ell)_+$ bits of its high word. An unmatched address gets zero bits. In the absence of a side message the other bits are independent fair guesses. If a fixed query asks for $h$ uncovered bits, its exact success is $2^{-h}$ for direct storage. Optimize the matching for the desired average.

### Why nonlinear products cannot help here

Fix $A$. Expanding each polynomial gives

$$
P_j(A+2^\ell U)\equiv P_j(A)+2^\ell\sum_i C_{ji}(A)U_i
\pmod{2^{w_j}}.
$$

Every term with two or more increments has a factor $2^{2\ell}$. This is the divisibility condition. After removing the fixed offset and the common power of two, a reachable state specifies linear congruences on $U$ with row moduli $2^{e_j}$. In particular the theorem also applies whenever this affine description holds on each slice, even if no global polynomial is specified.

### The part of the input that stays uniformly hidden

For a coefficient in a row modulo $2^e$ call its order the number of distinct residues obtained by multiplying it by integers. It is a power of two. A zero residue has order one. For a reachable state perform the following elimination. The pivot choices use only the coefficients, independently of the state.

1. If a nonzero coefficient remains, choose an entry $(j,i)$ of greatest order $2^d$. Every entry in row $j$ is divisible by $2^{e_j-d}$ and so is the right side, by reachability. After division the coefficient of $U_i$ is odd. This row fixes $U_i$ modulo $2^d$ as an affine function of the other inputs.
2. In every other row, changing $U_i$ by a multiple of $2^d$ has no effect by maximality of the chosen order. Substitute the affine expression there, leaving each remaining row at its own modulus. Remove row $j$ and input $i$, and give that input the number $d_i=d\le e_j$.
3. Stop when all remaining rows are constant. They hold because the state is reachable. Set $d_i=0$ at every unassigned input.

Reconstruct in reverse order. On every eliminated input the low $d_i$ bits are then forced, and the high $t-d_i$ bits are arbitrary. Every combination of all these arbitrary bits gives exactly one preimage of the fixed state. Conversely every preimage is obtained. Since the original input on the slice was uniform, these bits remain **jointly independent and uniform** given the state and $A$.

The pivots pair distinct inputs with distinct registers. For each pair replace $d_i$ by the possibly larger $e_j$, and write $c_i=e_j$ for the new precision, zero on unassigned inputs. This merely discards some of the uniformly hidden bits. All bits above these precisions remain jointly uniform. Direct storage gives the reader the low $c_i$ bits of every $U_i$.

### Why the same side-message budget suffices

Condition on a low part and a reachable state of the main memory where the original conditional expected score reaches at least its overall mean. Do **not** condition on the side message. Let $v$ be the vector of bits left uncovered by the matching just found. This vector is uniform on the chosen slice and has the same law for fresh data.

Fix the decoder at that reference state. Each possible side message specifies one response strategy over all queries. For each $v$, choose the strategy with the highest expected score over queries after crediting all covered bits as correct. This choice is made before seeing the query. It is at least as good as averaging over the original messages conditional on $v$, by monotonicity and independence of the query. A direct writer can now send this chosen index using the same alphabet. The reader supplies the covered bits from its registers and the remaining predictions from the fixed response strategy. Averaging over $v$ proves the theorem. Random encoders and readers cannot improve the optimum since independent coins can be fixed to a choice at least as good as their average.

## 3. Consequences

For a uniform single-address query with no side message, use the $n$ largest effective widths, padded with zeros when needed. Position assignments do not matter under this uniform query. Write $u=\#\{i:c_i<t\}$ and $M=\sum_i(t-c_i)$.

| Target | Exact optimum |
|---|---|
| Read one complete high word | $\frac1n\sum_i 2^{c_i-t}$ |
| Read one most significant bit | $1-u/(2n)$ |
| Read all high words | $2^{-M}$ |
| Read all high words with $L$ side messages | $\min(1,L/2^M)$ |
| Mean squared error on a single high-word value, minimized | $\frac1{12n}\sum_i(4^t-4^{c_i})$ |

For the first three entries the hidden bits must be guessed. With $L$ possible side messages at most $L$ hidden strings can be predicted exactly. Assign different messages to as many strings as possible to attain that count. With a tolerance of $h$ bit errors, the union bound gives probability at most $L\,2^{-M}\sum_{j=0}^{\min(M,h)}\binom Mj$, capped at one. Overlap of the balls may prevent equality.

Squared error needs a separate argument. Give the reader the low slice and all word values later in the elimination order than the queried input. At its reverse reconstruction step, the queried high word is uniform on a fixed low residue with $t-d_i$ free bits. Its conditional variance is $(4^t-4^{d_i})/12$. Extra information can only lower optimal mean squared error. Replacing $d_i$ by $c_i$ weakens this lower bound, and direct storage attains the new bound by returning the conditional mean. The optimal average uses the largest available precisions.

**One side bit for the most significant bit.** The $u$ hidden most significant bits are fair. Choose two binary predictions for them. A response strategy is one prediction per possible address. If the predictions differ in $k$ places, choosing the closer one increases the expected number correct over $u/2$ by $\mathbb E|2Z-k|/2$ where $Z\sim\mathrm{Binomial}(k,1/2)$. This expectation is nondecreasing in $k$ by convexity of absolute value when adding one independent fair sign. Take complementary predictions, $k=u$. For $u>0$ the gain is

$$
2^{-u}\sum_{j>u/2}(2j-u)\binom uj
=\frac{u}{2^u}\binom{u-1}{\lfloor(u-1)/2\rfloor},
$$

by telescoping adjacent binomial coefficients. Add $n-u$ certain answers and divide the total number correct by $n$. In the eight-byte case four bits are hidden. An auxiliary bit reporting their majority gives $(4+2+3/4)/8=27/32$.

## 4. Sharp boundaries

**Right shift.** Storing `(x >> 4) | ((y >> 4) << 4)` per byte pair gives every requested nibble. Right shift can bring high information into the low positions and lies outside the polynomial write model.

**One bit beyond the width condition.** Let $B=2\ell+1$, $t=\ell+1$, and take three inputs $X_i=2^\ell U_i$ with zero low parts. One $B$-bit register can compute

$$
X_1X_2+X_1X_3+X_2X_3\bmod 2^B.
$$

Its top bit is the majority of the three low bits of the $U_i$, since at least two ones give an odd number of pair products. If a uniform query asks for one of those three bits, predicting the majority succeeds with probability $3/4$. Storing one input directly gives only $2/3$. Thus the general dominance statement can fail already at $w=2\ell+1$. This example concerns the bit-query theorem.

**Other boundaries.** The model excludes query-dependent writes, additional uncharged state, input-dependent branching, and precision changes that invalidate the slice expansion. Arbitrary trained keys or value laws need a separate argument. The binary-position attention head is a controlled test, with no claim of a general lower bound for all attention implementations.

## 5. Verification and context

For equal-width registers Lean uses a different proof of the hidden-word lemma. A smallest set of columns generating the memory range cannot admit a relation with an odd coefficient because that column could be removed. Hence the parities of representatives supported there are determined by the image. If $G$ is the image and $S$ this set, then $(g,b)\mapsto(2g+F(b),\mathrm{top}(g))$ injects $G\times\{0,1\}^S$ into $G\times\{0,1\}^m$. Here $F$ is the word-linear memory and $b$ is lifted with zeros outside $S$. Equality in the first coordinate gives equality of parities, hence of $b$. The top bits and the doubled image then determine $g$. Therefore $|S|\le m$. Any simultaneous change outside $S$ can be canceled inside it. Translations prove the counting identity.

| File | Checked in Lean |
|---|---|
| [Generators](TensorCuts/Generators.lean) | Small generating set for any equal-width linear memory |
| [RandomAccess](TensorCuts/RandomAccess.lean) | Joint uniformity off the set, exact counts and linear upper bound |
| [Polynomial](TensorCuts/Polynomial.lean) | Integer expansion, factorization and arbitrary-reader bound |
| [Sharp](TensorCuts/Sharp.lean) | Direct storage reaches the exact address count |
| [Side](TensorCuts/Side.lean) | Whole-table success with arbitrary side data, necessary alphabet and fixed codebook inequality for natural-valued scores |
| [Attention](TensorCuts/Attention.lean) | Real softmax error, rounding, high extraction, binary logit gap and `eight_bytes` with factor 17/32 |

`Word t` in Lean has $t+1$ bits so that the alphabet is always nontrivial. The examples use `Word 3` for a nibble. The heterogeneous elimination, monotone score argument in full generality, squared-error and majority formulas, and implementation are written arguments. [Tests](test_retrieval.py) check the joint hidden projection on 5,632 small linear memories. They also enumerate all 64 low slices and 63 nonempty bit requests of a three-input quadratic example, optimize two-prediction codebooks on small binary cubes, test the majority counterexample, exhaust byte-pair repacking and compare rational attention to floating-point scaled dot products.

The arithmetic motivation comes from [OpenAI, *Arithmetic tensor geometry*](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026) and the retrieval question in [Feng's two-pairing model](https://arxiv.org/abs/2612.21913). Here an ordinary error bound identifies the rounded target while divisibility removes nonlinear variation on each slice. The proof stands independently of the preprint's asymptotic results.

For other memory models see [Haris and Onak](https://arxiv.org/abs/2502.15955) on compression barriers, [Chen et al.](https://arxiv.org/abs/2606.07205) on streaming attention, and [Laus et al.](https://arxiv.org/abs/2608.14191) on attention-aware transform coding under a quantization noise model. We restrict the write operations, fix the keys and give an exact finite optimum for a discrete target. No priority claim is made.
