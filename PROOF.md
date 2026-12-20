# A finite cut bound for wrapping integer registers

## Specification and claim

An input coordinate $x_i$ ranges from zero to $Q_i-1$. The only information available across a cut is the register vector

$$
z_k(x) = \sum_j C_{kj}x_j \pmod{L_k}.
$$

All entries are integers. The radices $Q_i$, register periods $L_k$ and scales $D_i$ are positive. A decoder succeeds at $x$ if **all** its outputs satisfy

$$
f_i(z(x)) \equiv D_i x_i + \sum_j E_{ij}x_j \pmod{D_i Q_i}.
$$

The signed matrix $E$ is fixed. The decoder may be arbitrary. Nonzero $E$ describes a specified residual in the target map, so feasibility for that residual is a different question from exact reconstruction. The obstruction also applies uniformly over a class of residuals if the row test holds throughout that class.

Choose any positive strides $s_i$ dividing $Q_i$ and put $q_i=Q_i/s_i$. Fix an offset $0\le a_i<s_i$ and write $x_i=a_i+s_i u_i$ for $0\le u_i<q_i$. For each register define

$$
g_k=\gcd\big(L_k,\ (C_{kj}s_j)_{j:q_j>1}\big), \qquad W_k=L_k/g_k.
$$

The gcd of the period alone is the period. Smaller positive common divisors also work, with weaker bounds.

**Row test.** For each nonempty set $S$ of coordinates, there must be some $i\in S$ with

$$
\sum_{j\in S}|E_{ij}|(Q_j-s_j)<D_i s_i. \tag{1}
$$

**Claim.** Under (1), at most $\prod_k W_k$ points per offset can be decoded successfully. Thus success everywhere requires

$$
\prod_i q_i\le\prod_k W_k. \tag{2}
$$

For a uniform input and a deficit of $\delta=\log_2(\prod_i q_i/\prod_k W_k)>0$ bits, success probability is at most $2^{-\delta}$. This also holds after averaging over decoder randomness independent of the input. The same count would apply to an input-independent random choice among encoders satisfying the **same** bound.

## Proof

Fix the offset. Every register is confined to a single congruence class modulo $g_k$ inside a period of length $L_k$, hence has at most $W_k$ values. This product upper bound may count joint states that cannot occur.

Suppose two distinct successful points give the same registers. Take $S$ to be their differing coordinates. At the row guaranteed by (1), subtraction of the two output congruences gives

$$
D_i s_i (u_i-u'_i)+e_i \equiv 0 \pmod{D_i s_i q_i},
\qquad
e_i=\sum_{j\in S}E_{ij}s_j(u_j-u'_j).
$$

The ordinary bound $|e_i|<D_i s_i$ and divisibility by $D_i s_i$ force $e_i=0$. Then $q_i$ divides $u_i-u'_i$, so these two digits agree. This contradicts $i\in S$. Consequently successful points inject into the register states. Sum the bound over the $\prod_i s_i$ offsets and divide by $\prod_i Q_i$ for the probability statement. The proof only needs the residual difference bound on the selected row. Absolute residuals need not be small.

To check (1), start with all rows and repeatedly remove a row meeting the inequality on the remaining set. If this stops early, the remaining set witnesses failure. If it finishes, the first removed member of any nonempty subset witnesses (1) on that subset by nonnegativity. Strictness matters. For one binary digit, $D=1,E=-1$ cancels the target identically and gives equality in (1) at stride one.

## Finding the largest capacity deficit

For $Q_i=2^{b_i}$ and $L_k=2^{w_k}$, put $s_i=2^{t_i}$ with $0\le t_i\le b_i$. Let $c_{ki}=\max(0,w_k-v_2(C_{ki}))$ for a nonzero tap and zero for a zero tap. Register $k$ contributes

$$
\log_2 W_k=\max\big(\{0\}\cup\{c_{ki}-t_i:t_i<b_i\}\big).
$$

Create left vertices $(i,t)$ for $0\le t<b_i$, and right vertices $(k,j)$ for $0\le j<w_k$. Link $(i,t)$ to $(k,j)$ exactly when $j<c_{ki}-t$. Left neighborhoods for each input are nested. Taking all left levels $t\ge t_i$ gives demand $\sum_i(b_i-t_i)$ and neighborhood size $\sum_k\log_2 W_k$. Conversely, any selection can be completed to these suffixes without adding neighbors. Hence the maximum capacity deficit is the maximum of $|U|-|N(U)|$ over all left sets.

A matching of size $M$ leaves $B-M$ unmatched left vertices, where $B=\sum_i b_i$. Every deficit is at most $B-M$. When no augmenting path remains, start at every unmatched left vertex, follow edges to the right and matched edges back. All reached right vertices are matched, and their mates together with the unmatched starts are exactly the reached left set. The reached left set therefore attains $B-M$. This proves optimality of the search in [check.py](check.py). With $V$ vertices and $F$ edges the simple augmenting-path implementation uses $O(B(V+F))$ time for matching and $O(V+F)$ graph space, polynomial in the expanded bit widths.

The matching calculation optimizes capacity alone. The implementation tests (1) on its returned maximizer. If that fails, no claim is made. This separation matters for nonzero residuals. Even for $E=0$ a zero deficit does not imply feasibility. Two identical registers can each have full individual range.

## A strict gap and a tight repair

Let $m>1$ be an integer and let $x,y$ each have radix $m^2$. The bank

$$
(a y\bmod m,\quad mbx+cy\bmod m^3)
$$

has nominal size $m^4$ for any integer multipliers $a,b,c$. Fix $y$ modulo $m$. The first register is constant and the second has at most $m^2$ possible values among $m^3$ inputs. Under (1) the uniform success probability is at most $1/m$.

For $a=b=c=1$, every fixed $y$ allows all $m^2$ values of $x$ to be distinguished. Choosing one $y$ per residue modulo $m$ and decoding those representatives achieves $1/m$ whenever (1) holds. Widening the first register to modulus $m^2$ yields exact recovery by $x=((z_1-y)\bmod m^3)/m$, after which the requested outputs can be computed. The same lower bound applies to added side information, which needs at least $m$ states for zero error.

For $m=2^h$ and unit multipliers, every nonempty input subset tested at a **common** stride $2^t$, $0\le t<2h$, passes (2). With only $x$ active the supply is $2h-t$. With only $y$ it is at least $3h-t$. With both the supply is $3h-t+\max(0,h-t)$, at least the demand $4h-2t$. Independent strides $(1,m)$ expose an $h$-bit deficit. This is an unbounded gap between the two tests.

## What is checked

- Lean proves (2) for all-input success via the zero-offset box, the abstract separation lemma, the general bank obstruction, and failure and repair for the concrete two-bit residual in [alias.json](alias.json). See [Audit.lean](Audit.lean).
- The offset counting argument, tight probability, common-stride comparison and matching reduction are written proofs. The Python implementation is tested separately. [test_check.py](test_check.py) compares matching against gcd-based enumeration on 5,625 small banks and directly counts register states on rejected examples.

## Related work

[OpenAI, *Arithmetic tensor geometry*](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026) studies a shared index across a cut, separating a divisible error from an ordinary norm error. Its robust cut-rank theorem uses minors and singular values. [Feng, *Arithmetic Tensor Geometry and the Cost of Sharing Information*](https://arxiv.org/abs/2612.21913) discusses related two-error questions for memory retrieval with two fixed pairings. Here the resource is a specified bank of wrapping integer residues with known taps, and the proof counts inputs successively distinguished on a strided box. The row condition differs from a Frobenius norm bound. No comparison of general tensor ranks or general memory architectures follows.

[Deterministic network models](https://web.stanford.edu/~dntse/papers/wirelessflow.pdf) also count distinguishable states across cuts. Our calculation uses integer carries and local divisibility before decoding. The matching argument is a direct application of classical bipartite matching. No priority claim is made for the underlying tools.
