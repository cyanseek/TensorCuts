# A lower bound for Hrubeš's parity representations

[中文](PARITYBOUND.zh.md) · [Lean reduction](TensorCuts/ParityBound.lean) · [Finite checks](test_parity_bound.py)

[Hrubeš, CCC 2024, §6, Problem 1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol300-ccc2024/LIPIcs.CCC.2024.12/LIPIcs.CCC.2024.12.pdf#page=9) asks whether all even subsets of $[t]$ can be represented in dimension $2^{(1/2+o(1))t}$ over $\mathbb C$. The vectors have bilinear self-product 1. Distinct sets with even intersection must have product zero.

**Assuming the Euclidean spectral price theorem, the answer is no.** If $s$ is the dimension, then

$$
\log_2 s\ \ge\ \frac{\sqrt5-1}{2}\,t-O(\sqrt t).
$$

The coefficient is about $0.618034$. The optimal coefficient is unknown here. This leaves open [Problem 2 in the author's longer version](https://users.math.cas.cz/~hrubes/PDFs/palindrome.pdf#page=20), which asks for any exponent below one over the reals.

## Why use a rectangle?

Hrubeš already observed that a positive answer would imply a sum-of-squares formula of length $n^{2+o(1)}$ for blocks of sizes $n,n^2$. The rectangular lower bound in [Sra, Theorem 3.2 and Corollary 3.3](https://hexagonmath.org/pdf/2611.01066v1#page=5) requires $n^{\sqrt5-o(1)}$ under the Euclidean price hypothesis. This gives a short conditional contradiction. The square case alone would not give it.

Below we give a direct reduction for **arbitrary matrices**, including asymmetric ones, and a bound allowing errors in the prescribed entries. We make no priority claim for the short implication. The results use the indicated preprints as mathematical inputs.

## The matrix reduction

Let $a$ range over $N$ labels carrying $x_a,y_a\in\mathbb F_2^m$. Write
$\omega(a,b)=x_a\cdot y_b+y_a\cdot x_b$. A fitting matrix $M$ has diagonal one and $M_{ab}=0$ if $a\ne b$ and $\omega(a,b)=0$. Neither symmetry nor positivity is required.

Let $d=2^m$. Over any field of characteristic different from two, put

$$
P_a(i,j)=(-1)^{y_a\cdot i}[j=i+x_a],\qquad i,j\in\mathbb F_2^m.
$$

These signed permutations satisfy $P_aP_b^{\mathsf T}=(-1)^{\omega(a,b)}P_b^{\mathsf T}P_a$. Form

$$
T_{ai,bj}=\tfrac12 M_{ab}\big(P_aP_b^{\mathsf T}+P_b^{\mathsf T}P_a\big)_{ij}.
$$

On the diagonal blocks this gives the identity. For distinct labels, either $M_{ab}=0$ or the two products cancel. Hence $T=I_N\otimes I_d$.

For a factorization $M=UW$ of inner size $r$, the first term uses $rd$ channels on $(a,i)\mid(b,j)$, with factors $U_{a\ell}P_a(i,h)/2$ and $W_{\ell b}P_b(j,h)$. The second uses $rd$ on $(a,j)\mid(b,i)$, with factors $U_{a\ell}P_a(h,j)/2$ and $W_{\ell b}P_b(h,i)$. Both use the same $M_{ab}$.

Write $n=\log_2 N$, $A=n+m$, $L=\sqrt{n^2+m^2}$ and $\Delta=2\sqrt2$. By Sra's finite two-cut inequality, assuming [Euclidean prices](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf) for the field, for $A>0$,

$$
\boxed{\log_2 r\ \ge\ L-m-\sqrt{A\Delta}.}
$$

Indeed, insert $h=\sqrt{\Delta/A}$ into (3.1) when $h\le L/A$. Otherwise the displayed lower bound is trivial. Only the lower-bound input is needed.

## Even subsets

Take $t=2m+1$. Write the first $2m$ bits as pairs $(p_i,q_i)$ and set the last bit to $\sum_i(p_i+q_i)$, all in $\mathbb F_2$. Set

$$
x_i=p_i+q_i,\qquad y_i=q_i+\sum_{j<i}x_j .
$$

This is a bijection onto pairs $(x,y)$. Expanding $\omega$ gives the sum of $p_i q'_i+q_i p'_i$ and all $x_i x'_j$ with $i\ne j$. This equals the ordinary binary dot product of the full even words, including their last bit. Thus their bilinear Gram matrix fits and has rank at most $s$. With $N=4^m$ this gives

$$
\log_2 s\ \ge\ (\sqrt5-1)m-\sqrt{6\sqrt2\,m}.
$$

For even $t$, restrict to the first $t-1$ coordinates. Equivalently use $m=\lfloor(t-1)/2\rfloor$ throughout.

## Errors on the prescribed entries

For an arbitrary real or complex $M$ of rank $r$ define

$$
E=\sum_{\omega(a,b)=0}|M_{ab}|^2,\qquad
f=\frac{|\operatorname{tr}M|^2}{N E}.
$$

Take $f=0$ if $E=0$. There is no charge on the other entries. Using also the [correlation theorem of Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2381-L2389) and the Euclidean flat supplied there, we get

$$
\boxed{f\ \le\ 2r\,2^{m-L+\sqrt{2A\Delta}}.}
$$

In particular, for a unit diagonal and $N=4^m$, a rank $2^{m+o(m)}$ matrix requires at least $2^{(\sqrt5-2)m-o(m)}$ total squared error per row on average on the prescribed off-diagonal entries.

**Proof.** The same two-cut construction gives $\|T\|_F^2=d E$ and $\operatorname{tr}T=d\operatorname{tr}M$. Its squared cosine with $Y=I_N\otimes I_d$ is exactly $f$. Suppose $f>0$. Rescale $T$ to have trace $Nd$. Conjugate independently on the two factors by uniform signed permutations. Signs kill off-diagonal entries in expectation and permutations average the diagonal. These are local actions and preserve both cuts. The mean of $k=\lceil1/f\rceil$ independent copies has expected squared norm

$$
Nd\left(1+\frac{1/f-1}{k}\right)\le 2Nd.
$$

Some such mean $Z$ has squared cosine at least $1/2$ and both ranks at most $R=krd$.

Place the two pairs at $\pm e_1,\pm e_2$. Their shared-bit cost is $\Delta$, and the target price is $2A$. If $D=L-\log_2 R>0$, use the two hubs at opposite displacements $h=D/A$ along the signed unit direction $(n,\pm m)/L$ on each cut. The spoke bound from Sra's proof gives price at most $2A-2hL+Ah^2+2h\log_2 R=2A-D^2/A$ per cut. Adding them costs at most $\Delta$ more. Correlation at least $1/\sqrt 2$ requires price at least $2A-\Delta$. Thus $\log_2 R\ge L-\sqrt{2A\Delta}$, also true for $D\le0$. Use $k\le2/f$.

## A graph comparison

On the full space of $4^m$ labels, join pairs with $\omega=1$. The graph includes the zero vertex. Its Shannon capacity is exactly $d$. The $d$ vertices with $x=0$ are independent. For the reverse inequality, $H_{ab}=(-1)^{\omega(a,b)}$ satisfies $HH^{\mathsf T}=d^2 I$ by character orthogonality. Thus $I-H/d$ is positive semidefinite. Give vectors with this Gram matrix a common extra coordinate $1/\sqrt d$. They become unit vectors orthogonal on distinct nonedges. On the $k$-th strong power, the tensor vectors of an independent set are orthonormal and have squared projection $d^{-k}$ on the common coordinate. Bessel's inequality gives the upper bound. This comparison is unconditional. The conditional rank bound above exceeds the capacity by an exponential factor in $m$. It concerns ordinary matrix rank, with no assertion about fractional Haemers bounds.

## Verification boundary

[Lean](TensorCuts/ParityBound.lean) checks the signed translations, two channel factorizations, ranks, binary coordinate identity, combined reduction for factored fitting matrices, and scalar exponent calculation with an explicit price premise. The spectral inputs, applications of their inequalities, error argument, and graph comparison are written proofs. The Python checks use small exact integers.

~~~sh
python parity_bound.py
python -m unittest test_parity_bound
lake build TensorCuts
lake env lean Audit.lean
lake env leanchecker --verbose TensorCuts.ParityBound
~~~
