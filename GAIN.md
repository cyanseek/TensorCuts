# A linear bound on the gain from a modular lookup

[中文](GAIN.zh.md) · [Matrix proof](TensorCuts/Tangent.lean) · [Block proof](TensorCuts/BlockGain.lean) · [Exact arithmetic](gain.py)

How much can a table improve on always returning zero? In the [two-bank model](PRECISION.md), write $e_{ij}$ for the squared error summed over **all** candidate addresses at query $(i,j)$. Set $L_\pi=\sum_{ij}\pi_{ij}e_{ij}$ for a joint probability law on $d^2$ queries. For $q\ge1$ integer bits, $b\ge0$ fractional bits, let

$$
 B(b,q)=\frac{4(b+q)\ln 2}{1+4(q-1)\ln 2}\le 3(1+b/q).
$$

If $\max_{ij}\pi_{ij}\le C/d^2$, then for **every** $1\le t\le d$,

$$
 \boxed{1-L_\pi\le \frac{CB(b,q)}{d}\left(\frac m t+vt\right).}
$$

Here $m$ is the width for $(i,j)\mid(k,l)$ and $v$ that for $(i,l)\mid(j,k)$. The bound requires neither a product law nor a uniform cap on the errors. Only the total raw table must be on the grid. The proof permits any choice of representatives after the modular operation.

For example, let $d=m=65536$, $v=4$, $C=2$, $q=b=1$. The single-label bound is vacuous. Taking $t=128$ proves $L_\pi\ge 0.826713$ after rounding down. This lower bound applies to every admissible design.

```sh
python gain.py
python -m unittest test_gain
```

## Keep the rank in the determinant estimate

Use the setting of the [two-error determinant inequality](DETERMINANT.md), based on [Feng, Section 4.3](https://arxiv.org/pdf/2612.21913#page=24). For matrices of order $N$ let $r=\operatorname{rank} X$, $s=\operatorname{rank} U$, and $G=N-\|I-U\|_F^2$. The previous estimate gives $r(b+q)\ge G(q-\log_2(1+\sqrt{1-G/N}))$ for $G\ge0,N>0$. At $q=1$ its coefficient of $G$ vanishes as $G/N$ tends to zero. We can instead use a fixed positive coefficient.

Choose a nonzero minor $D$ of order $s$. The arithmetic lower bound gives $\ln|D|\ge s\ln M-r\ln(SM)$. For any $u>0$, Hadamard's inequality and $x\le u^2\exp(x/u^2-1)$ applied to each squared row norm of this minor give

$$
 2u^2\big(\ln |D|-s\ln u\big)\le \|U\|_F^2-su^2.
$$

The column projection $P$ satisfies $\|P\|_F^2=s$ and $\|P-U\|_F^2=s-G$. For $a\ge0$, the squared norm of $aP+(P-U)$ is nonnegative. Expanding gives $a\|U\|_F^2\le(1+a)((1+a)s-G)$. Take $u=1+a$ and combine the inequalities to get

$$
 G+\left[2a(1+a)\ln\frac M{1+a}-(1-a^2)\right]s
 \le 2a(1+a)r\ln(SM).
$$

The parameter $a$ is free, independent of the error. For $a=1$, $M\ge2$ and $s\ge G$ this yields

$$
 \big(1+4\ln(M/2)\big)G\le4r\ln(SM).
$$

Setting $S=2^b,M=2^q$ gives $G\le B(b,q)r$. The two estimates can be used together. For instance the older bound remains stronger at zero error. For $q>1$ one may also set the bracketed coefficient to zero. The equation $2a\ln(M/(1+a))=1-a$ has a unique solution in $(0,1)$ by monotonicity and endpoint signs. That choice gives $G\le 2a(1+a)r\ln(SM)$.

## From a matrix to a query law

For any $t$-element set $T$ of first labels choose any $H\subseteq T\times[d]$. Restrict **both** the query pair and the candidate pair to $H$. The target is an identity of size $|H|$. The raw restricted rank is at most $m+vt^2$. An ordinary product contributes at most one. In a crossed product $C_{il}D_{jk}$, fix $i,k\in T$. With the row and column indicators for those fixed labels the product separates as a function of $(i,j)$ times one of $(k,l)$. Sum over the $t^2$ choices. Dropping candidate columns can only reduce each error, so

$$
 \sum_{(i,j)\in H}(1-e_{ij})\le B(b,q)(m+vt^2).
$$

Choose just the improving queries in each block. Multiplying each retained gain by at most $C$ bounds the weighted sum with weights $d^2\pi_{ij}$ from above. Average over the $d$ cyclic translates of one $T$. Every first label occurs $t$ times. Dividing gives the boxed formula.

For the crossed bank alone, [screening](SCREEN.md) with any integer lift of real rank $R$ at precision $b+q$ gives a second inequality. If the law is uniform on a nonempty mask $E$, then $1-L_E\le B(b,q)vR/|E|$. Here $|E|$ counts selected query pairs.

## Rates and limitations

Assume $C$ is bounded, $m\le d^{\rho+o(1)}$, $v\le d^{\sigma+o(1)}$, $0\le\rho,\sigma\le2$ and $1+b/q\le d^{\gamma+o(1)}$. Taking $t$ of order $d^{\max(0,(\rho-\sigma)/2)}$ shows that a fixed positive gain requires

$$
 \gamma+\max\{\sigma,(\rho+\sigma)/2\}\ge1.
$$

For $\rho\le\sigma$ this matches the [favorable-law construction](INDUCED.md) at the exponent level. For $\rho>\sigma$ the estimate improves on the single-label test. We do not have a matching construction in general. Uniform queries allow other stronger tests.

The supporting inequality, the linear bound, the arbitrary subset and weighted laws, and the crossed mask bound are Lean theorems [listed in the audit](Audit.lean). The rate calculation and the optional scalar optimization for $q>1$ are written arguments. [gain.py](gain.py) uses the displayed $B$, with a rational upper bound on $\ln2=2\sum_{k\ge0}3^{-2k-1}/(2k+1)$ obtained by bounding the tail by its first term times $9/8$. The price increases with this logarithm. For $v>0$, convexity reduces the integral minimum to the clipped neighbors of $\sqrt{m/v}$. [Tests](test_gain.py) compare with all feasible block sizes on 7,920 small parameter triples.
