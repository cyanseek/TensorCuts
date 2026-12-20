# One step of lookahead changes the optimal law of completed binary words

[中文](ERASURES.zh.md) · [Streaming code](erasures.py) · [Lean cost theorem](TensorCuts/ConvexLoad.lean) · [Exact distances](TensorCuts/Variation.lean)

Fill every `*` in a binary word, keeping every visible bit. There is no external randomness. How evenly can a deterministic rule distribute its outputs?

Assume $n\ge1$ independent input symbols with probabilities $1/4,1/4,1/2$ for $0,1,*$. Let $U_n$ be uniform on $n$ bits, and measure total variation by half the sum of absolute probability differences.

| Information available when writing bit $i$ | Optimal total variation from $U_n$ | Smallest possible largest output probability |
|---|---:|---:|
| Input through $i$, output irrevocable | $1/4$ | $(2^{n+1}-1)/4^n$ |
| Through $i+1$, retaining one flag | $2^{-n-1}$ | $(2^n+1)/4^n$ |
| Entire input | $2^{-n-1}$ | $(2^n+1)/4^n$ |

Each optimal rule also minimizes **every convex penalty summed over output probabilities**. The two rules use the following flags. Write $M_i=1$ for a hole and $0$ for a visible bit.

* **Online.** Fill a hole by $M_{i-1}$, starting with $M_0=1$.
* **Lookahead.** Fill a hole by $M_{i+1}$, wrapping $M_{n+1}=M_1$.

A stream can keep the first flag and postpone its current output until the next input arrives, emitting the last output at end of stream. With one-step lookahead **every proper subset of the output coordinates is exactly uniform**. The remaining bias is entirely in the parity of the complete word.

```sh
python erasures.py --enumerate "0*1**01*"
python -m unittest test_erasures
```

For the example the outputs are `00101010` and `00110010`. The program checks all 6,561 possible inputs. The two total variations are $1/4$ and $1/512$. The streaming rules use linear time and constant working memory. Enumeration is an optional exponential verification.

This models distribution matching with hard compatibility constraints. It does not measure truth recovery, predictive accuracy or the quality of statistical estimates. If independent fresh fair bits were free, filling each hole with one of them would give an exactly uniform output. Changing the input probabilities can also change the bounds.

## Proof from integer masses

Clear the denominator $4^n$. A partial observation with $r$ holes weighs $2^r$. Write $L_y$ for the mass assigned to the completed word $y$. The vector has length $2^n$, total $4^n$ and mean $m=2^n$. It is a restricted assignment instance of the [masked coordination model](MASKS.md), with the compatible completions as neighbors. The product law makes the integers factor across positions.

**Parity.** Every $L_y$ is odd. The fully visible word $y$ is forced to stay at $y$, contributing one. All other contributions are even. In particular, every mass differs from its mean by at least one. For any convex $\phi$ the secant line joining $m-1$ and $m+1$ is below $\phi$ at every allowed odd integer. Summing this affine bound uses only the total. It is attained by any vector containing just $m-1,m+1$, necessarily half of each.

**Closing the cycle.** Write $\chi_S(y)=(-1)^{\sum_{i\in S}y_i}$. Fix any nonempty proper set $S$. If some position in $S$ is visible, its independent fair bit makes the conditional mean of $\chi_S$ zero given the flags. On the event that all of $S$ is missing, take a position in $S$ with successor outside $S$. The successor's flag is still fair and appears only once, again giving zero. For $S$ the full set only the all-missing event contributes, with sign $(-1)^n$ and probability $2^{-n}$. Expanding the indicators of individual output words as products of sign factors gives

$$
\Pr(Y=y)=2^{-n}+(-1)^{\#\{i:y_i=0\}}4^{-n}.
$$

This attains the two nearest odd masses. Summing away even one coordinate cancels the parity term. The normalized peak load is $1+2^{-n}$ times the mean. Thus the gap from perfect balance vanishes exponentially but never disappears at any finite length.

## Why immediate decisions cost more

Consider the input prefixes of length $t$ giving a particular output prefix of integer weight $k$, measured in units of $4^{-t}$. The next two output branches have odd weights summing to $4k$. This uses causality since all earlier outputs must stay fixed. The most balanced split is $2k-1,2k+1$.

The online rule achieves this split everywhere. Let $a,b$ count the weight of the input prefixes in the group ending with a visible letter or a hole. Initially $(a,b)=(0,1)$. On reading the next **output** bit, update by

$$
0:\quad (a+b,2a),\qquad 1:\quad (a+b,2b).
$$

The two entries stay one apart, so the children have the two prescribed weights. Starting at one, the terminal weights are every odd number from $1$ through $2^{n+1}-1$ exactly once.

To prove simultaneous optimality, fix any convex real function $\phi$. Replacing the two child costs by the best possible sum induces the parent penalty

$$
\psi(k)=\phi(2k-1)+\phi(2k+1),
$$

which is again convex. Induct backward to the root. Every causal completion pays at least the resulting cost. Our rule achieves equality at each step. This comparison covers arbitrary internal memory and rules designed for a known horizon. A rule on a finite horizon can always be extended afterward without changing the earlier outputs.

For total variation take $\phi(x)=|x-m|$ and divide the sum by $2\cdot4^n$. For the odd progression the sum is $2(1+3+\cdots+(2^n-1))=2^{2n-1}$. The closed cycle has sum $2^n$. The peak bounds also follow by applying the hinge cost $\max(0,x-c)$ at any proposed peak $c$. The convex comparison is the usual [majorization criterion](https://homepage.univie.ac.at/immanuel.bomze/files/121009-w.polonik.pdf#page=19), so every Schur-concave entropy is maximized by the corresponding rule.

## Which local read graphs suffice?

Here the graph has $n\ge4$ positions and no loops. An arc $i\to j$ permits a hole at $i$ to inspect the original symbol at $j$. There is no communication of filled outputs and choices of which indices to query are fixed in advance.

**One neighbor per hole.** Attaining the unrestricted optimum is possible exactly when the permitted graph contains a directed Hamiltonian cycle. In a graph without one, every such rule has

$$
\operatorname{TV}\ge 2^{-\lfloor n/2\rfloor-1}.
$$

A hole may use a different Boolean function of its chosen neighbor at each position. If any function is unbalanced under the input law, its probability of a one differs from $1/2$ by at least $1/4$. The site's output bias is at least $1/8$. A balanced map of the three symbols must be the hole flag or its complement. If two positions read the same flag, their pair sign has expectation of absolute value $1/4$, again forcing total variation at least $1/8$. Indeed both have to be missing and then the product has constant sign. For any nonempty $S$, the bias of its parity event gives $\operatorname{TV}\ge |\mathbb E\chi_S|/2$.

The remaining read maps are permutations without fixed points. Each cycle of length $r$ gives a marginal at distance $2^{-r-1}$ by the closed-cycle calculation, unaffected by complementing some filling rules. Unless the permutation is a single cycle, the shortest cycle has length at most $\lfloor n/2\rfloor$. A single cycle attains the optimum. The shortest cycle gives a lower bound only. For two cycles of the same length $r$, the exact distance is $2^{-r-1}+2^{-2r-2}$ by multiplying their two independent parity perturbations. For two cycles of different lengths it equals the shorter cycle's distance.

**Affine functions of many flags.** A second class permits XOR of any allowed neighbor flags and an optional constant. Let $G$ now contain exactly the reads actually used after canceling repetitions. Independence gives, for every nonempty $S$,

$$
|\mathbb E\chi_S| =
\begin{cases}
0 & \text{if some vertex outside }S\text{ receives an odd number of arcs from }S,\\
2^{-|S|} & \text{otherwise}.
\end{cases}
$$

In fact on the all-missing event for $S$ the outside flags appear with precisely these multiplicities. Any nonzero moment of a proper subset forces distance at least $2^{-n}$, worse than the optimum. If some vertex has even indegree, take all other vertices as $S$. Otherwise every vertex has positive odd indegree, so there is a directed cycle. A shortest directed cycle has no extra internal arcs, since a chord would shorten it. If this cycle omits any vertex, take its complement as $S$. Each cycle vertex receives one internal arc and hence an even number from $S$. This again gives a biased proper subset. Thus the only optimal affine read graphs are single spanning directed cycles.

Consequently the decision problem of whether a permitted graph admits an optimal rule is NP-complete in **each** of these two restricted classes, by equivalence to [directed Hamiltonian cycle](https://www2.seas.gwu.edu/~simhaweb/champalg/tsp/papers/KarpOriginal.pdf). A cycle is a polynomial certificate. The exponential gap above concerns the one-neighbor model. The proofs do not classify arbitrary nonlinear functions of several neighbors.

```python
from erasures import affine_witness, find_cycle, parity_bias
from fractions import Fraction

g = [[1], [0], [3], [2]]
assert find_cycle(g) is None
s = affine_witness(g)
assert parity_bias(g, s) == Fraction(1, 4)
assert find_cycle([[1], [2], [3], [0]]) == [1, 2, 3, 0]
```

## Verification and scope

[Erasures.lean](TensorCuts/Erasures.lean) proves parity, total mass and the causal child identity from the actual rules. [Feedback.lean](TensorCuts/Feedback.lean) verifies compatibility, the online update and the closed load bound via its two starting flags. Lean indexes words newest first. The closed rule there uses the previous flag with the last flag wrapped. Reversing the word gives the lookahead implementation above and just permutes the load vector. [ConvexLoad.lean](TensorCuts/ConvexLoad.lean) proves both convex optima. [Variation.lean](TensorCuts/Variation.lean) verifies both total variation equalities and lower bounds. The sign expansion, graph classification, direct peak and entropy consequences, code, and stream reversal argument are written or executable results outside Lean.

[Tests](test_erasures.py) compare complete laws through length ten, exhaust all 64 unrestricted rules at length two and 8,192 causal rules at length three, and check all 4,096 loop-free directed graphs on four vertices. They also verify all 1,296 balanced one-neighbor rules on four vertices and the single-site obstruction for the other local maps.

[Binary erasure quantization](https://arxiv.org/abs/cs/0408008) studies compatibility with the visible symbols under a codebook constraint. Here every completed word is available and must occur. The optimization concerns the output law and the time at which symbols become irrevocable. This is a finite source model. No claim of priority is made.
