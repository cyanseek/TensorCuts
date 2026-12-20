# Same action counts, different multi-agent coordination limits

[中文](MASKS.zh.md) · [Exact policy](masked_cycle.py) · [Proof for arbitrary action masks](TensorCuts/Masks.lean)

Consider three agents with the same required action frequencies. The team broadcasts one shared signal word before a block of actions. Each agent then privately samples a full action word compatible with the broadcast. How much can this increase the probability of agreement **even on the least favored action word**, relative to independent sampling?

Here are two systems with **twelve actions, ten signals, the same frequencies, the same number of choices for each action and the same number of actions for each signal**. Their one-step optima coincide.

| Quantity | `cross` | `split` |
|---|---:|---:|
| One-step optimal minimum lift | 225/4 | 225/4 |
| Two-step smallest possible peak signal mass in a grouping | 1/100 | 1/75 |
| Two-step optimal minimum lift | **10,000** | **5,625** |
| Given the first agent chose the word (2,7), probability the other two match it in our policy | 1/9 | 1/16 |

Lift is a ratio, not a probability. The prescribed probability of (2,7) for one agent is $1/300$. Under independent sampling the last row would be $1/90000$. The last row describes the displayed policies. The optimized objective is the worst lift over **all** words. For every block length $N\ge2$, the ratio of the two optimal worst lifts stays $16/9$.

```sh
python masked_cycle.py --extra 6 --layout cross --length 2 --word 2 7
python masked_cycle.py --extra 6 --layout split --length 2 --word 2 7
python -m unittest test_masked_cycle
```

## Model and reduction

There are $s\ge2$ agents and finite action and signal alphabets. Each agent must realize the same marginal law $p_i>0$ with $\sum_i p_i=1$. A signal $h$ has designable mass $w_h$. Given $h$, agent $j$ independently chooses $i$ with probability $u_{jhi}$. Agent-specific masks impose zeros on forbidden pairs when $w_h>0$. Define

$$
D_i=\sum_h w_h\prod_{j=1}^s u_{jhi},\qquad
\text{minimum lift}=\min_i D_i/p_i^s.
$$

An action may itself be an entire trajectory. For the example its prescribed law is a product and each action must be compatible with the signal at that coordinate. Private draws may be dependent across time within an agent. The signal word can have any distribution, with no requirement that its letters be independent. Agents have the whole signal word in advance. There is no additional common observation, shared noise or feedback. These are finite open-loop policies. The example makes no claim about safety, training quality or real robot performance.

Intersect the masks of all agents. For a function $f$ assigning each action to one of its remaining allowed signals, let $C(f)=\max_h\sum_{f(i)=h} p_i$ and $C_*=\min_f C(f)$. Then

$$
\max_{w,u}\min_i D_i/p_i^s=C_*^{-(s-1)}.
$$

If an action has no common neighbor, no positive guarantee is possible. The theorem applies whenever every action has a common neighbor.

**Proof.** As in the [unmasked problem](COORDINATION.md), broadcast a group with its assigned mass. Independently sample in that group with conditional probabilities proportional to $p$. Each marginal is correct and the lift for an action in a group of mass $c$ is $c^{-(s-1)}$.

Conversely, assume the lift is at least $C^{-(s-1)}$ on every action. Let $v_{hi}$ be the mean of the last $s-1$ agents' conditional probabilities. For each $i$ only common neighbors contribute to $D_i$. By arithmetic-geometric mean and the first agent's marginal,

$$
p_i^s/C^{s-1}\le D_i\le p_i\max_{h\text{ common for }i}v_{hi}^{s-1}.
$$

Choose a maximizing common neighbor $f(i)$. Then $p_i\le C v_{f(i),i}$. Each row of $v$ sums to one, giving the desired allowed packing. [Lean verifies the equivalence](TensorCuts/Masks.lean), including asymmetric policies. This transfers an optimization over masked mixtures of product probability tensors to an indivisible assignment problem.

## An exact family at every block length

Let $0<a\le1/2$, $b=1-a$. The core consists of the six edges of a complete graph on four signal values. An action can use either endpoint.

| Action | Weight | Allowed signals |
|---:|---:|:---|
| 0 | 1 | 0, 1 |
| 1 | 1 | 2, 3 |
| 2 | $a$ | 0, 2 |
| 3 | $b$ | 0, 3 |
| 4 | $b$ | 1, 2 |
| 5 | $a$ | 1, 3 |

Add $d\ge0$ extra actions of weight one and $d$ extra signals. Each extra action can use any extra signal and no core signal. Core actions cannot use extra signals. Divide the weights by $d+4$ for the required probabilities. The mass of an input word is the product of its letter probabilities.

Write $P_N=(d+4)^N C_*$ for the optimal peak divided by the mean signal mass. Equivalently, assign the unnormalized products of weights to signal words and minimize peak load. Since total weight and number of bins both equal $(d+4)^N$, $P_N\ge1$. The exact answer for the complete extra block is

| Case | $P_N$ |
|---|---:|
| $N=1$ or $d=1$ | $1+a$ |
| $N\ge2$, $d$ even, including zero | $1$ |
| $N\ge2$, odd $d\ge3$ | $1+\min(a,1-2a)$ |

The best minimum lift is $((d+4)^N/P_N)^{s-1}$. At $a=1/3$ the excess for odd $d$ is exactly $1/3$ at every length.

### Why the lower bounds persist

One copy of the core has two unit items. Whichever endpoints they occupy, a light edge joins them. One of these two slots must take additional mass at least $a$. Sending actions $0,\ldots,5$ to $(0,2,0,3,1,3)$ attains $1+a$. When $d=1$, fix $N-1$ coordinates to the unique extra action. The remaining coordinate still faces the same obstacle.

For $d>0$, restrict $N-1$ coordinates to extra actions and the last to the core. This gives $K=d^{N-1}$ copies of every edge with $K$ slots at each vertex. Even if the copies can be rearranged arbitrarily, a peak strictly below $1+\min(a,1-2a)$ implies the following.

1. The $2K$ unit items occupy distinct slots alone.
2. The $2K$ items of weight $b$ cannot share a slot with one another because $2b=1+(1-2a)$. They occupy all remaining slots.
3. Each remaining slot can take at most one $a$ item because $b+2a=1+a$. Counting forces exactly one.

Let $r_j$ count non-unit slots at vertex $j$. Each edge's two endpoints have $r_u+r_v=K$. This holds for the unit matching by subtracting the unit counts from $2K$, and for both light matchings by counting their respective items. The triangle $0,1,2$ gives $2r_0=K$. This is impossible for odd $K$. [Replica.lean](TensorCuts/Replica.lean) proves the odd-copy and single-copy obstructions from the six endpoint counts, and checks the two- and three-copy constructions below.

### Matching upper bounds

Words with different patterns of core and extra positions have disjoint signal sets. Handle each pattern separately.

* **No core letters.** Copy all extra indices.
* **Two or more core letters.** Split the core positions into pairs, with one triple if the count is odd. Keep extra indices unchanged. Use a balanced assignment on each pair or triple. The load of a product assignment factors since the preimage of a product signal is the product of its preimages. Every resulting load is one.
* **Exactly one core letter and at least one extra.** Use one extra index to distinguish $d$ copies. Other extra indices are copied. For even $d$ use groups of two, for odd $d\ge3$ use pairs and one triple. A pair can be perfectly balanced. Place one unit item in each vertex's first slot and a complementary pair of light items in its second slot. Each edge has two copies, one for each endpoint.

For three copies, use the following slots. Each entry is the list of weights in one slot. At a vertex, the light weight names refer to its incident edges of the indicated classes, including when $a=b$.

| Vertex | First | Second | Third |
|---:|:---|:---|:---|
| 0 | $a,b$ | 1 | 1 |
| 1 | $a,b$ | $b,b$ | 1 |
| 2 | $a,a$ | 1 | 1 |
| 3 | $a,b$ | $a,b$ | 1 |

This routes three copies of every edge and costs at most $2b$. Alternatively handle the three copies separately at $1+a$. The better of the two costs is the stated bound.

**Balanced pair and triple certificates.** The functions `square` and `cube` in [MassTable.lean](TensorCuts/MassTable.lean) list the input IDs at each destination. Read inputs in base six and signals in base four, padded to the given length. To check a block of length $q=2,3$, give its unit edges the symbolic mass $a+b$. Each fiber must have total polynomial $(a+b)^q$. Expanding the product for every input, every output has coefficient vector $(1,2,1)$ or $(1,3,3,1)$ respectively in increasing powers of $a$. With $a+b=1$ these are exactly balanced. The certificates came from a finite integer feasibility search. Lean checks the permutations, allowed endpoints and symbolic sums independently of the search, for all real $a,b$. The full product assembly and extraction of the replicated subproblem are the written arguments above.

## Two masks with matching local statistics

Take $d=6$. Number the extra actions and signals locally by $0,\ldots,5$. In the program add 6 to the action index and 4 to the signal index.

* **`cross`** allows $j$, $j$ with its low bit flipped, and $(j+2)\bmod6$. The three disjoint pairs $\{0,1\},\{2,3\},\{4,5\}$ support the two-copy construction. Hence $P_N=1$ for $N\ge2$.
* **`split`** allows every signal in the same triple $\{0,1,2\}$ or $\{3,4,5\}$ as the action. Restrict all extra coordinates to the first triple to obtain the odd obstruction $K=3^{N-1}$. Apply the three-copy construction independently within each triple. Thus $P_N=1+\min(a,1-2a)$ for $N\ge2$.

Each extra action and signal has degree three in both systems. The core and the one-step optimum are identical. Substitution of $a=1/3$ and $s=3$ gives the opening table. This comparison holds the marginal law fixed.

## Running a policy

For a broadcast, sample an action word from its required product law and call `encode`. Send only the signal word. Every agent calls `draw` with a private source of independent uniform integers. It resamples each small block according to its input weights in the corresponding fiber. No sampler needs to enumerate the full word space. With rational weights, the implementation uses exact integer intervals.

```python
from masked_cycle import Policy
from fractions import Fraction

p = Policy(6, Fraction(1, 3), layout="split")
signal = p.encode((2, 7))
assert signal == (0, 5)
assert p.load(signal) == Fraction(4, 3)
assert p.guarantee(2, 3) == 5625
# A deterministic check at the left endpoint of each sampling interval
assert p.encode(p.draw(signal, lambda limit: 0)) == signal
```

[Tests](test_masked_cycle.py) compare the Python and Lean tables, verify polynomial coefficients, exhaust 63,320 short inputs across masks and parameters, recover the prescribed probabilities by counting all sampling intervals on small instances, and independently optimize the endpoint splits and local packing for up to four replicas. Longer tests check the inverse relationship up to 1,024 positions. The sampler and the full all-length theorem have not been verified end to end in Lean.

## Context

[CLAS](https://arxiv.org/abs/2211.15824) motivates studying shared latent actions in multi-robot work. Our object is a discrete model with prescribed marginals. The scheduling connection is [restricted assignment](https://arxiv.org/abs/1611.01934). The core graph with equal light weights is precisely the six-job graph in [Shavit's study of the configuration LP](https://arxiv.org/abs/2608.13318). Here the light weights vary, replicated jobs can repeat an edge in the same slot, and we study tensor powers and the agreement objective. The arithmetic obstruction arises from the indivisibility of the counts after taking products. No claim of priority is made.
