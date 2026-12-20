# A shortcut invisible to the first two block optima

[中文](SHORTCUT.zh.md) · [Encoder](shortcut.py) · [Recursive optimum in Lean](TensorCuts/Binary.lean) · [Obstructions in Lean](TensorCuts/Obstruction.lean)

One edge of an eligibility graph is redirected. All input frequencies, the number of choices per input, the strong components on the helper symbols, the set of one-step optimal fractional transports and the first **two** optimal integral peaks stay the same. Starting with the third step, one system loses a fixed fraction and the other loses exponentially little. There is an explicit optimal encoder at every length.

## The two systems

Fix $0<q\le 1/11$ and put $h=(1-3q)/2$. Input words have product weights. Every output letter must be allowed at the corresponding input letter. The encoder can inspect the entire input before writing. It minimizes the maximum total input weight at one output word, denoted $P_n$.

| Input | Weight | Direct edge | Detour |
|---|---:|---|---|
| H | 1 | 0, 1 | 0, 1 |
| A | $h$ | 0, 1 | 0, 1 |
| L | $h$ | 0 | 0 |
| b | $q$ | 1 | 1 |
| u | 1 | u, D | u, v |
| v | 1 | v, D | v, D |
| C | 1 | C, D | C, D |
| D | 1 | C, D | C, D |

**Theorem.** With the detour, $P_n=1+q$ for every $n\ge1$. With the direct edge,

$$
P_n=\begin{cases}
1+q & n=1,2,\\
1+q^n & n\ge 3.
\end{cases}
$$

The helper letters $u,v,C,D$ must exactly fill their four columns in a fractional plan of peak 1. Only $u$ can fill $u$, and then only $v$ can fill $v$. This forces zero traffic on the changed edge. Such a plan exists since H and A can split to top up the two binary columns after L and b. Taking powers and using the helper cut gives fractional optimum 1 at every length.

**A CS interpretation.** Normalize by $W=6-2q$, the sum of the letter weights. For iid inputs, the smallest possible maximum probability of any deterministic output is $P_n/W^n$. Equivalently the optimal output min-entropy is $n\log_2 W-\log_2 P_n$ bits. For [three agents with prescribed action laws](MASKS.md) the best minimum agreement lift is $(W^n/P_n)^2$.

With integer letter weights $(13,5,5,1,13,13,13,13)$, multiply peaks by $13^n$. At length 7, **62,748,518** for the direct edge and **67,575,326** for the detour are exact. Both instances have 2,097,152 inputs.

```sh
python shortcut.py uvb
python shortcut.py uvb --slow
python shortcut.py ubb --q 1/11
python -m unittest test_shortcut
```

## Proof

The positions with helper letters are visible in the output. Different patterns of helper positions therefore do not compete. Work separately on each pattern, gathering helpers first and retaining the relative order inside each of the two groups. Permute the output back afterwards.

### Binary positions alone

Call H, A, L and b binary inputs. On $n$ such positions the exact peak is $1+q^n$. The all-H input must collide with a different input made solely of L and b, forced to its output and weighing at least $q^n$.

Here is a matching code. For $n=1$ send H and b to 1, and A and L to 0. For $n\ge2$ split into lengths $r,s$ differing by at most one. Concatenate the recursive outputs, with two changes:

$$
H^r b^s\longmapsto 0^r 1^s,\qquad
b^r H^s\longmapsto 1^r 0^s .
$$

Exactly $H^n,b^n$ go to $1^n$. The load on $0^n$ is $(2h)^n$. All mixed outputs have load at most $1-q^{n-1}$. Indeed, the first changed destination has load

$$
(2h)^r(1+q^s)+q^s\le(1-3q)(1+q)+q
=1-q-3q^2\le 1-q^{n-1},
$$

and the second is symmetric. Every other mixed output already has a mixed child. If its length is $r$, the bound is

$$
(1-q^{r-1})(1+q^s)\le1-q^{r+s-1}
$$

since $s\ge r-1$. This proves the induction.

Leaving all helpers unchanged and applying this binary code gives peak at most $1+q$ on every pattern, and the all-binary pattern always forces $1+q^n$.

### Why the detour cannot improve

Consider $r$ helpers and one binary input. Call a helper word a prefix. Suppose a schedule has peak strictly below $1+q$. An H input then occupies its output alone, since every other input weighs at least $q$ in this pattern. Give H, A, L, b prices $2,1,1,0$. Every output receives price at most 2 since $3h\ge 1+q$. The total per input prefix is 4, so each output must receive exactly 2.

Assign levels $0,1,2,2$ to $u,v,C,D$ and add across a prefix. Levels can only increase along an edge. The sum of price times level is the same before and after assignment by the exact price totals. Every input of positive price must therefore preserve level in each coordinate. In particular, H, A and L from a prefix containing only $u,v$ stay at that prefix. Since L uses 0, H must take 1. No b can go to such a prefix.

With the detour, the prefix $u^r$ can reach only prefixes over $u,v$ in one application of the mask. Its b has nowhere to go, proving the obstruction, including $r=0$.

With the direct edge at $r=1$, all four b inputs must use C1 or D1. The two H inputs from C,D must stay within C,D and occupy distinct slots. At least one must take a 1 slot, since L from C still needs a 0 slot there. Thus all four b inputs must use the other 1 slot, already carrying price 2, hence weight at least $2h$ before b. But $2h+4q=1+q$. This rules out improvement at length two.

### Direct edge with at least three positions

It suffices to handle the two kinds of mixed patterns below. Unused helpers keep their own output letters. Different values of these unchanged letters use disjoint output sets.

**One binary action and two helpers.** Use this small table for a C,D pair, with the other helper fixed.

| Input | H | A | L | b |
|---|---|---|---|---|
| C | C1 | D1 | C0 | D1 |
| D | D0 | D1 | C0 | D1 |

The loads at C0, C1, D0, D1 are $2h,1,1,2h+2q$. Thus D1 can receive one extra b. Pair the two-letter helper prefixes containing exactly one C or D by fixing the other letter. There are four such pairs. Pair the four prefixes over C,D by keeping the second letter fixed.

At a prefix over $u,v$ only, send H to 1 and A,L to 0, keeping the prefix. For b, change the first helper to D if the helpers are equal, and the second to D otherwise. Use bit 1. The resulting prefixes Du, Dv, uD, vD contribute precisely one extra b to each of the four pairs that have one helper outside C,D. Their D1 slots now carry $2h+3q=1$.

**One helper and $j=1+s\ge2$ binary actions.** At either u or v use the binary code, except for $b^j$ which goes to $D1^j$. This leaves all loads at u,v at most 1.

For C,D use the table on the first binary action and the binary code on the remaining $s$ letters. Make the following changes.

* Send both $CHb^s$ and $DHb^s$ to $C0\,1^s$.
* Send $CbH^s$ to $D1\,0^s$.

The C1 and D0 slots with suffix $1^s$ are left with the all-H input alone. The only other loads needing inspection are

| Output | Load after changes | Upper bound |
|---|---:|---:|
| $C0\,1^s$ | $2h(1+q^s)+2q^s$ | $1-3q^2$ |
| $D1\,1^s$ | $(1-q)(1+q^s)-q+2q^{s+1}$ | $1-q+q^2$ |
| $D1\,0^s$ | $(1-q)(2h)^s+q$ | 1 |

All changes respect the masks. This proves peak at most 1 on every mixed pattern of length at least three. Together with the all-binary lower bound it proves the theorem.

## Verification

[Binary.lean](TensorCuts/Binary.lean) proves the binary optimum for all positive lengths and real parameters in the stated interval. [Obstruction.lean](TensorCuts/Obstruction.lean) proves price conservation, the detour obstruction with any number of helpers, and the single-helper obstruction with the direct edge. The two mixed-pattern constructions and assembly over patterns above are written proofs.

[Tests](test_shortcut.py) enumerate both masks through length 5 at $q=1/11,1/13,1/19,1/41$, check every edge and load, perform a separate one-helper packing search and test selected length-1024 words. The encoder itself never enumerates the output alphabet. The solution permits arbitrary block dependence, with no online execution claim.
