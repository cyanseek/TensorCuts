# 实数平方和合成的节省幅度超过任意固定对数幂

[English](LIFT.md) · [Lean 证明](TensorCuts/RealLift.lean) · [逐项计算](real_lift.py) · [测试](test_real_lift.py)

两个各含 $n$ 项的实平方和相乘，最少需要多少个实双线性形式的平方来表示？将下面恒等式中可行的最小 $R$ 记为 $\sigma_{\mathbb R}(n)$。全文对数以 2 为底。

$$
\left(\sum_{i=1}^n P_i^2\right)\left(\sum_{j=1}^n Q_j^2\right)
=\sum_{\nu=1}^R Z_\nu(P,Q)^2 .
$$

**定理。** 对每个 $n\ge32$，令 $m=1+\lfloor\log n\rfloor$。只用 $0,1,-1$ 作系数，可以做到

$$
R\,2^{\lfloor\sqrt{m/2}\rfloor}\le 2n^2 .
$$

因此

$$
\boxed{\displaystyle \sigma_{\mathbb R}(n)
\le 4 n^2\,2^{-\sqrt{(\log n)/2}} .}
$$

由于 $\sqrt{\log n}/\log\log n\to\infty$，对每个固定的 $C>0$，这个上界都比 $n^2/(\log n)^C$ 低一个趋于零的因子。仍未得到 $n^{2-\epsilon}$ 形式的固定幂次节省。定理无条件成立。[Lean 定理 **all_sizes**](TensorCuts/RealLift.lean) 同时证明上面的整数不等式和任意实数输入下的恒等式。公式在整数上也成立。

[Hurwitz–Radon 经典分块](https://users.math.cas.cz/~hrubes/PDFs/palindrome.pdf#page=2)给出 $O(n^2/\log n)$，[前一版递推](TOWER.zh.md)把节省幅度提高到接近对数的平方。本次的关键是当 $k$ 为 2 的幂时，用 **$k$ 个域坐标** 实现原先要用 $2^k-1$ 个域坐标的幂函数变化。举例说，$\log n=153$ 时，前一版加上不动坐标可以每组放 512 项，现在每组可以放 131072 项。

实系数限制很重要。[Hrubeš 第 7 节](https://users.math.cas.cz/~hrubes/PDFs/palindrome.pdf#page=20)提出实数奇偶表示的固定指数改进问题。[Zhang 和 Zhu](https://arxiv.org/abs/2605.00590)已在具体尺寸上分开不同的数域。本文不主张首创或最优。

## 一、代数构造

考虑 $\mathbb F_2$ 上的分次结合代数。各次系数都取自同一有限加法群 $E$。设 $a,b$ 的次数分别为 $i,j$，乘积的次数为 $i+j$，其系数写作 $a\star_i b$。这个乘法对两边分别满足加法分配律，并且

$$
(a\star_i b)\star_{i+j}c=a\star_i(b\star_j c).
$$

下文次数明确时省去下标，不要求乘法可交换。对一次元素 $u$，以 $u^{[k]}$ 表示它在这个乘法下的 $k$ 次幂的系数。

**引理。** 取 $k=2^h$。存在大小为 $|E|^k$ 的二元向量空间 $X$、函数 $F:X\to E$ 和移动 $T_u x=x+D_x(u)$，具有以下性质。

1. 固定 $x$ 后，$D_x$ 是 $\mathbb F_2$ 线性映射。
2. 同一方向连走两次回到原点，即 $T_u^2=I$。
3. 对所有 $x,u$ 均有 $F(T_u x)=F(x)+u^{[k]}$。

**证明。** 当 $k=1$ 时，取 $X=E$，$F(x)=x$，$D_x(u)=u$。

设引理已对所有这类代数的 $b$ 次幂成立。构造一个新代数，第 $i$ 次的系数为一对 $(a,c)$，分别代表旧代数中的第 $i$ 次和第 $i+b$ 次。定义

$$
(a,c)\star_i'(d,e)=(a\star_i d,\ a\star_i e+c\star_{i+b}d).
$$

两个只有第二分量非零的元素相乘为零。把三个元素的乘积展开，两种结合顺序在第二分量都得到相同的三项，因此新乘法也满足结合律。在这个新代数上调用 $b$ 次幂的归纳假设，所需的整个状态空间大小为 $(|E|^2)^b=|E|^{2b}$。

记移动前的函数值为 $(A,B)$，两个分量的次数分别为 $b,2b$。选择一次输入

$$
v=(u,uA+Au).
$$

对任意正整数 $j$，有

$$
v^{[j]}=(u^{[j]},u^{[j]}A+A u^{[j]}).
$$

因为第二分量恰好由一个因子贡献 $uA+Au$，展开后每个内部项都出现两次，相加为零。形式化证明只需 $j$ 为 2 的幂的情形，使用反复平方。

记 $p=u^{[b]}$。按归纳假设，$A$ 增加 $p$，$B$ 增加 $pA+Ap$。在固定状态下，输入 $v$ 对 $u$ 线性。移动后 $v$ 保持原值，因为 $up+pu=0$。于是新位移对 $u$ 线性，再走一次仍然还原。取新读数为 $A^2+B$，此处平方使用分次代数的乘法。它的变化量是

$$
(A+p)^2+B+pA+Ap+A^2+B=p^2=u^{[2b]} .
$$

归纳成立。两个分量用的是同一份扩张代数状态，这使得所需空间只有 $|E|^{2b}$ 个状态。

## 二、构造正负号

令 $k=2^h$，$s=2k+1$，$q=2^s$，$K=\mathbb F_q$。取 $E=K$，定义

$$
a\star_i b=a b^{4^i}.
$$

它对应映射 $z\mapsto a z^{4^i}$ 的复合。引理中的 $u^{[k]}=u^{1+4+\cdots+4^{k-1}}$。现在用**普通域乘法**把读数平方，取 $W=F^2$，就有

$$
W(T_u x)=W(x)+w,\qquad w=u^{2(4^k-1)/3}.
$$

当 $u\ne0$ 时，$uw^3=u^{2\cdot4^k-1}=u^{q-1}=1$。取到 $\mathbb F_2$ 的绝对迹，得到

$$
\operatorname{Tr}\big(u((z+w)^3+z^3)\big)
=\operatorname{Tr}(1+uwz^2+uw^2z)=1 .
$$

两个混合项有相同的迹，因为 $uwz^2=(uw^2z)^2$。扩张次数 $s$ 为奇数，所以 1 的迹是 1。

## 三、平方和恒等式

两个输入的下标都取自 $K\times X$，其中 $|X|=q^k$。采用[配对求和公式](TensorCuts/RealTower.lean)

$$
Z_{x,a,c}=\sum_{r\in K}(-1)^{\operatorname{Tr}(r W(x)^3)}
P_{r,c+D_x(r)}\,Q_{a+r,c+D_x(r)+x}
\qquad(x,c\in X,\ a\in K).
$$

每个有序输入对唯一确定 $r,x,a,c$，所以对角项之和为两个平方和的乘积。若 $r\ne t$，置 $u=r+t$。把这一交叉项与下面这个形式中对应同一 $r,t$ 的交叉项配对。

$$
y=T_u x,\qquad a'=a+u,\qquad c'=c+D_x(r)+D_y(r).
$$

由对合性得 $D_y(u)=D_x(u)$，再由线性性得 $c'+D_y(t)=c+D_x(t)$。两个 $P$ 下标不动，两个 $Q$ 下标互换，第二节的迹关系令符号乘积反号。配对做两次还原，所有交叉项抵消。对 $N=q^{k+1}$，所用形式数恰为 $N^2/q$。

| $k$ | $\log N$ | 每个形式的项数 $q$ | $\log(N^2/q)$ |
|---:|---:|---:|---:|
| 1 | 6 | 8 | 9 |
| 2 | 15 | 32 | 25 |
| 4 | 45 | 512 | 81 |
| 8 | 153 | 131072 | 289 |
| 16 | 561 | 8589934592 | 1089 |

## 四、任意长度

选择满足 $(2k+1)(k+1)\le m$ 的最大 2 的幂 $k$。因为 $m\ge6$，至少可选 $k=1$。下一级装不下，因此

$$
m<(4k+1)(2k+1)=(2s-1)s<2s^2 .
$$

给 $X$ 增加 $m-s(k+1)$ 个保持不动的二元坐标，原位移在这些坐标上取零，以上等式仍然成立。把两组输入补零到 $2^m\le2n$。于是 $R\,2^s=2^{2m}\le4n^2$，结合 $\lfloor\sqrt{m/2}\rfloor+1\le s$，就得到开头的整数不等式。

## 五、实数奇偶表示推论

当 $t=2m+1$ 且 $m\ge6$ 时，[前文的两份特征标构造](TOWER.zh.md#实数奇偶表示推论)只需要位移、对合及迹关系。在扩充后的 $X$ 上，它给出 $2^{2m+1-s}$ 维实数奇偶表示。由于 $s>\sqrt{m/2}$，维度上界为

$$
O\left(2^{t-\sqrt t/2}\right).
$$

偶数 $t$ 可以嵌入 $t+1$。Hrubeš 第 2 问要求的固定指数改进在此仍未达到。这一推论为单独的书面证明，未计入实平方和的 Lean 证明。

## 复算

~~~sh
python real_lift.py
python -m unittest test_real_lift
lake build TensorCuts
lake env lean Audit.lean
lake env leanchecker --verbose TensorCuts.RealTower
lake env leanchecker --verbose TensorCuts.RealBound
lake env leanchecker --verbose TensorCuts.RealLift
~~~

Python 示例可以单独计算任意一项。在 $k\le4$ 的各级，对两个选定状态遍历全部非零方向。在 $k=8$ 时检查选定方向。测试还独立展开分次乘法、穷举 $k=1$ 的交叉配对、核对输入位长至 8192 的整数界。大规模尺寸均由一般定理给出，未实际展开全部大数组。
