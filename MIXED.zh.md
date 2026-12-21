# Bergman 的混合乘积不等式最多相差多少？

[固定每对 $(n,h)$ 的精确公式](FIXED.zh.md)进一步收紧了下文的有限界。

允许 $n$ 变化时的精确最大值、首次取等的指数及取等结构见[第一次失效恰在七维](EXTREMAL.zh.md)。

[English](MIXED.md) · [精确算例](mixed_power.py) · [测试](test_mixed_power.py) · [对幂施加另一种条件](LAYERS.zh.md)

固定任意域 $F$ 和整数 $n\ge2$。设 $V$ 是一个交换结合 $F$ 代数的有限维子空间，代数可以没有单位元。记

$$
 W=V^n=\operatorname{span}\{v_1\cdots v_n:v_i\in V\},\quad
 h=\dim W,\quad s=\dim\big(V/\{v\in V:vW=0\}\big).
$$

也就是说，所有 $n$ 重乘积只占 $h$ 维空间。再乘一个来自 $V$ 的因子，有多少种线性独立的作用方式？[Bergman 第 23 问、式 (22)](https://math.berkeley.edu/~gbergman/papers/Eggert.pdf#page=16)问的是 $s\le h$ 是否必然成立。已有反例。这里允许代数和 $V$ 同时变化，求**每个给定的 $h$ 下最大的 $s$**，记作 $E_{n,F}(h)$。

**定理。** 设 $\beta=1-1/n$。当 $h\to\infty$ 时，

$$
 \boxed{E_{n,F}(h)=
 \frac{\beta^\beta}{(1+\beta)^{1+\beta}(n!)^{1/n}}\,
 h^{2-1/n}+O_n(h^{2-2/n}).}
$$

误差常数与底域无关。$n=2$ 时，主项是 $2h^{3/2}/(3\sqrt6)$。例如 $h=10{,}000$ 时，下文的有限界给出 $272{,}440\le E_{2,F}(h)\le283{,}839$。仅 $h=7$ 就能达到 $s=8$。

### 已知工作与问题边界

[Stanley 例 4.3](https://math.mit.edu/~rstan/pubs/pubfiles/30.pdf#page=14)给出了利用反向分次对偶模的经典构造。[已有的第 23 问反例](https://the-omega-institute.github.io/trureturing-mdbook/Problems/bergman-question23.html)说明了两者的联系，给出任意域上比值无界的一族例子。这里用多份对偶模给出下界，对任意乘法给出主项相同的上界。不主张首创。该问题使用所有**混合乘积**的线性张成空间。[Eggert 猜想](https://arxiv.org/abs/2612.28571)研究特征 $p$ 下纯 $p$ 次幂的张成空间，两者不同。

## 一、显式构造

取 $r\ge1$ 个变量和 $t\ge1$ 份对偶模。多重指标是非负整数向量，大小为各分量之和。代数的基由下列符号组成。

- $e_\alpha$，其中 $1\le|\alpha|\le n$。
- $f_{j,\alpha}$，其中 $1\le j\le t$ 且 $0\le|\alpha|\le n$。

两个 $e$ 相乘把指标相加，总次数超过 $n$ 则取零。若逐坐标有 $\alpha\le\delta$，定义 $e_\alpha f_{j,\delta}=f_{j,\delta-\alpha}$，否则乘积为零。两个 $f$ 的乘积取零。按交换律和双线性延拓。含一个 $f$ 的三重积，两种加括号方式都减去同一组指标之和，非零条件一致。特别地，指标总大小超过 $n$ 时必然无法减去。含至少两个 $f$ 时，两种括号均给出零。因此乘法结合。

取 $V$ 由大小为一的 $e$ 和大小为 $n$ 的 $f$ 张成。$V^n$ 的基恰为大小为 $n$ 的 $e$ 和大小为一的 $f$。后一类的每个符号均可从大小为 $n$ 的指标扣去 $n-1$ 个单位指标得到。用大小为 $n$ 的 $e_\alpha$ 乘待测向量，可在输出 $f_{j,0}$ 中读出每个 $f_{j,\alpha}$ 的系数。用 $f_{1,\epsilon_i}$ 乘它可读出 $e_{\epsilon_i}$ 的系数，这里 $\epsilon_i$ 为第 $i$ 个单位指标。故相对零化子为零。记

$$
 L_n(r)=\binom{r+n-1}{n}.
$$

于是

$$
 h=L_n(r)+tr,\qquad s=r+tL_n(r).
 \tag{1}
$$

此构造在任意特征下成立。取 $n=r=t=2$ 即得到 17 维代数，$s=8,h=7$。如需让 $h,s$ 同时增加一，给代数直和一份 $F[z]/(z^{n+2})$ 的正次理想，在 $V$ 中只添生成元 $z$。这些例子均为幂零代数。

## 二、同一乘法张量的两个切分

定义

$$
 R_n(a)=\max_{c\in\mathbb Z_{\ge1}}\frac{\min(a,L_n(c))}{c}.
$$

先证有限上界

$$
 s\le h+\max_{0\le a\le h,\ a\in\mathbb Z}(h-a)R_n(a).
 \tag{2}
$$

乘法张量把 $v_0,\ldots,v_n$ 送到 $v_0\cdots v_n$。先把任意 $n$ 个因子相乘，中间空间都只要 $h$ 维。关键是让两种分组分别使用这 $h$ 维中**互不重复**的两部分。

### 拆分维数

可以先把标量扩张到无限域。$h$ 是有限个乘积的秩，$s$ 是映射 $V\to\operatorname{Hom}(W,V^{n+1})$ 的秩，扩域均保持。选取 $z\in V^{n-1}$ 使 $M_z:V\to W,\ v\mapsto vz$ 的秩最大。记 $K=\ker M_z$。

每个 $y\in V^{n-1}$ 都有 $M_y K\subseteq M_z V$。证明是给 $M_z$ 选基，使其左上角为 $\rho$ 阶单位阵，其余为零。$M_z+\lambda M_y$ 的全部 $\rho+1$ 阶子式恒为零。把单位阵所在行列各扩充一行一列，行列式中 $\lambda$ 的一次项就是 $M_y$ 右下块对应的元素。这也涵盖秩为零的情况，空块无需检查。

由此得到

$$
 B=K V^{n-1}\subseteq zV,\qquad KB=0.
$$

后一式用到 $Kz=0$。设 $b=\dim B$，$a=\dim(W/B)=h-b$。从 $V$ 限制到 $K$ 至多损失 $h$ 维。取补空间 $V=K\oplus X$，记 $D=V^{n+1}$。每个 $k\in K$ 给出对称多线性映射

$$
 F_k:\underbrace{X\times\cdots\times X}_{n}\longrightarrow D,\qquad
 (x_1,\ldots,x_n)\longmapsto k x_1\cdots x_n .
$$

乘积除 $k$ 外再含一个来自 $K$ 的因子就因 $KB=0$ 而消失。因此 $k\mapsto F_k$ 的核恰为 $K\cap\operatorname{Ann}_V W$。设像为 $\mathcal F$，则 $s\le h+\dim\mathcal F$。

### 两次统计主元

给 $X,D$ 分别选基。系数表用输出编号 $j$ 和无序输入元组标记，后者记作大小为 $n$ 的多重指标 $\alpha$。这里直接记录在基向量元组上的值，**不乘多项式系数**。对 $(j,\alpha)$ 先比较输出，再对 $\alpha$ 用字典序。给 $\mathcal F$ 选一组消元后的基，每行最大的非零位置互不相同。

下面用两条初等事实。坐标子空间的任一线性子空间中，所有非零向量可能出现的最大非零位置数等于其维数，这可由阶梯形基看出。两个指标同时减去一个多重指标，只要均可减，字典序便不变。

1. **不同的输入指标 $\alpha$ 至多有 $a$ 个。** 若主元是 $(j,\alpha)$，取第 $j$ 个标量分量，其最大非零位置就是 $\alpha$。所有这些标量分量都来自 $(W/B)^*$ 沿 $n$ 个因子的乘法再投影的拉回，因为 $kB=0$。所得空间维数至多为 $a$。
2. **对所有主元及其中出现的变量，即 $\alpha_i>0$，不同的 $(j,i)$ 至多有 $b$ 个。** 固定 $\alpha-\epsilon_i$ 描述的 $n-1$ 个输入，所得映射 $X\to D$ 最大非零位置为 $(j,i)$，单位指标仍按相同字典序排列。固定输入只保留原来能逐项减去 $\alpha-\epsilon_i$ 的位置，然后减掉它。这样得到的映射均为乘一个 $B$ 中的元素，所以它们的张成空间至多 $b$ 维。

令 $c_j$ 为第二步与输出 $j$ 配对的不同输入变量个数。使用这些变量的多重指标最多有 $L_n(c_j)$ 个，第一步又给出上限 $a$。略去未用的输出，可得

$$
 \dim\mathcal F\le\sum_{j:c_j>0}\min(a,L_n(c_j))
 \le R_n(a)\sum_j c_j\le bR_n(a).
$$

这就证明了 (2)。全程不要求原代数分次，也不限制它的维数。

## 三、上下界的主项

对 $a\ge1$ 取使 $L_n(q)\ge a$ 的最小正整数 $q$。因 $L_n(c)/c$ 递增而 $a/c$ 递减，只需比较 $q$ 和正数范围内的 $q-1$。将 $n!L_n(q)$ 的各因子分别夹在 $q$ 和 $q+n-1$ 之间，可得 $q=(n!a)^{1/n}+O_n(1)$。于是

$$
 R_n(a)=(n!)^{-1/n}a^\beta+O_n(a^{1-2/n}).
$$

另有 $R_n(0)=0$。在 $[0,h]$ 上，$(h-a)a^\beta$ 在 $a=\beta h/(1+\beta)$ 取最大值。代入 (2) 得定理上界。

下界取 $r=\lfloor(n!\beta h/(1+\beta))^{1/n}\rfloor$，令 $a=L_n(r)$、$t=\lfloor(h-a)/r\rfloor$。当 $h$ 充分大时，两参数均为正。使用 (1)，再补足剩下的 $h-a-tr<r$ 维。此时

$$
 a=\frac{\beta h}{1+\beta}+O_n(h^{1-1/n}),\qquad
 s=\frac{(h-a)a}{r}+O_n(h).
$$

将 $a,r$ 换成各自主项，最后一式的变化为 $O_n(h^{2-2/n})$。故对每个充分大的整数 $h$，主项系数与上界相同。其余 $h$ 可用单生成元的直和实现，有限上界保证最大值存在。

## 复算

~~~sh
python mixed_power.py
python -m unittest -v test_mixed_power
~~~

程序在有限例子上直接作基元素乘法，逐一检查结合律，并在乘法作用矩阵中找出单位子式。有限上界和渐近定理由上面的书面论证给出，尚未用 Lean 形式化。
