# Hrubeš 奇偶表示的维数下界

[English](PARITYBOUND.md) · [Lean 归约](TensorCuts/ParityBound.lean) · [有限检验](test_parity_bound.py)

[Hrubeš 在 CCC 2024 第 6 节的第 1 问](https://drops.dagstuhl.de/storage/00lipics/lipics-vol300-ccc2024/LIPIcs.CCC.2024.12/LIPIcs.CCC.2024.12.pdf#page=9)要求给 $[t]$ 的每个偶数大小子集分配一个复向量。向量和自身的双线性内积为 1。两个不同集合的交集大小为偶数时，向量内积必须为零。这里的复内积不取共轭。维数能否做到 $2^{(1/2+o(1))t}$？

**在欧氏谱价格定理成立的前提下，答案是否定的。** 维数 $s$ 必须满足

$$
\log_2 s\ge\frac{\sqrt5-1}{2}\,t-O(\sqrt t).
$$

系数约为 $0.618034$。最优系数仍未确定。[作者长版的第 2 问](https://users.math.cas.cz/~hrubes/PDFs/palindrome.pdf#page=20)要求在实数域上取得任意小于 1 的指数，这一问仍然留着。

## 为何长方形比正方形有用

Hrubeš 已指出，若第 1 问答案为是，两个变量块大小为 $n,n^2$ 时将有长度 $n^{2+o(1)}$ 的平方和公式。而 [Sra 定理 3.2 和推论 3.3](https://hexagonmath.org/pdf/2611.01066v1#page=5)在欧氏价格假设下要求至少 $n^{\sqrt5-o(1)}$。两者直接矛盾。只看两个变量块都等于 $n$ 的情形，得不到这个矛盾。

下面直接处理**任意矩阵**，允许非对称，并给出指定位置出现误差时的定量结论。这里不对上述短推论主张首创。所引预印本的定理作为外部前提。

## 矩阵归约

对 $N$ 个标签，给每个 $a$ 两个向量 $x_a,y_a\in\mathbb F_2^m$，记
$\omega(a,b)=x_a\cdot y_b+y_a\cdot x_b$。矩阵 $M$ 的对角元为 1，且当 $a\ne b$ 和 $\omega(a,b)=0$ 同时成立时，$M_{ab}=0$。无需对称或正定。

令 $d=2^m$。在任意特征不为二的域中，取带符号的置换矩阵

$$
P_a(i,j)=(-1)^{y_a\cdot i}[j=i+x_a],\qquad i,j\in\mathbb F_2^m.
$$

直接相乘得到 $P_aP_b^{\mathsf T}=(-1)^{\omega(a,b)}P_b^{\mathsf T}P_a$。定义

$$
T_{ai,bj}=\tfrac12 M_{ab}\big(P_aP_b^{\mathsf T}+P_b^{\mathsf T}P_a\big)_{ij}.
$$

对角块恰为单位阵。两个标签不同时，或者 $M_{ab}=0$，或者两个乘积抵消。故 $T=I_N\otimes I_d$。

取内维数为 $r$ 的分解 $M=UW$。第一项在 $(a,i)\mid(b,j)$ 切分下用 $rd$ 个通道，两个因子为 $U_{a\ell}P_a(i,h)/2$ 与 $W_{\ell b}P_b(j,h)$。第二项在 $(a,j)\mid(b,i)$ 下也用 $rd$ 个通道，因子为 $U_{a\ell}P_a(h,j)/2$ 与 $W_{\ell b}P_b(h,i)$。两项都读取同一个 $M_{ab}$。

记 $n=\log_2 N$、$A=n+m$、$L=\sqrt{n^2+m^2}$、$\Delta=2\sqrt2$。若 $A>0$ 且所用域上的[欧氏价格定理](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf)成立，Sra 的双切分有限界给出

$$
\boxed{\log_2 r\ge L-m-\sqrt{A\Delta}.}
$$

具体地，若 $h=\sqrt{\Delta/A}\le L/A$，把它代入其式 (3.1)。其余情形右边非正。这里只用到价格下界。

## 代入偶数大小子集

取 $t=2m+1$，将前 $2m$ 位写成 $(p_i,q_i)$，最后一位等于 $\sum_i(p_i+q_i)$。在二元域上取

$$
x_i=p_i+q_i,\qquad y_i=q_i+\sum_{j<i}x_j .
$$

这给出全部 $(x,y)$ 的一一对应。展开 $\omega$ 得到所有 $p_i q'_i+q_i p'_i$ 以及 $i\ne j$ 时所有 $x_i x'_j$ 的和。它等于两个完整偶校验字的二元内积，最后一位也算在内。由此，原题向量的双线性格拉姆矩阵满足指定条件，且秩至多为 $s$。代入 $N=4^m$ 得

$$
\log_2 s\ge(\sqrt5-1)m-\sqrt{6\sqrt2\,m}.
$$

若 $t$ 为偶数，只取前 $t-1$ 个位置的子集。两种情形均可用 $m=\lfloor(t-1)/2\rfloor$。

## 指定位置允许误差

现在 $M$ 是任意秩为 $r$ 的实或复矩阵。记

$$
E=\sum_{\omega(a,b)=0}|M_{ab}|^2,\qquad
f=\frac{|\operatorname{tr}M|^2}{N E}.
$$

$E=0$ 时令 $f=0$。其余位置完全不计入误差。再用[算术张量几何的相关性定理](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2381-L2389)及该文给出的欧氏平坦空间，可得

$$
\boxed{f\le 2r\,2^{m-L+\sqrt{2A\Delta}}.}
$$

因此，若 $N=4^m$、对角元全为 1、矩阵秩为 $2^{m+o(m)}$，则所有指定为零的位置上，每行的平方误差之和平均至少为 $2^{(\sqrt5-2)m-o(m)}$。

**证明。** 同一个双切分公式给出 $\|T\|_F^2=d E$ 和 $\operatorname{tr}T=d\operatorname{tr}M$。因此 $T$ 与 $Y=I_N\otimes I_d$ 的余弦平方恰为 $f$。设 $f>0$。将 $T$ 缩放至迹为 $Nd$，在两对标签上各用一个独立的均匀随机带符号置换作共轭。符号使非对角元期望为零，置换平均对角元。操作逐端点进行，保留两种切分。取 $k=\lceil1/f\rceil$ 份独立副本，平均后的平方范数期望是

$$
Nd\left(1+\frac{1/f-1}{k}\right)\le 2Nd.
$$

故存在一个平均值 $Z$，余弦平方至少为 $1/2$，两路秩均至多为 $R=krd$。

将端点置于 $\pm e_1,\pm e_2$，共享一位的价格为 $\Delta$，目标价格为 $2A$。若 $D=L-\log_2 R>0$，每条切分沿相应的单位方向 $(n,\pm m)/L$ 正反移动 $h=D/A$ 放置两个内部点。Sra 证明中的外线界给出每路价格至多 $2A-2hL+Ah^2+2h\log_2 R=2A-D^2/A$，相加至多再花 $\Delta$。余弦至少为 $1/\sqrt 2$ 要求价格至少为 $2A-\Delta$，所以 $\log_2 R\ge L-\sqrt{2A\Delta}$。当 $D\le0$ 时也成立。再用 $k\le2/f$ 即得结论。

## 用图的香农容量作对照

在全部 $4^m$ 个标签上，$\omega=1$ 时连边，保留零向量对应的孤立点。这个图的香农容量恰为 $d$。取 $x=0$ 的 $d$ 个顶点得到独立集。反向令 $H_{ab}=(-1)^{\omega(a,b)}$，由特征标正交性有 $HH^{\mathsf T}=d^2 I$，故 $I-H/d$ 半正定。取以它为格拉姆矩阵的一组向量，给每个向量追加公共坐标 $1/\sqrt d$。所得向量均为单位向量，不同且不相邻的顶点对应正交向量。在图的第 $k$ 个强积幂上，独立集对应的张量积向量两两正交，每个在公共坐标上的投影平方为 $d^{-k}$。贝塞尔不等式给出所需上界。容量计算无条件成立。上文有条件的普通矩阵秩下界比该容量高出关于 $m$ 的指数倍，未对分数 Haemers 界作结论。

## 复核范围

[Lean](TensorCuts/ParityBound.lean)检查了带符号平移、两种通道分解及秩上界、二元坐标恒等式、指定矩阵分解下的整体归约、以价格不等式为显式前提的指数运算。外部谱定理、调用其不等式的步骤、误差论证与图的容量计算为书面证明。Python 使用小规模精确整数运算。

~~~sh
python parity_bound.py
python -m unittest test_parity_bound
lake build TensorCuts
lake env lean Audit.lean
lake env leanchecker --verbose TensorCuts.ParityBound
~~~
