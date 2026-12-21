# 实双线性平方和合成的渐近上界

[English](TOWER.md) · [Lean 构造](TensorCuts/RealTower.lean) · [Lean 一般规模上界](TensorCuts/RealBound.lean) · [Python 复算](real_tower.py)

两个各含 $n$ 项的实平方和相乘，最少需要多少个实双线性形式的平方才能表示？记最少项数为 $\sigma_{\mathbb R}(n)$。以下对数均以 2 为底。

**定理。** 只用 $0,1,-1$ 作系数，可以达到

$$
\boxed{\displaystyle \sigma_{\mathbb R}(n)
  = O\left(\frac{n^2(\log\log n)^2}{(\log n)^2}\right).}
$$

具体地，对每个 $n\ge32$，令 $m=1+\lfloor\log n\rfloor$。构造所得的平方项数 $R$ 满足

$$
R m^2 \le 8 n^2 (2\lfloor\log m\rfloor+3)^2.
$$

[Lean 定理 **all_sizes**](TensorCuts/RealBound.lean) 同时证明这条整数不等式和任意实数输入下的平方和恒等式。证明无条件成立。二元有限域只用来安排下标和正负号，所得多项式恒等式在整数上也成立。

[Hurwitz–Radon 经典分块](https://users.math.cas.cz/~hrubes/PDFs/palindrome.pdf#page=2)给出 $O(n^2/\log n)$。新旧两个上界之比趋于零。这个改进仍保留指数 2，尚未得到 $O(n^{2-\epsilon})$ 形式的固定幂次节省。复数域的更低指数不能直接用于实系数平方和，参见 [Hrubeš 第 7 节](https://users.math.cas.cz/~hrubes/PDFs/palindrome.pdf#page=20)与 [Zhang 和 Zhu 的域分离结果](https://arxiv.org/abs/2605.00590)。本文不主张首创或最优。

## 一族精确尺寸

取正整数 $k$，令 $s=2k+1$，$q=2^s$，$N=q^{2^k}$。我们构造 $[N,N,N^2/q]$ 恒等式。每个形式含 $q$ 个带符号单项式，全部 $N^2$ 个有序输入对各用一次。

| $k$ | 每个形式的项数 $q$ | $\log N$ | $\log(N^2/q)$ | Hurwitz–Radon 分块大小 $\rho(N)$ |
|---:|---:|---:|---:|---:|
| 1 | 8 | 6 | 9 | 12 |
| 2 | 32 | 20 | 35 | 41 |
| 3 | 128 | 56 | 105 | 113 |
| 4 | 512 | 144 | 279 | 289 |

[旧构造](SQUARES.zh.md)在规定的可交换条件下每个形式最多合并 32 项。这次仍要求沿同一方向走两次回到原点，允许两个方向交换顺序后走到不同的点。递推时让两个分支共用一部分状态，每层将其余坐标数翻倍。最终每个形式的项数接近 $\log N$ 的平方。

### 一、指定一次移动后函数值的变化

在 $K=\mathbb F_q$ 上，记 $\Delta F$ 为移动前后两个值的和。我们要构造大小为 $N/q$ 的状态空间 $X$、函数 $W:X\to K$ 和每个 $x\in X$ 对应的 $\mathbb F_2$ 线性映射 $D_x:K\to X$，使得

$$
T_u x=x+D_x(u),\qquad T_u^2=I,\qquad
\Delta W=H_k(u)^2,\qquad H_0=1,\quad H_{j+1}(u)=u H_j(u)^4.
$$

状态由若干个 $K$ 坐标组成。零个坐标时只有一个状态。

第 $j$ 层有 $2^j-1$ 个共用坐标 $x$，以及 $2^j$ 个独立坐标 $y$。输入 $u,v\in K$，维持以下性质。

1. 固定状态后，位移对 $(u,v)$ 是 $\mathbb F_2$ 线性的。共用部分的位移只依赖 $x,u$。
2. 输入不变再走一次就还原。
3. 有一个函数 $F(x,y)$ 满足 $\Delta F=H_j(u)v$。

第零层只有一个独立坐标，给它加 $v$，令 $F$ 等于该坐标即可。

先把第 $j$ 层的辅助输入改成 $\sqrt v$，并读取 $F^2$。开平方是 Frobenius 自同构的逆，保持 $\mathbb F_2$ 线性。新读数的变化为 $c v$，其中 $c=H_j(u)^2$。

升一层时，取三份独立坐标，**三者共用同一份旧的 $x$**。记调整后的三个读数为 $A,B,C$。将辅助输入分别取为 $u,v,R$，其中

$$
R=Av+Bu .
$$

所有读数都取移动前的值。因此 $\Delta A=cu$，$\Delta B=cv$，$\Delta C=cR$。固定状态时 $R$ 对输入线性。移动后 $(A+cu)v+(B+cv)u=R$，第二次移动的辅助输入保持原值，三个分支都能还原。共用部分只更新一次。把第一份独立坐标并入共用部分，它的移动与 $v$ 无关。余下两份成为新一层的独立坐标。新读数满足

$$
\Delta(AB+C)=c(Av+Bu)+c^2uv+cR
             =u H_j(u)^4 v .
$$

共用坐标数增加 $2^j$，独立坐标数翻倍，归纳成立。

最后在第 $k-1$ 层取 $v=u^{1/4}$，即唯一的四次方根，并取 $W=F^8$。合在一起的状态 $X$ 占用 $2^k-1$ 个域坐标。位移对 $u$ 线性，并且

$$
\Delta W=H_{k-1}(u)^8 u^2=H_k(u)^2.
$$

### 二、让符号乘积反号

对 $u\ne0$ 记 $h=H_k(u)^2$。递推每升一层都把 $u^2H_k(u)^6$ 变成原来的四次方。因此 $u^2H_k(u)^6=u^{2^{2k+1}}=u$，即 $uh^3=1$。取到 $\mathbb F_2$ 的绝对迹，有

$$
\operatorname{Tr}\big(u((w+h)^3+w^3)\big)
=\operatorname{Tr}\big(1+uhw^2+uh^2w\big)=1 .
$$

这是因为 $uhw^2=(uh^2w)^2$，而扩张次数为奇数。令 $\chi(z)=(-1)^{\operatorname{Tr}(z)}$。若 $r+t=u$，则沿 $T_u$ 移动后，$r,t$ 两项的符号乘积反号。

### 三、交叉项配对

取任意两个以 $K\times X$ 为下标的实数组 $P,Q$，定义

$$
Z_{x,a,b}=\sum_{r\in K}\chi(r W(x)^3)\,
P_{r,b+D_x(r)}\,Q_{a+r,b+D_x(r)+x}
\qquad(x,b\in X,\ a\in K).
$$

每一对输入下标都唯一确定 $r,x,a,b$，故 $\sum Z_{x,a,b}^2$ 的对角项恰好给出 $\|P\|_2^2\|Q\|_2^2$。

任取 $r\ne t$，令 $u=r+t$。把该交叉项与下面这个形式中相同 $r,t$ 对应的交叉项配对。

$$
y=T_u x,\qquad a'=a+u,\qquad b'=b+D_x(r)+D_y(r).
$$

连做两次回到原处。由 $D_y(u)=D_x(u)$ 和线性性还得到 $b'+D_y(t)=b+D_x(t)$。所以两个 $P$ 下标不变，两个 $Q$ 下标互换。第二节保证符号乘积反号。所有交叉项由此抵消，形式数为 $|X|^2q=N^2/q$。

### 四、任意输入长度

对 $n\ge32$，取满足 $(2k+1)2^k\le m=1+\lfloor\log n\rfloor$ 的最大整数 $k$。在 $X$ 上添加 $m-(2k+1)2^k$ 个保持不动的二元坐标。配对证明仍然成立。现在每个数组的长度为 $2^m\le2n$，将原输入补零即可。由

$$
R q=2^{2m},\qquad m<(2k+3)2^{k+1},\qquad k\le\lfloor\log m\rfloor
$$

及 $2^{2k+2}=2q$ 得到开头的整数不等式，渐近界随之成立。

## 实数奇偶表示推论

同一位移给出维度 $O(2^t(\log t)^2/t^2)$ 的实数 $t$ 元奇偶表示。[Hrubeš 第 2 问](https://users.math.cas.cz/~hrubes/PDFs/palindrome.pdf#page=20)要求某个固定 $\epsilon>0$ 下的 $O(2^{(1-\epsilon)t})$，这里尚未达到。

设 $t=2m+1$ 为奇数且 $m\ge6$，按上文选取 $k$ 和扩展后的 $X$。将 $V=K\times X$ 视为二元空间。对 $z=(a,x)$ 记 $L_z(u)=(u,D_x(u))$。令

$$
S=\{(z,\ell)\in V\times V^* :
        \ell(L_z(u))=\operatorname{Tr}(u W(x)^3)\text{ for every }u\in K\}.
$$

每个 $L_z$ 都是单射，所以 $|S|=2^{2m}/q$。当 $(d,g)\ne0$ 且 $g(d)=0$ 时，

$$
\sum_{(z,\ell)\in S}(-1)^{\ell(d)+g(z)}=0 .
$$

若 $d=0$，每个 $z$ 上可选的 $\ell$ 数目相同，按 $z$ 求和即得零。若 $d\ne0$，由特征标正交性，对每个固定的 $z$ 求和，只有 $d=L_z(u)$ 时才会留下非零项，此时 $u$ 唯一且非零。把这样的 $z$ 和 $z+d$ 配对。对合性保证两边对应同一 $u$，$g(z)$ 取值相同，第二节的迹相差 1。

用 $(d,g)$ 给向量编号，坐标取上式中的正负号除以 $\sqrt{|S|}$。准备两个彼此正交的空间副本，按 $g(d)$ 选择。不同编号 $(d,g),(d',g')$ 若满足 $g(d')+g'(d)=0$，对应向量正交。分属两个副本时显然，同属一个副本时有 $(g+g')(d+d')=0$，恰可用上面的消去式。

当 $t$ 为奇数时，$[t]$ 的偶数大小子集以对称差作加法，点积给出非退化交替型。因为该子空间在全空间中的正交补由全 1 向量张成，而全 1 向量的重量为奇数。选取辛基便可把点积写成上述交替配对。因此 $2|S|$ 维足够。偶数 $t$ 可以嵌入 $t+1$，有限个较小规模可直接给每个子集分配一个坐标向量。

## 复算与证明范围

~~~sh
python real_tower.py
python -m unittest test_real_tower
lake build TensorCuts
lake env lean Audit.lean
lake env leanchecker --verbose TensorCuts.RealTower
lake env leanchecker --verbose TensorCuts.RealBound
~~~

[RealTower.lean](TensorCuts/RealTower.lean) 证明所有 $k\ge1$ 的构造、迹关系、配对消去和精确尺寸。[RealBound.lean](TensorCuts/RealBound.lean) 证明 $n\ge32$ 时含补零的一般上界。奇偶表示推论为单独的书面证明。[测试](test_real_tower.py) 在 $k=1$ 穷举有序下标、交叉项配对和傅里叶消去式，在更大规模检查选定状态。表中的大规模尺寸来自一般定理，未展开计算整个数组。
