# 整数位为小数位偶数倍时的任意长度因果检索

[English](STAGGERED.md) · [模型与切点界](CAUSAL.zh.md) · [程序](causal.py)

设 $q=2rb$，其中 $b,r\ge1$。记 $s=r+1$，连续两次带余除法给出

$$
 d+1=sM+u,\qquad M=as+h,\qquad 0\le u,h<s.
$$

在单交叉库精确因果检索中，记 $K=\binom{d+1}2-v_*$ 为相对每条查询用一个乘积最多能省的乘积数。则

$$
 \binom M2+au+\max(0,h+u-s)\ \le K\le\
 \binom M2+au+\left\lfloor\frac{hu}{s}\right\rfloor .
$$

两界之差**至多为 $\lfloor s/4\rfloor$ 个乘积，与序列长度无关**。当 $h+u\le s$ 时用 $hu\le s^2/4$。否则将 $h+u-s$ 移入取整符号，用 $(s-h)(s-u)\le s^2/4$。特别地，除 $q=2b$ 外，$q=4b$ 时现在也有覆盖所有长度的精确公式。

## 证明

把 $d+1$ 个顶点分成前面 $s-u$ 个大小为 $M$ 的小块和后面 $u$ 个大小为 $M+1$ 的大块。块间 $s-1$ 个切点遗漏 $F=s\binom M2+uM$ 条边，每节省一秩需要 $sb$ 位。[切点不等式](TensorCuts/Capacity.lean)给出 $K\le\lfloor F/s\rfloor$。若 $M=0$，由 $b(d-1)<q$ 直接得 $K=0$。以下令 $M\ge1$。

构造每条含 $2s-1$ 条边的递增路径，不同路径不能共用边。因 $b(2s-2)=q$，由 [Paths.lean](TensorCuts/Paths.lean) 知每条路径各省一个乘积。每块内从零开始编号，记作余数。

1. 对每个 $x<y<M$，在每块内先访问 $x$ 再访问 $y$，依次连接所有块。若 $y=x+1$，在大块内将 $y$ 换为 $M$。块内边在固定 $x$ 时仍能区分各个 $y$。从跨块边的终点余数 $x$ 及前一个端点也能恢复这对参数。由此得到 $\binom M2$ 条不共边的路径。
2. 小块之间以及进入首个大块时，余数不变的跨块边尚未使用。大块内所有前进一步的边也都空着。大块之间，原路径的余数至少下降两位，所以下降一位的边全部可用。
3. 将余数 $0,\ldots,M-1$ 分成 $a$ 组，每组长 $s$，余下长度为 $h$ 的一组。对于从 $z$ 起长为 $w$ 的组，令 $c=\max(0,w+u-s)$。对每个 $0\le i<c$，以 $z+i$ 为起始余数，水平通过各小块进入首个大块。大块编号为 $j=0,\ldots,u-1$。在 $j=i$ 时连续前进 $w$ 步，在 $j\ge c$ 时前进一步，其余情况在块内不动。每次跨越两个大块之间的边界时，余数下降一位。
4. 每条路径有 $s-1$ 条跨块边和 $w+u-c=s$ 条块内边。到第 $i$ 个大块为止，进入余数为 $z+i-j$，所以连续前进的起点是 $z$。当 $i<j<c$ 时，进入余数为 $z+w+i-j$。从第 $c$ 个大块起，进入余数为 $z+w+i-c$，落在 $z$ 到 $z+w-1$ 之间。因此路径合法。固定 $j<c$ 时，已经连续前进和仍在等待的路径，离开时相对 $z$ 的偏移分别为 $w+i-j$ 和 $i-j$，因 $c\le w$ 而互不相交。在 $j\ge c$ 时，离开偏移 $w+i-c+1$ 也各不相同。大块间转移的起点余数在 $(z,z+w]$，块内单步的起点在 $[z,z+w)$，因此相邻组也不重复用边。块内或者仅有一条连续前进的路径，或者所有单步起点不同。

新增路径共 $au+\max(0,h+u-s)$ 条，证得节省数下界。可用 [first_saving.py](first_saving.py) 的稀疏整数算法实际构造全部因子。

例如 $d=16,b=1,q=4$ 时，136 条查询恰需 123 个乘积。$d=25,b=1,q=6$ 时，本族构造用 308 个，[独立的 18 条路径证书](PATHS.zh.md)达到了 307 的下界。

```sh
python causal.py --d 16 --b 1 --q 4
python causal.py --d 25 --b 1 --q 6
python -m unittest test_causal
```

[Balanced.lean](TensorCuts/Balanced.lean) 证明下界，[Lanes.lean](TensorCuts/Lanes.lean) 与 [Staggered.lean](TensorCuts/Staggered.lean) 证明一般路径排列和加性误差保证 `uniform_gap`。定理 `four_bits` 给出 $q=4b$ 时所有长度的精确最优值。[测试](test_causal.py)覆盖 $1\le d\le119$、$1\le r\le13$ 的所有路径边，对其中 $d\le12$ 的情形逐项检验实际分数，共 1,547 组路径和 156 组完整分数表。
