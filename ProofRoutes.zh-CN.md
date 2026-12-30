# 两处可以换掉的论证（12 月 26 日版）

> 本文保留 12 月 26 日版的定理编号。12 月 30 日版请读[修订稿证明导读](REVISION.zh-CN.md)或打开[新版总定理](TwoPoint/UniformStatements.lean)。[离线索引](ProofGuide.html)同时收录两个版本。

这份笔记解释 Lean 工程中两条与原文有差别的局部推导，以及它们对主证明依赖关系的影响。所有概率界都在论文 (1.1) 的假设下讨论。下面记 $H=A_n/\sqrt n$。

## 一、引理 2.1 用独立矩形块代替第 13 节的浓度分层

目标是同时控制全部单位特征向量。希望存在只依赖 $B$ 的 $b>0$，使每个这样的 $v$ 都有至少 $7n/8$ 个坐标满足 $|v_i|\ge b/\sqrt n$，例外概率不超过 $Ce^{-cn}$。

论文 §13.3 用到 §12 的选行以及 §13.2 的高浓度层计数。这里保留引理 10.2 的几何信息，接着只在一个固定正尺度做小球估计。关键在于每个确定的网点都能单独选择一个备用坐标块。

### 1. 从反例得到一个确定网点

先排除 $\|H\|>K$ 的事件，并使用引理 10.2。对一个固定的单位右端方向，所有特征向量都属于强迫系数为零的解。于是存在 $\delta,\eta>0$，可取 $\delta\le 1/8$，使每个单位特征向量都满足

$$
\|v_{S^c}\|_2\ge\eta \qquad (|S|\le\delta n).
$$

若引理 2.1 失败，取 $T$ 包含全部大坐标且 $|T|=\lfloor 7n/8\rfloor$。此时 $\|v_{T^c}\|_2\le b$。在 $T$ 支撑的单位球面取网，并把特征值在 $[-K,K]$ 上离散化。对某个网点 $y$ 和实数网点 $a$ 有

$$
\|v-y\|_2\le 3b,\qquad \|Hy-ay\|_2\le(6K+1)b=:t.
$$

取 $3b\le\eta/2$。网点 $y$ 也满足上面的分散条件，只需将 $\eta$ 换为 $\eta/2$。支撑集和网在抽取矩阵前已确定。

[把反例化到小支撑](TwoPoint/Delocalization.lean) · [逼近误差](TwoPoint/DelocalizationCost.lean) · [支撑网](TwoPoint/DelocalizationNet.lean)

### 2. 保留足够多的独立行

固定一个符合分散条件的网点 $y$。至少 $\delta n$ 个坐标达到 $\eta/(4\sqrt n)$ 量级，否则它就集中在过小的支撑上。去掉最大的少量坐标，从剩余坐标中选取

$$
|J|=\lfloor\delta n/2\rfloor,\qquad
\sum_{j\in J} y_j^2\ge\delta\eta^2/64,\qquad
\max_{j\in J}|y_j|\le C_\delta/\sqrt n .
$$

这些不等式对充分大的 $n$ 成立。令 $I=J^c$，则 $|I|\ge15n/16$。只检验 $I$ 上的方程。固定 $A_{I,I}$ 后，每行留下的随机部分为

$$
X_i=\sum_{j\in J} A_{ij}y_j,\qquad i\in I.
$$

矩形块 $A_{I,J}$ 中没有两项互为转置，每个无序下标对只出现一次。这保证了各个 $X_i$ 独立，右端平移量则可任意依赖已固定的主块。对每个确定网点选择一次 $J$，无需再对所有 $J$ 付出并集代价。

[选取坐标块及其质量下界](TwoPoint/Reserve.lean) · [独立矩形块的分布](TwoPoint/BlockLaw.lean)

### 3. 固定尺度小球概率足以抵消网的大小

先固定 $b$，再取充分大的维数。此时 $\max_{j\in J}|y_j|$ 小到足以使所需频率都落在特征函数的高斯衰减区。单行估计对中心一致。经拉普拉斯变换和独立性相乘，得到

$$
\Pr\{\|Hy-ay\|_2\le t\}\le e^n(Ct)^{|I|}.
$$

每个支撑上的网至多有 $(1+2/b)^{|T|}$ 个点，支撑至多 $2^n$ 种，特征值网大小 $N_b$ 与维数无关。取 $Cb<1$，把固定常数并入 $C_1$ 后，总代价至多为

$$
N_b\,C_1^n\, b^{(15/16-7/8)n}
= N_b\,C_1^n\,b^{n/16}.
$$

**余下的 $n/16$ 就是这条证明能成立的原因。** 先取 $b$ 充分小使 $C_1b^{1/16}<1$，再把有限个小维数吸收到前置常数中。

[固定尺度小球估计](TwoPoint/DiffuseBall.lean) · [行上的乘积估计](TwoPoint/DiffuseRows.lean) · [合并概率](TwoPoint/Delocalization.lean)

这个方法仅控制坐标大小。定理 3.1 还要控制一到二维解空间中所有方向在指数长频率区间内的格点逼近，因此仍然使用 §11–13 的论证。

## 二、引理 4.1 只追踪斯蒂尔切斯变换的虚部

记 $z=E+iv$，$|E|\le K<2$，$s=n^{-1}\operatorname{Tr}(H-zI)^{-1}$。原文先证明复数距离界 (4.2)。计数本身只需要两个高度上的虚部估计。以下说明如何缩短这一步的逻辑依赖。

### 1. 方程残差排除极小的虚部

选 $0<r\le1/2$ 满足 $K^2/4+8r\le1$。在 $0<v\le2$ 上，假设从较高一层和行误差控制已经得到

$$
|z+s|\ge r,\qquad |s+(z+s)^{-1}|\le\delta,
\qquad \delta\le 1,\qquad (5+1/r)\delta\le r .
$$

于是 $|s|\le\delta+1/r$，$|z+s|\le5+1/r$，从而 $|s^2+zs+1|\le r$。写 $s=x+iy$，由谱表示 $y\ge0$。若 $y<2r$，则

$$
\operatorname{Re}(s^2+zs+1)
=(x+E/2)^2+1-E^2/4-y^2-vy
\ge 8r-6r=2r,
$$

与残差界矛盾。这里用了 $y\le1$ 和 $v\le2$。另一方面，若 $y\ge1$，则 $|z+s|\ge1$，故 $y\le |s|\le2$。这样直接得到 $2r\le y\le2$。

[实部配方](TwoPoint/Interior.lean) · [行误差平均](TwoPoint/RowAverage.lean) · [首次失败概率](TwoPoint/HeightFailure.lean) · [逐层下降](TwoPoint/Descent.lean)

随机部分仍需证明上述残差的高概率控制。工程保留了 Schur 补、二次型尾界和逐层下降，对首次失败的高度求和，得到量级 $Ce^{-cnv}$ 的例外概率。仅靠前面的代数不等式得不到这个概率界。

### 2. 两个高度给出上下计数

令 $L=4/r$，$N_\eta$ 表示落在 $[E-\eta,E+\eta]$ 内的特征值个数，计重数。记 $P_v(t)=v/(t^2+v^2)$。在窗口内 $P_\eta\ge1/(2\eta)$，故 $\operatorname{Im}s(E+i\eta)\le2$ 给出 $N_\eta\le4n\eta$。

当 $|t|>\eta$ 时，$P_{\eta/L}(t)\le (2/L)P_\eta(t)$。因此第二个高度的窗口外贡献至多为 $4/L=r$，而总虚部至少为 $2r$。窗口内每项至多为 $L/\eta$，所以

$$
(r/L)n\eta\le N_\eta\le4n\eta .
$$

两个高度相差固定倍数，例外概率仍可写成 $Ce^{-cn\eta}$。起始高度要求通过增大 $\eta\ge C/n$ 中的常数满足。

[确定性计数](TwoPoint/Counts.lean) · [概率估计](TwoPoint/LocalCounts.lean) · [论文尺度的引理 4.1](TwoPoint/FromArithmetic.lean)

### 3. 如何恢复原文的式 (4.2)

工程也单独证明了更强的复数误差界。设 $m$ 为 $m^2+zm+1=0$ 在上半平面的唯一根。实部配方同样给出 $\operatorname{Im}m\ge2r$。由于

$$
s^2+zs+1=(s-m)(s+z+m),
\qquad |s+z+m|\ge2r,
$$

只需把之前的残差压到 $r\varepsilon$，即可得到 $|s-m|\le\varepsilon$。因此可以针对每个固定的 $\varepsilon>0$ 重新选择阈值。计数用的短证明无需事先构造这个根。

[上半平面根](TwoPoint/SemicircleRoot.lean) · [加强的逐层估计](TwoPoint/ComplexDescent.lean) · [式 (4.2)](TwoPoint/LocalSemicircle.lean)

## 三、全谱单重性为什么可以绕过引理 4.1

这部分沿用论文第 8 节。单重性只关心间隙恰好为零，足以使用有界移位的起始指数。把原点附近和远处异号对的贡献平衡，就能让间隙参数带上正幂 $4/285$。取零后只剩指数余项。详细计算见[中文导读](GUIDE.zh-CN.md)。

[短证明](TwoPoint/DirectSimplicity.lean) 的证明项引用定理 3.1 和引理 2.1。[依赖审计](Audit.lean) 检查它没有引用引理 4.1、式 (4.2) 或六轮迭代。这个结论仅描述当前证明的引用关系。
