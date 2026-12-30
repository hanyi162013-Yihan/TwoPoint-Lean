# 12 月 30 日修订稿的 Lean 证明导读

Yi Han，*Repeated singular values of a random symmetric matrix and decoupled singular value estimates*。这份导读对应 2026 年 12 月 30 日的 24 页修订稿。

**第 1 节的七项结果已全部证明。** [总定理](TwoPoint/UniformStatements.lean) `TwoPoint.Uniform.statements (B : ℝ)` 只接收矩上界 $B$。展开同一文件里的 `Statements`，可以直接看到概率事件、常数选取顺序和允许的参数范围。

[离线证明索引](ProofGuide.html) · [分节对照](STATUS.md) · [编译与公理审计](VERIFICATION.txt) · [内核回放](KERNEL_REPLAY.txt) · [12 月 26 日版导读](GUIDE.zh-CN.md)

## 两版差别在哪里

| 问题 | 12 月 26 日版 | 12 月 30 日版 |
| --- | --- | --- |
| 一个中心 | 谱内部有线性界，较大范围有维数损失 | 任意实数中心，同时控制期望计数 |
| 两个中心 | 谱内部要求中心不同，系数含 $g_n^{-M}$ | 全谱允许中心重合。对不同标签给出乘积界，允许相同标签时显式加上交集长度项 |
| 不同中心的间距因子 | 幂次 $M$ 不指定 | 改为 $g_n^{-1}$，其中 $g_n=\min(1,\sqrt n\,|\lambda_1-\lambda_2|)$ |
| 定理 1.4 | 有界归一化移位的双点估计 | 任意 Borel 集合上的一阶、二阶阶乘矩测度 |
| 最小奇异值间隙 | 全谱界带维数因子和较小的半径幂次 | 在 $\varepsilon n^{-3/2}$ 尺度上得到 $C\varepsilon+Ce^{-cn}$ |
| 下界 | 原第 1 节有六项主要结论 | 命题 1.7 补齐单窗、分离双窗、近邻双窗三种例子 |

两版放在同一仓库。新版的公开定理在 `TwoPoint.Uniform` 下，旧版在 `TwoPoint.Paper` 下。旧版的若干中间结果仍用于新版，包括同号间距界和特征向量坐标筛选。[离线索引](ProofGuide.html)下载后可直接打开，点击「追踪至」查看 Lean 证明项中的引用路径。

与 [12 月 26 日版的提交](https://github.com/hanyi162013-Yihan/TwoPoint-Lean/tree/7e56e3f83d70ca7a8c7f9c5ce00d00a62a18f037) 相比，`TwoPoint/` 下原有的 285 个源码文件全部保留，新增 170 个。沿离线索引中 `Uniform.statements` 的类型和证明引用逐层追踪，共涉及 392 个源码文件，其中 252 个来自旧版，140 个来自新版。这个统计按文件去重，自动生成的声明已合并到对应的源码位置。

## 从一个例子读定理 1.2

设两扇窗口恰好相同。若要求两个不同标签同时命中，窗口必须包含至少两个特征值，按重数计。若允许同一标签命中两次，只需一个特征值。因此后一个事件的上界中会出现一阶项。对应的两个等价关系在 [OriginalWindows](TwoPoint/OriginalWindows.lean) 的 `coincident` 和 `hit_two`。它们也适用于零半径和端点相接的情形。

[Overlap](TwoPoint/Overlap.lean) 的 `count_product` 把两个计数的乘积分为不同标签的有序对计数与交集计数。`overlap_eq` 把谱间距坐标下的交集长度换回原文单位。两个闭区间只共享一个端点时，交集长度为零，原子概率由指数误差项覆盖。

## 第 1 节各项入口

下表省略共同前缀 `TwoPoint.Uniform`。各项上界的最终签名在 [UniformTheorems](TwoPoint/UniformTheorems.lean)。

| 原文 | Lean 入口 | 可核对的关键点 |
| --- | --- | --- |
| 命题 1.1 | [`proposition11`](TwoPoint/UniformTheorems.lean#L12) | 命中概率不超过期望计数，两者都对任意中心成立 |
| 定理 1.2 | [`theorem12`](TwoPoint/UniformTheorems.lean#L18) | 分别给出 (1.3)、(1.4)、(1.5) |
| 推论 1.3 | [`corollary13`](TwoPoint/UniformTheorems.lean#L27) | 允许 $0\le\sigma\le1$，显式写出 $\max(1,\Delta^{-1})$ |
| 定理 1.4 | [`theorem14`](TwoPoint/UniformTheorems.lean#L34) | 二维取最大值距离，允许闭邻域体积无穷 |
| 推论 1.5 | [`corollary15`](TwoPoint/UniformTheorems.lean#L44)、[`corollary15_simple`](TwoPoint/UniformTheorems.lean#L57) | 实际奇异值按重数排列。空集上的最小值取正无穷 |
| 推论 1.6 | [`corollary16`](TwoPoint/UniformTheorems.lean#L50) | 任意截距、有界斜率、无中心分离要求 |
| 命题 1.7 | [`proposition17`](TwoPoint/Sharpness.lean#L63) | 三类下界的中心均在矩阵抽样前选取 |

对称公平符号矩阵的例子也有单独证明。[TripleSlots](TwoPoint/TripleSlots.lean) 选出上三角的独立条目。[TripleEvent](TwoPoint/TripleEvent.lean) 证明前三行相同的概率恰为 $2^{1-2n}$，其中 $n=d+3$。[TripleKernel](TwoPoint/TripleKernel.lean) 证明这会强迫两个不同标签对应零特征值。

## 为什么全谱上界成立

1. [Theorem21](TwoPoint/Theorem21.lean) 证明固定阶数解空间的加权格距下界。先指定坐标集、正权重和单位向量，再抽取随机矩阵。高概率事件可依赖这些预先给定的数据。
2. [JointIdentity](TwoPoint/JointIdentity.lean) 从两份独立样本逐坐标交换得到等式。[WeightedRestriction](TwoPoint/WeightedRestriction.lean) 证明命题 3.2。[JointFamily](TwoPoint/JointFamily.lean) 进一步允许线性频率有界平移。整个证明保留了同一列内不同投影的依赖关系。
3. [Lemma23](TwoPoint/Lemma23.lean) 的 `lemma23` 证明 (2.6)。展开 `SchurEstimates` 可见一维和二维使用同一个例外集，常数先于所有足够小的 $\alpha>0$ 选取，窗口半径从 $e^{-4\alpha n}$ 起。两个截断和的幂次分别为 10、20。[SchurCoordinates](TwoPoint/SchurCoordinates.lean) 证明了算子写法与原文的谱坐标公式一致。
4. 第 1 节的证明只需上述二维估计的一个尺度。[UniformInput](TwoPoint/UniformInput.lean) 依次给出 `fourier_input`、`regular_values` 和 `disjoint_windows`。[RegularReduction](TwoPoint/RegularReduction.lean) 处理删行平均与例外事件。[SingleScale](TwoPoint/SingleScale.lean) 去掉极窄对角带，再对不同标签的有序对做平移平均。
5. [FactorialReduction](TwoPoint/FactorialReduction.lean) 得出二阶阶乘矩测度界，再取边际得到一阶界。[UniformAffine](TwoPoint/UniformAffine.lean) 估计仿射条带的邻域面积，最后取斜率 $1$ 和 $-1$ 覆盖奇异值间隙事件。

## 正文与 Lean 的证明差异

### 第 3 至 5 节的积分

[引理 3.1](TwoPoint/EigenvectorBoxes.lean) 允许任意正交归一特征向量组。对固定基，[`Fresnel.lemma31`](TwoPoint/Lemma31.lean) 给出平移窗口以及任意实数阶 $p\ge1$ 的加权估计。先用已有的单重性结论排除重谱，再把任意特征向量组化为带符号的子列。[ProjectionDamping](TwoPoint/ProjectionDamping.lean) 单独证明两份独立列之和满足 (3.4)。

引理 4.1 的[一维](TwoPoint/LineVolume.lean)和[二维](TwoPoint/DeletionVolume.lean)版本都已证明。后续的积分采用正权函数。二维用 $(2\det D)^4$ 乘以选定投影上的高斯因子，一维用标量 Gram 项的八次方。两者展开后都是总次数为 16 的单项式，系数非负。[PoleGram](TwoPoint/PoleGram.lean) 和 [RegularRegion](TwoPoint/RegularRegion.lean) 给出权函数在所需区域上的下界。

实有限差分处理投影乘积。[FresnelKernel](TwoPoint/FresnelKernel.lean) 和 [AxisIteration](TwoPoint/AxisIteration.lean) 处理一维复高斯傅里叶变换及逐坐标积分。最多选取 36 个大极点，并按频率再选至多 8 个标签。[PoleShells](TwoPoint/PoleShells.lean) 中极点乘积与积分高度相消，例外集体积按 $U^7$ 增长，补集上的主项按 $U^{-8}$ 衰减。取 $U=2^j$ 后可对 $2^{-j}$ 求和。

因此，正文命题 4.2 指定的光滑截断与衰减次数、引理 4.3 的正则化积分公式没有作为独立结论逐字证明。[DyadicSchur](TwoPoint/DyadicSchur.lean) 保留了按正文幂次进行的条件推导。最终证明直接使用上面已验证的权函数估计。

### 第 6 至 8 节的几何与计数

[MonicTail](TwoPoint/MonicTail.lean) 用分块重抽样和有限差分控制首一多项式作用于确定向量后的范数。[SpanPolynomial](TwoPoint/SpanPolynomial.lean) 把结果用于整个解空间，[Geometry](TwoPoint/Geometry.lean) 得到命题 6.3。这里绕开了引理 6.2 的固定方向矩收敛。该矩收敛本身没有作为独立定理给出。

[FixedRows](TwoPoint/FixedRows.lean)、[FixedMoment](TwoPoint/FixedMoment.lean) 和 [FixedCover](TwoPoint/FixedCover.lean) 分别处理选行、高斯二阶矩和各浓度层的覆盖。[WeightedRound](TwoPoint/WeightedRound.lean) 与 [WeightedScale](TwoPoint/WeightedScale.lean) 对加权坐标和向量长度离散化。[AllRanks](TwoPoint/AllRanks.lean) 按解空间的实际维数合并例外集，所以生成向量可以线性相关。更细的分节对应见 [STATUS.md](STATUS.md)。

## 怎样复核

在装好对应版 Lean 和 Mathlib 后，可按 [README](README.md) 从头构建。也可以先打开一个 Lean 文件，检查下面的声明。

```lean
import TwoPoint
#print TwoPoint.Uniform.Statements
#check TwoPoint.Uniform.statements
#print axioms TwoPoint.Uniform.statements
#print TwoPoint.Uniform.SchurEstimates
#check TwoPoint.Uniform.lemma23
#check TwoPoint.Uniform.Fresnel.lemma31_lists
#check TwoPoint.Uniform.Signs.bernoulli_obstruction
```

[公理审计](Audit.lean) 检查所有项目声明依赖的公理，只允许 `propext`、`Classical.choice` 和 `Quot.sound`。检查定理陈述还要看 Lean 类型。带前提的中间推导即使通过公理审计，也需要在总定理中提供该前提的证明。

全库共 456 个模块，其中 455 个位于 `TwoPoint/`，另有根模块 `TwoPoint.lean`。两版合计 36,101 行 Lean 源码，不含审计和回放驱动。独立内核回放逐一检查 4,808 个不同声明。离线导读按源码位置合并自动生成项，索引 2,833 条源码声明。
