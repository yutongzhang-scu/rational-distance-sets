# 外部数学输入及其转写

[返回首页](../README.md) · [论文对照](PAPER_COVERAGE.md) · [审计代码](../AuditExternal.lean)

## 如何理解这份清单

[默认库](../RationalDistance.lean)把数学输入作为参数。[可选入口](../WithExternal.lean)在 `RDS.Literature` 中声明下列 12 项公理。两者的差别可用 `#print axioms` 检查。每项都给出本地谓词、用于支持它的数学事实和对应方式。表中的编号只用于本项目。

**Lean 已检查各输入之后的推导。** 这里把几种经典定理转换到同一套多项式、函数域和赋值语言。尤其第 7 项是一组相互相容的几何数据的存在性断言。它在原文献中没有同名、同类型的单一定理。下文给出的实现方法属于数学论证，尚未在本项目里把每条文献定理与 Lean 接口逐字段等同起来。审计通过也不能证明这些前提本身的正确性。

| 编号 | 外部声明 | 本地类型 | 主要用途 |
| --- | --- | --- | --- |
| 1 | `genericSmooth` | [`Chord.GenericSmooth`](../RationalDistance/SmoothGerms.lean) | 在稠密点集中选光滑点 |
| 2 | `tangentDuality` | [`TangentCotangent`](../RationalDistance/LowGenus.lean) | 一维局部环的余切维数 |
| 3 | `classification` | [`References.Classification`](../RationalDistance/References.lean) | 低亏格函数域的生成元 |
| 4 | `lineAction` | [`References.LineAction`](../RationalDistance/References.lean) | 射影直线的自同构 |
| 5 | `ellipticAction` | [`References.EllipticAction`](../RationalDistance/References.lean) | 椭圆曲线的自同构 |
| 6 | `smoothParameters` | [`Chord.FormalCoordinates`](../RationalDistance/SmoothInput.lean) | 光滑点的形式参数和单根提升 |
| 7 | `projectiveCalculus` | [`Chord.ProjectiveCalculus`](../RationalDistance/CartierInput.lean) | 消解、赋值、交数和一般纤维 |
| 8 | `pluricanonicalBaseChange` | [`Canonical.GroundChange`](../RationalDistance/Orders.lean) | 更换常数域后保持一般型 |
| 9 | `fiberedPower` | [`Ultra.ComplexFiberedPower`](../RationalDistance/LangDescent.lean) | 复数域上的纤维幂 |
| 10 | `langMap` | [`Ultra.LangMap`](../RationalDistance/LangDescent.lean) | 正 Lang 维数下降到有理数域 |
| 11 | `mazur` | [`References.MazurBound`](../RationalDistance/References.lean) | 特殊化后保证有无限多个有理点 |
| 12 | `openAI` | [`Canonical.StrongChart`](../RationalDistance/Exceptional.lean) | 从强形式得到论文所需弱 BL |

## 函数域与射影模型的对应

[`Pluriform.lean`](../RationalDistance/Pluriform.lean)用超越基 $x_1,\ldots,x_k$ 和对偶导子表示有理顶次微分。以下说明处理特征零、有限生成、几何整的情形。系数属于函数域，基准形式为 $\omega=dx_1\wedge\cdots\wedge dx_k$。可分性给出对偶导子。对含常数域的赋值环 $R$，把 $dy_1\wedge\cdots\wedge dy_k$ 写成 $\omega$ 的倍数，其中所有 $y_i\in R$，系数正是 `Coordinates.jac`。它们生成的 $R$-模是 `lattice`。

1. 在光滑完备模型上，每个这样的赋值环都有中心。模型上的正则顶次微分在该中心用局部微分的外积表示，故相应的 $m$ 次张量系数属于 `lattice ^ m`。
2. 反过来，只需在模型每个余维一局部环测试。它本身就是赋值环，且光滑性把该格子识别为顶次微分在泛点内的像。正则簇上的线丛截面在所有余维一处正则即整体正则。因此 `Regular` 给出经典的多重典范截面。
3. `Pencil` 要求同一次数的截面有 $k$ 个代数无关的比值。这恰好表达某个多重典范有理映射具有满维像。`FieldGT` 还要求 $k>0$，排除零维目标。`genusClass` 只区分 $0,1,\ge 2$。对于几何整光滑射影曲线，独立的两个正则微分之比非常数，且常数域在函数域中相对代数闭，因而该比值超越。反向由同样的比值给出两个独立微分。

上述对应使用完备性的赋值判别、光滑微分层、正规簇的余维一延拓以及 Iitaka 维数。可对照 Hartshorne, *Algebraic Geometry*, II §§4, 6, 8、IV §1，及 Lazarsfeld, *Positivity in Algebraic Geometry I*, §§2.1–2.2。

## 1、2、6　光滑性与局部坐标

- **1**　特征零域为完美域。整仿射簇在泛点光滑，光滑轨迹开，取其内的非空主开集 $D(q)$。Jacobian 判别把有理点处的切空间识别为所有定义方程一阶导数的公共核，维数等于超越次数。选一个基就给出 `SmoothAt.T`。有理点本身的存在由 [`smooth_point`](../RationalDistance/SmoothGerms.lean) 在稠密性下推出。
- **2**　在有理点，取商后的坐标环中把在该点非零的函数局部化。切空间等于 $(\mathfrak m/\mathfrak m^2)^\vee$。因此一维 Jacobian 核给出 `SmoothStalk` 所需的维数界。局部整环、可除性和局部平方根转化分别见 [`PointStalk`](../RationalDistance/PointStalk.lean)、[`Cotangent`](../RationalDistance/Cotangent.lean)、[`Stalk`](../RationalDistance/Stalk.lean)。
- **6**　令 $L=\overline K$。选与指定切基对偶的正则参数，完备局部环同构于 $L[[z_1,\ldots,z_k]]$。在原仿射坐标的展开中代入 $z=t y$，减去中心并除以 $t$。所得坐标属于 $L[[t]]$ 上关于 $y$ 的限制幂级数，模 $t$ 后正好是指定切映射。取 `R` 为 $L[[t]]$、`E` 为 $L((t))$，`analytic` 取这些限制幂级数在 $R^k$ 上的求值函数所成的子代数。中心非零的多项式代入后仍为单位。若模 $t$ 后某一偏导非零，固定其余坐标，按 $t$ 的阶逐次校正该坐标即可提升零点。`simple` 的二阶余项要求是多项式，故一次项确实给出该导数。Lean 内再证明二次型的代入与提升条件。

可对照 [Stacks Project, Tag 00T1](https://stacks.math.columbia.edu/tag/00T1)、[Tag 0B28](https://stacks.math.columbia.edu/tag/0B28)、[Tag 0323](https://stacks.math.columbia.edu/tag/0323)、[Tag 04GE](https://stacks.math.columbia.edu/tag/04GE)，以及 Hartshorne II.8。

## 3–5　有理点曲线的分类和作用

[`OnPointedCurves`](../RationalDistance/References.lean)的输入是几何整的一维仿射模型及一个光滑有理点。这个点在光滑射影模型上给出有理点 $O$。由上面的微分字典可使用经典的亏格分类。

- **3**　亏格零时，Riemann–Roch 作用于 $O$ 得到一次函数，取 $y=0$。亏格一时，分别从 $2O$ 和 $3O$ 取极阶为二和三的函数。Riemann–Roch 给出 Weierstrass 方程，特征零可化为短式，判别式非零。生成元之后的有理函数分解、公分母、余有限域上的求值与覆盖由 [`WeierstrassFractions`](../RationalDistance/WeierstrassFractions.lean)、[`CurveGerms`](../RationalDistance/CurveGerms.lean)、[`FromGenerators`](../RationalDistance/FromGenerators.lean) 证明。
- **4**　光滑完备曲线的函数域自同构通过逆拉回忠实地作用在几何点上。射影直线上非平凡对合在代数闭包上共轭于 $z\mapsto -z$，有两个不动点，不动点处切字符为 $-1$。链式法则给出稳定子上的乘法性。用这些事实构造 [`RationalAut`](../RationalDistance/GeometricAut.lean)，所需的群阶界在 Lean 中推出。
- **5**　以 $O$ 为零点，刚性定理给出自同构是平移与群自同构的复合。非零自同态是满同源，且特征零下几何二挠点有四个。这给出 [`GenusOneAut`](../RationalDistance/EllipticAut.lean)。对合族的界随后由代码推出。

参考 Hartshorne IV §§1–4，Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., [Chapter III](https://doi.org/10.1007/978-0-387-09494-6)，以及 [Stacks Project, Tag 0BXX](https://stacks.math.columbia.edu/tag/0BXX) 的曲线与函数域对应。

## 7　光滑射影模型与 Cartier 除子

这一组最需要单独复核。详细构造、每个字段的含义及其文献依据列在 [PROJECTIVE_INPUT.md](PROJECTIVE_INPUT.md)。该输入适用于任意多项式图像和双线性截面。它没有指定距离、二次扩张、奇重数部分的正性、覆盖的一般型或有理点的维数结论。

## 8　常数域扩张

对几何整簇选光滑射影模型。域扩张为平坦基变换，光滑顶次微分及其张量幂与之交换，各次全局截面空间也由原空间扩张标量而得。多重典范映射的像维数保持，因而双向保持一般型。`GeometricField` 允许更换基变换后函数域的同构副本。参考 [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)、Hartshorne III §9 及上面的函数域字典。

## 9　复纤维幂

Dan Abramovich, [*A high fibered power of a family of varieties of general type dominates a variety of general type*](https://arxiv.org/abs/alg-geom/9604024), Theorem 0.1，原文在复数域工作。

在 [`ModelOverQ`](../RationalDistance/Horizontal.lean) 中，$a$ 是一个参数组，它在有理数域上的关系理想定义底空间，$J$ 定义几何整总空间。坐标投影的理想收缩给出支配性。$a$ 指定了底空间函数域到复数域的嵌入，`generic` 给出泛纤维经此嵌入扩张后的方程。泛纤维几何整且为正维一般型。对泛纤维取光滑射影模型，再把有限个方程、映射和多重典范截面铺开。缩小底空间后得到光滑射影族，几何整性保持。选择给出满秩有理映射的截面，非退化微分子式在每个一般纤维上仍可取非零值，因此可再缩小使纤维都是一般型。

对这族的复基变换使用 Theorem 0.1。`Horizontal` 通过泛纤维上消失的所有有理多项式指定支配底空间的闭包。泛纤维几何整，故其幂也几何整，主分量唯一。消解及缩小不改变该分量的函数域。支配有理映射在仿射开集上给出目标坐标环到源函数域的单射，正是 [`MapsToGT`](../RationalDistance/GenericDominance.lean)。这是本地转写所用的双有理解释。

## 10　Lang 映射

Dan Abramovich, [*Lang maps and Harris’s conjecture*](https://arxiv.org/abs/alg-geom/9512015), Theorem 1.1。这里用的是该文给出的特征零泛性质。若 $X_{\mathbb C}$ 支配一个正维一般型簇，则该映射通过 $L(X)_{\mathbb C}$ 分解。因此 $L(X)$ 为正维，且 $X\dashrightarrow L(X)$ 定义在 $\mathbb Q$ 上。源几何整，支配性保证目标几何整。换成仿射开集得到 `LangMap`。此处没有使用文中讨论的 Harris 猜想。

[`ComplexEmbedding`](../RationalDistance/ComplexEmbedding.lean) 在 Lean 中处理超幂嵌入复数域的问题。[`LangDescent`](../RationalDistance/LangDescent.lean) 用第 9、10 项和第 8 项完成引理 5.1。弱 BL 仅用于有理数域上的目标。该引理没有假定超幂上的 BL。

## 11　Mazur 挠点定理

Barry Mazur, [*Modular curves and the Eisenstein ideal*](https://doi.org/10.1007/BF02684339)。非奇异短 Weierstrass 曲线的仿射有理点若有限，添上无穷远点后是有限群，全部为挠点。Mazur 分类给出群的阶至多为 16。`MazurBound` 对仿射点采用足够用的较松上界 16。`References.mazur17` 在 Lean 中用单射和基数推出 17 个不同点足以保证无限性。对有理数域上的椭圆曲线，Mordell–Weil 定理把无限性解释为正秩。

## 12　OpenAI 的强 Bombieri–Lang

本项目核对的上游版本为 `openai/math` 提交 `0a7d702ba75db81ba09de7600adeefcd637588c1`。上游 Lean 工具链为 [4.34.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/lean-toolchain)。本工程使用 4.24.0，未在本地重编上游工程。核对位置如下。

- [上游证明 Main.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Main.lean#L97) 的 `OAI.NumberTheory.Vojta.strong_bombieri_lang` 第 (i) 项给出空边界情形下例外集外有理点有限。
- [Setup 的证明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Main.lean#L19) 与 [PairFacts.closed 和 ne_univ](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Statements.lean#L549-L572) 一起给出所需的闭性和真子集性质。另见[上游范围说明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/383.md)。
- 检查时下载的 Main.lean 的 SHA-256 为 `0b3d3687dddf4c5d506763cf2104154dab01bd68b9ef8382e338bb24972bccaa`。本项目没有采用 comparator 中单独列出的待比对命题作为证明。

取数域 $K$，在上游定理中用 $K'=K$ 和空边界。对本项目任一几何整的一般型仿射模型取光滑射影模型，二者有同构的稠密开集。再与例外集的补集相交，在仿射一侧取包含于交集的非空主开集 $D(P)$。于是 $P$ 不属于定义素理想且 $D(P)(K)$ 有限，这给出 `StrongChart`。由 [`Canonical.weak_of_strong`](../RationalDistance/Exceptional.lean) 在 Lean 内逐点消去有限例外集，得到论文的弱 BL。超幂不满足这里要求的有限生成条件，超幂情形另由引理 5.1 推出。

如仅采用论文原假设，使用 `RDS.WithExternal.paper_under_BL`。其内核依赖清单中没有 `RDS.Literature.openAI`。
