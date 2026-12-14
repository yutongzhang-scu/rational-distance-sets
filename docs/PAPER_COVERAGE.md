# 论文与 Lean 逐条对照

[原始 LaTeX](../Erdos_Ulam_AMS.tex) · [论文 PDF](../Erdos_Ulam_AMS.pdf) · [外部输入](ASSUMPTIONS.md)

原文共八条编号结论。下表列出对照入口，Lean 名称均在 `RDS` 下。带外部输入的版本请看 [`WithExternal.lean`](../WithExternal.lean)。公理依赖和定理参数是两件事。一个声明的公理清单为空或只含标准逻辑公理，仍可要求调用者提供几何结构或数学前提。

| 原文位置 | 核心声明 | 对照内容 |
| --- | --- | --- |
| [定理 1.1，行 77](../Erdos_Ulam_AMS.tex#L77) | [`References.theorem_1_1`](../RationalDistance/References.lean) | 实曲线覆盖、几何整性、总次数、几何亏格、同仿射张成无限延拓 |
| [定理 1.2，行 107](../Erdos_Ulam_AMS.tex#L107) | [`References.theorem_1_2`](../RationalDistance/References.lean) 和 [`ArithmeticStructure.presentation`](../RationalDistance/Statements.lean) | 有理坐标、有限例外、开集上的映射、平方条件及统一权重 |
| [命题 2.1，行 177](../Erdos_Ulam_AMS.tex#L177) | [`Birational.Model.proposition_2_1`](../RationalDistance/Discrepancy.lean#L236) | 在赋值和数值除子数据上证明移动分歧判别 |
| [定理 3.1，行 340](../Erdos_Ulam_AMS.tex#L340) | [`References.theorem_3_1`](../RationalDistance/Statements.lean) | 从一个光滑基域点出发，对一般元组的所有支配分量证明一般型 |
| [推论 3.2，行 448](../Erdos_Ulam_AMS.tex#L448) | [`References.corollary_3_2`](../RationalDistance/Statements.lean) | 在给定域的 BL 下，闭包坐标环的超越次数至多一 |
| [引理 4.1，行 480](../Erdos_Ulam_AMS.tex#L480) | [`Squares.lemma_4_1`](../RationalDistance/SquareDescent.lean#L144) | 在除子、Picard 限制及伽罗瓦数据上证明平方下降 |
| [命题 4.2，行 516](../Erdos_Ulam_AMS.tex#L516) | [`References.proposition_4_2`](../RationalDistance/Statements.lean) | 在高亏格曲线有理点有限的条件下得到相容参数化 |
| [引理 5.1，行 653](../Erdos_Ulam_AMS.tex#L653) | [`Ultra.lang_lemma_5_1`](../RationalDistance/LangDescent.lean) | 数域情形推出有理数超幂情形 |

## 从几何到统一界

```mermaid
flowchart TB
    A["2.1 移动除子"] --> B["3.1 几何覆盖"]
    B --> C["3.2 维数至多一"]
    D["5.1 超幂上的 BL"] --> C
    D --> E["高亏格曲线有理点有限"]
    E --> F["4.2 相容参数化"]
    C --> F
    F --> G["有理数域上的统一特殊化"]
    G --> H["1.2 算术结构"]
    H --> I["1.1 曲线覆盖和无限延拓"]
    J["4.1 平方下降"] -. "原论文路线，本库单独证明" .-> F
```

主入口 [`RDS.paper`](../RationalDistance.lean) 合并算术表示、曲线覆盖、实系数方程组、同仿射张成的延拓和闭包维数。引理 4.1 也有单独的证明。主入口所走的命题 4.2 证明使用多二次扩张与极大集，因此没有调用 4.1。图中虚线仅表示原论文中的关系。

## 第 1 节

### 实欧氏空间与有理坐标

[`Basic`](../RationalDistance/Basic.lean) 中 `Space n` 是 Mathlib 的实欧氏空间，`RationalDistances` 要求每一对点的实际距离等于某个有理数的实嵌入。[`coordinates`](../RationalDistance/Coordinates.lean) 选择集合内的原点和来自平移后集合的实线性无关基。极化给出有理 Gram 矩阵及坐标，正定性与坐标映射的单射性均在 Lean 内证明。`Frame.span_eq` 验证返回实空间后仿射张成相等。

### 定理 1.2 的算术表达

[`Chart`](../RationalDistance/Charts.lean) 的源为 $y=0$ 或非奇异短式 $y^2=x^3+ax+b$ 的仿射图。定义域为 $Q(x)\ne 0$，第 $i$ 个坐标为

$$
\frac{A_i(x)+y B_i(x)}{Q(x)}.
$$

`Chart.good` 要求光滑、至少两个不同的函数值以及定义域有无限多个有理点。这给出非空开集和非常值态射。光滑射影曲线到射影空间的有理映射唯一延拓。在有理数域，椭圆曲线有无限多个有理点等价于正秩。映射的次数界按原文最后一段齐次化的办法给出。若分母与各 $A_i$ 的次数至多为 $D$，各 $B_i$ 的次数加一至多为 $D$，则线性系统在直线或平面三次曲线上分别有次数 $D$ 或 $3D$。消去公共基除子只会降低次数。因此 `Chart.weight` 给出的逐图权重足以控制 $\deg\bar\phi_i^*\mathcal O(1)$。本地结论直接给出多项式系数和次数约束，未另行构造射影层的拉回。

[`Bounded`](../RationalDistance/Uniform.lean) 用统一的 $D$ 和允许重复的 $e$ 个点给出更宽的成本 $e+t+3Dt$。[`Presentation`](../RationalDistance/Statements.lean) 把点去重为有限集，按每个源分别求权重之和，并验证包含关系、全体点对的平方条件、原空间有理距离及仿射张成相等。空集作为单独分支，取零个点和零条曲线即可。单点允许零维坐标。[`maximal_structure`](../RationalDistance/GeometricMain.lean) 给出极大集的等式形式。

### 定理 1.1 的几何表达

- [`LowGenusCurve`](../RationalDistance/CurveClosure.lean) 要求复 Zariski 闭集、实点稠密、消失理想为素理想、点集无限、代数维数至多一、Hilbert 界和低亏格支配参数化。[`trdeg_eq_one`](../RationalDistance/Statements.lean) 证明坐标环超越次数恰为一。[`real_equations`](../RationalDistance/RealEquations.lean) 给出有限个实系数多项式，且在复数上共同零点恰为该曲线。
- `GenusLEOne` 给出来自直线或光滑三次曲线的稠密像。延拓到射影模型并通过正规化分解后，由特征零 Riemann–Hurwitz 公式，目标正规化的亏格至多一。反过来，复数域上亏格零和一的光滑射影曲线分别有这些标准模型。Lean 中采用支配参数化作为证据，这一步与经典亏格的对照使用上述曲线理论。
- [`HilbertLE`](../RationalDistance/Hilbert.lean) 用总次数至多 $m$ 的多项式函数中独立族的基数表达 Hilbert 上界。齐次化把该空间识别为射影闭包齐次坐标环的第 $m$ 次部分。对次数为 $\delta$ 的整曲线，一方面 Hilbert 多项式的斜率为 $\delta$，另一方面向正规化拉回得到 $H(m)\le m\delta+1$，因为次数 $e\ge0$ 的线丛截面空间维数至多为 $e+1$。因此满足所有 $H(m)\le mb+1$ 的最小非负整数 $b$ 恰为 $\delta$。这是 [`hilbertDegree`](../RationalDistance/Consequences.lean) 的几何含义。Lean 内证明这个最小值满足所给界、严格为正，并给出曲线条数与总次数的同一上界。
- [`curveCover_of_structure`](../RationalDistance/GeometricMain.lean) 将每个例外点放在一条直线上，采用 $B=3b$ 的保守界。定理只要求存在依赖维数的界。对超过该界的有限集，表示中至少有一条曲线，其像无限。见 [`extension_of_structure`](../RationalDistance/Uniform.lean)。
- [`CurveCover.not_dense`](../RationalDistance/Consequences.lean) 先证明任意二坐标投影满足某个非零实多项式关系，再用连续性得到 $n\ge2$ 时欧氏不稠密。[`main_one`](../RationalDistance/GeometricMain.lean) 在一维直接证明，无需外部输入。

## 第 2 节

主证明使用对数差异估计。以 `Model.Series` 表示除子的一般限制与数值类，以 `IncidenceBound` 表示纤维维数定理提供的估计。实际光滑射影情形中，$D^x\subsetneq A$ 给出参数纤维维数至多 $\dim A-1$。一般限制有效且数值等价。参考成员可选为大除子。若参数空间为点，处处为真纤维迫使除子为空，与大性冲突。

[`Series.few`](../RationalDistance/Discrepancy.lean) 排除同一点属于超过 $k$ 个一般成员。设 $c=k(\deg D+1)$，$N=2c$。对除子赋值 $v$，代码证明总边界系数至多为 $c A_Y(v)$，并由分歧指标条件推出

$$
e(w)\bigl(NK_Y(v)+\sum_i v(D_i)\bigr)
\le N\operatorname{ord}_w(\pi^*\omega).
$$

当下方赋值是 $Y$ 上的素除子时，上方赋值的中心支配该素除子，维数至少 $k-1$，从而是 $Z$ 上的素除子，正好适用论文假设。其余中心的对数差异至少二。结合大锥开放性、数值不变性及多重典范截面的赋值判别，得到一般型。经典输入见[模型说明](PROJECTIVE_INPUT.md)。

另保留 [`Moving.proposition_2_1`](../RationalDistance/Moving.lean) 的截面增长、消失条件和局部延拓证明。它使用另一组几何接口。两条证明均以明确的模型数据为参数，未在 Lean 内从 Mathlib 的任意射影概形构造这些数据。

## 第 3 节

[`Statements`](../RationalDistance/Statements.lean) 直接从几何整素理想、维数、光滑点和正定二次型开始。Mathlib 的零点定理给出代数闭包上的全部几何点。[`JointOpen`](../RationalDistance/JointOpen.lean) 用一个涉及所有锚点坐标的多项式定义元组空间上的非空主开集。`atTop` 表示所有充分大的 $m$，每个 $m$ 允许不同的开集。

[`ResolvedPairing`](../RationalDistance/ResolvedPairing.lean) 组合切空间、无基点、形式弧和局部奇重数论证。[`CycleIntersection`](../RationalDistance/CycleIntersection.lean) 把横截导数用于奇部的交数，[`OddCover`](../RationalDistance/OddCover.lean) 处理平方根带来的分歧。结论 `GeometricCovers` 测试满足方程、消失理想为素且投影支配基底的每个子集，因而包括原文的所有支配几何分量。[`GeometricLifts`](../RationalDistance/GeometricLifts.lean) 将锚点选回基域。[`DimensionDrop`](../RationalDistance/DimensionDrop.lean) 排除高维相容集。

## 第 4 节

[`Squares.lemma_4_1`](../RationalDistance/SquareDescent.lean) 以 `Divisors` 表示主除子映射与除子类群的正合性，`Fiber` 表示适当限制，`ProductPicard` 表示二挠类限制的开闭性与 see-saw，`Descent` 表示正规局部环、取值及伽罗瓦作用。令 $T,T'$ 为原文给出的曲线，取 $X=T(\overline F)$ 并赋予 Zariski 拓扑。目标 Picard 群取几何纤维上的群。由 $\operatorname{Pic}^0(T')[2]$ 有限 étale 和限制映射的代数性得到开闭性，由 see-saw 原理得到另一条限制消去剩余拉回类。指定纤维不在原函数的零极点支撑中，故半除子可适当限制。常数域代数闭保证零除子的非零函数是常数平方。取几何函数域上的绝对伽罗瓦作用，固定域即原函数域。Lean 证明半除子类消失、几何平方根存在，再利用指定点的非零平方值排除负号。抽象输入的具体来源可对照 Mumford, *Abelian Varieties*, §5 的 see-saw 原理，以及 Hartshorne III §12 和 IV §1。

[命题 4.2](../RationalDistance/Completion.lean) 另用极大相容集。在曲线函数域逐次添入尚未成为平方的平方根，[`Tower.simultaneous_squares`](../RationalDistance/Tower.lean) 用独立变号和低亏格自同构界限制扩张步骤。选定共同开集并在局部赋值环中正则化平方根，再由极大性得到参数像上的全部点对相容。此路线证明原命题的集合结论，没有额外声称把原证明中每个乘积函数域上的中间等式都重做一遍。

## 第 5 节

[`RationalClosure`](../RationalDistance/RationalClosure.lean) 用有理系数多项式关系与超幂传递证明有理点稠密性。[`FiniteParameters`](../RationalDistance/FiniteParameters.lean) 和 [`Horizontal`](../RationalDistance/Horizontal.lean) 构造有限参数的有理模型和主分量。[`ComplexEmbedding`](../RationalDistance/ComplexEmbedding.lean) 将超幂嵌入复数域。应用复纤维幂定理后，以 Lang 映射的泛性质将正 Lang 维数降到有理数域，再由 [`GenericDominance`](../RationalDistance/GenericDominance.lean) 得到矛盾。这替代原文在复数域上铺开映射再特殊化到数域的步骤。

[`Specialize`](../RationalDistance/Specialize.lean) 处理图的定义域、函数值、非常值和无限点的传递，使用 Mazur 的挠点界。[`Uniform`](../RationalDistance/Uniform.lean) 先固定仿射维数，再在 $d\le n$ 中取得统一常数。[`Examples`](../RationalDistance/Examples.lean) 与 [`CircleChart`](../RationalDistance/CircleChart.lean) 验证原文圆参数例子的单位圆方程、平方距离公式、参数重合条件以及图的次数上界和无限性。

## 范围

这里所说的全文覆盖指八条编号结果、主要推导和上述例子。它不包括引言对其他论文的历史叙述或全部文献的 Lean 重证。默认库还保留 [`RDS.Alternative`](../RationalDistance/Paper.lean) 的另一种接口以便对照，主入口不需要额外传入它的 `SpreadLanguage`、`GraphGeometry` 或 `CurveModels`。
