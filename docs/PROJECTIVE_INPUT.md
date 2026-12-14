# 第 7 项外部输入的数学构造

[输入总表](ASSUMPTIONS.md) · [Lean 类型](../RationalDistance/CartierInput.lean) · [定理 3.1](../RationalDistance/ResolvedPairing.lean)

`RDS.Literature.projectiveCalculus` 的内容是为一个仿射图像的光滑射影模型同时选择若干标准数据。以下给出按字段核对的构造。每节都指出使用的经典几何事实及其适用条件。这份构造用于说明受信输入的数学依据，Lean 的机器检查从 `ProjectiveCalculus` 开始。

## 图像、模型与代表元

设 $K$ 为特征零域，$L=\overline K$。令 $V$ 为 $I$ 定义的几何整 $k$ 维仿射簇，$k\ge 2$。给定 $X\subset V(L)$ 且其消失理想恰好为 $I_L$，则 $X$ 稠密。函数域由 $L[x]/I_L$ 的分式域给出。

对任意多项式 $h$ 取图像 $x\mapsto[1:x:h(x)]$ 的射影闭包。图像在首坐标非零的仿射图内闭，故为此闭包的稠密开集。特征零消解给出光滑整射影簇 $Y$ 到闭包的真双有理态射，可取其在光滑轨迹上为同构。所给映射在闭点上满射。对每个几何点选非零齐次代表元得到 `rep`、`valid`、`surj`。图像的线性张成是射影线性子空间，故包含整个闭包，得到 `span`。在稠密开集上，图像同构给出 $L(Y)$ 与指定函数域的识别。

这里使用 Hironaka 的特征零消解定理及其保持光滑开集的形式，参见 Kollár, *Lectures on Resolution of Singularities*, Annals of Mathematics Studies 166，及 [Stacks Project, Tag 0BXM](https://stacks.math.columbia.edu/tag/0BXM) 的有理映射字典。代码 [`linear_graph_span`](../RationalDistance/GraphClosure.lean) 把线性张成变为逐条线性方程。

## 赋值和数值交理论

在 [`Birational.Model`](../RationalDistance/Discrepancy.lean) 中进行如下选择。

- `Point` 取 $Y(L)$，`V` 取函数域上正规化的除子赋值，对常数取零。每个赋值在 $Y$ 有中心，`center` 在其中心闭包中取一闭点。函数零的阶在代码中约定为零，乘积加法公式只用于非零因子。
- 每个 Cartier 除子 $D$ 编码为 $v\mapsto v(D)$，即在实现赋值的模型上取总变换的系数。由于包括 $Y$ 上全部素除子，这个编码单射。`Cartier` 为其像，`trivial` 取数值平凡除子的像。投影到 $Y$ 的素除子即可检测有效性。`K` 用固定非零有理顶次形式 $\omega$ 的典范除子编码。
- `log` 为 $A_Y(v)=1+\operatorname{ord}_v(K_{Y'/Y})$。光滑性使其为正整数。在 $Y$ 上的素除子取值一，中心余维至少二的赋值取值至少二。后者也可由一般中心点处局部参数的 Jacobian 阶估计得到。
- 选择很充足除子 $H$。`degree` 对有效除子取 $H^{k-1}D$，`mult` 取点处重数。`Curve` 取整曲线，`onCurve` 在曲线上选闭点。`dot` 和 `top` 分别取曲线交数和 $D^k$。只在上述有定义的输入上要求相应恒等式，未使用的函数值可任取。

### `Model.Positivity`

| Lean 字段 | 为什么成立 |
| --- | --- |
| `mult_degree` | 嵌入射影空间后，用过指定点的一般超平面作适当切割。局部交重数至少为原点重数，总长度为次数 |
| `threshold` | 若有效除子在所选点处重数为 $m>0$，局部阈值至少为 $1/m$，于是 $v(D)\le m A_Y(v)$。若 $m=0$，该点不在支撑上，赋值为零 |
| `sameDegree`、`sameCurve` | 数值等价保持相应交数 |
| `effective_intersection` | 曲线上一点不在支撑中，故整条曲线不包含于支撑。限制后的有效零循环有非负次数 |
| `nef_big` | nef 除子顶自交正即为大除子 |
| `big_open` | 大锥是开锥。固定 $D$ 大和 $H'$，对充分大的 $m$，$D+H'/m$ 仍大，故 $H'+mD$ 大 |
| `big_numerical` | 大性仅依赖数值类 |

`Big` 由某次线性系统有 $k$ 个代数无关的截面比值表示。光滑射影模型上正则截面的赋值判别与 [多重典范形式字典](ASSUMPTIONS.md) 相同。

重数估计见 Mircea Mustață, [*IMPANGA lecture notes on log canonical thresholds*](https://arxiv.org/abs/1107.2676), Property 1.18，及 §1 的赋值定义。讲义中以复数域表述的局部不等式可用于这里的特征零代数闭域。固定除子、中心和实现给定赋值的光滑模型，这些有限型数据及计算阶数的局部方程都定义在某个有限生成的有理数域扩张上。把该子域嵌入复数域，平坦扩张保持重数、相对典范系数与给定素除子上的阶，得到相同整数不等式。数值几何参见 Lazarsfeld, *Positivity in Algebraic Geometry I*, §§1.4、2.2，及 Fulton, *Intersection Theory*, §§2、4、7。

### `Model.Tame` 和 `Model.Extension`

对有限函数域扩张 $L(Y)\hookrightarrow E$，特征零保证可分。取 `W` 为 $E$ 的全部除子赋值。每个赋值限制到基域后是某个正规化除子赋值 $v$ 乘以正整数 $e$。有限扩张保持剩余域的超越次数，故 $v$ 也是除子赋值。取 $E$ 的超越基及其对偶导子，将拉回的 $\omega$ 写成相应基准体积形式的非零倍数 `form`。

在实现 $v$ 的光滑模型的泛素除子上作有限正规化。对应离散赋值环的剩余特征为零，故不同理想的阶为 $e-1$。因此有

$$
\operatorname{ord}_w(\pi^*\omega)
=e\bigl(v(K_Y)+A_Y(v)-1\bigr)+(e-1)
=e\bigl(v(K_Y)+A_Y(v)\bigr)-1.
$$

这就是 `different`。在 $E$ 的光滑射影模型上检验所有素除子上的非负阶，再由完备性对任意赋值环取中心，得到 `regular`。可参考 Serre, *Local Fields*, Ch. III, §6 的温和分歧不同理想公式。一般除子赋值可先完备化，指标和不同指数保持。对具体二次方程的奇阶及分歧推断在 [`OddCover`](../RationalDistance/OddCover.lean) 中完成。

## 任意双线性截面的分解和限制

`ProjectiveModel.cartier` 的输入是任意双线性 $F$、其在仿射图上的表达 $Q$ 和至少一处非零值。它们给出 $Y\times Y$ 上从 $\mathcal O(1,1)$ 拉回的非零截面。两因子都光滑，故乘积正则。取它的有效 Cartier 零除子

$$
D=\sum_{j=1}^N m_j D_j
$$

并固定一次编号。允许 $N=0$。以下数据对每个非负整数权重 $w$ 同时适用。未预设哪一个权重会被后续证明使用。

### 一般纤维的数据

- [`Cycles`](../RationalDistance/FiberCycles.lean) 中 `coeff` 是 $D_j$ 限制到一般第二坐标纤维后的有效除子的总变换系数。只在可以适当限制的稠密开集上需要几何意义，其他参数的系数可置零。
- 若 $D_j$ 支配第二因子，特征零下一般光滑性使其不光滑投影点的闭包维数至多为 $2k-2$。若不支配，则一般纤维为空，可用空坏集。两个不同素分量的交维数也至多为 $2k-2$。对这些坏集使用一般纤维维数公式，空纤维记为零。一般纤维中若某素分量重数大于一，则其泛点不光滑。若两个限制共享素分量，该素分量位于二者相交处。这给出 `bad`、`meet`、`multiple`、`common`。由此排除重分量与公共分量是代码中的 `general_simple`。
- [`Restrictions`](../RationalDistance/CycleSeries.lean) 中 `reference w` 取一次适当限制。对每个 $w$，同一线丛在连通参数族中给出数值等价的限制。若截面在 $(x,a)$ 非零，该点不在任何有正重数的 $D_j$ 上，故所有组合在那里重数为零。
- `Trivialization.boundary` 取第一因子首齐次坐标为零的拉回除子的有限个素分量。仿射平凡化内，截面由函数 $Q(x,a)$ 表示，零除子的阶即这个函数的阶。边界回避由 `disjoint_boundary` 另行证明。

### 关联簇的维数、局部方程和交长

对给定 $w$，记 $D(w)=\sum_j w_jD_j$。取 $Y\times Y^r$ 中所有 $(x,a_1,\ldots,a_r)$ 满足 $(x,a_i)\in D(w)$ 的关联闭子概形。

1. `Incidences.fiber` 记录固定 $x$ 的参数支撑维数。若一般参数避开 $x$，则该支撑为真闭集，维数至多为 $k-1$。若每个这种纤维的维数至多 $b$，关联簇维数至多 $k+rb$。当维数小于 $rk$ 时，像的闭包为真闭集。限制到 $X^r$ 后仍能选非空联合主开集，这给出 `proper`、`dimension`、`missing`。
2. [`LocalChart`](../RationalDistance/CycleIntersection.lean) 在给定光滑点 $p$ 和扩域参数点 $a$ 处取乘积的局部环，`ev` 为取值，`diff` 在第一因子指定基方向求导。`Specializes` 保证 $a$ 落在包含 $p$ 的光滑开集内，故可经消解同构提升。正则局部环为唯一分解整环，每个 $D_j$ 局部有一个方程，不经过该点的分量可取单位。原截面为这些方程的 $m_j$ 次幂之积乘以单位。在指定平凡化下，值和一阶导数分别为 $Q(p,a)$ 和 `linearTerm` 中的系数。特征零使多项式的一阶系数由给定等式唯一确定。
3. `Products.jacobian` 对 $r=k$ 用相对 Jacobian 判别。若方程在该处为零且第一因子上的 $k$ 阶行列式可逆，则向参数空间的投影在该点 étale。étale 态射是开映射，因而在不可约参数空间上支配。这一论证可在扩域后进行，支配性随忠实平坦域扩张下降。
4. 若关联簇维数至多为 $k^2$ 且投影支配，则一般参数纤维非空且零维。投影为射影态射，纤维长度有限且为正。这给出 `Products.generic`。在光滑 $k$ 维簇上，$k$ 个 Cartier 除子适当相交，零维交为局部完全交，交数等于方案长度之和。一般限制的数值等价把交数写成 `reference w` 的顶自交，得到 `lci`。在 `proper` 的定义中包含所需的适当限制条件。

可对照 Hartshorne II §8、III §§9–10，Fulton, *Intersection Theory*, Chapters 2, 7–8，及 Stacks Project 的[平坦基变换](https://stacks.math.columbia.edu/tag/02KH)、[平坦有限表示态射的开放性](https://stacks.math.columbia.edu/tag/01UA)和[交重数计算](https://stacks.math.columbia.edu/tag/0B01)。

## 在本库中继续证明的部分

[`ProjectiveCalculus.resolution`](../RationalDistance/CartierInput.lean)把上述通用数据传入几何论证。[`ArcSpan`](../RationalDistance/ArcSpan.lean) 证明无基点，[`Arcs`](../RationalDistance/Arcs.lean) 证明横截性，[`CycleIntersection`](../RationalDistance/CycleIntersection.lean) 从完整截面的导数推出奇重数组合的正顶自交和大性。[`ProjectiveCovers`](../RationalDistance/ProjectiveCovers.lean) 再应用分歧判别，最后得到支配基底的每个几何分量都是一般型。
