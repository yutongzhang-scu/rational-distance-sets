# 形式化范围和验证记录

本次发布为 1.0.0。原作取自 [Zhang 与 Yang 的仓库](https://github.com/yutongzhang-scu/rational-distance-sets)。原始 TeX 的 SHA-256 为 `32defdf4012f1fc3cadfbb15c484615d9feab7cee1b12d109da2fd3dbe3b5756`，PDF 的 SHA-256 为 `791fa0cd9cacd3070cfe5ee5673448fca73d6f05225dbe16eaaae560a83d69ce`。

## 验证结果

- 工具链为 Lean 4.24.0，Mathlib 提交为 `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`。
- 108 个 Lean 文件。源码重新复制到无本项目编译产物的独立目录后，用已缓存的上游依赖完成 Windows 构建和双重公理审计。PowerShell 和 Git 提供的 shell 两种检查脚本都已本地通过。GitHub Actions 配置随包发布，未远程运行。
- [独立重建日志](verification.txt) 包括命题类型、实际公理清单和检查结果。Lake 的 3270 项任务包含上游依赖，不等于定理数量。
- 默认库审计覆盖 2935 个本项目声明，含可选信任层时覆盖 2959 个声明。计数包括 Lean 自动生成的声明，不含审计工具自身。审计遍历内核常量依赖并核对公理名称集合。源文件检查没有发现 `sorry`、`admit` 或 `sorryAx`。
- 默认库的公理依赖仅为 `propext`、`Classical.choice`、`Quot.sound`。主定理类型带显式数学参数。可选库精确增加 [12 项外部输入](ASSUMPTIONS.md)。审计代码还检查保留原假设的版本不依赖第 12 项。

| 已检查声明 | 外部公理编号 | 其余主要参数 |
| --- | --- | --- |
| `RDS.paper` | 无 | 11 组数学事实及弱 BL，详见声明 |
| `WithExternal.paper_under_BL` | 1–11 | 弱 BL |
| `WithExternal.paper`、`theorem_1_1`、`theorem_1_2` | 1–12 | 维数和正维条件 |
| `Birational.Model.proposition_2_1` | 无 | 除子、正性、关联维数及分歧的抽象数据 |
| `WithExternal.theorem_3_1` | 6、7 | 有序域、几何整、正定型、维数和光滑点 |
| `WithExternal.corollary_3_2` | 1、6、7、8 | 该域上的 BL 与点集相容性等 |
| `Squares.lemma_4_1` | 无 | Picard、除子限制、局部环、下降和原文中的平方条件 |
| `WithExternal.proposition_4_2` | 1–5 | 曲线有限性、维数及相容性 |
| `WithExternal.lemma_5_1` | 8–10 | 数域上的弱 BL |
| `WithExternal.ultrapower_BL` | 8–10、12 | 无 |

表中简写的命名空间均以 `RDS.` 开头。公理检查不检验数学解释与原始文献之间的等价性。具体请参阅[论文对照](PAPER_COVERAGE.md)及[第 7 项输入](PROJECTIVE_INPUT.md)。

## 手动复现

```sh
lake exe cache get
lake build RationalDistance RationalDistance.Audit WithExternal
lake env lean -DautoImplicit=false Audit.lean
lake env lean -DautoImplicit=false AuditExternal.lean
```

核心库可独立使用。开启外部输入需要显式 `import WithExternal`。归档内 `SHA256SUMS` 记录除自身以外的文件摘要，可在解压后的项目根目录使用 `sha256sum -c SHA256SUMS` 检验。
