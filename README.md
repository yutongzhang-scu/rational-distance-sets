# Rational distances and curves in arbitrary dimension

**Lean 4 · 有理距离集与低亏格曲线**

本项目按允许引用外部已证数学结果的方式，形式化 Zhang 与 Yang 的[原论文](Erdos_Ulam_AMS.pdf)。[原始 TeX](Erdos_Ulam_AMS.tex) 和[上游仓库](https://github.com/yutongzhang-scu/rational-distance-sets)供对照。

给定任意维数 $n\ge 1$，主结论给出只依赖于 $n$ 的常数。每个有理距离集可以用几何整、几何亏格至多一的实曲线覆盖，曲线总次数有统一上界。超过该界的有限集可以在原仿射张成内扩张为无限有理距离集。算术形式还给出有限例外集和参数曲线的统一复杂度界。证明不计算这些常数的具体数值。

## 读哪一个入口

| 用途 | Lean 声明 | 信任范围 |
| --- | --- | --- |
| 检查每一个前提 | [`RDS.paper`](RationalDistance.lean) | 12 组数学前提显式列出。默认库未声明本地公理 |
| 保留论文的弱 Bombieri–Lang 假设 | [`RDS.WithExternal.paper_under_BL`](WithExternal.lean) | 11 组外部输入，另需传入 `BombieriLang` |
| 允许使用 OpenAI 已给出的强形式 | [`RDS.WithExternal.paper`](WithExternal.lean) | 12 组外部输入，只需给出 `n` 和 `0 < n` |
| 单独使用主定理 | `RDS.WithExternal.theorem_1_1` 与 `theorem_1_2` | 同上 |
| 查阅总次数与欧氏不稠密 | `RDS.WithExternal.total_degree` 与 `erdos_ulam` | 同上 |

**验证范围**　八条编号命题均有 Lean 证明，部分证明采用等价表述或另一条论证路线。命题 2.1 和引理 4.1 在显式的除子、赋值、Picard 群等数据上证明。几何亏格用支配参数化刻画，次数用 Hilbert 函数或齐次线性系统上界表达。与经典几何定义的数学对应见[逐条对照](docs/PAPER_COVERAGE.md)。

**外部输入**　[`WithExternal.lean`](WithExternal.lean) 集中声明 12 项 `axiom`。其中包括对若干文献结果的组合转写，尤其是 `projectiveCalculus`。本地 Lean 检查从这些前提到结论的推导。外部原定理到这些转写的全部桥接仍需依据[数学说明](docs/ASSUMPTIONS.md)人工核对。OpenAI 的上游证明使用另一版 Lean，本工程没有将其编译进来。整个工程没有 `sorry` 或 `admit`。

## 构建

使用 [elan](https://github.com/leanprover/elan) 安装 Lean。工程锁定 Lean 4.24.0 和 Mathlib v4.24.0。首次运行需要下载依赖和缓存。

Linux 或 macOS 可在项目根目录运行以下命令。

```sh
sh scripts/check.sh
```

Windows PowerShell 可在项目根目录运行以下命令。

```powershell
./scripts/check.ps1
```

本地依赖已齐备时，可传 `--offline` 或 `-Offline` 跳过 Mathlib 缓存下载。脚本构建两个库，核对锁文件，并检查 Lean 内核记录的公理依赖。单独运行 `lake build` 只构建默认库。

```lean
import WithExternal

#check RDS.WithExternal.theorem_1_1
#check RDS.WithExternal.theorem_1_2
#print axioms RDS.WithExternal.paper
#print axioms RDS.paper
```

## 复核

- [各节命题、定义与证明路线](docs/PAPER_COVERAGE.md)
- [外部结论、适用条件与文献](docs/ASSUMPTIONS.md)
- [重建与审计记录](docs/FORMALIZATION_STATUS.md)
- [核心审计](Audit.lean) 和 [外部输入审计](AuditExternal.lean)
- [贡献与发布](CONTRIBUTING.md)

## English summary

This Lean 4 project covers the eight numbered results of the paper. The default library exposes the hypotheses as arguments. The optional `WithExternal` library trusts twelve translations of external mathematics, including the strong Bombieri–Lang input. The code checks the deductions from those translations. Some interfaces group multiple classical results, and their identification with the original statements is documented mathematically. The upstream OpenAI build is separate. Run `sh scripts/check.sh` or `./scripts/check.ps1` to build and audit both libraries.

## 署名

原论文 © 2026 Yutong Zhang and Yaoran Yang，采用 [CC BY 4.0](LICENSE)。本项目增加了独立的 Lean 形式化、不同的证明路线、验证脚本和说明文档。原论文作者的署名只说明原作来源。
