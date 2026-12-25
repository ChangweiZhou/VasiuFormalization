# Vasiu 形式化：从现在到 Target M 的分步路线图

日期：2026-12-25。对象：`ChangweiZhou/VasiuFormalization`，main `6d0f70cc`（Lean 4.37.0-rc1，Mathlib `6b934b0`，Stacks `0fda2261`）。
这是研究和规划，没有改动任何仓库。

**证据等级。** 除第 1 步的仿射核心已在本机编译通过外，本文对外部结果的判断都是**打开源码读过、没有编译**：本次会话的网络设置拒绝了 Mathlib 缓存服务器 `cache.mathlib.org`，所以没有对外部项目跑过 `#print axioms`。对计划最依赖的几条，我另外扫过它们的全部 import 闭包，文本里没有 `sorry`、`axiom` 或 `megatheorem`（下面记作“闭包已扫”）。“没有人做过”的意思是：在 31 个仓库的声明名和文档里按多个名字搜过都没有，不等于绝对不存在。

工作量用 S（几周）、M（1–3 人月）、L（3–9 人月）、XL（9 人月以上）粗估，沿用 12 月 15 日估算的口径，把握不大。

---

## 1. 结论

1. **M1 比仓库文档写的近。** 文档把 Néron 模型列为 M1 的最长一段。但仓库里已经有一条没人用过的 DVR 延拓定理，加上已移植的 Hartogs 引理，看来足以证掉 M1 剩下两个输入中的一个（`ModularLevelwiseExtension`），不需要 Néron 模型，也不需要 purity。状态见 §3 第 1 步。
2. **M1 剩下的主要工作是 GL2 典范模型**：level 3 模空间的泛性质、复点、Hecke 作用、CM 点的互反律。泛性质 TauCeti 已经证了，类域论 TauCeti 也有，带 level 的 CM 主定理要自己证。
3. **复用价值最高的新来源是 TauCeti，不是 formal-papers。** FLT 项目对 M1 之后更有用（Siegel 型精细模空间、Raynaud 唯一性）。Stacks 已经有分支轨迹的 purity，今天就能 import。
4. **Target M 的核心没有人做过**：Grothendieck–Messing、一般的 Serre–Tate、阿贝尔概形的 purity 定理、带张量的整比较、Shimura 簇的典范模型、整的好嵌入。这些必须自己证，或者和 TauCetiRoadmap 分工（它计划做同一件事，基本还没开始）。

---

## 2. 现在缺什么

M1 的终点是 `RequestProject/Vasiu/ModularFullPrimeToPICM.lean` 里的 `modular_targetMSpine_sourceFaithful`，还有两组输入没有证：

| 输入 | 内容 | 本路线图里的步骤 |
|---|---|---|
| `ModularLevelwiseExtension p hp hp5 T`（第 130 行） | 每一层上，测试概形的一般纤维点能延拓 | 第 1 步 |
| `V`、`genericIso`、`genericIso_over`、`genericAction`、`genericIso_equivariant` | 一般纤维就是真正的 Shimura 簇，而且与 Hecke 作用相容 | 第 2–4 步 |

更后面的缺口：

- `ShimuraDatumBoundary` 里 `IsShimuraPair` 等字段是调用者给的 `Prop`，`genericShimuraVariety` 也是调用者给的函数。要换成真正的定义（第 3 步）。
- 覆盖表里 54 个没有对应的论文结果，43 个完全没有表示。EEP、p-healthy、strongly smooth、special quadruple、very good embedding 都没有定义。
- Va3 6.2.3 和 3.2.3 的陈述与原文有偏差，3.4.1 是条件性的，3.2.17 和 6.1.2* 是假设。
- `Conditional/GSTProEtaleAndDnHApplication` 只是骨架。

---

## 3. 分步计划

依赖关系：`0 → 1 → M1`，`0 → 2 → 3 → 4 → M1`；`M1 → 5 → 6`；`6 → 7、8、9 → 11`；`6 → 10 → M2-DH`；`10、11 → 12 → Target M`。
第 1 步和第 2–4 步可以并行；第 7、8、9 步可以并行。

### 第 0 步　对齐版本，接上 TauCeti（S）

- **目标**：Lean 4.37.0、Mathlib `b19a33db`、Stacks `d759079e`、TauCeti tag `v4.37.0`（`8da081f3`）同时可用。这几个项目（以及 formal-papers 的 PaperLib）已经共用同一组版本，仓库只差从 rc1 升到正式版。
- **复用**：TauCeti 像 Stacks 一样只经过一个文件进来，例如 `RequestProject/Bridge/TauCeti.lean`。
- **自己做**：修小版本差异；把 `MATHLIB_GAPS`、`docs/STACKS_DEPENDENCY.md`、`docs/VASIU_FULL_FORMALIZATION_ROADMAP.md` 里过时的条目改掉。
- **完成标准**：全量构建通过；桥文件里每条定理 `#print axioms` 只有标准三条；没有第二个文件直接 import TauCeti。
- **风险**：TauCeti 有 8 万多个文件，但只会编译用到的闭包（下面用到的每条约 1,300–2,350 个模块，多数是 Mathlib）。

### 第 1 步　证掉 `ModularLevelwiseExtension`（S）

- **目标**：对测试类 T = smooth 类和 healthy regular 类证明 `ModularLevelwiseExtension p hp hp5 T`。
- **论证**：
  1. 整模型在 Z_(p) 上是仿射的，设为 Spec B。
  2. 测试概形是正规、平坦、局部 noetherian 的。取仿射片 Spec A，它的每个高度 1 局部环要么在一般纤维里，要么是 DVR。
  3. 在每个这样的 DVR 上，B → Frac A 能延拓。这就是仓库里已证的 `awayOriginalFull_existsUnique_DVR_extension`（`Vasiu/AwayOriginalFullDVRPointExtension.lean`，p ≥ 5，任意 DVR）。
  4. A 等于它所有高度 1 局部化的交，所以 B → Frac A 落在 A 里。再用唯一性粘合。
- **复用**：上面那条定理；已从 FLT 移植的 `External/FLT/WeilExtension/` 里的 Hartogs 引理。
- **自己做**：把仿射核心搬到概形上并粘合；每个有限层上，存在性由投影得到，唯一性由分离性和平坦性得到；测试概形的正规性（光滑推出正则、正则推出正规）从 Stacks 取，同时填上 `SmoothRegularityTheorem`。
- **为什么仓库里的反例不矛盾**：`StandardModularLevelThreeNoExtensionProperty` 说单个有限层没有延拓性质。这里的输入是**整个极限层**的一般纤维点，所以每个高度 1 处都有好约化。
- **限制**：对任意谓词 T 这条不成立，必须保留正规性。`FaltingsHealthyTheorem` 只在证明“光滑概形属于 healthy 类”时才用到。如果 M1 先用 smooth 类，就完全不需要它。
- **完成标准**：`ModularLevelwiseExtension` 对 smooth 类成为无假设的定理，公理标准，并被 M1 终点实际调用。
- **状态（2026-12-25）**：**smooth 类已完成**。`modularLevelwiseExtension_smooth`（`Vasiu/ModularLevelwiseExtensionSmooth.lean`）没有任何假设，公理标准，终点 `modular_targetMSpine_sourceFaithful_smooth` 已经调用它。更一般的 `modularLevelwiseExtension_of_normal` 对局部 noetherian、平坦、正规的测试概形成立。healthy regular 类的推论在 `ModularLevelwiseExtensionHealthyRegular.lean`。

### 第 2 步　level 3 模空间的泛性质（S–M）

- **目标**：仓库里固定的 level 3 概形，对**任意**基上的椭圆曲线加满 level 3 结构，具有精细模空间的泛性质；然后推广到 Γ(N) 塔（3 | N 的情形先做，再用 N 与 p 互素的共尾性）。
- **复用**：TauCeti `ModuliProblem.gammaNaiveThreeRepresentableBy` 和 `existsUnique_hom_universalLevelThree`；Γ(N) 相对可表且在 1/N 上有限 étale；`gammaOneRepresentableBy`（N ≥ 4）。
- **自己做**：证明 TauCeti 的万有曲线环与仓库的 `originalCoefficient` 环同构，并且两边的椭圆曲线、level 结构、Weil 配对约定一致。
- **可以停掉**：仓库自己证“任意族的泛性质”的工作（旧路线图 §5 的第一项）。
- **完成标准**：一条同构定理，两边的万有族在同构下对应；塔的转移映射相容。
- **状态（2026-12-25）**：环同构、曲线的缩放和乘积分解已证（`Bridge/TauCetiLevelThree.lean`、`Bridge/TauCetiLevelThreeProduct.lean`）。任意基上的泛性质 `existsUnique_levelThree` 已写好，等 4.37.0 构建后编译。塔还没做。

### 第 3 步　真正的 Shimura datum 和典范模型定义（M）

- **目标**：用真定义代替 `ShimuraDatumBoundary` 的 `Prop` 字段；定义 `IsCanonicalModel`（在反射域上的概形塔、连续 Hecke 作用、复点同构、每个 special pair 上的互反律）；证明它的唯一性。
- **复用**：TauCeti `Shimura.PureDatum`（SV1–SV3 是真条件）、`SpecialPair`、torus datum；`PureDatum.gl2` 和 `ReflexField` 目录只在 TauCeti HEAD（Lean 4.38-rc2），等下一个对齐的 tag，或先移植这几个文件。仓库的 `Audit/CanonicalModelContractRegression.lean` 里已有互反律的合同，可以沿用。
- **自己做**：`IsCanonicalModel` 的定义和唯一性（Deligne：special points 稠密，加互反律）。TauCetiRoadmap 计划做典范模型，但还没开始。
- **完成标准**：旧审计里的 14 个边界字段，与 GL2 有关的都变成定义或定理；加一个反例回归测试，证明平凡数据不满足新定义。
- **状态（2026-12-25）**：GL2 的定义已写好：`CanonicalShimuraModel.IsCanonicalModel`（`Vasiu/ModularCanonicalModel.lean`），互反律用 TauCeti 的 Artin 映射（几何正规化），对所有 CM 点提出要求；`exists_modularCMPoint` 证明每个 special point 都是 CM 点。唯一性和一般 (G, X) 的版本还没做。

### 第 4 步　GL2 的典范模型 → **M1 完成**（L）

- **目标**：填上 `V`、`genericIso`、`genericIso_over`、`genericAction`、`genericIso_equivariant`。
- **依次证**：
  1. 模空间的复点 = `GL2(Q)\(H± × GL2(A_f))/K`。仓库里的复一致化和 double coset 大多已有，要接到第 2 步的真模空间上。
  2. 概形层面的 Hecke 作用，与复点上的右平移一致。仓库的 `ModularCurveHeckeCorrespondence` 只有点层面。
  3. **带 level 的 CM 主定理**：CM 椭圆曲线的挠点在 Artin 映射下怎么变。这是本步最难的一段。
  4. 由 3 得到每个 special pair 的互反律，套第 3 步的唯一性。
- **复用**：TauCeti 的类域论（298 个文件；`ideleClassArtinMap_surjective`、`finiteIdeleArtinMap`、ring class field）；formal-papers PaperLib 的 `complexMultiplication_ringClassField_parametric`（CM 第一主定理加 Shimura 互反律，但只到 ring class field 的 j 不变量，没有挠点；闭包已扫）。PaperLib 不宜作依赖，先只参考或移植这一段。
- **没有人做过**：adèle 形式、带 level 的 CM 主定理。
- **状态（2026-12-25）**：仓库里已有的结果足够填满终点的全部输入：`modular_targetMSpine_independentGeneric` 没有任何假设，V 取独立构造的有理模塔 `awayIndependentRationalLimitScheme p`，Hecke 作用等变。还没证的是 V 就是典范模型：各层复点的双射（现在只有 level 3）、全纯性、CM 点的互反律。
- **可以停掉**：`External/FLT/Artin`（72 个文件，1.16 万行，329 个 donor 模块只移植了 69 个），换成 TauCeti 的类域论。
- **完成标准**：`modular_targetMSpine_sourceFaithful` 有一个没有假设参数的实例（p ≥ 5，测试类 T 明确写出），全量构建通过，公理标准。

### 第 5 步　把转移定理改成忠于原文（M）

- **目标**：旧路线图 §3 的六项：替换 `sourceComponent_smooth`；去掉多余的 T 子句；去掉 `hcompact`；把有限商和正规化等同起来；实例化 `SourceFaithfulFiniteLevelTransferData`；接到终点。同时按原文改正 Va3 3.2.3 和 6.2.3 的陈述，并从 Shimura 数据推出 Va3 2.4 的正则性。
- **复用**：Stacks 的正规化、有限商、平坦下降；TauCeti `contractedProductScheme`（可替换仓库 `ContractedProductSplit` 等的一部分）。
- **完成标准**：`CorrectedPreabelianTransferData` 的字段都不再直接包含结论；Va3 6.2.3 的 Lean 陈述逐条对照原文。

### 第 6 步　Va3 第 2–3 章的定义和形式部分（M–L）

- **目标**：定义 EP、EEP、p-healthy、strongly smooth、integral canonical model 的一般版本，并证 3.2.1–3.2.12、3.2.15、3.3.2、3.4.1、3.4.5.1。
- **复用**：Stacks 的分支轨迹 purity `hasPurity_of_isRegularLocalRing`（0BMA/0BMB）和有限 étale 覆盖延拓 `essSurj_finiteEtaleBaseChange_of_hasPurity`（0EY7），在仓库现在的 pin 里就有（闭包已扫）；`GroupScheme.exists_section_extending_of_regular`；`smooth_iff_isRegular_over_perfectField`。
- **自己做**：论文本身的内容，没有外部来源。Va3 3.2.15 的开浸入子句目前是假设，要在这里证掉。
- **完成标准**：覆盖表里第 2–3 章不再有“无表示”；除第 7 步外没有假设字段。

### 第 7 步　阿贝尔概形的 purity（Va3 3.2.17，e = 1）（L–XL）

- **目标**：v 非分歧、p ≥ 3 时，正则形式光滑概形上，余维 2 以外的阿贝尔概形能延拓。Target M 只需要 e = 1，不必证 e < p − 1 的一般情形。
- **两条路线（要你选，见 §6）**：
  - **A. Faltings / Raynaud 路线**：先延拓 `A[p^n]`（用 Raynaud 唯一性加 purity），再从 p-divisible 群回到阿贝尔概形。复用 FLT 的 `HopfAlgebra.Raynaud.hopfOrder_eq_of_le_of_hasFVectDevissage`（p 是一致化子、p ≠ 2 时，有限平坦 Hopf order 唯一，正好是 e = 1）、`AbelianSchemePropertyBundle.existsUnique_extension_hom_of_genericFibre`、Stacks 0EY7。缺：Faltings–Chai 的环面紧化，以及第 9 步的形变理论。
  - **B. Vasiu–Zink 路线**：仓库现在这条 Witt/Breuil/window 线（约 714 个文件）。剩六关：Cohen/Witt 表示，window 分类，fppf 正合与 p-divisible 组装，一般 isogeny 定理，全 O 线性 Hom，独立的 Shimura 来源。复用 TauCeti 的 display 代数（只有代数，没有和 p-divisible 群比较）和它的 `mulBy` 定理（`[n]` 在 n 可逆处有限平坦满；椭圆曲线对所有 n ≠ 0）。
- **没有人做过**：两条路线的主定理都没有。
- **完成标准**：`FaltingsHealthyTheorem`（e = 1）成为定理，第 1 步的 healthy 类随之没有假设。

### 第 8 步　Siegel 整典范模型（g > 1，Va3 3.2.9）（L–XL）

- **目标**：Siegel 模空间在 Z_(p) 上光滑，并有延拓性质。
- **复用**：FLT 的 `FramedPolarisedAbelianScheme.exists_isFineModuli_quasiProjective` 和 `PolarisedAbelianScheme.Satisfying.exists_isFineModuli_thetaTypeLocally_quasiProjective`：任意 g、level n（n ≥ 3，n 可逆）的极化阿贝尔概形有拟射影精细模空间。这是 FLT 项目里对 Target M 最值钱的一条，千万不要重证。闭包约 3,138 个模块，Lean 4.33.1，要移植。FLT 里还有阿贝尔概形同态的提升障碍类。
- **自己做**：光滑性（第 9 步的形变理论）；DVR 上的延拓，也就是维数 > 1 的 Néron–Ogg–Shafarevich。后者需要 Néron 模型的一般存在性，两者都没有人做过。仓库已有 smoothening 和有限光滑模型族（10 月的工作），离存在性只差群律粘合和映射性质，这部分工作在这里才用得上。
- **完成标准**：Siegel 塔满足第 6 步的 integral canonical model 定义。

### 第 9 步　形变理论：Grothendieck–Messing、Serre–Tate（L–XL）

- **目标**：PD 加厚上，提升阿贝尔概形 = 提升 p-divisible 群 = 提升 Hodge 滤过。
- **复用**：Stacks 的晶体 site、晶体、PD envelope、晶体–de Rham 比较（仓库里已可用）；仓库 `Crystalline/` 里的万有向量扩张；FLT 的 p-divisible 群和 Dieudonné 模（只在 Z_p 等基上）；TauCeti 的 Barsotti–Tate 群定义。`daddeziomath/affine-crystalline` 可作参考。
- **没有人做过**：Grothendieck–Messing，一般的 Serre–Tate。FLT 的 Serre–Tate 只对四元数乘法的 fake elliptic curve。
- **完成标准**：两条等价，加上推论“极化阿贝尔概形的形变形式光滑”。

### 第 10 步　M2-DH：D_n^H，n ≥ 4（L–XL）

- **目标**：给出一个真正的非 GL2 应用，即 Va3 6.1.2* 在 D_n^H 上成立。
- **省力之处**：Va3 6.8.1 说明，只要在特殊纤维每个连通分支上面找到 N 的**一个** V0 点就够了，不需要稠密性。
- **两条路线（要你选）**：
  - **A. PEL 路线**：Va3 6.8.6 给出 PEL 型嵌入，整模型用第 8 步的模空间加内射自同态，避开第 11 步的四次张量。openai/math 有“精细 PEL 模型”的框架，但已证的实例只有 rank 3。
  - **B. GST 8.2.4 的一般路线**：用 GST 1.6.1（Sh-ordinary 稠密）和 1.6.3(a)（典范提升有 CM）。覆盖面大（中心阶为 2 的幂的 A、B、C、D 型），但这两条本身没有人做过，且依赖第 11 步。
- **复用**：Stacks purity；TauCeti 类域论。
- **完成标准**：`GSTProEtaleAndDnHApplication` 从骨架变成无假设实例。

### 第 11 步　Va3 第 4–5 章：Hodge 型（XL，全程最大的一块）

- **目标**：Va3 5.1：Hodge 型、满足条件 (*)、p ≥ 5 时，Siegel 模型里闭包的正规化是光滑的整典范模型。
- **依次证**：整比较（Fa3 定理 7 和推论 9，带次数 ≤ 2(p−2) 的 Hodge 张量）；定理 10 的形变；5.2 的环 R̃e；5.3 的好提升；4.3 的 well-positioned 张量；5.2.16 的 Principle B。
- **路线（已定，2026-12-25）**：照 Vasiu 原文的证明，用 Faltings 的环 R̃e。
- **复用**：
  - openai/math 的 `GeometricComparison.Public.comparison_and_weak_admissibility_on_hecke_summands`：数域上、在 Z_q 上有好约化的阿贝尔簇，H¹ 的晶体–de Rham–Betti **有理**比较、Frobenius 和弱容许性，签名里没有假设参数，闭包已扫。它不是整的，不带张量，也不含 étale 侧，只能当地基或参考。同目录的 `CrystallineComparisonInput`、`GoodReductionInput`、`CharpolyInput` 是假设接口，**不要当成已证结果**。
  - Hodge 群：openai/math `mumfordTateGroup` 和 TauCeti 的 Mumford–Tate Hopf ideal。`cadamcat/mumford-tate-lean` 证了阿贝尔簇的 Mumford–Tate 猜想，构建要 192 GB 内存。
  - TauCeti `IsHyperspecialSubgroup` 及 GL_n 的实例。
- **没有人做过**：带张量的整比较；Deligne“Hodge 循环是绝对 Hodge 循环”；一般约化群概形的延拓（SGA3）。
- **完成标准**：5.1 对具体的 Hodge 型数据给出无假设实例；5.7.1 的实用形式（三个四次张量）能直接调用。

### 第 12 步　Va3 第 6 章 → **Target M**（XL）

- **目标**：Va3 6.4.1（定理 2）：preabelian 型 Shimura 簇，p ≥ 5，有整典范模型。
- **按论文实际依赖的顺序**：6.4.2（通过 6.5、6.6 的整好嵌入）→ 6.1、6.2.1、6.2.3、6.2.2、6.2.4 → 6.4.1。先做 abelian 型，它不需要 6.1.2*；再用第 10 步补上 preabelian 剩下的 D^H。
- **复用**：第 5 步的转移定理；6.2.2 的 pro-étale 商用 Stacks purity。
- **自己做**：整好嵌入（Deligne 2.3.10 的整版本，按 Dynkin 型做），没有外部来源。
- **完成标准**：6.4.1 的 Lean 陈述逐字对照原文，没有额外假设，公理标准，由第 4、10 步的实例证明非空。

### 汇总

| 里程碑 | 步骤 | 12 月 15 日估算 | 现在的看法 |
|---|---|---|---|
| M1 | 0–4 | 6–12 人月 | 偏低端甚至更少，前提是第 1 步剩下的对接和粘合能写通、TauCeti 能接上 |
| M2-DH | +5、6、10（及 7–9 的一部分） | +6–12 人月 | 偏高端：需要的形变理论和 purity 没有现成的 |
| Target M | 全部 | 4–7 人年 | 不变，第 7–9 和 11 步占大头 |

---

## 4. 复用表

许可证除注明外都是 Apache-2.0。“import” = 版本对齐后直接依赖；“移植” = 改写进仓库；“参考” = 只看写法。

| 结果 | 项目 @commit | 声明（文件） | 版本 | 与 Vasiu 需要相比 | 用法 | 步骤 |
|---|---|---|---|---|---|---|
| naive Γ(3) 精细模 | TauCeti `8da081f3` | `ModuliProblem.gammaNaiveThreeRepresentableBy`、`existsUnique_hom_universalLevelThree`（`AlgebraicGeometry/ModularCurve/Rigidifier/LevelThree.lean`） | 4.37.0 | 任意基，足够 | import | 2 |
| Γ(N)、Γ₁(N) | 同上 | `gammaOneRepresentableBy`（`ModularCurve/Comparison.lean`）；naive Γ(N) 有限 étale | 4.37.0 | 足够 | import | 2 |
| 整体类域论 | 同上 | `ideleClassArtinMap_surjective`、`finiteIdeleArtinMap`（`NumberTheory/ClassFieldTheory`） | 4.37.0 | 足够 | import | 4、10 |
| Shimura datum | 同上 | `Shimura.PureDatum`、`SpecialPair`（`Geometry/Shimura/ShimuraData`） | 4.37.0；`gl2` 只在 HEAD | 定义足够；没有典范模型 | import / 移植 | 3 |
| `[n]` 有限平坦满 | 同上 | `AbelianScheme.isFinite_mulBy_left`、`flat_mulBy_left`；`EllipticCurveGeom.flat_mulBy_left` | 4.37.0 | 高维只到 n 可逆处；椭圆曲线对所有 n ≠ 0 | import | 7、8 |
| 椭圆曲线 NOS 双向 | 同上 | `hasGoodReduction_iff_forall_mem_inertiaSubgroup…`（`EllipticCurve/TateModule`） | 4.37.0 | 只有 g = 1；M1 已不需要 | 参考 | 8 |
| 概形层 contracted product | 同上 | `contractedProductScheme` | 4.37.0 | 足够 | import | 5 |
| hyperspecial | 同上 | `IsHyperspecialSubgroup`、`isHyperspecialSubgroup_generalLinear` | 4.37.0 | GL_n 和 torus | import | 6、11 |
| 分支轨迹 purity | Stacks `0fda2261` | `AlgebraicGeometry.hasPurity_of_isRegularLocalRing`；`essSurj_finiteEtaleBaseChange_of_hasPurity` | 现有 pin | 足够 | import（现在就行） | 6、7、10、12 |
| 群概形截面延拓 | 同上 | `GroupScheme.exists_section_extending_of_regular` | 现有 pin | 足够 | import | 6 |
| 光滑 ⇔ 正则 | 同上 | `smooth_iff_isRegular_over_perfectField` 等 | 现有 pin | 足够 | import | 1、6 |
| 晶体 site 与比较 | 同上 | `StacksFrontier/AlgebraicGeometry/Crystalline` | 现有 pin | 没有带 Frobenius 的 p-adic 整结构 | import | 9、11 |
| Siegel 型精细模空间 | FLT `6e837e75` | `FramedPolarisedAbelianScheme.exists_isFineModuli_quasiProjective` 等 | 4.33.1 | 任意 g、N、n（n 可逆）；没有光滑性 | 移植 | 8、10 |
| Raynaud 唯一性 | 同上 | `HopfAlgebra.Raynaud.hopfOrder_eq_of_le_of_hasFVectDevissage` | 4.33.1 | e = 1、p ≠ 2，足够 | 移植 | 7A |
| 同态从一般纤维延拓 | 同上 | `GoodReductionJacobian.AbelianSchemePropertyBundle.existsUnique_extension_hom_of_genericFibre` | 4.33.1 | DVR 上，足够 | 移植 | 7、8 |
| p-divisible 群 | 同上 | `PDivisibleGroup.exists_isCartierDual`、`eq_of_hasDimension_of_linearEquiv_tateModule_of_ringOfIntegers` | 4.33.1 | 基是 p-adic 整数环 | 移植 | 7、9 |
| ring class field 的 CM 互反律 | formal-papers `da9b15ab` | `TauCeti.BinaryQuadraticForm.complexMultiplication_ringClassField_parametric`（`PaperLib/NumberTheory/ClassFieldHecke/ShimuraReciprocity.lean`） | 4.37.0 | 只有 j 不变量，没有挠点 | 参考 / 移植 | 4 |
| H¹ 有理晶体比较 | openai/math `25d68c07` | `GeometricComparison.Public.comparison_and_weak_admissibility_on_hecke_summands` | 4.34.1 | 有理、H¹、Z_q；不是整的 | 参考 / 移植 | 11 |

---

## 5. 相关外部项目

**直接有用**

- [anthropics/fermats-last-theorem](https://github.com/anthropics/fermats-last-theorem)：就是仓库文档里说的 “FLT donor”，也就是你说的 Anthropic FLT 项目，不是帝国理工的那个。没有 `sorry` 和自定义公理。没有 purity、一般 Néron 存在性、晶体上同调。
- [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks)：已在用。没有 Hilbert 概形、Dieudonné 理论、Shimura 簇。
- [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti)：除 FLT 和 Stacks 外**最相关**。模曲线、阿贝尔概形、类域论、Shimura datum、display 代数。
- [TauCetiProject/TauCetiRoadmap](https://github.com/TauCetiProject/TauCetiRoadmap)：TauCeti 的计划书。它要做 Shimura 簇典范模型、PEL 模空间、Néron 模型、abelian 型整模型，和我们的第 3、7–12 步重合，大多还没开始。
- [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers)：主仓库是共享库 PaperLib（4.3 万个文件），各篇论文在按年份分的 `formal-papers-<年份>` 仓库里。**没有** Vasiu、Kisin 或整模型的论文；与我们有关的只有 CM 互反律那一段。注意它用 “megatheorem” 标记当公理用的结果（约 294 个文件提到），README 也提醒会有错误，所以每条都要查公理。
- [openai/math](https://github.com/openai/math)：p-adic Hodge、晶体上同调、PEL 模空间、Mumford–Tate 群。已证定理和假设接口混在一起，要逐条分辨。

**可参考**

- [cadamcat/mumford-tate-lean](https://github.com/cadamcat/mumford-tate-lean)：阿贝尔簇的 Mumford–Tate 猜想，构建要 192 GB 内存。
- [facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean)：Néron 模型、p-divisible 群、约化群概形的定义和唯一性；没有存在性定理，`WantedExt` 只有陈述。
- [Qunsheng-Zhang/lean-modular-curves](https://github.com/Qunsheng-Zhang/lean-modular-curves)：从 Anthropic FLT 抽出的模曲线部分，闭包小（1,430 个文件），移植时可能比原仓库方便。
- [daddeziomath/affine-crystalline](https://github.com/daddeziomath/affine-crystalline)：仿射情形晶体 = de Rham。
- [mccorvie/arithmetic-deformations-masullo](https://github.com/mccorvie/arithmetic-deformations-masullo)：版本和仓库完全相同，但证明没做完，也没有许可证文件，只能看。
- [RoaminS/sga3-group-scheme-exponent-lean4](https://github.com/RoaminS/sga3-group-scheme-exponent-lean4)：SGA3 的一小块。
- 类域论的其他实现：[n-yamaguchi-0729/ClassFieldTheory](https://github.com/n-yamaguchi-0729/ClassFieldTheory)、[mathlib-initiative/global-class-field-theory](https://github.com/mathlib-initiative/global-class-field-theory)、[mathlib-initiative/local-class-field-theory](https://github.com/mathlib-initiative/local-class-field-theory)。有 TauCeti 就不需要。

**查过，用不上**

- [ImperialCollegeLondon/FLT](https://github.com/ImperialCollegeLondon/FLT)：270 个文件里 20 个有 `sorry`，没有我们要的结果。
- [AxiomMath/Mordell](https://github.com/AxiomMath/Mordell)：走 Bombieri–Vojta 路线，没有 p-divisible 群。
- [cadamcat/tate-shafarevich-finiteness-lean4](https://github.com/cadamcat/tate-shafarevich-finiteness-lean4)。

---

## 6. 要你决定的地方

第 5 项已定，其余五项还没定，都不挡第 0–3 步。我的建议写在前面。

1. **M1 的测试类**：建议先用 smooth 类，这样 M1 不带任何假设；healthy regular 类等第 7 步。代价是 M1 的陈述比论文的弱一点。
2. **TauCeti 怎么用**：建议作依赖，和 Stacks 一样只走一个桥文件。代价是多跟一个变化很快的项目。
3. **purity 走哪条路（第 7 步）**：建议 M1 之前暂停 window 线，到第 7 步再比较。M1 不需要它，而它是现在最大的一条支线。
4. **M2-DH 走 PEL 还是 GST（第 10 步）**：建议 PEL，因为绕开第 11 步。代价是只覆盖 D^H，不能推广。
5. **第 5 章的路线（第 11 步）**：**已定，照 Vasiu 原文走**（2026-12-25）。
6. **与 TauCetiRoadmap 的关系**：继续独立做，还是在第 7–9 步与它分工。联系对方要由你出面。

---

## 7. 仓库里可以去掉或停掉的重复

先接上替代品、改完所有调用者、全量构建通过，再删。

| 现有部分 | 规模 | 替代品 |
|---|---|---|
| `External/FLT/Artin` | 72 个文件，1.16 万行，未完成 | TauCeti 类域论 |
| `External/FLT/LevelThreeNormalForm` 和 marked level 3 泛性质的在建工作 | 6 个文件以上 | TauCeti Γ(3) |
| `SmoothRegular`、`HenselianEtale`、`WeilRestriction` 等 | 约 16 个文件 | Stacks / Mathlib |
| `External/FLT/WeilExtension` 的一部分 | 73 个文件，1.52 万行 | Stacks `exists_section_extending_of_regular`；Hartogs 引理第 1 步要用，先留 |
| `Crystalline/ContractedProductSplit` 等 | 少量 | TauCeti `contractedProductScheme` |
| `docs/HISTORICAL_CALLERS_EXCLUDED.md` 里的历史文件 | 68 个 | 不需要，第 5 步后可删 |

这些还没有逐个证明能替换，只是内容重合。M1 期间可以不再投入的支线：Néron 模型、曲线的 H¹ 和相对 Riemann–Roch、window 线。

---

## 8. 没能核实的

- 外部项目一条也没有在本机编译，也没有打印公理（缓存服务器被网络设置挡住；第 1 步的小测试是从源码编译 Mathlib 完成的）。真正依赖之前，第 0 步要对 §4 的每条补上 `#print axioms`。
- `formal-papers-2000s` 和 `formal-papers-2010s` 打不开，可能没有公开。按年份的论文仓库只查了文件名列表，没有逐个打开。
- openai/math 的有理比较：签名没有假设参数，import 闭包（11,350 个文件）的文本里没有 `sorry`、`axiom`、`native_decide`，但没有编译。
- “没有人做过”是按名字搜的结论；非公开的项目看不到。
- 工作量是粗估。
