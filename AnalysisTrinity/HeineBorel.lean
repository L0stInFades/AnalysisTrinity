/-
Copyright (c) 2024 AnalysisTrinity. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib
import AnalysisTrinity.BolzanoWeierstrass

/-!
# 有限覆盖定理 / Heine-Borel Theorem

实数完备性的第三座丰碑。

## 数学直觉

想象闭区间 `[a, b]` 上下着雨，每个点都有一把小伞（一个包含它的开区间）。
虽然有无穷多把伞，但有限覆盖定理说：
**一定可以只留下有限把伞，照样遮住整个区间。**

这就是"紧性"的力量——它将无穷的覆盖压缩为有限的覆盖。

    ╭──────╮  ╭────────╮╭──────╮╭──────────╮
    │      │  │        ││      ││          │
    ├──────┴──┴────┬───┴┴──────┴┴──────────┤
    a              │                        b
                   从无穷多把伞中选出有限把

## 三种等价表述

1. **开覆盖形式**：闭区间的任意开覆盖都有有限子覆盖
2. **序列紧性**：闭区间中的任意序列都有收敛子列（Bolzano-Weierstrass）
3. **闭集有限交性**：若闭区间中的一族闭集具有有限交性质，则全族交非空

## 证明的逻辑链条

```
聚点定理 (Bolzano-Weierstrass)
    │
    ↓
[a, b] 序列紧 (IsSeqCompact)
    │
    ↓  度量空间中序列紧 ⟺ 紧（Mathlib: IsSeqCompact.isCompact）
[a, b] 紧 (IsCompact)
    │
    ↓  紧集的定义（Mathlib: IsCompact.elim_finite_subcover）
任意开覆盖有有限子覆盖 ✓
```

## 推广：Heine-Borel 特征

在 ℝⁿ 中：**紧致 ⟺ 闭且有界**

这是拓扑学中最优美的等价关系之一。
-/

open Filter Set Topology

namespace AnalysisTrinity

/-! ### 核心定理：[a, b] 的紧性

从聚点定理出发，经过序列紧性，到达紧性。
这是三大定理逻辑链条的最后一环。 -/

/-- **有限覆盖定理 (Heine-Borel for [a, b])**：
闭区间 `[a, b]` 的任意开覆盖都有有限子覆盖。

即：若开集族 `{Uᵢ}` 覆盖了 `[a, b]`（即 `[a, b] ⊆ ⋃ᵢ Uᵢ`），
则可以从中选出有限个 `Uᵢ₁, ..., Uᵢₙ` 仍然覆盖 `[a, b]`。 -/
theorem heine_borel_Icc (a b : ℝ) {ι : Type*} (U : ι → Set ℝ)
    (hU_open : ∀ i, IsOpen (U i))
    (hU_cover : Icc a b ⊆ ⋃ i, U i) :
    ∃ t : Finset ι, Icc a b ⊆ ⋃ i ∈ t, U i :=
  -- [a, b] 紧 → 有限子覆盖（紧性的核心性质）
  isCompact_Icc.elim_finite_subcover U hU_open hU_cover

/-! ### 从 Bolzano-Weierstrass 推导紧性

展示三大定理之间的逻辑联系：
  聚点定理 → 序列紧 → 紧 → 有限覆盖

在度量空间中，序列紧和紧是等价的。
这个等价性依赖于度量空间一致结构的可数生成性。 -/

/-- [a, b] 的紧性可以从序列紧性推出。
在 ℝ（度量空间 = 一致空间 + 可数生成）中，
序列紧 → 紧。 -/
theorem isCompact_Icc_via_BolzanoWeierstrass (a b : ℝ) :
    IsCompact (Icc a b) :=
  (isSeqCompact_Icc a b).isCompact

/-- 从 BW 出发，重新推导有限覆盖定理。
这完成了逻辑链：聚点 → 序列紧 → 紧 → 有限覆盖 -/
theorem heine_borel_via_BW (a b : ℝ) {ι : Type*} (U : ι → Set ℝ)
    (hU_open : ∀ i, IsOpen (U i))
    (hU_cover : Icc a b ⊆ ⋃ i, U i) :
    ∃ t : Finset ι, Icc a b ⊆ ⋃ i ∈ t, U i :=
  (isCompact_Icc_via_BolzanoWeierstrass a b).elim_finite_subcover U hU_open hU_cover

/-! ### Heine-Borel 特征定理

这是实数分析中最深刻的等价关系之一：
在 ℝ 中，紧致 ⟺ 闭且有界。

右推左（闭 + 有界 → 紧）是难点，需要完备性。
左推右（紧 → 闭 + 有界）在一般拓扑空间中就成立。 -/

/-- **Heine-Borel 特征定理**：
ℝ 中子集紧致 ⟺ 闭且有界。

- （→）紧集在 Hausdorff 空间中是闭的；紧集在度量空间中是有界的。
- （←）闭有界集可嵌入某个 `[a, b]`，由 `[a, b]` 的紧性和闭子集的紧性得证。 -/
theorem heine_borel_characterization (s : Set ℝ) :
    IsCompact s ↔ IsClosed s ∧ Bornology.IsBounded s :=
  Metric.isCompact_iff_isClosed_bounded

/-! ### 有限覆盖定理的经典应用

有限覆盖定理是证明闭区间上连续函数性质的利器。 -/

/-- **一致连续性定理 (Heine-Cantor)**：
闭区间上的连续函数一致连续。
这是有限覆盖定理的经典应用。 -/
theorem uniformContinuousOn_of_continuousOn_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    UniformContinuousOn f (Icc a b) :=
  isCompact_Icc.uniformContinuousOn_of_continuous hf

/-- **有界性定理**：
闭区间上的连续函数有界。 -/
theorem bddAbove_of_continuousOn_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    BddAbove (f '' Icc a b) :=
  (isCompact_Icc.image_of_continuousOn hf).isBounded.bddAbove

/-- **最值定理 (Weierstrass Extreme Value Theorem)**：
闭区间上的连续函数取到最大值。 -/
theorem exists_max_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    ∃ c ∈ Icc a b, ∀ x ∈ Icc a b, f x ≤ f c :=
  isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hf

end AnalysisTrinity
