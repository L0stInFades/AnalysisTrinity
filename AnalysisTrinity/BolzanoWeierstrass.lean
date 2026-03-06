/-
Copyright (c) 2024 AnalysisTrinity. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib

/-!
# 聚点定理 / Bolzano-Weierstrass Theorem

实数完备性的第二座丰碑。

## 数学直觉

想象在数轴上的有界区域内撒下无穷多个点。无论这些点如何分布，
总有某个位置附近"挤满"了无穷多个点——这就是聚点（极限点）。

等价地说：有界数列必有收敛子列。

    ·  · ··  · · ·· ···· · · ·  ··  ·
    ├──────────────┼──────────────┤
    a              ↑              b
              聚点（极限点）

## 证明的两条路径

### 路径一：从区间套定理出发（经典二分法）
```
有界序列 ⊂ [a₀, b₀]
    │
    ↓ 二分：至少一半含无穷多项
[a₁, b₁] ⊃ 无穷多项，长度 = (b₀-a₀)/2
    │
    ↓ 再分
[a₂, b₂] ⊃ 无穷多项，长度 = (b₀-a₀)/4
    │
    ↓ 区间套定理
唯一公共点 c = lim aₙ = lim bₙ
    │
    ↓ 从每个 [aₙ, bₙ] 中选一项
构造子列 → c
```

### 路径二：ProperSpace 上的紧性理论
```
ℝ 是 ProperSpace（闭球紧）
    │
    ↓ 有界集 ⊂ 闭球 ⊂ 紧集
有界集的闭包是紧的
    │
    ↓ 紧集是序列紧的（度量空间中）
有界序列有收敛子列 ✓
```
-/

open Filter Set Topology

namespace AnalysisTrinity

/-! ### 版本一：有界序列有收敛子列（区间形式）

利用 Mathlib 中 ℝ 作为 ProperSpace 的理论。
ProperSpace 意味着闭球是紧的，紧性蕴含序列紧性。 -/

/-- **聚点定理 (Bolzano-Weierstrass)**：
有界序列必有收敛子列。

设 `x : ℕ → ℝ` 是取值在 `[a, b]` 中的序列，则存在：
- 子列提取函数 `φ : ℕ → ℕ`（严格递增）
- 极限点 `c ∈ [a, b]`
使得 `x ∘ φ → c`。 -/
theorem bolzano_weierstrass_Icc (x : ℕ → ℝ) (a b : ℝ)
    (hx : ∀ n, x n ∈ Icc a b) :
    ∃ c ∈ Icc a b, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (x ∘ φ) atTop (nhds c) := by
  -- ℝ 是 ProperSpace（闭球紧），Icc a b 是有界集
  -- tendsto_subseq_of_bounded 给出 c ∈ closure(Icc a b) 和收敛子列
  obtain ⟨c, hc_cls, φ, hφ_mono, hφ_conv⟩ :=
    tendsto_subseq_of_bounded isCompact_Icc.isBounded hx
  -- closure(Icc a b) = Icc a b（闭集的闭包是自身）
  rw [isClosed_Icc.closure_eq] at hc_cls
  exact ⟨c, hc_cls, φ, hφ_mono, hφ_conv⟩

/-- **聚点定理（有界范围版本）**：
若序列 `x` 的值域有界（`IsBounded (range x)`），则存在收敛子列。 -/
theorem bolzano_weierstrass (x : ℕ → ℝ)
    (hbdd : Bornology.IsBounded (range x)) :
    ∃ c : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (x ∘ φ) atTop (nhds c) := by
  obtain ⟨c, _, φ, hφ, hconv⟩ :=
    tendsto_subseq_of_bounded hbdd (fun n => mem_range_self n)
  exact ⟨c, φ, hφ, hconv⟩

/-! ### 鸽巢原理：二分法的基础

经典的二分法构造依赖于这个简单但深刻的事实：
无穷集不能被两个有限集覆盖。 -/

/-- 鸽巢原理的无穷版本：若无穷集被分为两个子集，至少一个是无穷的。
这是二分法构造的基础。 -/
theorem infinite_pigeonhole {α : Type*} {S A B : Set α}
    (hS : S.Infinite) (hcover : S ⊆ A ∪ B) :
    A.Infinite ∨ B.Infinite := by
  by_contra h
  push_neg at h
  obtain ⟨hA, hB⟩ := h
  exact hS (hA.union hB |>.subset hcover)

/-! ### [a, b] 的序列紧性

序列紧性是连接聚点定理和有限覆盖定理的桥梁。
在度量空间中：序列紧 ⟺ 紧。 -/

/-- [a, b] 是序列紧的：由聚点定理直接得到。
这是连接聚点定理和有限覆盖定理的桥梁。 -/
theorem isSeqCompact_Icc (a b : ℝ) : IsSeqCompact (Icc a b) := by
  intro x hx
  obtain ⟨c, hc, φ, hφ_mono, hφ_conv⟩ := bolzano_weierstrass_Icc x a b hx
  exact ⟨c, hc, φ, hφ_mono, hφ_conv⟩

end AnalysisTrinity
