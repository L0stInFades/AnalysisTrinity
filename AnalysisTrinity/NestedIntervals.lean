/-
Copyright (c) 2024 AnalysisTrinity. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib

/-!
# 区间套定理 / Nested Intervals Theorem

实数完备性的第一座丰碑。

## 数学直觉

想象一列俄罗斯套娃式的闭区间：

    [a₁,────────────────────b₁]
       [a₂,──────────────b₂]
          [a₃,─────────b₃]
             [a₄,────b₄]
                [a₅,b₅]
                  · ← 唯一的公共点 x

左端点 `aₙ` 不断右移（单调递增），右端点 `bₙ` 不断左移（单调递减），
区间长度 `bₙ - aₙ → 0`。实数的完备性保证这些区间"夹住"唯一一个点。

## 证明的逻辑骨架

```
实数完备性 (上确界公理)
    │
    ↓
单调收敛定理：aₙ ↗ sup{aₙ},  bₙ ↘ inf{bₙ}
    │
    ↓
极限算术 + 唯一性：bₙ - aₙ → 0  ⟹  sup{aₙ} = inf{bₙ}
    │
    ↓
x = sup{aₙ} 是唯一的公共点
```

## 关键引理

- `tendsto_atTop_ciSup`：单调递增有界序列收敛于上确界
- `tendsto_atTop_ciInf`：单调递减有界序列收敛于下确界
- `tendsto_nhds_unique`：Hausdorff 空间中极限的唯一性
-/

open Filter Set Topology

namespace AnalysisTrinity

/-! ### 辅助引理：交叉不等式

这是区间套的核心结构性质：任意一个左端点都不超过任意一个右端点。
证明的关键技巧是对 `m` 和 `n` 的大小关系分类讨论。 -/

/-- 若 `a` 单调递增，`b` 单调递减，且对所有 `n` 有 `aₙ ≤ bₙ`，
则对任意 `m, n` 都有 `aₘ ≤ bₙ`。 -/
lemma cross_ineq {a b : ℕ → ℝ}
    (ha : Monotone a) (hb : Antitone b) (hab : ∀ n, a n ≤ b n) :
    ∀ m n, a m ≤ b n := by
  intro m n
  -- 分两种情况：m ≤ n 或 n < m
  by_cases h : m ≤ n
  · -- 情况一 m ≤ n：利用 a 的单调性和 aₙ ≤ bₙ
    -- a m ≤ a n ≤ b n
    exact (ha h).trans (hab n)
  · -- 情况二 m > n：利用 aₘ ≤ bₘ 和 b 的单调性
    -- a m ≤ b m ≤ b n
    push_neg at h
    exact (hab m).trans (hb h.le)

/-! ### 主定理 -/

/-- **区间套定理** (Nested Intervals Theorem)

设 `{[aₙ, bₙ]}` 是一列嵌套闭区间，其中 `aₙ` 单调递增、`bₙ` 单调递减，
且区间长度 `bₙ - aₙ → 0`。则存在唯一实数 `x`，使得对所有 `n` 都有
`aₙ ≤ x ≤ bₙ`。

**证明要点**：
1. 交叉不等式：∀ m n, aₘ ≤ bₙ
2. `{aₙ}` 单调递增有上界 → 收敛于 `⨆ n, aₙ`（单调收敛定理）
3. `{bₙ}` 单调递减有下界 → 收敛于 `⨅ n, bₙ`（单调收敛定理）
4. 由 `bₙ - aₙ → 0` 和极限唯一性推出 `⨆ aₙ = ⨅ bₙ`
5. 这个公共极限就是唯一的交点 -/
theorem nested_intervals (a b : ℕ → ℝ)
    (ha_mono : Monotone a) (hb_anti : Antitone b)
    (hab : ∀ n, a n ≤ b n)
    (hlen : Tendsto (fun n => b n - a n) atTop (nhds 0)) :
    ∃! x : ℝ, ∀ n, a n ≤ x ∧ x ≤ b n := by
  -- ─────────────── 第一幕：结构性质 ───────────────
  -- 交叉不等式：任意左端点 ≤ 任意右端点
  have cross := cross_ineq ha_mono hb_anti hab
  -- {aₙ} 有上界（被任意 bₙ 控制，特别是 b 0）
  have ha_bdd : BddAbove (range a) :=
    ⟨b 0, by rintro _ ⟨n, rfl⟩; exact cross n 0⟩
  -- {bₙ} 有下界（被任意 aₙ 控制，特别是 a 0）
  have hb_bdd : BddBelow (range b) :=
    ⟨a 0, by rintro _ ⟨n, rfl⟩; exact cross 0 n⟩
  -- ─────────────── 第二幕：单调收敛 ───────────────
  -- 单调递增 + 有上界 ⟹ aₙ → ⨆ aₙ
  have ha_lim := tendsto_atTop_ciSup ha_mono ha_bdd
  -- 单调递减 + 有下界 ⟹ bₙ → ⨅ bₙ
  have hb_lim := tendsto_atTop_ciInf hb_anti hb_bdd
  -- ─────────────── 第三幕：确定公共极限 ───────────────
  -- bₙ - aₙ → (⨅ bₙ) - (⨆ aₙ)，同时 bₙ - aₙ → 0
  -- 由极限唯一性：(⨅ bₙ) - (⨆ aₙ) = 0，即 ⨆ aₙ = ⨅ bₙ
  have heq : ⨆ n, a n = ⨅ n, b n := by
    have h_sub_lim := hb_lim.sub ha_lim
    have h_zero := tendsto_nhds_unique h_sub_lim hlen
    linarith
  -- ─────────────── 第四幕：构造唯一解 ───────────────
  refine ⟨⨆ n, a n, fun n => ⟨le_ciSup ha_bdd n, heq ▸ ciInf_le hb_bdd n⟩, ?_⟩
  -- 唯一性：若 y 也在每个区间中，则 y = ⨆ aₙ
  intro y hy
  apply le_antisymm
  · -- y ≤ ⨆ aₙ：因为 y ≤ 每个 bₙ，所以 y ≤ ⨅ bₙ = ⨆ aₙ
    rw [heq]
    exact le_ciInf fun n => (hy n).2
  · -- ⨆ aₙ ≤ y：因为每个 aₙ ≤ y，上确界 ≤ y
    exact ciSup_le fun n => (hy n).1

/-! ### 集合论形式

将区间套定理表述为闭区间族的交集恰含一个点。 -/

/-- 区间套定理（集合论版本）：
嵌套闭区间序列 `⋂ₙ [aₙ, bₙ]` 恰含一个点。 -/
theorem nested_intervals_iInter (a b : ℕ → ℝ)
    (ha_mono : Monotone a) (hb_anti : Antitone b)
    (hab : ∀ n, a n ≤ b n)
    (hlen : Tendsto (fun n => b n - a n) atTop (nhds 0)) :
    ∃! x : ℝ, x ∈ ⋂ n, Icc (a n) (b n) := by
  obtain ⟨x, hx, huniq⟩ := nested_intervals a b ha_mono hb_anti hab hlen
  exact ⟨x,
    mem_iInter.mpr fun n => mem_Icc.mpr (hx n),
    fun y hy => huniq y (fun n => mem_Icc.mp (mem_iInter.mp hy n))⟩

end AnalysisTrinity
