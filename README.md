# Analysis Trinity

**实数完备性的三座丰碑 — Lean 4 形式化证明**

Formal verification of three fundamental theorems of real analysis in Lean 4, powered by [Mathlib](https://github.com/leanprover-community/mathlib4).

> *区间套定理 · 聚点定理 · 有限覆盖定理*
>
> *Nested Intervals · Bolzano-Weierstrass · Heine-Borel*

---

## Overview

These three theorems are equivalent characterizations of the **completeness of the real numbers** — the property that distinguishes ℝ from ℚ. Each reveals a different facet of the same deep truth:

| Theorem | Statement | Perspective |
|---------|-----------|-------------|
| **Nested Intervals** | Shrinking nested closed intervals meet in exactly one point | Sequences & Limits |
| **Bolzano-Weierstrass** | Every bounded sequence has a convergent subsequence | Accumulation & Convergence |
| **Heine-Borel** | Every open cover of `[a, b]` has a finite subcover | Compactness & Covering |

They form a logical cycle, each implying the next:

```
    Completeness of ℝ (Least Upper Bound)
                 │
                 ▼
      Monotone Convergence Theorem
                 │
     ┌───────────┴───────────┐
     ▼                       ▼
 ① Nested              Cauchy
   Intervals           Completeness
     │
     ▼
 ② Bolzano-Weierstrass
     │
     ▼
 ③ Heine-Borel
     │
     └──────── ▶ ① ───┘  (cycle)
```

## Proof Architecture

### ① Nested Intervals Theorem (`NestedIntervals.lean`)

The most detailed proof, built from first principles on ℝ:

1. **Cross Inequality** — `∀ m n, aₘ ≤ bₙ` (case split on `m ≤ n`)
2. **Monotone Convergence** — `aₙ → ⨆ aₙ`, `bₙ → ⨅ bₙ` via `tendsto_atTop_ciSup/ciInf`
3. **Limit Uniqueness** — `bₙ - aₙ → 0` forces `⨆ aₙ = ⨅ bₙ` via `tendsto_nhds_unique`
4. **Existence & Uniqueness** — `le_antisymm` + `ciSup_le` + `le_ciInf`

### ② Bolzano-Weierstrass Theorem (`BolzanoWeierstrass.lean`)

Two formulations:
- **Interval form**: bounded sequence in `[a, b]` has a convergent subsequence in `[a, b]`
- **General form**: sequence with bounded range has a convergent subsequence

Key path: `ProperSpace ℝ → IsCompact.isBounded → tendsto_subseq_of_bounded`

Also includes the **Infinite Pigeonhole Principle**, foundation of the classical bisection argument.

### ③ Heine-Borel Theorem (`HeineBorel.lean`)

The logical chain connecting all three:

```
Bolzano-Weierstrass → IsSeqCompact [a,b] → IsCompact [a,b] → finite subcover
```

Plus the full **Heine-Borel characterization** for ℝ:

> `IsCompact s ↔ IsClosed s ∧ IsBounded s`

And three classical applications:
- **Heine-Cantor**: continuous on `[a,b]` → uniformly continuous
- **Boundedness**: continuous on `[a,b]` → bounded
- **Extreme Value Theorem**: continuous on `[a,b]` → attains maximum

## Building

### Prerequisites

- [elan](https://github.com/leanprover/elan) (Lean version manager)

### Build

```bash
git clone https://github.com/L0stInFades/AnalysisTrinity.git
cd AnalysisTrinity
lake exe cache get    # download prebuilt Mathlib (~8000 files)
lake build            # verify all proofs
```

## Project Structure

```
AnalysisTrinity/
├── lakefile.toml                          # build configuration
├── lean-toolchain                         # Lean version
├── AnalysisTrinity.lean                   # root import
└── AnalysisTrinity/
    ├── NestedIntervals.lean               # 区间套定理
    ├── BolzanoWeierstrass.lean            # 聚点定理 (Bolzano-Weierstrass)
    └── HeineBorel.lean                    # 有限覆盖定理 (Heine-Borel)
```

## Mathlib Dependency

This project builds on [Mathlib4](https://github.com/leanprover-community/mathlib4), using:

- `Mathlib.Topology.Order.MonotoneConvergence` — monotone convergence in ordered spaces
- `Mathlib.Topology.MetricSpace.Sequences` — Bolzano-Weierstrass for proper metric spaces
- `Mathlib.Topology.Compactness.Compact` — compactness and finite subcovers
- `Mathlib.Topology.MetricSpace.Bounded` — Heine-Borel characterization
- `Mathlib.Order.ConditionallyCompleteLattice.Indexed` — `iSup`/`iInf` properties

## License

Apache 2.0
