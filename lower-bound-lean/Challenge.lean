module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.ENNReal.Real

/-!
# Comparator Specification for the Univalent Bloch Constant (`57c`)

Formalization target for entry `57c` in `teorth/optimizationproblems` (univalent
Bloch constant `B_u`): prove `B_u ≥ 1531 / 2500 = 0.6124` (and `B_u > √(3 / 8)`),
yielding open disks of every radius `0 < R < 1531 / 2500` in `F(𝔻)` for every
holomorphic univalent `F` on `Metric.ball 0 1` with `deriv F 0 = 1`.
-/

@[expose] public section

namespace C57c

/-- A function `F : ℂ → ℂ` admits a schlicht (univalent) open disk of radius `R` inside `F(𝔻)`
if there exist a center `c : ℂ` and an open set `U ⊆ Metric.ball 0 1` on which `F` is injective
and whose image `F '' U` contains `Metric.ball c R`. -/
def HasSchlichtDisk (F : ℂ → ℂ) (R : ℝ) : Prop :=
  ∃ (c : ℂ) (U : Set ℂ), IsOpen U ∧ U ⊆ Metric.ball 0 1 ∧ Set.InjOn F U ∧
    Metric.ball c R ⊆ F '' U

/-- The Bloch radius `β(F) ∈ [0, ∞]` of `F : ℂ → ℂ` is the supremum of all radii `R` for which
`F(𝔻)` contains a schlicht open disk of radius `R`. -/
noncomputable def blochRadius (F : ℂ → ℂ) : ENNReal :=
  ⨆ (R : ℝ) (_ : HasSchlichtDisk F R), ENNReal.ofReal R

/-- The univalent Bloch constant
`B_u = inf { β(F) : F holomorphic and univalent on 𝔻, F'(0) = 1 }`. -/
noncomputable def univalentBlochConst : ℝ :=
  (⨅ (F : ℂ → ℂ) (_ : DifferentiableOn ℂ F (Metric.ball 0 1))
    (_ : Set.InjOn F (Metric.ball 0 1)) (_ : deriv F 0 = 1),
    blochRadius F).toReal

/-- Lower bound for `B_u` (`1531 / 2500` and `√(3 / 8)`) and schlicht-disk containment for
every smaller positive radius. Comparator placeholder; proved in `Solution.lean`. -/
theorem c57c_univalent_bloch_lower_bound :
    (1531 : ℝ) / 2500 ≤ univalentBlochConst ∧
    Real.sqrt (3 / 8) < univalentBlochConst ∧
    ∀ (F : ℂ → ℂ), DifferentiableOn ℂ F (Metric.ball 0 1) →
      Set.InjOn F (Metric.ball 0 1) → deriv F 0 = 1 →
      ∀ R : ℝ, R < (1531 : ℝ) / 2500 → HasSchlichtDisk F R := by
  sorry

end C57c
