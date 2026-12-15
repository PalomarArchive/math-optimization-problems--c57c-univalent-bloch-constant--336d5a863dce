module

public import UnivalentBloch.MainProof

@[expose] public section

namespace C57c

theorem c57c_univalent_bloch_lower_bound :
    (1531 : ℝ) / 2500 ≤ univalentBlochConst ∧
    Real.sqrt (3 / 8) < univalentBlochConst ∧
    ∀ (F : ℂ → ℂ), DifferentiableOn ℂ F (Metric.ball 0 1) →
      Set.InjOn F (Metric.ball 0 1) → deriv F 0 = 1 →
      ∀ R : ℝ, R < (1531 : ℝ) / 2500 → HasSchlichtDisk F R :=
  c57c_univalent_bloch_lower_bound_proof

end C57c
