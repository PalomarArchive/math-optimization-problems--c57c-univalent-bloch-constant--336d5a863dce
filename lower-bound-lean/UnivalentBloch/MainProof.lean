module

public import UnivalentBloch.Cover

@[expose] public section

namespace C57c

theorem c57c_univalent_bloch_lower_bound_proof :
    (1531 : ℝ) / 2500 ≤ univalentBlochConst ∧
    Real.sqrt (3 / 8) < univalentBlochConst ∧
    ∀ (F : ℂ → ℂ), DifferentiableOn ℂ F (Metric.ball 0 1) →
      Set.InjOn F (Metric.ball 0 1) → deriv F 0 = 1 →
      ∀ R : ℝ, R < (1531 : ℝ) / 2500 → HasSchlichtDisk F R := by
  have hAll : ∀ (F : ℂ → ℂ), DifferentiableOn ℂ F (Metric.ball 0 1) →
      Set.InjOn F (Metric.ball 0 1) → deriv F 0 = 1 →
      ∀ R : ℝ, R < (1531 : ℝ) / 2500 → HasSchlichtDisk F R := by
    intro F hF hFinj hF0 R hR
    exact hasSchlichtDisk_of_univalentBlochClass (R := (1531 : ℝ) / 2500) (by norm_num)
      (fun _ hG => univalentBlochClass_hasSchlichtDisk_of_covers
        extCoverHolds aux5DCoverHolds slide6DCoverHolds hG)
      hF hFinj hF0 hR
  have hge : (1531 : ℝ) / 2500 ≤ univalentBlochConst :=
    univalentBlochConst_ge_of_forall_hasSchlichtDisk (by norm_num) hAll
  have hstrict : Real.sqrt (3 / 8) < (1531 : ℝ) / 2500 := by
    have hsq : Real.sqrt (3 / 8) ^ 2 = 3 / 8 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt (3 / 8) := Real.sqrt_nonneg (3 / 8)
    nlinarith
  exact ⟨hge, lt_of_lt_of_le hstrict hge, hAll⟩

end C57c
