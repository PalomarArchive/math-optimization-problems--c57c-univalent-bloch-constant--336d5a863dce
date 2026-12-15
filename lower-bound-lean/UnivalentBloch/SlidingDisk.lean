module

public import UnivalentBloch.JetSound


@[expose] public section

namespace C57c

open Complex Metric Set Filter Topology Real


lemma centerW26Real_global_bounds {s u v : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 3) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (ha : u ^ 2 + v ^ 2 ≤ (2 / 3 - s ^ 2 / 2) ^ 2) :
    ‖(⟨(centerW26Real s u v).1, (centerW26Real s u v).2⟩ : ℂ)‖ ≤ 25 / 108 := by
  have hqq0 : 0 ≤ u ^ 2 + v ^ 2 := by positivity
  have hqq_le : u ^ 2 + v ^ 2 ≤ 4 / 9 := by
    have : 2 / 3 - s ^ 2 / 2 ≤ 2 / 3 := by nlinarith
    have : 0 ≤ 2 / 3 - s ^ 2 / 2 := by nlinarith
    nlinarith
  have hu_le : u ≤ 2 / 3 := by nlinarith
  have hv_le : v ≤ 2 / 3 := by nlinarith
  unfold centerW26Real
  dsimp only
  set A0 := (2 / 5 : ℝ) - (u ^ 2 + v ^ 2) * (1 / 3) - s ^ 2 * (1 / 5)
  set B0 := (25 / 24 : ℝ) - (u ^ 2 + v ^ 2) * (3 / 2) - s ^ 2 * (1 / 4)
  have hs2_le : s ^ 2 ≤ 1 / 9 := by nlinarith
  have hA0_lo : 0 ≤ A0 := by dsimp only [A0]; nlinarith
  have hA0_hi : A0 ≤ 2 / 5 := by dsimp only [A0]; nlinarith [sq_nonneg s]
  have hB0_lo : 0 ≤ B0 := by dsimp only [B0]; nlinarith
  have hB0_hi : B0 ≤ 25 / 24 := by dsimp only [B0]; nlinarith [sq_nonneg s]
  have hA_le_B : A0 ^ 2 ≤ (25 / 24 : ℝ) ^ 2 := by nlinarith
  have hB_le : B0 ^ 2 ≤ (25 / 24 : ℝ) ^ 2 := by nlinarith
  have hsq : (s * A0 * u) ^ 2 + (-(s * B0 * v)) ^ 2 ≤ (25 / 108 : ℝ) ^ 2 := by
    have h1 : A0 ^ 2 * u ^ 2 + B0 ^ 2 * v ^ 2 ≤ (25 / 24 : ℝ) ^ 2 * (u ^ 2 + v ^ 2) := by
      have ha1 : A0 ^ 2 * u ^ 2 ≤ (25 / 24 : ℝ) ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right hA_le_B (sq_nonneg u)
      have hb1 : B0 ^ 2 * v ^ 2 ≤ (25 / 24 : ℝ) ^ 2 * v ^ 2 := mul_le_mul_of_nonneg_right hB_le (sq_nonneg v)
      linarith
    have h3 : (s * A0 * u) ^ 2 + (-(s * B0 * v)) ^ 2 = s ^ 2 * (A0 ^ 2 * u ^ 2 + B0 ^ 2 * v ^ 2) := by ring
    rw [h3]
    have h4a : A0 ^ 2 * u ^ 2 + B0 ^ 2 * v ^ 2 ≤ (25 / 24 : ℝ) ^ 2 * (4 / 9 : ℝ) := by
      have : (25 / 24 : ℝ) ^ 2 * (u ^ 2 + v ^ 2) ≤ (25 / 24 : ℝ) ^ 2 * (4 / 9 : ℝ) :=
        mul_le_mul_of_nonneg_left hqq_le (by norm_num)
      linarith
    have h4 : s ^ 2 * (A0 ^ 2 * u ^ 2 + B0 ^ 2 * v ^ 2) ≤ (1 / 9 : ℝ) * ((25 / 24 : ℝ) ^ 2 * (4 / 9 : ℝ)) :=
      mul_le_mul hs2_le h4a (by positivity) (by norm_num)
    linarith
  rw [Complex.norm_def, Complex.normSq_apply]
  have hsq' : (s * A0 * u) * (s * A0 * u) + (-(s * B0 * v)) * (-(s * B0 * v)) ≤ (25 / 108 : ℝ) ^ 2 := by
    nlinarith
  have := Real.sqrt_le_sqrt hsq'
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 25 / 108)] at this

lemma centerW26Real_corner_bounds {s u v : ℝ}
    (hs : (255 / 768 : ℝ) ≤ s ∧ s ≤ 1 / 3) (hu : 0 ≤ u ∧ u ≤ 1 / 24) (hv : 0 ≤ v ∧ v ≤ 1 / 24) :
    0 ≤ (centerW26Real s u v).1 ∧ (centerW26Real s u v).1 ≤ 3 / 500 ∧
    -(1 / 60 : ℝ) ≤ (centerW26Real s u v).2 ∧ (centerW26Real s u v).2 ≤ 0 ∧
    ‖(⟨(centerW26Real s u v).1, (centerW26Real s u v).2⟩ : ℂ)‖ + RConst + deltaConst < 16 / 25 := by
  unfold centerW26Real RConst deltaConst
  dsimp only
  have hqq_le : u ^ 2 + v ^ 2 ≤ 1 / 288 := by nlinarith [hu.1, hu.2, hv.1, hv.2]
  have hs2_le : s ^ 2 ≤ 1 / 9 := by nlinarith [hs.1, hs.2]
  set A0 := (2 / 5 : ℝ) - (u ^ 2 + v ^ 2) * (1 / 3) - s ^ 2 * (1 / 5)
  set B0 := (25 / 24 : ℝ) - (u ^ 2 + v ^ 2) * (3 / 2) - s ^ 2 * (1 / 4)
  have hA0_lo : 0 ≤ A0 := by dsimp only [A0]; nlinarith
  have hA0_hi : A0 ≤ 2 / 5 := by dsimp only [A0]; nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg s]
  have hB0_lo : 0 ≤ B0 := by dsimp only [B0]; nlinarith
  have hB0_hi : B0 ≤ 25 / 24 := by dsimp only [B0]; nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg s]
  have hcx0 : 0 ≤ s * A0 * u := mul_nonneg (mul_nonneg (by linarith [hs.1]) hA0_lo) hu.1
  have hcx1 : s * A0 * u ≤ 3 / 500 := by
    have h1 : s * A0 ≤ (1 / 3 : ℝ) * (2 / 5 : ℝ) := mul_le_mul hs.2 hA0_hi hA0_lo (by norm_num)
    have h2 : s * A0 * u ≤ ((1 / 3 : ℝ) * (2 / 5 : ℝ)) * (1 / 24 : ℝ) :=
      mul_le_mul h1 hu.2 hu.1 (by norm_num)
    linarith
  have hcy0 : -(s * B0 * v) ≤ 0 := neg_nonpos.mpr (mul_nonneg (mul_nonneg (by linarith [hs.1]) hB0_lo) hv.1)
  have hcy1 : -(1 / 60 : ℝ) ≤ -(s * B0 * v) := by
    have h1 : s * B0 ≤ (1 / 3 : ℝ) * (25 / 24 : ℝ) := mul_le_mul hs.2 hB0_hi hB0_lo (by norm_num)
    have h2 : s * B0 * v ≤ ((1 / 3 : ℝ) * (25 / 24 : ℝ)) * (1 / 24 : ℝ) :=
      mul_le_mul h1 hv.2 hv.1 (by norm_num)
    linarith
  refine ⟨hcx0, hcx1, hcy1, hcy0, ?_⟩
  have hnorm_le : ‖(⟨s * A0 * u, -(s * B0 * v)⟩ : ℂ)‖ ≤ 3 / 500 + 1 / 60 := by
    have hsq : (s * A0 * u) ^ 2 + (-(s * B0 * v)) ^ 2 ≤ (3 / 500 + 1 / 60 : ℝ) ^ 2 := by nlinarith
    rw [Complex.norm_def, Complex.normSq_apply]
    have := Real.sqrt_le_sqrt (show (s * A0 * u) * (s * A0 * u) + (-(s * B0 * v)) * (-(s * B0 * v)) ≤
      (3 / 500 + 1 / 60 : ℝ) ^ 2 by nlinarith)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 500 + 1 / 60)] at this
  linarith

lemma corner_p_hi_in_rho_range {s u v d τ : ℝ} {arcId : Nat}
    (hs : (255 / 768 : ℝ) ≤ s ∧ s ≤ 1 / 3) (hu : 0 ≤ u ∧ u ≤ 1 / 24) (hv : 0 ≤ v ∧ v ≤ 1 / 24)
    (hd : -deltaConst ≤ d ∧ d ≤ deltaConst) (hτ : -tauCapConst ≤ τ ∧ τ ≤ tauCapConst)
    (harc : arcId = 0 ∨ arcId = 2) :
    let c := centerW26Real s u v
    let e := arcUnitReal arcId τ
    rhoLoConst < polarPHiReal (c.1 + d) c.2 e.1 e.2 ∧
    polarPHiReal (c.1 + d) c.2 e.1 e.2 < rhoHiConst := by
  have hcb := centerW26Real_corner_bounds hs hu hv
  have hR : RConst = 1531 / 2500 := rfl
  have hd_val : deltaConst = 1 / 4096 := rfl
  have htc_val : tauCapConst = 1 / 32 := rfl
  have hrlo : rhoLoConst = 3 / 5 := rfl
  have hrhi : rhoHiConst = 5 / 8 := rfl
  set c := centerW26Real s u v
  set e := arcUnitReal arcId τ
  have hτ2 : τ ^ 2 ≤ 1 / 1024 := by nlinarith [hτ.1, hτ.2, htc_val]
  have hinv_lo : 1024 / 1025 ≤ (1 + τ ^ 2)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (by positivity)]; linarith
  have hinv_hi : (1 + τ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hc0_lo : 1023 / 1025 ≤ (1 - τ ^ 2) * (1 + τ ^ 2)⁻¹ := by
    have : 1023 / 1024 ≤ 1 - τ ^ 2 := by linarith
    nlinarith
  have hc0_hi : (1 - τ ^ 2) * (1 + τ ^ 2)⁻¹ ≤ 1 := by nlinarith
  have hs0_abs : |(2 * τ) * (1 + τ ^ 2)⁻¹| ≤ 1 / 16 := by
    rw [abs_le]; constructor <;> nlinarith [hτ.1, hτ.2, htc_val]
  have hex_abs : |e.1| ≤ 1 ∧ |e.2| ≤ 1 / 16 := by
    rcases harc with rfl | rfl
    · simp only [e, arcUnitReal, beq_self_eq_true, ↓reduceIte]
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hs0_abs⟩
    · simp only [e, arcUnitReal, show (2 == 0) = false by decide,
        show (2 == 1) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by rwa [abs_neg]⟩
  have hcx_abs : |c.1 + d| ≤ 3 / 500 + 1 / 4096 := by
    rw [abs_le]; constructor <;> linarith [hcb.1, hcb.2.1, hd.1, hd.2, hd_val]
  have hcy_abs : |c.2| ≤ 1 / 60 := by
    rw [abs_le]; constructor <;> linarith [hcb.2.2.1, hcb.2.2.2.1]
  have hh_abs : |(c.1 + d) * e.1 + c.2 * e.2| ≤ 1 / 100 := by
    have h1 : |(c.1 + d) * e.1| ≤ (3 / 500 + 1 / 4096) * 1 := by
      rw [abs_mul]; exact mul_le_mul hcx_abs hex_abs.1 (abs_nonneg _) (by norm_num)
    have h2 : |c.2 * e.2| ≤ (1 / 60) * (1 / 16) := by
      rw [abs_mul]; exact mul_le_mul hcy_abs hex_abs.2 (abs_nonneg _) (by norm_num)
    have htri := abs_add_le ((c.1 + d) * e.1) (c.2 * e.2)
    linarith
  have htp_abs : |(c.1 + d) * e.2 - c.2 * e.1| ≤ 1 / 50 := by
    have h1 : |(c.1 + d) * e.2| ≤ (3 / 500 + 1 / 4096) * (1 / 16) := by
      rw [abs_mul]; exact mul_le_mul hcx_abs hex_abs.2 (abs_nonneg _) (by norm_num)
    have h2 : |c.2 * e.1| ≤ (1 / 60) * 1 := by
      rw [abs_mul]; exact mul_le_mul hcy_abs hex_abs.1 (abs_nonneg _) (by norm_num)
    have htri := abs_sub ((c.1 + d) * e.2) (c.2 * e.1)
    linarith
  have htp2_le : ((c.1 + d) * e.2 - c.2 * e.1) ^ 2 ≤ 1 / 2500 := by
    have := abs_le.mp htp_abs; nlinarith
  have htp2_nn : 0 ≤ ((c.1 + d) * e.2 - c.2 * e.1) ^ 2 := sq_nonneg _
  have htp4_le : (((c.1 + d) * e.2 - c.2 * e.1) ^ 2) ^ 2 ≤ (1 / 2500 : ℝ) ^ 2 := by nlinarith
  have htp4_nn : 0 ≤ (((c.1 + d) * e.2 - c.2 * e.1) ^ 2) ^ 2 := sq_nonneg _
  unfold polarPHiReal
  dsimp only
  have hh_b := abs_le.mp hh_abs
  rw [hR, hrlo, hrhi]
  constructor <;> linarith


def ExtCoverHolds : Prop :=
  ∀ arcId : Nat, arcId < 4 →
  ∀ x0 x1 x2 τ : ℝ, 0 ≤ x0 → x0 ≤ 1 → 0 ≤ x1 → x1 ≤ 1 → 0 ≤ x2 → x2 ≤ 1 →
    -1 / 2 ≤ τ → τ ≤ 1 / 2 →
    let s := x0 * (1 / 3); let u := x1 * (2 / 3); let v := x2 * (2 / 3)
    ((2 / 3 - s ^ 2 / 2) ^ 2 < u ^ 2 + v ^ 2) ∨
    ((255 / 256 : ℝ) ≤ x0 ∧ x1 ≤ 1 / 16 ∧ x2 ≤ 1 / 16) ∨
    (∃ az bz gz dz : ℤ,
      let c := centerW26Real s u v
      let e := arcUnitReal arcId τ
      let ρ := polarPHiReal c.1 c.2 e.1 e.2
      0 ≤ az * az - bz * bz ∧ 0 ≤ az * gz - bz * dz ∧ 0 ≤ gz * gz - dz * dz ∧
      0 < ρ ∧ ρ < MConst ∧ evalP2Real s u v e.1 e.2 ρ az bz gz dz < 0)

def Aux5DCoverHolds : Prop :=
  (∀ arcId : Nat, (arcId = 1 ∨ arcId = 3) →
    ∀ u0 u1 u2 d τ : ℝ, 0 ≤ u0 → u0 ≤ 1 → 0 ≤ u1 → u1 ≤ 1 → 0 ≤ u2 → u2 ≤ 1 →
      -deltaConst ≤ d → d ≤ deltaConst → -1 / 2 ≤ τ → τ ≤ 1 / 2 →
      ∃ az bz gz dz : ℤ,
        let s := (255 / 768 : ℝ) + u0 * (1 / 768); let u := u1 * (1 / 24); let v := u2 * (1 / 24)
        let c := centerW26Real s u v; let e := arcUnitReal arcId τ
        let ρ := polarPHiReal (c.1 + d) c.2 e.1 e.2
        0 ≤ az * az - bz * bz ∧ 0 ≤ az * gz - bz * dz ∧ 0 ≤ gz * gz - dz * dz ∧
        0 < ρ ∧ ρ < MConst ∧ evalP2Real s u v e.1 e.2 ρ az bz gz dz < 0) ∧
  (∀ u0 u1 u2 τ : ℝ, 0 ≤ u0 → u0 ≤ 1 → 0 ≤ u1 → u1 ≤ 1 → 0 ≤ u2 → u2 ≤ 1 →
      -1 / 2 ≤ τ → τ ≤ 1 / 2 →
      ∃ az bz gz dz : ℤ,
        let s := (255 / 768 : ℝ) + u0 * (1 / 768); let u := u1 * (1 / 24); let v := u2 * (1 / 24)
        let c := centerW26Real s u v; let e := arcUnitReal 0 τ
        let ρ := polarPHiReal (c.1 + (-deltaConst)) c.2 e.1 e.2
        0 ≤ az * az - bz * bz ∧ 0 ≤ az * gz - bz * dz ∧ 0 ≤ gz * gz - dz * dz ∧
        0 < ρ ∧ ρ < MConst ∧ evalP2Real s u v e.1 e.2 ρ az bz gz dz < 0) ∧
  (∀ u0 u1 u2 τ : ℝ, 0 ≤ u0 → u0 ≤ 1 → 0 ≤ u1 → u1 ≤ 1 → 0 ≤ u2 → u2 ≤ 1 →
      -1 / 2 ≤ τ → τ ≤ 1 / 2 →
      ∃ az bz gz dz : ℤ,
        let s := (255 / 768 : ℝ) + u0 * (1 / 768); let u := u1 * (1 / 24); let v := u2 * (1 / 24)
        let c := centerW26Real s u v; let e := arcUnitReal 2 τ
        let ρ := polarPHiReal (c.1 + deltaConst) c.2 e.1 e.2
        0 ≤ az * az - bz * bz ∧ 0 ≤ az * gz - bz * dz ∧ 0 ≤ gz * gz - dz * dz ∧
        0 < ρ ∧ ρ < MConst ∧ evalP2Real s u v e.1 e.2 ρ az bz gz dz < 0) ∧
  (∀ arcId : Nat, (arcId = 0 ∨ arcId = 2) →
    ∀ u0 u1 u2 d τ : ℝ, 0 ≤ u0 → u0 ≤ 1 → 0 ≤ u1 → u1 ≤ 1 → 0 ≤ u2 → u2 ≤ 1 →
      -deltaConst ≤ d → d ≤ deltaConst → -1 / 2 ≤ τ → τ ≤ 1 / 2 →
      (τ ≤ -tauCapConst ∨ tauCapConst ≤ τ) →
      ∃ az bz gz dz : ℤ,
        let s := (255 / 768 : ℝ) + u0 * (1 / 768); let u := u1 * (1 / 24); let v := u2 * (1 / 24)
        let c := centerW26Real s u v; let e := arcUnitReal arcId τ
        let ρ := polarPHiReal (c.1 + d) c.2 e.1 e.2
        0 ≤ az * az - bz * bz ∧ 0 ≤ az * gz - bz * dz ∧ 0 ≤ gz * gz - dz * dz ∧
        0 < ρ ∧ ρ < MConst ∧ evalP2Real s u v e.1 e.2 ρ az bz gz dz < 0)

def Slide6DCoverHolds : Prop :=
  ∀ u0 u1 u2 d τ₁ τ₂ : ℝ,
    0 ≤ u0 → u0 ≤ 1 → 0 ≤ u1 → u1 ≤ 1 → 0 ≤ u2 → u2 ≤ 1 →
    -deltaConst ≤ d → d ≤ deltaConst →
    -tauCapConst ≤ τ₁ → τ₁ ≤ tauCapConst →
    -tauCapConst ≤ τ₂ → τ₂ ≤ tauCapConst →
    let s := (255 / 768 : ℝ) + u0 * (1 / 768); let u := u1 * (1 / 24); let v := u2 * (1 / 24)
    let c := centerW26Real s u v
    let e1 := arcUnitReal 0 τ₁; let e2 := arcUnitReal 2 τ₂
    let p1 := polarPHiReal (c.1 + d) c.2 e1.1 e1.2
    let p2 := polarPHiReal (c.1 + d) c.2 e2.1 e2.2
    (∃ az bz gz dz : ℤ,
      0 ≤ az * az - bz * bz ∧ 0 ≤ az * gz - bz * dz ∧ 0 ≤ gz * gz - dz * dz ∧
      0 < p1 ∧ p1 < MConst ∧ evalP2Real s u v e1.1 e1.2 p1 az bz gz dz < 0) ∨
    (∃ az bz gz dz : ℤ,
      0 ≤ az * az - bz * bz ∧ 0 ≤ az * gz - bz * dz ∧ 0 ≤ gz * gz - dz * dz ∧
      0 < p2 ∧ p2 < MConst ∧ evalP2Real s u v e2.1 e2.2 p2 az bz gz dz < 0) ∨
    (0 < evalBEReal s u v e1.1 e1.2 p1 e2.1 e2.2 p2)


lemma univalentBloch_image_isOpen {F : ℂ → ℂ} (hF : InUnivalentBlochClass F) :
    IsOpen (F '' ball 0 1) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have hd_ne := holomorphic_injOn_deriv_ne_zero isOpen_ball hF.1 hF.2.1 hz
  have hst := (hF.1.analyticAt (isOpen_ball.mem_nhds hz)).hasStrictDerivAt
  rw [← hst.map_nhds_eq hd_ne]
  exact Filter.image_mem_map (isOpen_ball.mem_nhds hz)

theorem univalentBlochClass_hasSchlichtDisk_of_covers
    (hExt : ExtCoverHolds) (hAux : Aux5DCoverHolds) (hSlide : Slide6DCoverHolds)
    {F : ℂ → ℂ} (hF : InUnivalentBlochClass F) :
    HasSchlichtDisk F RConst := by
  obtain ⟨G, hG, hG_sch, ha3_im, ha3_lo, ha3_hi, hu0, hv0⟩ := univalentBloch_symmetry_normalize hF
  set s : ℝ := -(taylorCoeff G 3).re
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s ≤ 1 / 3 := by linarith
  have ha3 : taylorCoeff G 3 = -(s : ℂ) := by
    apply Complex.ext
    · simp [s]
    · simp [ha3_im]
  apply hG_sch RConst
  set u : ℝ := (taylorCoeff G 4).re
  set v : ℝ := (taylorCoeff G 4).im
  have ha4_norm : ‖taylorCoeff G 4‖ ≤ 2 / 3 - s ^ 2 / 2 := univalentBloch_a4_bound hG hs0 ha3
  have ha4_sq : u ^ 2 + v ^ 2 ≤ (2 / 3 - s ^ 2 / 2) ^ 2 := by
    have h1 := Complex.normSq_eq_norm_sq (taylorCoeff G 4)
    rw [Complex.normSq_apply] at h1
    have hle : ‖taylorCoeff G 4‖ ^ 2 ≤ (2 / 3 - s ^ 2 / 2) ^ 2 := by
      nlinarith only [ha4_norm, norm_nonneg (taylorCoeff G 4)]
    dsimp only [u, v]
    nlinarith only [h1, hle]
  have hu_le : u ≤ 2 / 3 := by
    have hre := Complex.re_le_norm (taylorCoeff G 4)
    dsimp only [u]
    nlinarith only [hre, ha4_norm, hs0]
  have hv_le : v ≤ 2 / 3 := by
    have him := Complex.im_le_norm (taylorCoeff G 4)
    dsimp only [v]
    nlinarith only [him, ha4_norm, hs0]
  set x0 : ℝ := 3 * s
  set x1 : ℝ := (3 / 2 : ℝ) * u
  set x2 : ℝ := (3 / 2 : ℝ) * v
  have hx0 : 0 ≤ x0 ∧ x0 ≤ 1 := ⟨by dsimp only [x0]; linarith, by dsimp only [x0]; linarith⟩
  have hx1 : 0 ≤ x1 ∧ x1 ≤ 1 := ⟨by dsimp only [x1]; linarith, by dsimp only [x1]; linarith⟩
  have hx2 : 0 ≤ x2 ∧ x2 ≤ 1 := ⟨by dsimp only [x2]; linarith, by dsimp only [x2]; linarith⟩
  have hs_eq : x0 * (1 / 3) = s := by simp only [x0]; ring
  have hu_eq : x1 * (2 / 3) = u := by simp only [x1]; ring
  have hv_eq : x2 * (2 / 3) = v := by simp only [x2]; ring
  set c : ℂ := ⟨(centerW26Real s u v).1, (centerW26Real s u v).2⟩
  have hc_norm : ‖c‖ ≤ 25 / 108 := centerW26Real_global_bounds hs0 hs1 hu0 hv0 ha4_sq
  have hM_gt : 5 < MConst := by
    have hM := MConst_in_M_IV; unfold inIv M_IV ONE at hM; linarith
  have hmk : ∀ center : ℂ, ball center RConst ⊆ G '' ball 0 1 → HasSchlichtDisk G RConst :=
    fun center hsub => ⟨center, ball 0 1, isOpen_ball, subset_rfl, hG.2.1, hsub⟩
  have homit_norm : ∀ d : ℝ, -deltaConst ≤ d → d ≤ deltaConst → ∀ w : ℂ,
      w ∈ closedBall (c + (d : ℂ)) RConst → w ∉ G '' ball 0 1 →
      0 < ‖w‖ ∧ ‖w‖ < MConst ∧ (1 / 4 : ℝ) < ‖w‖ := by
    intro d hd1 hd2 w hw hw_om
    have hw_ne : w ≠ 0 := by
      intro h0; apply hw_om; rw [h0]; exact ⟨0, mem_ball_self zero_lt_one, hG.2.2.1⟩
    have hρ0 : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hρM : ‖w‖ < MConst := by
      have htri := norm_le_norm_sub_add w (c + (d : ℂ))
      have hw_le : ‖w - (c + (d : ℂ))‖ ≤ RConst := mem_closedBall_iff_norm.mp hw
      have hcd : ‖c + (d : ℂ)‖ ≤ ‖c‖ + |d| := by
        calc ‖c + (d : ℂ)‖ ≤ ‖c‖ + ‖(d : ℂ)‖ := norm_add_le _ _
          _ = ‖c‖ + |d| := by rw [Complex.norm_real, Real.norm_eq_abs]
      have hd_abs : |d| ≤ deltaConst := abs_le.mpr ⟨hd1, hd2⟩
      unfold RConst deltaConst at *
      linarith
    have hq : (1 / 4 : ℝ) < ‖w‖ := by
      set e : ℂ := w / (‖w‖ : ℂ)
      have he : ‖e‖ = 1 := by simp [e, Complex.norm_real, hρ0.ne']
      have hw_eq : ((‖w‖ : ℝ) : ℂ) * e = w := mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr hρ0.ne')
      exact univalentBloch_omit_norm_gt_quarter hG ha3 hρ0 hρM he (hw_eq.symm ▸ hw_om)
    exact ⟨hρ0, hρM, hq⟩
  have hkill : ∀ d : ℝ, ∀ w : ℂ, w ∈ closedBall (c + (d : ℂ)) RConst → w ∉ G '' ball 0 1 →
      0 < ‖w‖ → ‖w‖ < MConst →
      ∀ arcId : Nat, ∀ τ : ℝ, w / (‖w‖ : ℂ) = ⟨(arcUnitReal arcId τ).1, (arcUnitReal arcId τ).2⟩ →
      (∃ az bz gz dz : ℤ,
        let e := arcUnitReal arcId τ
        let ρ_hi := polarPHiReal (c.re + d) c.im e.1 e.2
        0 ≤ az * az - bz * bz ∧ 0 ≤ az * gz - bz * dz ∧ 0 ≤ gz * gz - dz * dz ∧
        0 < ρ_hi ∧ ρ_hi < MConst ∧ evalP2Real s u v e.1 e.2 ρ_hi az bz gz dz < 0) → False := by
    intro d w hw hw_om hρ0 hρM arcId τ he_eq ⟨az, bz, gz, dz, hAz, hBz, hCz, hhi0, hhiM, hPneg⟩
    set e : ℂ := ⟨(arcUnitReal arcId τ).1, (arcUnitReal arcId τ).2⟩
    have he : ‖e‖ = 1 := arcUnitReal_complex_norm arcId τ
    have hw_eq : (‖w‖ : ℂ) * e = w := by rw [← he_eq]; exact mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr hρ0.ne')
    have hball : ‖(‖w‖ : ℂ) * e - (c + (d : ℂ))‖ ≤ RConst := by rw [hw_eq]; exact mem_closedBall_iff_norm.mp hw
    have hpol := polar_p_hi_ge_norm he hball
    have hre_cd : (c + (d : ℂ)).re = c.re + d := by simp
    have him_cd : (c + (d : ℂ)).im = c.im := by simp
    rw [hre_cd, him_cd] at hpol
    have hneg_ρ := evalP2Real_neg_of_le_rho hAz hBz hCz hρ0 hpol.2 hhiM hPneg
    have hnn_ρ := univalentBloch_P2_nonneg hG ha3 hρ0 hρM he (hw_eq.symm ▸ hw_om) az bz gz dz
    linarith
  by_cases hcorner : (255 / 256 : ℝ) ≤ x0 ∧ x1 ≤ 1 / 16 ∧ x2 ≤ 1 / 16
  ·
    set u0 : ℝ := 256 * x0 - 255
    set u1 : ℝ := 16 * x1
    set u2 : ℝ := 16 * x2
    have hu0_b : 0 ≤ u0 ∧ u0 ≤ 1 := ⟨by dsimp only [u0]; linarith [hcorner.1], by dsimp only [u0]; linarith [hx0.2]⟩
    have hu1_b : 0 ≤ u1 ∧ u1 ≤ 1 := ⟨by dsimp only [u1]; linarith [hx1.1], by dsimp only [u1]; linarith [hcorner.2.1]⟩
    have hu2_b : 0 ≤ u2 ∧ u2 ≤ 1 := ⟨by dsimp only [u2]; linarith [hx2.1], by dsimp only [u2]; linarith [hcorner.2.2]⟩
    have hs_u : (255 / 768 : ℝ) + u0 * (1 / 768) = s := by simp only [u0, x0]; ring
    have hu_u : u1 * (1 / 24) = u := by simp only [u1, x1]; ring
    have hv_u : u2 * (1 / 24) = v := by simp only [u2, x2]; ring
    have hs_cb : (255 / 768 : ℝ) ≤ s ∧ s ≤ 1 / 3 := ⟨by linarith [hcorner.1, hs_eq], hs1⟩
    have hu_cb : 0 ≤ u ∧ u ≤ 1 / 24 := ⟨hu0, by linarith [hcorner.2.1, hu_eq]⟩
    have hv_cb : 0 ≤ v ∧ v ≤ 1 / 24 := ⟨hv0, by linarith [hcorner.2.2, hv_eq]⟩
    have hcb := centerW26Real_corner_bounds hs_cb hu_cb hv_cb
    by_contra hno
    have hall_om : ∀ d ∈ Icc (-deltaConst) deltaConst, ∃ w ∈ closedBall (c + (d : ℂ)) RConst, w ∉ G '' ball 0 1 := by
      intro d _
      by_contra hsub
      push Not at hsub
      exact hno (hmk (c + (d : ℂ)) fun w hw => hsub w (ball_subset_closedBall hw))
    set I_R : Set ℝ := {d | d ∈ Icc (-deltaConst) deltaConst ∧
      ∃ w ∈ closedBall (c + (d : ℂ)) RConst, c.re ≤ w.re ∧ w ∉ G '' ball 0 1}
    set I_L : Set ℝ := {d | d ∈ Icc (-deltaConst) deltaConst ∧
      ∃ w ∈ closedBall (c + (d : ℂ)) RConst, w.re ≤ c.re ∧ w ∉ G '' ball 0 1}
    have hO_closed : IsClosed (G '' ball 0 1)ᶜ := (univalentBloch_image_isOpen hG).isClosed_compl
    have hIR_closed : IsClosed I_R := by
      rw [← isSeqClosed_iff_isClosed]
      intro dn d hdn htend
      have hd_mem : d ∈ Icc (-deltaConst) deltaConst :=
        isClosed_Icc.mem_of_tendsto htend (Eventually.of_forall fun n => (hdn n).1)
      choose wn hwn_ball hwn_re hwn_om using fun n => (hdn n).2
      have hwn_in2 : ∀ n, wn n ∈ closedBall (0 : ℂ) 2 := fun n => by
        rw [mem_closedBall_zero_iff]
        have htri := norm_le_norm_sub_add (wn n) (c + (dn n : ℂ))
        have h1 : ‖wn n - (c + (dn n : ℂ))‖ ≤ RConst := mem_closedBall_iff_norm.mp (hwn_ball n)
        have h2 : ‖c + (dn n : ℂ)‖ ≤ ‖c‖ + |dn n| := by
          calc ‖c + (dn n : ℂ)‖ ≤ ‖c‖ + ‖(dn n : ℂ)‖ := norm_add_le _ _
            _ = ‖c‖ + |dn n| := by rw [Complex.norm_real, Real.norm_eq_abs]
        have h3 : |dn n| ≤ deltaConst := abs_le.mpr (hdn n).1
        unfold RConst deltaConst at *; linarith
      obtain ⟨w, _, φ, hφ_mono, hw_tend⟩ := (isCompact_closedBall (0 : ℂ) 2).tendsto_subseq hwn_in2
      have hd_sub : Tendsto (dn ∘ φ) atTop (𝓝 d) := htend.comp hφ_mono.tendsto_atTop
      have hw_om : w ∉ G '' ball 0 1 :=
        hO_closed.mem_of_tendsto hw_tend (Eventually.of_forall fun n => hwn_om (φ n))
      have hw_re : c.re ≤ w.re :=
        ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hw_tend)
          (Eventually.of_forall fun n => hwn_re (φ n))
      have hw_ball : w ∈ closedBall (c + (d : ℂ)) RConst := by
        rw [mem_closedBall_iff_norm]
        have hsub_t : Tendsto (fun n => ‖wn (φ n) - (c + (dn (φ n) : ℂ))‖) atTop (𝓝 ‖w - (c + (d : ℂ))‖) :=
          (hw_tend.sub (tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp hd_sub))).norm
        exact le_of_tendsto hsub_t (Eventually.of_forall fun n => mem_closedBall_iff_norm.mp (hwn_ball (φ n)))
      exact ⟨hd_mem, w, hw_ball, hw_re, hw_om⟩
    have hIL_closed : IsClosed I_L := by
      rw [← isSeqClosed_iff_isClosed]
      intro dn d hdn htend
      have hd_mem : d ∈ Icc (-deltaConst) deltaConst :=
        isClosed_Icc.mem_of_tendsto htend (Eventually.of_forall fun n => (hdn n).1)
      choose wn hwn_ball hwn_re hwn_om using fun n => (hdn n).2
      have hwn_in2 : ∀ n, wn n ∈ closedBall (0 : ℂ) 2 := fun n => by
        rw [mem_closedBall_zero_iff]
        have htri := norm_le_norm_sub_add (wn n) (c + (dn n : ℂ))
        have h1 : ‖wn n - (c + (dn n : ℂ))‖ ≤ RConst := mem_closedBall_iff_norm.mp (hwn_ball n)
        have h2 : ‖c + (dn n : ℂ)‖ ≤ ‖c‖ + |dn n| := by
          calc ‖c + (dn n : ℂ)‖ ≤ ‖c‖ + ‖(dn n : ℂ)‖ := norm_add_le _ _
            _ = ‖c‖ + |dn n| := by rw [Complex.norm_real, Real.norm_eq_abs]
        have h3 : |dn n| ≤ deltaConst := abs_le.mpr (hdn n).1
        unfold RConst deltaConst at *; linarith
      obtain ⟨w, _, φ, hφ_mono, hw_tend⟩ := (isCompact_closedBall (0 : ℂ) 2).tendsto_subseq hwn_in2
      have hd_sub : Tendsto (dn ∘ φ) atTop (𝓝 d) := htend.comp hφ_mono.tendsto_atTop
      have hw_om : w ∉ G '' ball 0 1 :=
        hO_closed.mem_of_tendsto hw_tend (Eventually.of_forall fun n => hwn_om (φ n))
      have hw_re : w.re ≤ c.re :=
        le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hw_tend)
          (Eventually.of_forall fun n => hwn_re (φ n))
      have hw_ball : w ∈ closedBall (c + (d : ℂ)) RConst := by
        rw [mem_closedBall_iff_norm]
        have hsub_t : Tendsto (fun n => ‖wn (φ n) - (c + (dn (φ n) : ℂ))‖) atTop (𝓝 ‖w - (c + (d : ℂ))‖) :=
          (hw_tend.sub (tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp hd_sub))).norm
        exact le_of_tendsto hsub_t (Eventually.of_forall fun n => mem_closedBall_iff_norm.mp (hwn_ball (φ n)))
      exact ⟨hd_mem, w, hw_ball, hw_re, hw_om⟩
    have hR_cap : ∀ d ∈ Icc (-deltaConst) deltaConst, ∀ w ∈ closedBall (c + (d : ℂ)) RConst,
        c.re ≤ w.re → w ∉ G '' ball 0 1 →
        ∃ τ : ℝ, -tauCapConst ≤ τ ∧ τ ≤ tauCapConst ∧
          w / (‖w‖ : ℂ) = ⟨(arcUnitReal 0 τ).1, (arcUnitReal 0 τ).2⟩ := by
      intro d hd w hw hre hw_om
      obtain ⟨hρ0, hρM, _⟩ := homit_norm d hd.1 hd.2 w hw hw_om
      set e : ℂ := w / (‖w‖ : ℂ)
      have he : ‖e‖ = 1 := by simp [e, Complex.norm_real, hρ0.ne']
      obtain ⟨arcId, harc_lt, τ, hτ1, hτ2, he_eq⟩ := circle_covered_by_four_arcs he
      have harc0 : arcId = 0 := by
        by_contra hne0
        have hcases : arcId = 1 ∨ arcId = 2 ∨ arcId = 3 := by omega
        rcases hcases with rfl | rfl | rfl
        · exact hkill d w hw hw_om hρ0 hρM 1 τ he_eq
            (by
              have h := hAux.1 1 (Or.inl rfl) u0 u1 u2 d τ
                hu0_b.1 hu0_b.2 hu1_b.1 hu1_b.2 hu2_b.1 hu2_b.2 hd.1 hd.2 hτ1 hτ2
              simp only [hs_u, hu_u, hv_u] at h
              exact h)
        ·
          have he_re : e.re = -((1 - τ ^ 2) * (1 + τ ^ 2)⁻¹) := by
            rw [he_eq]; simp [arcUnitReal]
          have he_neg : e.re < 0 := by
            rw [he_re]
            have h1 : 0 < 1 - τ ^ 2 := by nlinarith only [hτ1, hτ2]
            have h2 : 0 < (1 + τ ^ 2)⁻¹ := inv_pos.mpr (by positivity)
            exact neg_lt_zero.mpr (mul_pos h1 h2)
          have hw_eq : w.re = ‖w‖ * e.re := by
            have := congrArg Complex.re (mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr hρ0.ne'))
            simpa [e] using this.symm
          have : w.re < 0 := by rw [hw_eq]; exact mul_neg_of_pos_of_neg hρ0 he_neg
          linarith [hcb.1]
        · exact hkill d w hw hw_om hρ0 hρM 3 τ he_eq
            (by
              have h := hAux.1 3 (Or.inr rfl) u0 u1 u2 d τ
                hu0_b.1 hu0_b.2 hu1_b.1 hu1_b.2 hu2_b.1 hu2_b.2 hd.1 hd.2 hτ1 hτ2
              simp only [hs_u, hu_u, hv_u] at h
              exact h)
      subst harc0
      by_cases hcap : -tauCapConst ≤ τ ∧ τ ≤ tauCapConst
      · exact ⟨τ, hcap.1, hcap.2, he_eq⟩
      · have htail : τ ≤ -tauCapConst ∨ tauCapConst ≤ τ := by
          by_contra hnot; push Not at hnot; exact hcap ⟨hnot.1.le, hnot.2.le⟩
        exact False.elim (hkill d w hw hw_om hρ0 hρM 0 τ he_eq
          (by
            have h := hAux.2.2.2 0 (Or.inl rfl) u0 u1 u2 d τ
              hu0_b.1 hu0_b.2 hu1_b.1 hu1_b.2 hu2_b.1 hu2_b.2 hd.1 hd.2 hτ1 hτ2 htail
            simp only [hs_u, hu_u, hv_u] at h
            exact h))
    have hL_cap : ∀ d ∈ Icc (-deltaConst) deltaConst, ∀ w ∈ closedBall (c + (d : ℂ)) RConst,
        w.re ≤ c.re → w ∉ G '' ball 0 1 →
        ∃ τ : ℝ, -tauCapConst ≤ τ ∧ τ ≤ tauCapConst ∧
          w / (‖w‖ : ℂ) = ⟨(arcUnitReal 2 τ).1, (arcUnitReal 2 τ).2⟩ := by
      intro d hd w hw hre hw_om
      obtain ⟨hρ0, hρM, hq⟩ := homit_norm d hd.1 hd.2 w hw hw_om
      set e : ℂ := w / (‖w‖ : ℂ)
      have he : ‖e‖ = 1 := by simp [e, Complex.norm_real, hρ0.ne']
      obtain ⟨arcId, harc_lt, τ, hτ1, hτ2, he_eq⟩ := circle_covered_by_four_arcs he
      have harc2 : arcId = 2 := by
        by_contra hne2
        have hcases : arcId = 0 ∨ arcId = 1 ∨ arcId = 3 := by omega
        rcases hcases with rfl | rfl | rfl
        ·
          have he_re : e.re = (1 - τ ^ 2) * (1 + τ ^ 2)⁻¹ := by
            rw [he_eq]; simp [arcUnitReal]
          have he_ge : 3 / 5 ≤ e.re := by
            rw [he_re, le_mul_inv_iff₀ (by positivity)]
            nlinarith only [hτ1, hτ2]
          have hw_eq : w.re = ‖w‖ * e.re := by
            have := congrArg Complex.re (mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr hρ0.ne'))
            simpa [e] using this.symm
          have : (3 / 20 : ℝ) < w.re := by rw [hw_eq]; nlinarith only [hq, he_ge]
          linarith [hcb.2.1]
        · exact hkill d w hw hw_om hρ0 hρM 1 τ he_eq
            (by
              have h := hAux.1 1 (Or.inl rfl) u0 u1 u2 d τ
                hu0_b.1 hu0_b.2 hu1_b.1 hu1_b.2 hu2_b.1 hu2_b.2 hd.1 hd.2 hτ1 hτ2
              simp only [hs_u, hu_u, hv_u] at h
              exact h)
        · exact hkill d w hw hw_om hρ0 hρM 3 τ he_eq
            (by
              have h := hAux.1 3 (Or.inr rfl) u0 u1 u2 d τ
                hu0_b.1 hu0_b.2 hu1_b.1 hu1_b.2 hu2_b.1 hu2_b.2 hd.1 hd.2 hτ1 hτ2
              simp only [hs_u, hu_u, hv_u] at h
              exact h)
      subst harc2
      by_cases hcap : -tauCapConst ≤ τ ∧ τ ≤ tauCapConst
      · exact ⟨τ, hcap.1, hcap.2, he_eq⟩
      · have htail : τ ≤ -tauCapConst ∨ tauCapConst ≤ τ := by
          by_contra hnot; push Not at hnot; exact hcap ⟨hnot.1.le, hnot.2.le⟩
        exact False.elim (hkill d w hw hw_om hρ0 hρM 2 τ he_eq
          (by
            have h := hAux.2.2.2 2 (Or.inr rfl) u0 u1 u2 d τ
              hu0_b.1 hu0_b.2 hu1_b.1 hu1_b.2 hu2_b.1 hu2_b.2 hd.1 hd.2 hτ1 hτ2 htail
            simp only [hs_u, hu_u, hv_u] at h
            exact h))
    have hd_pos : (0 : ℝ) < deltaConst := by unfold deltaConst; norm_num
    have hneg_mem : -deltaConst ∈ Icc (-deltaConst) deltaConst := ⟨le_rfl, by linarith⟩
    have hpos_mem : deltaConst ∈ Icc (-deltaConst) deltaConst := ⟨by linarith, le_rfl⟩
    have hneg_not_R : -deltaConst ∉ I_R := by
      rintro ⟨_, w, hw, hre, hw_om⟩
      obtain ⟨hρ0, hρM, _⟩ := homit_norm (-deltaConst) hneg_mem.1 hneg_mem.2 w hw hw_om
      obtain ⟨τ, hτ1, hτ2, he_eq⟩ := hR_cap (-deltaConst) hneg_mem w hw hre hw_om
      have hτ_half : -1 / 2 ≤ τ ∧ τ ≤ 1 / 2 := by unfold tauCapConst at hτ1 hτ2; constructor <;> linarith
      exact hkill (-deltaConst) w hw hw_om hρ0 hρM 0 τ he_eq
        (by
          have h := hAux.2.1 u0 u1 u2 τ
            hu0_b.1 hu0_b.2 hu1_b.1 hu1_b.2 hu2_b.1 hu2_b.2 hτ_half.1 hτ_half.2
          simp only [hs_u, hu_u, hv_u] at h
          exact h)
    have hpos_not_L : deltaConst ∉ I_L := by
      rintro ⟨_, w, hw, hre, hw_om⟩
      obtain ⟨hρ0, hρM, _⟩ := homit_norm deltaConst hpos_mem.1 hpos_mem.2 w hw hw_om
      obtain ⟨τ, hτ1, hτ2, he_eq⟩ := hL_cap deltaConst hpos_mem w hw hre hw_om
      have hτ_half : -1 / 2 ≤ τ ∧ τ ≤ 1 / 2 := by unfold tauCapConst at hτ1 hτ2; constructor <;> linarith
      exact hkill deltaConst w hw hw_om hρ0 hρM 2 τ he_eq
        (by
          have h := hAux.2.2.1 u0 u1 u2 τ
            hu0_b.1 hu0_b.2 hu1_b.1 hu1_b.2 hu2_b.1 hu2_b.2 hτ_half.1 hτ_half.2
          simp only [hs_u, hu_u, hv_u] at h
          exact h)
    have hcov : Icc (-deltaConst) deltaConst ⊆ I_R ∪ I_L := by
      intro d hd
      obtain ⟨w, hw, hw_om⟩ := hall_om d hd
      rcases le_total c.re w.re with hre | hre
      · exact Or.inl ⟨hd, w, hw, hre, hw_om⟩
      · exact Or.inr ⟨hd, w, hw, hre, hw_om⟩
    have hnonempty_inter : (Icc (-deltaConst) deltaConst ∩ (I_R ∩ I_L)).Nonempty := by
      have hpos_R : deltaConst ∈ I_R := (hcov hpos_mem).resolve_right hpos_not_L
      have hneg_L : -deltaConst ∈ I_L := (hcov hneg_mem).resolve_left hneg_not_R
      exact isPreconnected_closed_iff.mp (isPreconnected_Icc (a := -deltaConst) (b := deltaConst))
        I_R I_L hIR_closed hIL_closed hcov ⟨deltaConst, hpos_mem, hpos_R⟩ ⟨-deltaConst, hneg_mem, hneg_L⟩
    obtain ⟨d, hd, ⟨_, w1, hw1, hre1, hw1_om⟩, ⟨_, w2, hw2, hre2, hw2_om⟩⟩ := hnonempty_inter
    obtain ⟨hρ1_0, hρ1_M, _⟩ := homit_norm d hd.1 hd.2 w1 hw1 hw1_om
    obtain ⟨hρ2_0, hρ2_M, _⟩ := homit_norm d hd.1 hd.2 w2 hw2 hw2_om
    obtain ⟨τ₁, hτ1_lo, hτ1_hi, he1_eq⟩ := hR_cap d hd w1 hw1 hre1 hw1_om
    obtain ⟨τ₂, hτ2_lo, hτ2_hi, he2_eq⟩ := hL_cap d hd w2 hw2 hre2 hw2_om
    have hslide := hSlide u0 u1 u2 d τ₁ τ₂ hu0_b.1 hu0_b.2 hu1_b.1 hu1_b.2 hu2_b.1 hu2_b.2
      hd.1 hd.2 hτ1_lo hτ1_hi hτ2_lo hτ2_hi
    simp only [hs_u, hu_u, hv_u] at hslide
    rcases hslide with hW1 | hW2 | hBE
    · exact hkill d w1 hw1 hw1_om hρ1_0 hρ1_M 0 τ₁ he1_eq hW1
    · exact hkill d w2 hw2 hw2_om hρ2_0 hρ2_M 2 τ₂ he2_eq hW2
    ·
      set e1 : ℂ := ⟨(arcUnitReal 0 τ₁).1, (arcUnitReal 0 τ₁).2⟩
      set e2 : ℂ := ⟨(arcUnitReal 2 τ₂).1, (arcUnitReal 2 τ₂).2⟩
      have he1_n : ‖e1‖ = 1 := arcUnitReal_complex_norm 0 τ₁
      have he2_n : ‖e2‖ = 1 := arcUnitReal_complex_norm 2 τ₂
      have hw1_eq : (‖w1‖ : ℂ) * e1 = w1 := by rw [← he1_eq]; exact mul_div_cancel₀ w1 (Complex.ofReal_ne_zero.mpr hρ1_0.ne')
      have hw2_eq : (‖w2‖ : ℂ) * e2 = w2 := by rw [← he2_eq]; exact mul_div_cancel₀ w2 (Complex.ofReal_ne_zero.mpr hρ2_0.ne')
      have hM1 := checkM1_true
      have hu0_I : inIv u0 (0, ONE) := by unfold inIv ONE; constructor <;> linarith [hu0_b.1, hu0_b.2]
      have hu1_I : inIv u1 (0, ONE) := by unfold inIv ONE; constructor <;> linarith [hu1_b.1, hu1_b.2]
      have hu2_I : inIv u2 (0, ONE) := by unfold inIv ONE; constructor <;> linarith [hu2_b.1, hu2_b.2]
      have hτ1_I : inIv τ₁ (-TAUCAP_IV.2, TAUCAP_IV.2) := by
        unfold tauCapConst at hτ1_lo hτ1_hi; unfold inIv TAUCAP_IV ONE; constructor <;> linarith
      have hτ2_I : inIv τ₂ (-TAUCAP_IV.2, TAUCAP_IV.2) := by
        unfold tauCapConst at hτ2_lo hτ2_hi; unfold inIv TAUCAP_IV ONE; constructor <;> linarith
      have hρ1_ge : rhoLoConst ≤ ‖w1‖ := by
        by_contra hlt; push Not at hlt
        have hm1 := checkCornerRay5D_sound hM1.1 hu0_I hu1_I hu2_I inIv_zero hτ1_I (fun _ => rhoLoConst_in_RLO_IV)
        simp only [hs_u, hu_u, hv_u, ↓reduceIte] at hm1
        have hneg := evalP2Real_neg_of_le_rho hm1.1 hm1.2.1 hm1.2.2.1 hρ1_0 hlt.le hm1.2.2.2.2.1 hm1.2.2.2.2.2
        have hnn := univalentBloch_P2_nonneg hG ha3 hρ1_0 hρ1_M he1_n (hw1_eq.symm ▸ hw1_om) 256 1 104 (-2)
        linarith
      have hρ2_ge : rhoLoConst ≤ ‖w2‖ := by
        by_contra hlt; push Not at hlt
        have hm1 := checkCornerRay5D_sound hM1.2 hu0_I hu1_I hu2_I inIv_zero hτ2_I (fun _ => rhoLoConst_in_RLO_IV)
        simp only [hs_u, hu_u, hv_u, ↓reduceIte] at hm1
        have hneg := evalP2Real_neg_of_le_rho hm1.1 hm1.2.1 hm1.2.2.1 hρ2_0 hlt.le hm1.2.2.2.2.1 hm1.2.2.2.2.2
        have hnn := univalentBloch_P2_nonneg hG ha3 hρ2_0 hρ2_M he2_n (hw2_eq.symm ▸ hw2_om) 256 (-1) 95 2
        linarith
      have hpol1 := polar_p_hi_ge_norm he1_n (by rw [hw1_eq]; exact mem_closedBall_iff_norm.mp hw1)
      have hpol2 := polar_p_hi_ge_norm he2_n (by rw [hw2_eq]; exact mem_closedBall_iff_norm.mp hw2)
      have hre_cd : (c + (d : ℂ)).re = c.re + d := by simp
      have him_cd : (c + (d : ℂ)).im = c.im := by simp
      rw [hre_cd, him_cd] at hpol1 hpol2
      have hp1_rng := corner_p_hi_in_rho_range hs_cb hu_cb hv_cb hd ⟨hτ1_lo, hτ1_hi⟩ (Or.inl rfl)
      have hp2_rng := corner_p_hi_in_rho_range hs_cb hu_cb hv_cb hd ⟨hτ2_lo, hτ2_hi⟩ (Or.inr rfl)
      have hM2 := checkM2Global_sound hs_cb hu_cb hv_cb ⟨hτ1_lo, hτ1_hi⟩ ⟨hτ2_lo, hτ2_hi⟩
        hρ1_ge hpol1.2 hp1_rng.2.le hρ2_ge hpol2.2 hp2_rng.2.le
      have hw12_ne : (‖w1‖ : ℂ) * e1 ≠ (‖w2‖ : ℂ) * e2 := by
        intro heq
        have hre_eq := congrArg Complex.re heq
        simp only [Complex.re_ofReal_mul, e1, e2, arcUnitReal, beq_self_eq_true, ↓reduceIte,
          show (2 == 0) = false by decide, show (2 == 1) = false by decide, Bool.false_eq_true] at hre_eq
        have h1 : 0 < 1 - τ₁ ^ 2 := by unfold tauCapConst at hτ1_lo hτ1_hi; nlinarith only [hτ1_lo, hτ1_hi]
        have h2 : 0 < 1 - τ₂ ^ 2 := by unfold tauCapConst at hτ2_lo hτ2_hi; nlinarith only [hτ2_lo, hτ2_hi]
        have hp1 : 0 < ‖w1‖ * ((1 - τ₁ ^ 2) * (1 + τ₁ ^ 2)⁻¹) := mul_pos hρ1_0 (mul_pos h1 (inv_pos.mpr (by positivity)))
        have hp2 : 0 < ‖w2‖ * ((1 - τ₂ ^ 2) * (1 + τ₂ ^ 2)⁻¹) := mul_pos hρ2_0 (mul_pos h2 (inv_pos.mpr (by positivity)))
        linarith
      have hbe_le := univalentBloch_BE_evalBEReal_le_zero hG ha3 hρ1_0 hρ1_M hρ2_0 hρ2_M
        he1_n he2_n hw12_ne (hw1_eq.symm ▸ hw1_om) (hw2_eq.symm ▸ hw2_om) hM2.1
      have hM2_le := hM2.2
      dsimp only [c, e1, e2] at hM2_le hbe_le
      change evalBEReal s u v _ _ _ _ _ _ ≤ 0 at hbe_le
      linarith only [hBE, hM2_le, hbe_le]
  ·
    refine hmk c fun w hw => ?_
    by_contra hw_om
    have hw_cl : w ∈ closedBall (c + ((0 : ℝ) : ℂ)) RConst := by simpa using ball_subset_closedBall hw
    have hd0 : -deltaConst ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ deltaConst := by unfold deltaConst; constructor <;> norm_num
    obtain ⟨hρ0, hρM, _⟩ := homit_norm 0 hd0.1 hd0.2 w hw_cl hw_om
    set e : ℂ := w / (‖w‖ : ℂ)
    have he : ‖e‖ = 1 := by simp [e, Complex.norm_real, hρ0.ne']
    obtain ⟨arcId, harc_lt, τ, hτ1, hτ2, he_eq⟩ := circle_covered_by_four_arcs he
    have hext := hExt arcId harc_lt x0 x1 x2 τ hx0.1 hx0.2 hx1.1 hx1.2 hx2.1 hx2.2 hτ1 hτ2
    simp only [hs_eq, hu_eq, hv_eq] at hext
    rcases hext with hAcap | hC | hF2
    · linarith
    · exact hcorner hC
    · exact hkill 0 w hw_cl hw_om hρ0 hρM arcId τ he_eq (by simpa [add_zero] using hF2)

theorem c57c_univalent_bloch_lower_bound_of_covers
    (hExt : ExtCoverHolds) (hAux : Aux5DCoverHolds) (hSlide : Slide6DCoverHolds) :
    (1531 / 2500 : ℝ) ≤ univalentBlochConst :=
  univalentBlochConst_ge_of_forall_hasSchlichtDisk (by norm_num) fun _ hF hFinj hF0 _ hR =>
    hasSchlichtDisk_of_univalentBlochClass (R := RConst) (by unfold RConst; norm_num)
      (fun _ hG => univalentBlochClass_hasSchlichtDisk_of_covers hExt hAux hSlide hG)
      hF hFinj hF0 hR

end C57c
