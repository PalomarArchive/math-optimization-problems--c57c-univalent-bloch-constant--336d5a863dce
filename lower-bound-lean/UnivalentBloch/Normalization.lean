module

public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Basic.ENNReal.Real
import UnivalentBloch.Shards.Ext09
import UnivalentBloch.Shards.Ext04
import UnivalentBloch.Shards.Ext07
import UnivalentBloch.Shards.Ext05


@[expose] public section

namespace C57c

open Complex Metric Set Filter Topology Real


def HasSchlichtDisk (F : ℂ → ℂ) (R : ℝ) : Prop :=
  ∃ (c : ℂ) (U : Set ℂ), IsOpen U ∧ U ⊆ Metric.ball 0 1 ∧ Set.InjOn F U ∧
    Metric.ball c R ⊆ F '' U

noncomputable def blochRadius (F : ℂ → ℂ) : ENNReal :=
  ⨆ (R : ℝ) (_ : HasSchlichtDisk F R), ENNReal.ofReal R

noncomputable def univalentBlochConst : ℝ :=
  (⨅ (F : ℂ → ℂ) (_ : DifferentiableOn ℂ F (Metric.ball 0 1))
    (_ : Set.InjOn F (Metric.ball 0 1)) (_ : deriv F 0 = 1),
    blochRadius F).toReal


def InUnivalentBlochClass (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F (ball 0 1) ∧
  InjOn F (ball 0 1) ∧
  F 0 = 0 ∧
  deriv F 0 = 1 ∧
  ∀ z ∈ ball 0 1, (1 - ‖z‖ ^ 2) * ‖deriv F z‖ ≤ 1

noncomputable def taylorCoeff (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  ((k.factorial : ℂ)⁻¹) * iteratedDeriv k f 0

noncomputable def mobiusDisk (a w : ℂ) : ℂ :=
  (w + a) / (1 + starRingEnd ℂ a * w)

lemma mobiusDisk_denom_ne_zero {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 + starRingEnd ℂ a * w ≠ 0 := by
  intro h
  have h1 : ‖starRingEnd ℂ a * w‖ = 1 := by
    have : starRingEnd ℂ a * w = -1 := eq_neg_of_add_eq_zero_right h
    rw [this, norm_neg, norm_one]
  rw [norm_mul, Complex.norm_conj] at h1
  have h2 : ‖a‖ * ‖w‖ < 1 := by
    calc ‖a‖ * ‖w‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hw (norm_nonneg a)
      _ < 1 := by linarith
  linarith

lemma one_sub_norm_sq_mobiusDisk {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 - ‖mobiusDisk a w‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 + starRingEnd ℂ a * w‖ ^ 2 := by
  have hd : 1 + starRingEnd ℂ a * w ≠ 0 := mobiusDisk_denom_ne_zero ha hw
  have hd_pos : 0 < ‖1 + starRingEnd ℂ a * w‖ ^ 2 := by positivity
  simp only [mobiusDisk, norm_div, div_pow]
  rw [one_sub_div hd_pos.ne']
  congr 1
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [hsq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
  ring

lemma mobiusDisk_mapsTo_ball {a : ℂ} (ha : ‖a‖ < 1) :
    MapsTo (mobiusDisk a) (ball 0 1) (ball 0 1) := by
  intro w hw
  rw [mem_ball_zero_iff] at hw ⊢
  have h1 := one_sub_norm_sq_mobiusDisk ha hw.le
  have hnum : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    apply mul_pos <;> nlinarith [norm_nonneg a, norm_nonneg w]
  have hden : 0 < ‖1 + starRingEnd ℂ a * w‖ ^ 2 := by
    have := mobiusDisk_denom_ne_zero ha hw.le; positivity
  have hpos : 0 < 1 - ‖mobiusDisk a w‖ ^ 2 := h1 ▸ div_pos hnum hden
  nlinarith [norm_nonneg (mobiusDisk a w)]

lemma mobiusDisk_comp_neg {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    mobiusDisk (-a) (mobiusDisk a w) = w := by
  have hd1 : 1 + starRingEnd ℂ a * w ≠ 0 := mobiusDisk_denom_ne_zero ha hw.le
  have hmw : ‖mobiusDisk a w‖ < 1 := by
    simpa [mem_ball_zero_iff] using mobiusDisk_mapsTo_ball ha (mem_ball_zero_iff.mpr hw)
  have hd2 : 1 + starRingEnd ℂ (-a) * mobiusDisk a w ≠ 0 :=
    mobiusDisk_denom_ne_zero (by simpa using ha) hmw.le
  simp only [mobiusDisk, map_neg, neg_mul] at hd2 ⊢
  rw [div_eq_iff hd2]
  have hnum : (w + a) / (1 + starRingEnd ℂ a * w) + -a =
      (w * (1 - starRingEnd ℂ a * a)) / (1 + starRingEnd ℂ a * w) := by
    rw [eq_div_iff hd1, add_mul, div_mul_cancel₀ _ hd1]; ring
  have hden : 1 + -(starRingEnd ℂ a * ((w + a) / (1 + starRingEnd ℂ a * w))) =
      (1 - starRingEnd ℂ a * a) / (1 + starRingEnd ℂ a * w) := by
    rw [eq_div_iff hd1, add_mul, one_mul, neg_mul, mul_assoc, div_mul_cancel₀ _ hd1]; ring
  rw [hnum, hden]; ring

lemma mobiusDisk_injOn {a : ℂ} (ha : ‖a‖ < 1) :
    InjOn (mobiusDisk a) (ball 0 1) := by
  intro w₁ hw₁ w₂ hw₂ heq
  have h1 := mobiusDisk_comp_neg ha (mem_ball_zero_iff.mp hw₁)
  have h2 := mobiusDisk_comp_neg ha (mem_ball_zero_iff.mp hw₂)
  rw [← h1, ← h2, heq]

lemma hasDerivAt_mobiusDisk {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    HasDerivAt (mobiusDisk a) ((1 - (‖a‖ ^ 2 : ℂ)) / (1 + starRingEnd ℂ a * w) ^ 2) w := by
  have hd : 1 + starRingEnd ℂ a * w ≠ 0 := mobiusDisk_denom_ne_zero ha hw
  have hnum : HasDerivAt (fun z : ℂ => z + a) 1 w := (hasDerivAt_id w).add_const a
  have hden : HasDerivAt (fun z : ℂ => 1 + starRingEnd ℂ a * z) (starRingEnd ℂ a) w := by
    simpa using (hasDerivAt_id w).const_mul (starRingEnd ℂ a) |>.const_add (1 : ℂ)
  have hq : HasDerivAt (fun z : ℂ => (z + a) / (1 + starRingEnd ℂ a * z))
      ((1 * (1 + starRingEnd ℂ a * w) - (w + a) * starRingEnd ℂ a) /
        (1 + starRingEnd ℂ a * w) ^ 2) w :=
    hnum.fun_div hden hd
  have hnorm : (‖a‖ ^ 2 : ℂ) = a * starRingEnd ℂ a := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hval : (1 * (1 + starRingEnd ℂ a * w) - (w + a) * starRingEnd ℂ a) /
        (1 + starRingEnd ℂ a * w) ^ 2 =
      (1 - (‖a‖ ^ 2 : ℂ)) / (1 + starRingEnd ℂ a * w) ^ 2 := by
    rw [hnorm]; ring
  change HasDerivAt (fun z : ℂ => (z + a) / (1 + starRingEnd ℂ a * z)) _ w
  rwa [← hval]

lemma differentiableOn_mobiusDisk {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (mobiusDisk a) (ball 0 1) := fun _w hw =>
  (hasDerivAt_mobiusDisk ha (mem_ball_zero_iff.mp hw).le).differentiableAt.differentiableWithinAt

lemma isOpen_mobiusDisk_image {a : ℂ} (ha : ‖a‖ < 1) {U : Set ℂ} (hU : IsOpen U)
    (hU_sub : U ⊆ ball 0 1) : IsOpen (mobiusDisk a '' U) := by
  have heq : mobiusDisk a '' U = ball 0 1 ∩ mobiusDisk (-a) ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp (hU_sub hw)
      exact ⟨mobiusDisk_mapsTo_ball ha (hU_sub hw), by
        simpa [mem_preimage, mobiusDisk_comp_neg ha hw1] using hw⟩
    · rintro ⟨hz, hpre⟩
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      refine ⟨mobiusDisk (-a) z, hpre, ?_⟩
      have ha' : ‖-a‖ < 1 := by simpa using ha
      have := mobiusDisk_comp_neg ha' hz1
      simpa using this
  rw [heq]
  have hcont : ContinuousOn (mobiusDisk (-a)) (ball 0 1) :=
    (differentiableOn_mobiusDisk (by simpa using ha)).continuousOn
  exact hcont.isOpen_inter_preimage isOpen_ball hU

theorem hasSchlichtDisk_of_univalentBlochClass {R : ℝ} (hR : 0 < R)
    (hB : ∀ G : ℂ → ℂ, InUnivalentBlochClass G → HasSchlichtDisk G R)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) (hF_inj : InjOn F (ball 0 1))
    (hF0 : deriv F 0 = 1) {r : ℝ} (hr : r < R) : HasSchlichtDisk F r := by
  by_cases hr0 : r ≤ 0
  · refine ⟨0, ∅, isOpen_empty, empty_subset _, injOn_empty F, ?_⟩
    have : ball (0 : ℂ) r = ∅ := Metric.ball_eq_empty.mpr hr0
    rw [this]; exact empty_subset _
  push Not at hr0
  obtain ⟨ρ, hρ_gt, hρ_lt⟩ := exists_between (show r / R < 1 by rwa [div_lt_one hR])
  have hρ_pos : 0 < ρ := lt_trans (div_pos hr0 hR) hρ_gt
  set Fρ : ℂ → ℂ := fun z => F ((ρ : ℂ) * z) / (ρ : ℂ)
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
  have hFρ_diff : DifferentiableOn ℂ Fρ (ball 0 (1 / ρ)) := by
    intro z hz
    have hρz : (ρ : ℂ) * z ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      calc ρ * ‖z‖ < ρ * (1 / ρ) := mul_lt_mul_of_pos_left hz hρ_pos
        _ = 1 := mul_one_div_cancel hρ_pos.ne'
    have h1 : DifferentiableAt ℂ F ((ρ : ℂ) * z) := hF.differentiableAt (isOpen_ball.mem_nhds hρz)
    have h2 : DifferentiableAt ℂ (fun w : ℂ => (ρ : ℂ) * w) z := differentiableAt_id.const_mul _
    exact ((h1.comp z h2).div_const (ρ : ℂ)).differentiableWithinAt
  have hFρ_deriv : ∀ z ∈ ball 0 (1 / ρ), deriv Fρ z = deriv F ((ρ : ℂ) * z) := by
    intro z hz
    have hρz : (ρ : ℂ) * z ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      calc ρ * ‖z‖ < ρ * (1 / ρ) := mul_lt_mul_of_pos_left hz hρ_pos
        _ = 1 := mul_one_div_cancel hρ_pos.ne'
    have h1 : HasDerivAt F (deriv F ((ρ : ℂ) * z)) ((ρ : ℂ) * z) :=
      (hF.differentiableAt (isOpen_ball.mem_nhds hρz)).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => (ρ : ℂ) * w) (ρ : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (ρ : ℂ)
    have h3 := (h1.comp z h2).div_const (ρ : ℂ)
    simpa [Fρ, mul_div_cancel_right₀ _ hρ_ne] using h3.deriv
  have hFρ_inj : InjOn Fρ (ball 0 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 : (ρ : ℂ) * z₁ ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hz₁ ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      nlinarith
    have h2 : (ρ : ℂ) * z₂ ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hz₂ ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      nlinarith
    have hFeq : F ((ρ : ℂ) * z₁) = F ((ρ : ℂ) * z₂) := (div_left_inj₀ hρ_ne).mp heq
    exact mul_left_cancel₀ hρ_ne (hF_inj h1 h2 hFeq)
  have hcl_sub : closedBall (0 : ℂ) 1 ⊆ ball 0 (1 / ρ) := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt hz ((one_lt_div hρ_pos).mpr hρ_lt)
  set m : ℂ → ℝ := fun z => (1 - ‖z‖ ^ 2) * ‖deriv Fρ z‖
  have hm_cont : ContinuousOn m (closedBall 0 1) := by
    have hd_cont : ContinuousOn (deriv Fρ) (closedBall 0 1) :=
      ((hFρ_diff.deriv isOpen_ball).continuousOn).mono hcl_sub
    exact ((continuousOn_const.sub (continuous_norm.continuousOn.pow 2)).mul hd_cont.norm)
  obtain ⟨a, ha_cl, ha_max⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn (nonempty_closedBall.mpr zero_le_one) hm_cont
  have h0_mem : (0 : ℂ) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  have hm0 : m 0 = 1 := by
    have h0_ball : (0 : ℂ) ∈ ball 0 (1 / ρ) := hcl_sub h0_mem
    simp [m, hFρ_deriv 0 h0_ball, hF0]
  have hM_ge : 1 ≤ m a := hm0 ▸ ha_max h0_mem
  have ha_norm_lt : ‖a‖ < 1 := by
    have hle : ‖a‖ ≤ 1 := mem_closedBall_zero_iff.mp ha_cl
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso; have : m a = 0 := by simp [m, heq]
      linarith
  have h1a_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hFρ'_ne : deriv Fρ a ≠ 0 := by
    intro h0; have : m a = 0 := by simp [m, h0]
    linarith
  set scale : ℂ := ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * deriv Fρ a
  have hscale_ne : scale ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr h1a_pos.ne') hFρ'_ne
  have hscale_norm : ‖scale‖ = m a := by
    simp only [scale, m, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1a_pos.le]
  set G : ℂ → ℂ := fun w => (Fρ (mobiusDisk a w) - Fρ a) / scale
  have hG_deriv : ∀ w ∈ ball 0 1,
      HasDerivAt G (deriv Fρ (mobiusDisk a w) /
        (deriv Fρ a * (1 + starRingEnd ℂ a * w) ^ 2)) w := by
    intro w hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hτw : mobiusDisk a w ∈ ball 0 1 := mobiusDisk_mapsTo_ball ha_norm_lt hw
    have hF1 : HasDerivAt Fρ (deriv Fρ (mobiusDisk a w)) (mobiusDisk a w) :=
      (hFρ_diff.differentiableAt (isOpen_ball.mem_nhds (hcl_sub (ball_subset_closedBall hτw)))).hasDerivAt
    have hτ1 := hasDerivAt_mobiusDisk ha_norm_lt hw1.le
    have hcomp := ((hF1.comp w hτ1).sub_const (Fρ a)).div_const scale
    have hval : deriv Fρ (mobiusDisk a w) * ((1 - (‖a‖ ^ 2 : ℂ)) / (1 + starRingEnd ℂ a * w) ^ 2) / scale =
        deriv Fρ (mobiusDisk a w) / (deriv Fρ a * (1 + starRingEnd ℂ a * w) ^ 2) := by
      have h1a_c : (1 - (‖a‖ ^ 2 : ℂ)) ≠ 0 := by
        have := Complex.ofReal_ne_zero.mpr h1a_pos.ne'
        simpa using this
      simp only [scale, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
      field_simp [h1a_c, hFρ'_ne]
    simpa only [G, Function.comp_def, hval] using hcomp
  have hG_inj : InjOn G (ball 0 1) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hsub : Fρ (mobiusDisk a w₁) - Fρ a = Fρ (mobiusDisk a w₂) - Fρ a :=
      (div_left_inj₀ hscale_ne).mp heq
    have hFeq : Fρ (mobiusDisk a w₁) = Fρ (mobiusDisk a w₂) := sub_left_inj.mp hsub
    have hmeq := hFρ_inj (mobiusDisk_mapsTo_ball ha_norm_lt hw₁)
      (mobiusDisk_mapsTo_ball ha_norm_lt hw₂) hFeq
    exact mobiusDisk_injOn ha_norm_lt hw₁ hw₂ hmeq
  have hG_bloch : InUnivalentBlochClass G := by
    refine ⟨fun w hw => (hG_deriv w hw).differentiableAt.differentiableWithinAt, hG_inj, ?_, ?_, ?_⟩
    · simp [G, mobiusDisk]
    · have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
      have := (hG_deriv 0 h0).deriv
      simp [mobiusDisk, hFρ'_ne] at this ⊢
      exact this
    · intro w hw
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      rw [(hG_deriv w hw).deriv]
      have hd_ne : 1 + starRingEnd ℂ a * w ≠ 0 := mobiusDisk_denom_ne_zero ha_norm_lt hw1.le
      have h1 := one_sub_norm_sq_mobiusDisk ha_norm_lt hw1.le
      have hτ_cl : mobiusDisk a w ∈ closedBall 0 1 :=
        ball_subset_closedBall (mobiusDisk_mapsTo_ball ha_norm_lt hw)
      have hmax_w : m (mobiusDisk a w) ≤ m a := ha_max hτ_cl
      have hrel : (1 - ‖w‖ ^ 2) * ‖deriv Fρ (mobiusDisk a w) /
            (deriv Fρ a * (1 + starRingEnd ℂ a * w) ^ 2)‖ =
          m (mobiusDisk a w) / m a := by
        simp only [m, norm_div, norm_mul, norm_pow]
        rw [h1]
        have hd2 : ‖1 + starRingEnd ℂ a * w‖ ^ 2 ≠ 0 := by positivity
        have hF'_n : ‖deriv Fρ a‖ ≠ 0 := norm_ne_zero_iff.mpr hFρ'_ne
        field_simp [h1a_pos.ne', hd2, hF'_n]
      rw [hrel]
      exact (div_le_one (by linarith)).mpr hmax_w
  rcases hB G hG_bloch with ⟨c, U, hU_open, hU_sub, hG_injU, hball⟩
  set V : Set ℂ := (fun z : ℂ => (ρ : ℂ) * z) '' (mobiusDisk a '' U)
  have hV_open : IsOpen V := by
    have hU' : IsOpen (mobiusDisk a '' U) := isOpen_mobiusDisk_image ha_norm_lt hU_open hU_sub
    exact (Homeomorph.mulLeft₀ (ρ : ℂ) hρ_ne).isOpenMap _ hU'
  have hV_sub : V ⊆ ball 0 1 := by
    rintro _ ⟨z, ⟨w, hw, rfl⟩, rfl⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    have hτw : ‖mobiusDisk a w‖ < 1 :=
      mem_ball_zero_iff.mp (mobiusDisk_mapsTo_ball ha_norm_lt (hU_sub hw))
    nlinarith
  have hscale_ρ : (ρ : ℂ) * scale ≠ 0 := mul_ne_zero hρ_ne hscale_ne
  have hF_eq : ∀ w ∈ ball 0 1,
      F ((ρ : ℂ) * mobiusDisk a w) = ((ρ : ℂ) * scale) * G w + (ρ : ℂ) * Fρ a := by
    intro w _; simp only [G, Fρ]; field_simp [hρ_ne, hscale_ne]; ring
  have hV_inj : InjOn F V := hF_inj.mono hV_sub
  refine ⟨((ρ : ℂ) * scale) * c + (ρ : ℂ) * Fρ a, V, hV_open, hV_sub, hV_inj, ?_⟩
  intro y hy
  have hr_le : r ≤ ‖(ρ : ℂ) * scale‖ * R := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, hscale_norm]
    have h1 : r < ρ * R := (div_lt_iff₀ hR).mp hρ_gt
    nlinarith
  set y' : ℂ := ((ρ : ℂ) * scale)⁻¹ * (y - (ρ : ℂ) * Fρ a)
  have hy' : y' ∈ ball c R := by
    rw [mem_ball_iff_norm] at hy ⊢
    have hdiff : y' - c = ((ρ : ℂ) * scale)⁻¹ * (y - (((ρ : ℂ) * scale) * c + (ρ : ℂ) * Fρ a)) := by
      simp only [y']; field_simp [hscale_ρ]; ring
    rw [hdiff, norm_mul, norm_inv]
    have hsn : 0 < ‖(ρ : ℂ) * scale‖ := norm_pos_iff.mpr hscale_ρ
    calc ‖(ρ : ℂ) * scale‖⁻¹ * ‖y - (((ρ : ℂ) * scale) * c + (ρ : ℂ) * Fρ a)‖
        < ‖(ρ : ℂ) * scale‖⁻¹ * r := by gcongr
      _ ≤ ‖(ρ : ℂ) * scale‖⁻¹ * (‖(ρ : ℂ) * scale‖ * R) := by gcongr
      _ = R := by field_simp [hsn.ne']
  rcases hball hy' with ⟨w, hw, hGw⟩
  refine ⟨(ρ : ℂ) * mobiusDisk a w, ⟨mobiusDisk a w, ⟨w, hw, rfl⟩, rfl⟩, ?_⟩
  rw [hF_eq w (hU_sub hw), hGw]
  simp only [y']; field_simp [hscale_ρ]; ring

theorem univalentBlochConst_ge_of_forall_hasSchlichtDisk {R : ℝ} (hR : 0 ≤ R)
    (hAll : ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) → InjOn F (ball 0 1) →
      deriv F 0 = 1 → ∀ r : ℝ, r < R → HasSchlichtDisk F r) :
    R ≤ univalentBlochConst := by
  have hid_radius : blochRadius id ≤ 1 := by
    unfold blochRadius
    refine iSup₂_le fun r hr => ?_
    rcases hr with ⟨c, U, _, hU_sub, _, hball⟩
    have hr1 : r ≤ 1 := by
      by_contra hlt
      push Not at hlt
      let δ : ℝ := (r + 1) / 2
      have hδ_def : δ = (r + 1) / 2 := rfl
      have hδ_gt : 1 < δ := by linarith
      have hδ_lt : δ < r := by linarith
      have hδ_pos : 0 ≤ δ := by linarith
      have hp1 : c + (δ : ℂ) ∈ ball c r := by
        rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hδ_pos]
        exact hδ_lt
      have hp2 : c - (δ : ℂ) ∈ ball c r := by
        rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg hδ_pos]
        exact hδ_lt
      have hm1 : c + (δ : ℂ) ∈ ball (0 : ℂ) 1 := by
        rcases hball hp1 with ⟨w, hw, rfl⟩; exact hU_sub hw
      have hm2 : c - (δ : ℂ) ∈ ball (0 : ℂ) 1 := by
        rcases hball hp2 with ⟨w, hw, rfl⟩; exact hU_sub hw
      rw [mem_ball_zero_iff] at hm1 hm2
      have h2δ : ‖(2 * δ : ℂ)‖ ≤ ‖c + (δ : ℂ)‖ + ‖c - (δ : ℂ)‖ := by
        have : (2 * δ : ℂ) = (c + (δ : ℂ)) - (c - (δ : ℂ)) := by ring
        rw [this]; exact norm_sub_le _ _
      have h2δ' : ‖(2 * δ : ℂ)‖ = 2 * δ := by
        rw [show (2 * δ : ℂ) = ((2 * δ : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    exact ENNReal.ofReal_le_one.mpr hr1
  have hinf_ne_top :
      (⨅ (F : ℂ → ℂ) (_ : DifferentiableOn ℂ F (ball 0 1)) (_ : InjOn F (ball 0 1))
        (_ : deriv F 0 = 1), blochRadius F) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc (⨅ (F : ℂ → ℂ) (_ : DifferentiableOn ℂ F (ball 0 1)) (_ : InjOn F (ball 0 1))
            (_ : deriv F 0 = 1), blochRadius F)
        ≤ ⨅ (_ : DifferentiableOn ℂ id (ball 0 1)) (_ : InjOn id (ball 0 1))
            (_ : deriv id 0 = 1), blochRadius id := iInf_le _ id
      _ ≤ ⨅ (_ : InjOn id (ball 0 1)) (_ : deriv id 0 = 1), blochRadius id :=
          iInf_le _ differentiableOn_id
      _ ≤ ⨅ (_ : deriv id 0 = 1), blochRadius id := iInf_le _ (injOn_id _)
      _ ≤ blochRadius id := iInf_le _ (by simp)
      _ ≤ 1 := hid_radius
  have hinf_ge : ENNReal.ofReal R ≤
      ⨅ (F : ℂ → ℂ) (_ : DifferentiableOn ℂ F (ball 0 1)) (_ : InjOn F (ball 0 1))
        (_ : deriv F 0 = 1), blochRadius F := by
    refine le_iInf fun F => le_iInf fun hF => le_iInf fun hFinj => le_iInf fun hF0 => ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    by_cases hR0 : R = 0
    · simp [hR0]
    have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    by_cases hε_top : ε = ⊤
    · simp [hε_top]
    set δ : ℝ := min (R / 2) (ε.toReal / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hRpos) (half_pos (ENNReal.toReal_pos hε.ne' hε_top))
    have hsch : HasSchlichtDisk F (R - δ) := hAll F hF hFinj hF0 (R - δ) (by linarith)
    have hle_rad : ENNReal.ofReal (R - δ) ≤ blochRadius F :=
      le_iSup₂_of_le (R - δ) hsch le_rfl
    have hδ_le_ε : ENNReal.ofReal δ ≤ ε := by
      calc ENNReal.ofReal δ ≤ ENNReal.ofReal ε.toReal :=
            ENNReal.ofReal_le_ofReal (le_trans (min_le_right _ _)
              (by linarith [ENNReal.toReal_nonneg (a := ε)]))
        _ = ε := ENNReal.ofReal_toReal hε_top
    calc ENNReal.ofReal R = ENNReal.ofReal ((R - δ) + δ) := by rw [sub_add_cancel]
      _ = ENNReal.ofReal (R - δ) + ENNReal.ofReal δ :=
          ENNReal.ofReal_add (by linarith [min_le_left (R / 2) (ε.toReal / 2)]) hδ_pos.le
      _ ≤ blochRadius F + ε := add_le_add hle_rad hδ_le_ε
  unfold univalentBlochConst
  calc R = (ENNReal.ofReal R).toReal := (ENNReal.toReal_ofReal hR).symm
    _ ≤ _ := ENNReal.toReal_mono hinf_ne_top hinf_ge


lemma deriv_differentiableOn {F : ℂ → ℂ} (hF : InUnivalentBlochClass F) :
    DifferentiableOn ℂ (deriv F) (ball 0 1) :=
  hF.1.deriv isOpen_ball

lemma iteratedDeriv_differentiableOn {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (n : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv n f) (ball 0 1) := by
  induction n with
  | zero => simpa using hf
  | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv isOpen_ball

lemma taylorCoeff_succ_eq_deriv (F : ℂ → ℂ) (k : ℕ) :
    taylorCoeff F (k + 1) = taylorCoeff (deriv F) k / ((k + 1 : ℕ) : ℂ) := by
  unfold taylorCoeff
  rw [iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk1, hkf]

lemma bloch_deriv_deriv_zero {F : ℂ → ℂ} (hF : InUnivalentBlochClass F) :
    deriv (deriv F) 0 = 0 := by
  set f := deriv F
  have hf : DifferentiableOn ℂ f (ball 0 1) := deriv_differentiableOn hF
  have hf0 : f 0 = 1 := hF.2.2.2.1
  have hbound : ∀ z ∈ ball 0 1, (1 - ‖z‖ ^ 2) * ‖f z‖ ≤ 1 := hF.2.2.2.2
  by_contra hne
  set u : ℂ := starRingEnd ℂ (deriv f 0) / (‖deriv f 0‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_ne_zero_iff.mpr hne]
  have hprod : deriv f 0 * u = (‖deriv f 0‖ : ℂ) := by
    simp only [u]
    have h1 : deriv f 0 * starRingEnd ℂ (deriv f 0) = (‖deriv f 0‖ ^ 2 : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    have hne_r : (‖deriv f 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)
    calc deriv f 0 * (starRingEnd ℂ (deriv f 0) / (‖deriv f 0‖ : ℂ))
        = (deriv f 0 * starRingEnd ℂ (deriv f 0)) / (‖deriv f 0‖ : ℂ) := by ring
      _ = (‖deriv f 0‖ ^ 2 : ℂ) / (‖deriv f 0‖ : ℂ) := by rw [h1]
      _ = (‖deriv f 0‖ : ℂ) := by field_simp [hne_r]
  set g : ℂ → ℂ := fun w => f (w * u)
  have hg_deriv : HasDerivAt g (deriv f 0 * u) 0 := by
    have hfd : HasDerivAt f (deriv f 0) (0 * u) := by
      simpa using (hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    have hwu : HasDerivAt (fun w : ℂ => w * u) u 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const u
    simpa [g, Function.comp_def] using hfd.comp (0 : ℂ) hwu
  have hre_deriv : HasDerivAt (fun t : ℝ => (g (t : ℂ)).re) ‖deriv f 0‖ 0 := by
    have h1 : HasDerivAt (fun t : ℝ => g (t : ℂ)) (deriv f 0 * u) 0 := hg_deriv.comp_ofReal
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    simpa [Function.comp_def, hprod] using h2
  set φ : ℝ → ℝ := fun t => (1 - t ^ 2) * (g (t : ℂ)).re
  have hφ_deriv : HasDerivAt φ ‖deriv f 0‖ 0 := by
    have hpoly : HasDerivAt (fun t : ℝ => 1 - t ^ 2) 0 0 := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).fun_pow 2
      simpa using hsq.const_sub (1 : ℝ)
    simpa [φ, g, hf0] using hpoly.fun_mul hre_deriv
  have hφ_le : ∀ t ∈ Ioo (-1 : ℝ) 1, φ t ≤ φ 0 := by
    intro t ht
    have htz : (t : ℂ) * u ∈ ball 0 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, hu_norm, mul_one, Real.norm_eq_abs]
      exact abs_lt.mpr ht
    have h1 : (1 - t ^ 2) * ‖f ((t : ℂ) * u)‖ ≤ 1 := by
      have hb := hbound ((t : ℂ) * u) htz
      have hnt : ‖(t : ℂ) * u‖ ^ 2 = t ^ 2 := by
        rw [norm_mul, Complex.norm_real, hu_norm, mul_one, Real.norm_eq_abs, sq_abs]
      rwa [hnt] at hb
    have h2 : (1 - t ^ 2) * (f ((t : ℂ) * u)).re ≤ (1 - t ^ 2) * ‖f ((t : ℂ) * u)‖ := by
      apply mul_le_mul_of_nonneg_left (Complex.re_le_norm _)
      nlinarith [ht.1, ht.2]
    simpa [φ, g, hf0] using le_trans h2 h1
  have hloc : IsLocalMax φ 0 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with t ht
    exact hφ_le t ht
  exact hne (norm_eq_zero.mp (hloc.hasDerivAt_eq_zero hφ_deriv))

lemma univalentBloch_taylorCoeff_two_zero {F : ℂ → ℂ} (hF : InUnivalentBlochClass F) :
    taylorCoeff F 2 = 0 := by
  rw [taylorCoeff_succ_eq_deriv]
  simp [taylorCoeff, bloch_deriv_deriv_zero hF]

lemma bloch_deriv_coeff_two_norm_le_one {F : ℂ → ℂ} (hF : InUnivalentBlochClass F) :
    ‖taylorCoeff (deriv F) 2‖ ≤ 1 := by
  set f := deriv F
  have hf : DifferentiableOn ℂ f (ball 0 1) := deriv_differentiableOn hF
  have hf0 : f 0 = 1 := hF.2.2.2.1
  have hf'0 : deriv f 0 = 0 := bloch_deriv_deriv_zero hF
  set q1 : ℂ → ℂ := dslope f 0
  have hq1_diff : DifferentiableOn ℂ q1 (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hf
  have hq1_0 : q1 0 = 0 := by simp [q1, dslope_same, hf'0]
  set q2 : ℂ → ℂ := dslope q1 0
  have hq2_diff : DifferentiableOn ℂ q2 (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hq1_diff
  have hf_eq : ∀ z : ℂ, f z = 1 + z ^ 2 * q2 z := by
    intro z
    have h1 : z * q1 z = f z - f 0 := by simpa [q1, smul_eq_mul] using sub_smul_dslope f 0 z
    have h2 : z * q2 z = q1 z - q1 0 := by simpa [q2, smul_eq_mul] using sub_smul_dslope q1 0 z
    rw [hf0] at h1; rw [hq1_0, sub_zero] at h2
    calc f z = 1 + z * q1 z := by linear_combination -h1
      _ = 1 + z * (z * q2 z) := by rw [h2]
      _ = 1 + z ^ 2 * q2 z := by ring
  have hq2_zero : q2 0 = taylorCoeff f 2 := by
    have hderiv_f : ∀ z ∈ ball 0 1, deriv f z = 2 * z * q2 z + z ^ 2 * deriv q2 z := by
      intro z hz
      have hq2a := (hq2_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hsq : HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by
        simpa [pow_one] using (hasDerivAt_id z).fun_pow 2
      have hf' : HasDerivAt (fun w : ℂ => 1 + w ^ 2 * q2 w) (2 * z * q2 z + z ^ 2 * deriv q2 z) z := by
        simpa using (hsq.fun_mul hq2a).const_add (1 : ℂ)
      have heq_f : f = fun w => 1 + w ^ 2 * q2 w := funext hf_eq
      rw [heq_f]; exact hf'.deriv
    have hderiv_ev : deriv f =ᶠ[𝓝 0] (fun z => 2 * z * q2 z + z ^ 2 * deriv q2 z) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
      exact hderiv_f z hz
    have hq2d' : DifferentiableAt ℂ (deriv q2) 0 :=
      (hq2_diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hq2a0 := (hq2_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    have hterm1 : HasDerivAt (fun z : ℂ => 2 * z * q2 z) (2 * q2 0) 0 := by
      have h2z : HasDerivAt (fun z : ℂ => 2 * z) 2 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul 2
      simpa using h2z.fun_mul hq2a0
    have hterm2 : HasDerivAt (fun z : ℂ => z ^ 2 * deriv q2 z) 0 0 := by
      have hsq : HasDerivAt (fun z : ℂ => z ^ 2) 0 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).fun_pow 2
      simpa using hsq.fun_mul hq2d'.hasDerivAt
    have hdd : deriv (deriv f) 0 = 2 * q2 0 := by
      rw [hderiv_ev.deriv_eq]
      simpa using (hterm1.fun_add hterm2).deriv
    rw [taylorCoeff, iteratedDeriv_succ, iteratedDeriv_one, hdd]
    simp only [Nat.factorial_two, Nat.cast_ofNat]
    ring
  rw [← hq2_zero]
  by_cases hq0 : q2 0 = 0
  · simp [hq0]
  set θ : ℝ := -(Complex.arg (q2 0)) / 2
  set u : ℂ := Complex.exp ((θ : ℂ) * I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hu_sq : u ^ 2 * q2 0 = (‖q2 0‖ : ℂ) := by
    have h1 : u ^ 2 = Complex.exp ((-(Complex.arg (q2 0)) : ℂ) * I) := by
      simp only [u, ← Complex.exp_nat_mul]
      congr 1; simp only [θ]; push_cast; ring
    rw [h1]
    have hpolar := Complex.norm_mul_exp_arg_mul_I (q2 0)
    calc Complex.exp ((-(Complex.arg (q2 0)) : ℂ) * I) * q2 0
        = Complex.exp ((-(Complex.arg (q2 0)) : ℂ) * I) *
            ((‖q2 0‖ : ℂ) * Complex.exp ((Complex.arg (q2 0) : ℂ) * I)) := by rw [hpolar]
      _ = (‖q2 0‖ : ℂ) * (Complex.exp ((-(Complex.arg (q2 0)) : ℂ) * I) *
            Complex.exp ((Complex.arg (q2 0) : ℂ) * I)) := by ring
      _ = (‖q2 0‖ : ℂ) * Complex.exp 0 := by rw [← Complex.exp_add]; simp
      _ = (‖q2 0‖ : ℂ) := by simp
  have hle_t : ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t ^ 2) * (u ^ 2 * q2 ((t : ℂ) * u)).re ≤ 1 := by
    intro t ht
    have htz : (t : ℂ) * u ∈ ball 0 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, hu_norm, mul_one,
        Real.norm_of_nonneg ht.1.le]
      exact ht.2
    have hnt : ‖(t : ℂ) * u‖ ^ 2 = t ^ 2 := by
      rw [norm_mul, Complex.norm_real, hu_norm, mul_one, Real.norm_of_nonneg ht.1.le]
    have hb : (1 - t ^ 2) * (f ((t : ℂ) * u)).re ≤ 1 := by
      have h1 := hF.2.2.2.2 ((t : ℂ) * u) htz
      rw [hnt] at h1
      exact le_trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by nlinarith [ht.1, ht.2])) h1
    have hre : (f ((t : ℂ) * u)).re = 1 + t ^ 2 * (u ^ 2 * q2 ((t : ℂ) * u)).re := by
      rw [hf_eq ((t : ℂ) * u)]
      have : ((t : ℂ) * u) ^ 2 * q2 ((t : ℂ) * u) = ((t ^ 2 : ℝ) : ℂ) * (u ^ 2 * q2 ((t : ℂ) * u)) := by
        push_cast; ring
      rw [this, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul]
    rw [hre] at hb
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht.1
    nlinarith
  have htend : Tendsto (fun t : ℝ => (1 - t ^ 2) * (u ^ 2 * q2 ((t : ℂ) * u)).re)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 - 0 ^ 2) * (u ^ 2 * q2 (((0 : ℝ) : ℂ) * u)).re)) := by
    have hq2c : ContinuousAt q2 (((0 : ℝ) : ℂ) * u) := by
      simpa using (hq2_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).continuousAt
    have htu : ContinuousAt (fun t : ℝ => (t : ℂ) * u) 0 :=
      (Complex.continuous_ofReal.mul continuous_const).continuousAt
    have hc1 : ContinuousAt (fun t : ℝ => (u ^ 2 * q2 ((t : ℂ) * u)).re) 0 :=
      Complex.continuous_re.continuousAt.comp
        (continuousAt_const.mul (ContinuousAt.comp (g := q2) (f := fun t : ℝ => (t : ℂ) * u) hq2c htu))
    have hc2 : ContinuousAt (fun t : ℝ => (1 - t ^ 2) * (u ^ 2 * q2 ((t : ℂ) * u)).re) 0 :=
      (continuousAt_const.sub (continuousAt_id.pow 2)).mul hc1
    exact hc2.continuousWithinAt
  have hlim_le : (1 - (0 : ℝ) ^ 2) * (u ^ 2 * q2 (((0 : ℝ) : ℂ) * u)).re ≤ 1 :=
    le_of_tendsto htend (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
      exact hle_t t ht)
  simpa [hu_sq] using hlim_le

lemma univalentBloch_taylorCoeff_three_norm_le {F : ℂ → ℂ} (hF : InUnivalentBlochClass F) :
    ‖taylorCoeff F 3‖ ≤ 1 / 3 := by
  rw [taylorCoeff_succ_eq_deriv, norm_div]
  have h2 := bloch_deriv_coeff_two_norm_le_one hF
  have h3 : ‖((3 : ℕ) : ℂ)‖ = 3 := by norm_num
  rw [h3]
  linarith

lemma univalentBloch_rotate {F : ℂ → ℂ} (hF : InUnivalentBlochClass F) (τ : ℝ) :
    let u : ℂ := Complex.exp ((τ : ℂ) * I)
    let G : ℂ → ℂ := fun z => starRingEnd ℂ u * F (u * z)
    InUnivalentBlochClass G ∧
    (∀ R : ℝ, HasSchlichtDisk G R → HasSchlichtDisk F R) ∧
    ∀ k : ℕ, taylorCoeff (deriv G) k = u ^ k * taylorCoeff (deriv F) k := by
  intro u G
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I τ
  have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm
  have huc_ne : starRingEnd ℂ u ≠ 0 := by simpa using hu_ne
  have hu_mul_conj : starRingEnd ℂ u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]; norm_num
  have hG_deriv : ∀ z ∈ ball 0 1, HasDerivAt G (deriv F (u * z)) z := by
    intro z hz
    have huz : u * z ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hz ⊢; rw [norm_mul, hu_norm, one_mul]; exact hz
    have h1 := (hF.1.differentiableAt (isOpen_ball.mem_nhds huz)).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => u * w) u z := by simpa using (hasDerivAt_id z).const_mul u
    have h3 := (h1.comp z h2).const_mul (starRingEnd ℂ u)
    have hval : starRingEnd ℂ u * (deriv F (u * z) * u) = deriv F (u * z) := by
      calc starRingEnd ℂ u * (deriv F (u * z) * u) = (starRingEnd ℂ u * u) * deriv F (u * z) := by ring
        _ = deriv F (u * z) := by rw [hu_mul_conj, one_mul]
    simpa only [G, Function.comp_def, hval] using h3
  have hG_inj : InjOn G (ball 0 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hu1 : u * z₁ ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hz₁ ⊢; rw [norm_mul, hu_norm, one_mul]; exact hz₁
    have hu2 : u * z₂ ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hz₂ ⊢; rw [norm_mul, hu_norm, one_mul]; exact hz₂
    have hFeq : F (u * z₁) = F (u * z₂) := mul_left_cancel₀ huc_ne heq
    exact mul_left_cancel₀ hu_ne (hF.2.1 hu1 hu2 hFeq)
  have hG_bloch : InUnivalentBlochClass G := by
    refine ⟨fun z hz => (hG_deriv z hz).differentiableAt.differentiableWithinAt, hG_inj, ?_, ?_, ?_⟩
    · simp [G, hF.2.2.1]
    · rw [(hG_deriv 0 (mem_ball_self zero_lt_one)).deriv]; simp [hF.2.2.2.1]
    · intro z hz
      rw [(hG_deriv z hz).deriv]
      have huz : u * z ∈ ball 0 1 := by
        rw [mem_ball_zero_iff] at hz ⊢; rw [norm_mul, hu_norm, one_mul]; exact hz
      have hb := hF.2.2.2.2 (u * z) huz
      rwa [norm_mul, hu_norm, one_mul] at hb
  have hG_sch : ∀ R : ℝ, HasSchlichtDisk G R → HasSchlichtDisk F R := by
    rintro R ⟨c, U, hU_open, hU_sub, hG_injU, hball⟩
    refine ⟨u * c, (fun z : ℂ => u * z) '' U,
      (Homeomorph.mulLeft₀ u hu_ne).isOpenMap U hU_open, ?_, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      rw [mem_ball_zero_iff, norm_mul, hu_norm, one_mul]; exact mem_ball_zero_iff.mp (hU_sub hw)
    · rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ hFeq
      have hGeq : G w₁ = G w₂ := by simp only [G, hFeq]
      rw [hG_injU hw₁ hw₂ hGeq]
    · intro y hy
      have hy' : starRingEnd ℂ u * y ∈ ball c R := by
        rw [mem_ball_iff_norm] at hy ⊢
        have hdiff : starRingEnd ℂ u * y - c = starRingEnd ℂ u * (y - u * c) := by
          calc starRingEnd ℂ u * y - c = starRingEnd ℂ u * y - (starRingEnd ℂ u * u) * c := by
                rw [hu_mul_conj, one_mul]
            _ = starRingEnd ℂ u * (y - u * c) := by ring
        rw [hdiff, norm_mul, Complex.norm_conj, hu_norm, one_mul]; exact hy
      rcases hball hy' with ⟨w, hw, hGw⟩
      refine ⟨u * w, ⟨w, hw, rfl⟩, ?_⟩
      have hu_conj_mul : u * starRingEnd ℂ u = 1 := by rw [mul_comm, hu_mul_conj]
      have hFu : F (u * w) = u * G w := by
        simp only [G]
        calc F (u * w) = (u * starRingEnd ℂ u) * F (u * w) := by rw [hu_conj_mul, one_mul]
          _ = u * (starRingEnd ℂ u * F (u * w)) := by ring
      rw [hFu, hGw]
      calc u * (starRingEnd ℂ u * y) = (u * starRingEnd ℂ u) * y := by ring
        _ = y := by rw [hu_conj_mul, one_mul]
  have hG_coeff : ∀ k : ℕ, taylorCoeff (deriv G) k = u ^ k * taylorCoeff (deriv F) k := by
    intro k
    have hit_eq : ∀ n : ℕ, iteratedDeriv n (deriv G) 0 = u ^ n * iteratedDeriv n (deriv F) 0 := by
      have hgen : ∀ n : ℕ, ∀ z ∈ ball 0 1,
          iteratedDeriv n (deriv G) z = u ^ n * iteratedDeriv n (deriv F) (u * z) := by
        intro n
        induction n with
        | zero => intro z hz; simp [(hG_deriv z hz).deriv]
        | succ m ih =>
          intro z hz
          have hev_m : iteratedDeriv m (deriv G) =ᶠ[𝓝 z]
              fun w => u ^ m * iteratedDeriv m (deriv F) (u * w) := by
            filter_upwards [isOpen_ball.mem_nhds hz] with w hw
            exact ih w hw
          rw [iteratedDeriv_succ, hev_m.deriv_eq, iteratedDeriv_succ]
          have huz : u * z ∈ ball 0 1 := by
            rw [mem_ball_zero_iff] at hz ⊢; rw [norm_mul, hu_norm, one_mul]; exact hz
          have hdiff_m := iteratedDeriv_differentiableOn (deriv_differentiableOn hF) m
          have hd1 := (hdiff_m.differentiableAt (isOpen_ball.mem_nhds huz)).hasDerivAt
          have hd2 : HasDerivAt (fun w : ℂ => u * w) u z := by simpa using (hasDerivAt_id z).const_mul u
          have hd3 : HasDerivAt (fun w : ℂ => u ^ m * iteratedDeriv m (deriv F) (u * w))
              (u ^ m * (deriv (iteratedDeriv m (deriv F)) (u * z) * u)) z := by
            simpa only [Function.comp_def] using (hd1.comp z hd2).const_mul (u ^ m)
          rw [hd3.deriv, pow_succ]; ring
      intro n
      simpa using hgen n 0 (mem_ball_self zero_lt_one)
    simp only [taylorCoeff, hit_eq k]; ring
  exact ⟨hG_bloch, hG_sch, hG_coeff⟩

lemma hasDerivAt_conj_comp_conj {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasDerivAt f f' (starRingEnd ℂ z)) :
    HasDerivAt (fun w : ℂ => starRingEnd ℂ (f (starRingEnd ℂ w))) (starRingEnd ℂ f') z := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  have hslope : ∀ w : ℂ, slope (fun ξ => starRingEnd ℂ (f (starRingEnd ℂ ξ))) z w =
      starRingEnd ℂ (slope f (starRingEnd ℂ z) (starRingEnd ℂ w)) := by
    intro w
    simp only [slope_def_field, map_div₀, map_sub, starRingEnd_self_apply]
  have hconj_tend : Tendsto (starRingEnd ℂ) (𝓝[≠] z) (𝓝[≠] (starRingEnd ℂ z)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    intro heq
    have := congrArg (starRingEnd ℂ) heq
    simp only [starRingEnd_self_apply] at this
    exact hw this
  have ht := (Complex.continuous_conj.continuousAt.tendsto.comp (hf.comp hconj_tend))
  refine ht.congr (fun w => (hslope w).symm)

lemma univalentBloch_conjugate {F : ℂ → ℂ} (hF : InUnivalentBlochClass F) :
    let G : ℂ → ℂ := fun z => starRingEnd ℂ (F (starRingEnd ℂ z))
    InUnivalentBlochClass G ∧
    (∀ R : ℝ, HasSchlichtDisk G R → HasSchlichtDisk F R) ∧
    ∀ k : ℕ, taylorCoeff (deriv G) k = starRingEnd ℂ (taylorCoeff (deriv F) k) := by
  intro G
  have hG_deriv : ∀ z ∈ ball 0 1, HasDerivAt G (starRingEnd ℂ (deriv F (starRingEnd ℂ z))) z := by
    intro z hz
    have hzc : starRingEnd ℂ z ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hz ⊢; rwa [Complex.norm_conj]
    exact hasDerivAt_conj_comp_conj ((hF.1.differentiableAt (isOpen_ball.mem_nhds hzc)).hasDerivAt)
  have hG_inj : InjOn G (ball 0 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 : starRingEnd ℂ z₁ ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hz₁ ⊢; rwa [Complex.norm_conj]
    have h2 : starRingEnd ℂ z₂ ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hz₂ ⊢; rwa [Complex.norm_conj]
    have hFeq : F (starRingEnd ℂ z₁) = F (starRingEnd ℂ z₂) := by
      have := congrArg (starRingEnd ℂ) heq; simpa [G] using this
    have hc := hF.2.1 h1 h2 hFeq
    have := congrArg (starRingEnd ℂ) hc; simpa using this
  have hG_bloch : InUnivalentBlochClass G := by
    refine ⟨fun z hz => (hG_deriv z hz).differentiableAt.differentiableWithinAt, hG_inj, ?_, ?_, ?_⟩
    · simp [G, hF.2.2.1]
    · rw [(hG_deriv 0 (mem_ball_self zero_lt_one)).deriv]; simp [hF.2.2.2.1]
    · intro z hz
      rw [(hG_deriv z hz).deriv, Complex.norm_conj]
      have hzc : starRingEnd ℂ z ∈ ball 0 1 := by
        rw [mem_ball_zero_iff] at hz ⊢; rwa [Complex.norm_conj]
      have hb := hF.2.2.2.2 (starRingEnd ℂ z) hzc
      rwa [Complex.norm_conj] at hb
  have hG_sch : ∀ R : ℝ, HasSchlichtDisk G R → HasSchlichtDisk F R := by
    rintro R ⟨c, U, hU_open, hU_sub, hG_injU, hball⟩
    have hconj_open : IsOpenMap (starRingEnd ℂ) := Complex.conjCLE.toHomeomorph.isOpenMap
    refine ⟨starRingEnd ℂ c, starRingEnd ℂ '' U, hconj_open U hU_open, ?_, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      rw [mem_ball_zero_iff, Complex.norm_conj]; exact mem_ball_zero_iff.mp (hU_sub hw)
    · rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ hFeq
      have hGeq : G w₁ = G w₂ := by simp only [G, hFeq]
      rw [hG_injU hw₁ hw₂ hGeq]
    · intro y hy
      have hy' : starRingEnd ℂ y ∈ ball c R := by
        rw [mem_ball_iff_norm] at hy ⊢
        have : starRingEnd ℂ y - c = starRingEnd ℂ (y - starRingEnd ℂ c) := by simp
        rw [this, Complex.norm_conj]; exact hy
      rcases hball hy' with ⟨w, hw, hGw⟩
      refine ⟨starRingEnd ℂ w, ⟨w, hw, rfl⟩, ?_⟩
      have := congrArg (starRingEnd ℂ) hGw
      simpa [G] using this
  have hG_coeff : ∀ k : ℕ, taylorCoeff (deriv G) k = starRingEnd ℂ (taylorCoeff (deriv F) k) := by
    have hgen : ∀ n : ℕ, ∀ z ∈ ball 0 1,
        iteratedDeriv n (deriv G) z = starRingEnd ℂ (iteratedDeriv n (deriv F) (starRingEnd ℂ z)) := by
      intro n
      induction n with
      | zero => intro z hz; simp [(hG_deriv z hz).deriv]
      | succ m ih =>
        intro z hz
        have hev_m : iteratedDeriv m (deriv G) =ᶠ[𝓝 z]
            fun w => starRingEnd ℂ (iteratedDeriv m (deriv F) (starRingEnd ℂ w)) := by
          filter_upwards [isOpen_ball.mem_nhds hz] with w hw
          exact ih w hw
        rw [iteratedDeriv_succ, hev_m.deriv_eq, iteratedDeriv_succ]
        have hzc : starRingEnd ℂ z ∈ ball 0 1 := by
          rw [mem_ball_zero_iff] at hz ⊢; rwa [Complex.norm_conj]
        have hdiff_m := iteratedDeriv_differentiableOn (deriv_differentiableOn hF) m
        exact (hasDerivAt_conj_comp_conj ((hdiff_m.differentiableAt (isOpen_ball.mem_nhds hzc)).hasDerivAt)).deriv
    intro k
    have hk0 := hgen k 0 (mem_ball_self zero_lt_one)
    simp only [taylorCoeff, hk0, map_zero, map_mul, map_inv₀, map_natCast]
  exact ⟨hG_bloch, hG_sch, hG_coeff⟩

theorem univalentBloch_symmetry_normalize {F : ℂ → ℂ} (hF : InUnivalentBlochClass F) :
    ∃ G : ℂ → ℂ, InUnivalentBlochClass G ∧
      (∀ R : ℝ, HasSchlichtDisk G R → HasSchlichtDisk F R) ∧
      (taylorCoeff G 3).im = 0 ∧
      -(1 / 3 : ℝ) ≤ (taylorCoeff G 3).re ∧ (taylorCoeff G 3).re ≤ 0 ∧
      0 ≤ (taylorCoeff G 4).re ∧ 0 ≤ (taylorCoeff G 4).im := by
  set c2 := taylorCoeff (deriv F) 2
  set τ1 : ℝ := if c2 = 0 then 0 else (Real.pi - Complex.arg c2) / 2
  set u1 : ℂ := Complex.exp ((τ1 : ℂ) * I)
  set G1 : ℂ → ℂ := fun z => starRingEnd ℂ u1 * F (u1 * z)
  obtain ⟨hG1_B, hG1_S, hG1_c⟩ := univalentBloch_rotate hF τ1
  have hG1_c2_eq : taylorCoeff (deriv G1) 2 = -(‖c2‖ : ℂ) := by
    rw [hG1_c 2]
    by_cases ha : c2 = 0
    · simp [c2, ha]
    · simp only [τ1, ha, ↓reduceIte]
      have h1 : Complex.exp ((((Real.pi - Complex.arg c2) / 2 : ℝ) : ℂ) * I) ^ 2 =
          -Complex.exp ((-(Complex.arg c2) : ℂ) * I) := by
        rw [← Complex.exp_nat_mul]
        have hexp : (2 : ℕ) * ((((Real.pi - Complex.arg c2) / 2 : ℝ) : ℂ) * I) =
            (Real.pi : ℂ) * I + (-(Complex.arg c2) : ℂ) * I := by push_cast; ring
        rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I]; ring
      have h2 : Complex.exp ((-(Complex.arg c2) : ℂ) * I) * c2 = (‖c2‖ : ℂ) := by
        have hp := Complex.norm_mul_exp_arg_mul_I c2
        calc Complex.exp ((-(Complex.arg c2) : ℂ) * I) * c2
            = Complex.exp ((-(Complex.arg c2) : ℂ) * I) *
                ((‖c2‖ : ℂ) * Complex.exp ((Complex.arg c2 : ℂ) * I)) := by
                exact congrArg (Complex.exp ((-(Complex.arg c2) : ℂ) * I) * ·) hp.symm
          _ = (‖c2‖ : ℂ) * (Complex.exp ((-(Complex.arg c2) : ℂ) * I) *
                Complex.exp ((Complex.arg c2 : ℂ) * I)) := by ring
          _ = (‖c2‖ : ℂ) * Complex.exp 0 := by rw [← Complex.exp_add]; simp
          _ = (‖c2‖ : ℂ) := by simp
      change Complex.exp ((((Real.pi - Complex.arg c2) / 2 : ℝ) : ℂ) * I) ^ 2 * c2 = -(‖c2‖ : ℂ)
      rw [h1, neg_mul, h2]
  have hG1_c2_im : (taylorCoeff (deriv G1) 2).im = 0 := by rw [hG1_c2_eq]; simp
  have hG1_c2_le : (taylorCoeff (deriv G1) 2).re ≤ 0 := by rw [hG1_c2_eq]; simp [norm_nonneg]
  set τ2 : ℝ := if 0 ≤ (taylorCoeff (deriv G1) 3).re then 0 else Real.pi
  set u2 : ℂ := Complex.exp ((τ2 : ℂ) * I)
  set G2 : ℂ → ℂ := fun z => starRingEnd ℂ u2 * G1 (u2 * z)
  obtain ⟨hG2_B, hG2_S, hG2_c⟩ := univalentBloch_rotate hG1_B τ2
  have hG2_c2 : taylorCoeff (deriv G2) 2 = taylorCoeff (deriv G1) 2 := by
    rw [hG2_c 2]
    by_cases h : 0 ≤ (taylorCoeff (deriv G1) 3).re
    · simp only [τ2, h, ↓reduceIte, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_pow, one_mul]
      rfl
    · simp only [τ2, h, ↓reduceIte, Complex.exp_pi_mul_I, even_two, Even.neg_pow, one_pow, one_mul]
      rfl
  have hG2_u3 : 0 ≤ (taylorCoeff (deriv G2) 3).re := by
    rw [hG2_c 3]
    by_cases h : 0 ≤ (taylorCoeff (deriv G1) 3).re
    · simp only [τ2, h, ↓reduceIte, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_pow, one_mul]
      exact h
    · simp only [τ2, h, ↓reduceIte, Complex.exp_pi_mul_I]
      have : ((-1 : ℂ) ^ 3 * taylorCoeff (deriv G1) 3).re = -(taylorCoeff (deriv G1) 3).re := by
        norm_num
      change 0 ≤ ((-1 : ℂ) ^ 3 * taylorCoeff (deriv G1) 3).re
      rw [this]; linarith
  have hdiv_re : ∀ (z : ℂ) (n : ℕ), (z / ((n : ℕ) : ℂ)).re = z.re / (n : ℝ) := by
    intro z n; rw [show ((n : ℕ) : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
  have hdiv_im : ∀ (z : ℂ) (n : ℕ), (z / ((n : ℕ) : ℂ)).im = z.im / (n : ℝ) := by
    intro z n; rw [show ((n : ℕ) : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_im]
  by_cases hv : 0 ≤ (taylorCoeff (deriv G2) 3).im
  · refine ⟨G2, hG2_B, fun R h => hG1_S R (hG2_S R h), ?_, ?_, ?_, ?_, ?_⟩
    · rw [taylorCoeff_succ_eq_deriv, hdiv_im, hG2_c2, hG1_c2_im]; simp
    · have hn := univalentBloch_taylorCoeff_three_norm_le hG2_B
      linarith [(abs_le.mp (le_trans (Complex.abs_re_le_norm _) hn)).1]
    · rw [taylorCoeff_succ_eq_deriv, hdiv_re, hG2_c2]; exact div_nonpos_of_nonpos_of_nonneg hG1_c2_le (by norm_num)
    · rw [taylorCoeff_succ_eq_deriv, hdiv_re]; exact div_nonneg hG2_u3 (by norm_num)
    · rw [taylorCoeff_succ_eq_deriv, hdiv_im]; exact div_nonneg hv (by norm_num)
  · set G3 : ℂ → ℂ := fun z => starRingEnd ℂ (G2 (starRingEnd ℂ z))
    obtain ⟨hG3_B, hG3_S, hG3_c⟩ := univalentBloch_conjugate hG2_B
    refine ⟨G3, hG3_B, fun R h => hG1_S R (hG2_S R (hG3_S R h)), ?_, ?_, ?_, ?_, ?_⟩
    · rw [taylorCoeff_succ_eq_deriv, hdiv_im, hG3_c 2, Complex.conj_im, hG2_c2, hG1_c2_im]; simp
    · have hn := univalentBloch_taylorCoeff_three_norm_le hG3_B
      linarith [(abs_le.mp (le_trans (Complex.abs_re_le_norm _) hn)).1]
    · rw [taylorCoeff_succ_eq_deriv, hdiv_re, hG3_c 2, Complex.conj_re, hG2_c2]
      exact div_nonpos_of_nonpos_of_nonneg hG1_c2_le (by norm_num)
    · rw [taylorCoeff_succ_eq_deriv, hdiv_re, hG3_c 3, Complex.conj_re]
      exact div_nonneg hG2_u3 (by norm_num)
    · rw [taylorCoeff_succ_eq_deriv, hdiv_im, hG3_c 3, Complex.conj_im]
      exact div_nonneg (by linarith) (by norm_num)


lemma hasDerivAt_half_log_ratio {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x))) (1 / (1 - r ^ 2)) r := by
  have h1p : 0 < 1 + r := by linarith
  have h1m : 0 < 1 - r := by linarith
  have hd1 : HasDerivAt (fun x : ℝ => 1 + x) 1 r := by simpa using (hasDerivAt_id r).const_add (1 : ℝ)
  have hd2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) r := by simpa using (hasDerivAt_id r).const_sub (1 : ℝ)
  have hdiv : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x))
      ((1 * (1 - r) - (1 + r) * (-1)) / (1 - r) ^ 2) r := hd1.fun_div hd2 h1m.ne'
  have hlog : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x)))
      (((1 * (1 - r) - (1 + r) * (-1)) / (1 - r) ^ 2) / ((1 + r) / (1 - r))) r :=
    hdiv.log (div_pos h1p h1m).ne'
  have hmul := hlog.const_mul (1 / 2 : ℝ)
  convert hmul using 1
  have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith
  field_simp [h1p.ne', h1m.ne', h1r2]
  ring

theorem univalentBloch_norm_le_half_log {F : ℂ → ℂ} (hF : InUnivalentBlochClass F)
    {z : ℂ} (hz : z ∈ ball 0 1) :
    ‖F z‖ ≤ (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) := by
  rw [mem_ball_zero_iff] at hz
  by_cases hz0 : z = 0
  · simp [hz0, hF.2.2.1]
  have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  set u : ℂ := z / (‖z‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by simp [u, hzn_pos.ne']
  have huz : ((‖z‖ : ℝ) : ℂ) * u = z := by
    simp only [u]; field_simp [Complex.ofReal_ne_zero.mpr hzn_pos.ne']
  set g : ℝ → ℂ := fun r => F ((r : ℂ) * u)
  set g' : ℝ → ℂ := fun r => deriv F ((r : ℂ) * u) * u
  have hru_mem : ∀ r ∈ uIcc (0 : ℝ) ‖z‖, (r : ℂ) * u ∈ ball 0 1 := by
    intro r hr
    rw [uIcc_of_le hzn_pos.le] at hr
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, hu_norm, mul_one, Real.norm_of_nonneg hr.1]
    exact lt_of_le_of_lt hr.2 hz
  have hg_deriv : ∀ r ∈ uIcc (0 : ℝ) ‖z‖, HasDerivAt g (g' r) r := by
    intro r hr
    have hFd := (hF.1.differentiableAt (isOpen_ball.mem_nhds (hru_mem r hr))).hasDerivAt
    have hru : HasDerivAt (fun x : ℝ => (x : ℂ) * u) u r := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const u
    simpa [g, g', Function.comp_def] using hFd.comp r hru
  have hg'_cont : ContinuousOn g' (uIcc (0 : ℝ) ‖z‖) := by
    have h1 : ContinuousOn (fun r : ℝ => (r : ℂ) * u) (uIcc (0 : ℝ) ‖z‖) :=
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
    have h2 : ContinuousOn (deriv F) (ball 0 1) := (deriv_differentiableOn hF).continuousOn
    exact (h2.comp h1 (fun r hr => hru_mem r hr)).mul continuousOn_const
  have hφ_deriv : ∀ r ∈ uIcc (0 : ℝ) ‖z‖,
      HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x))) (1 / (1 - r ^ 2)) r := by
    intro r hr
    rw [uIcc_of_le hzn_pos.le] at hr
    exact hasDerivAt_half_log_ratio hr.1 (lt_of_le_of_lt hr.2 hz)
  have hφ'_cont : ContinuousOn (fun r : ℝ => (1 : ℝ) / (1 - r ^ 2)) (uIcc (0 : ℝ) ‖z‖) := by
    refine continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2)) ?_
    intro r hr; rw [uIcc_of_le hzn_pos.le] at hr; nlinarith [hr.1, hr.2, hz]
  have hg_int := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv
    (hg'_cont.intervalIntegrable)
  have hφ_int := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv
    (hφ'_cont.intervalIntegrable)
  have hnorm_le : ∀ r ∈ Icc (0 : ℝ) ‖z‖, ‖g' r‖ ≤ 1 / (1 - r ^ 2) := by
    intro r hr
    have hmem : (r : ℂ) * u ∈ ball 0 1 := hru_mem r (by rwa [uIcc_of_le hzn_pos.le])
    have hb := hF.2.2.2.2 ((r : ℂ) * u) hmem
    have hnr : ‖(r : ℂ) * u‖ ^ 2 = r ^ 2 := by
      rw [norm_mul, Complex.norm_real, hu_norm, mul_one, Real.norm_of_nonneg hr.1]
    rw [hnr] at hb
    have hpos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2, hz]
    simp only [g', norm_mul, hu_norm, mul_one]
    exact (le_div_iff₀' hpos).mpr hb
  have hFz_eq : F z = g ‖z‖ - g 0 := by simp [g, huz, hF.2.2.1]
  have hφ0 : (1 / 2 : ℝ) * Real.log ((1 + 0) / (1 - 0)) = 0 := by simp
  calc ‖F z‖ = ‖g ‖z‖ - g 0‖ := by rw [hFz_eq]
    _ = ‖∫ r in (0 : ℝ)..‖z‖, g' r‖ := by rw [← hg_int]
    _ ≤ ∫ r in (0 : ℝ)..‖z‖, ‖g' r‖ := intervalIntegral.norm_integral_le_integral_norm hzn_pos.le
    _ ≤ ∫ r in (0 : ℝ)..‖z‖, (1 : ℝ) / (1 - r ^ 2) :=
        intervalIntegral.integral_mono_on hzn_pos.le
          (hg'_cont.norm.intervalIntegrable) (hφ'_cont.intervalIntegrable) hnorm_le
    _ = (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) - (1 / 2 : ℝ) * Real.log ((1 + 0) / (1 - 0)) := hφ_int
    _ = (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) := by rw [hφ0, sub_zero]

noncomputable def tConst : ℝ := (24575 : ℝ) / 24576

noncomputable def MConst : ℝ := (1 / 2 : ℝ) * Real.log 49151

noncomputable def qConst : ℝ := (tConst / MConst) ^ 2

theorem univalentBloch_scaled_norm_lt_M {F : ℂ → ℂ} (hF : InUnivalentBlochClass F)
    {ζ : ℂ} (hζ : ζ ∈ ball 0 1) :
    ‖F ((tConst : ℂ) * ζ)‖ < MConst := by
  rw [mem_ball_zero_iff] at hζ
  have ht_pos : (0 : ℝ) < tConst := by unfold tConst; norm_num
  have ht_lt1 : tConst < 1 := by unfold tConst; norm_num
  have hnorm_lt : ‖(tConst : ℂ) * ζ‖ < tConst := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    nlinarith
  have hmem : (tConst : ℂ) * ζ ∈ ball 0 1 := by
    rw [mem_ball_zero_iff]; exact lt_trans hnorm_lt ht_lt1
  have hle := univalentBloch_norm_le_half_log hF hmem
  have hratio_lt : (1 + ‖(tConst : ℂ) * ζ‖) / (1 - ‖(tConst : ℂ) * ζ‖) < 49151 := by
    have h1m : 0 < 1 - ‖(tConst : ℂ) * ζ‖ := by linarith
    rw [div_lt_iff₀ h1m]
    unfold tConst at hnorm_lt ⊢
    linarith
  have hratio_pos : 0 < (1 + ‖(tConst : ℂ) * ζ‖) / (1 - ‖(tConst : ℂ) * ζ‖) := by
    apply div_pos <;> linarith [norm_nonneg ((tConst : ℂ) * ζ)]
  have hlog_lt : Real.log ((1 + ‖(tConst : ℂ) * ζ‖) / (1 - ‖(tConst : ℂ) * ζ‖)) < Real.log 49151 :=
    Real.log_lt_log hratio_pos hratio_lt
  unfold MConst
  linarith

theorem log_ratio_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, 2 * x ^ (2 * k + 1) / (2 * k + 1 : ℝ)) ≤
      Real.log ((1 + x) / (1 - x)) ∧
    Real.log ((1 + x) / (1 - x)) ≤
      (∑ k ∈ Finset.range N, 2 * x ^ (2 * k + 1) / (2 * k + 1 : ℝ)) +
        2 * x ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - x ^ 2)) := by
  have hlog_deriv : ∀ r ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun y : ℝ => Real.log ((1 + y) / (1 - y))) (2 / (1 - r ^ 2)) r := by
    intro r hr
    rw [uIcc_of_le hx0.le] at hr
    have h := (hasDerivAt_half_log_ratio hr.1 (lt_of_le_of_lt hr.2 hx1)).const_mul 2
    convert h using 1 <;> [ext y; skip] <;> ring
  have hsum_deriv : ∀ r ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun y : ℝ => ∑ k ∈ Finset.range N, 2 * y ^ (2 * k + 1) / (2 * k + 1 : ℝ))
        (∑ k ∈ Finset.range N, 2 * r ^ (2 * k)) r := by
    intro r _
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hp : HasDerivAt (fun y : ℝ => y ^ (2 * k + 1)) (((2 * k + 1 : ℕ) : ℝ) * r ^ (2 * k)) r := by
      simpa using (hasDerivAt_id r).fun_pow (2 * k + 1)
    have h2 := (hp.const_mul (2 : ℝ)).div_const (2 * k + 1 : ℝ)
    convert h2 using 1
    have hne : (2 * k + 1 : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hne]
  have htail_deriv : ∀ r ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun y : ℝ => 2 * y ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - x ^ 2)))
        (2 * r ^ (2 * N) / (1 - x ^ 2)) r := by
    intro r _
    have hp : HasDerivAt (fun y : ℝ => y ^ (2 * N + 1)) (((2 * N + 1 : ℕ) : ℝ) * r ^ (2 * N)) r := by
      simpa using (hasDerivAt_id r).fun_pow (2 * N + 1)
    have h2 := (hp.const_mul (2 : ℝ)).div_const ((2 * N + 1 : ℝ) * (1 - x ^ 2))
    convert h2 using 1
    have hne1 : (2 * N + 1 : ℝ) ≠ 0 := by positivity
    have hne2 : 1 - x ^ 2 ≠ 0 := by nlinarith
    push_cast; field_simp [hne1, hne2]
  have hid : ∀ r ∈ Icc (0 : ℝ) x,
      2 / (1 - r ^ 2) = (∑ k ∈ Finset.range N, 2 * r ^ (2 * k)) + 2 * r ^ (2 * N) / (1 - r ^ 2) := by
    intro r hr
    have h1r : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2, hx1]
    have hgeom : (∑ k ∈ Finset.range N, (r ^ 2) ^ k) * (1 - r ^ 2) = 1 - (r ^ 2) ^ N := by
      have := geom_sum_mul (r ^ 2) N
      linarith
    have hpow : ∀ k : ℕ, (r ^ 2) ^ k = r ^ (2 * k) := fun k => by rw [← pow_mul]
    simp only [hpow] at hgeom
    rw [← Finset.mul_sum]
    field_simp [h1r]
    linarith
  have hc_log : ContinuousOn (fun r : ℝ => (2 : ℝ) / (1 - r ^ 2)) (uIcc 0 x) := by
    refine continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2)) ?_
    intro r hr; rw [uIcc_of_le hx0.le] at hr; nlinarith [hr.1, hr.2, hx1]
  have hc_sum : ContinuousOn (fun r : ℝ => ∑ k ∈ Finset.range N, 2 * r ^ (2 * k)) (uIcc 0 x) := by
    fun_prop
  have hc_tail : ContinuousOn (fun r : ℝ => 2 * r ^ (2 * N) / (1 - x ^ 2)) (uIcc 0 x) :=
    (continuousOn_const.mul (continuousOn_id.pow _)).div_const _
  have hint_log := intervalIntegral.integral_eq_sub_of_hasDerivAt hlog_deriv hc_log.intervalIntegrable
  have hint_sum := intervalIntegral.integral_eq_sub_of_hasDerivAt hsum_deriv hc_sum.intervalIntegrable
  have hint_tail := intervalIntegral.integral_eq_sub_of_hasDerivAt htail_deriv hc_tail.intervalIntegrable
  have hlog0 : Real.log ((1 + 0) / (1 - 0)) = 0 := by simp
  have hsum0 : (∑ k ∈ Finset.range N, 2 * (0 : ℝ) ^ (2 * k + 1) / (2 * k + 1 : ℝ)) = 0 := by
    apply Finset.sum_eq_zero; intro k _; simp [zero_pow (Nat.succ_ne_zero _)]
  have htail0 : 2 * (0 : ℝ) ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - x ^ 2)) = 0 := by
    simp [zero_pow (Nat.succ_ne_zero _)]
  rw [hlog0, sub_zero] at hint_log
  rw [hsum0, sub_zero] at hint_sum
  rw [htail0, sub_zero] at hint_tail
  constructor
  · rw [← hint_sum, ← hint_log]
    refine intervalIntegral.integral_mono_on hx0.le hc_sum.intervalIntegrable hc_log.intervalIntegrable ?_
    intro r hr
    rw [hid r hr]
    have hnn : 0 ≤ 2 * r ^ (2 * N) / (1 - r ^ 2) := by
      apply div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hr.1 _)) (by nlinarith [hr.1, hr.2, hx1])
    linarith
  · rw [← hint_log, ← hint_sum, ← hint_tail, ← intervalIntegral.integral_add hc_sum.intervalIntegrable hc_tail.intervalIntegrable]
    refine intervalIntegral.integral_mono_on hx0.le hc_log.intervalIntegrable
      (hc_sum.add hc_tail).intervalIntegrable ?_
    intro r hr
    rw [hid r hr]
    have h1x : 0 < 1 - x ^ 2 := by nlinarith
    have h1r : 1 - x ^ 2 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hle : 2 * r ^ (2 * N) / (1 - r ^ 2) ≤ 2 * r ^ (2 * N) / (1 - x ^ 2) :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (pow_nonneg hr.1 _)) h1x h1r
    linarith

theorem neg_log_one_sub_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, x ^ (k + 1) / (k + 1 : ℝ)) ≤ -Real.log (1 - x) ∧
    -Real.log (1 - x) ≤
      (∑ k ∈ Finset.range N, x ^ (k + 1) / (k + 1 : ℝ)) +
        x ^ (N + 1) / ((N + 1 : ℝ) * (1 - x)) := by
  have hlog_deriv : ∀ r ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun y : ℝ => -Real.log (1 - y)) (1 / (1 - r)) r := by
    intro r hr
    rw [uIcc_of_le hx0.le] at hr
    have h1r : 0 < 1 - r := by linarith [hr.2]
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) r := by simpa using (hasDerivAt_id r).const_sub (1 : ℝ)
    have h2 := (h1.log h1r.ne').neg
    convert h2 using 1
    field_simp [h1r.ne']
  have hsum_deriv : ∀ r ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun y : ℝ => ∑ k ∈ Finset.range N, y ^ (k + 1) / (k + 1 : ℝ))
        (∑ k ∈ Finset.range N, r ^ k) r := by
    intro r _
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hp : HasDerivAt (fun y : ℝ => y ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * r ^ k) r := by
      simpa using (hasDerivAt_id r).fun_pow (k + 1)
    have h2 := hp.div_const (k + 1 : ℝ)
    convert h2 using 1
    have hne : (k + 1 : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hne]
  have htail_deriv : ∀ r ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun y : ℝ => y ^ (N + 1) / ((N + 1 : ℝ) * (1 - x)))
        (r ^ N / (1 - x)) r := by
    intro r _
    have hp : HasDerivAt (fun y : ℝ => y ^ (N + 1)) (((N + 1 : ℕ) : ℝ) * r ^ N) r := by
      simpa using (hasDerivAt_id r).fun_pow (N + 1)
    have h2 := hp.div_const ((N + 1 : ℝ) * (1 - x))
    convert h2 using 1
    have hne1 : (N + 1 : ℝ) ≠ 0 := by positivity
    have hne2 : 1 - x ≠ 0 := by linarith
    push_cast; field_simp [hne1, hne2]
  have hid : ∀ r ∈ Icc (0 : ℝ) x,
      1 / (1 - r) = (∑ k ∈ Finset.range N, r ^ k) + r ^ N / (1 - r) := by
    intro r hr
    have h1r : 1 - r ≠ 0 := by linarith [hr.2]
    have hgeom : (∑ k ∈ Finset.range N, r ^ k) * (1 - r) = 1 - r ^ N := by
      have := geom_sum_mul r N; linarith
    field_simp [h1r]; linarith
  have hc_log : ContinuousOn (fun r : ℝ => (1 : ℝ) / (1 - r)) (uIcc 0 x) := by
    refine continuousOn_const.div (continuousOn_const.sub continuousOn_id) ?_
    intro r hr; rw [uIcc_of_le hx0.le] at hr; linarith [hr.2]
  have hc_sum : ContinuousOn (fun r : ℝ => ∑ k ∈ Finset.range N, r ^ k) (uIcc 0 x) := by
    fun_prop
  have hc_tail : ContinuousOn (fun r : ℝ => r ^ N / (1 - x)) (uIcc 0 x) :=
    (continuousOn_id.pow _).div_const _
  have hint_log := intervalIntegral.integral_eq_sub_of_hasDerivAt hlog_deriv hc_log.intervalIntegrable
  have hint_sum := intervalIntegral.integral_eq_sub_of_hasDerivAt hsum_deriv hc_sum.intervalIntegrable
  have hint_tail := intervalIntegral.integral_eq_sub_of_hasDerivAt htail_deriv hc_tail.intervalIntegrable
  have hlog0 : -Real.log (1 - (0 : ℝ)) = 0 := by simp
  have hsum0 : (∑ k ∈ Finset.range N, (0 : ℝ) ^ (k + 1) / (k + 1 : ℝ)) = 0 := by
    apply Finset.sum_eq_zero; intro k _; simp [zero_pow (Nat.succ_ne_zero _)]
  have htail0 : (0 : ℝ) ^ (N + 1) / ((N + 1 : ℝ) * (1 - x)) = 0 := by
    simp [zero_pow (Nat.succ_ne_zero _)]
  rw [hlog0, sub_zero] at hint_log
  rw [hsum0, sub_zero] at hint_sum
  rw [htail0, sub_zero] at hint_tail
  constructor
  · rw [← hint_sum, ← hint_log]
    refine intervalIntegral.integral_mono_on hx0.le hc_sum.intervalIntegrable hc_log.intervalIntegrable ?_
    intro r hr
    rw [hid r hr]
    have hnn : 0 ≤ r ^ N / (1 - r) := div_nonneg (pow_nonneg hr.1 _) (by linarith [hr.2])
    linarith
  · rw [← hint_log, ← hint_sum, ← hint_tail, ← intervalIntegral.integral_add hc_sum.intervalIntegrable hc_tail.intervalIntegrable]
    refine intervalIntegral.integral_mono_on hx0.le hc_log.intervalIntegrable
      (hc_sum.add hc_tail).intervalIntegrable ?_
    intro r hr
    rw [hid r hr]
    have h1x : 0 < 1 - x := by linarith
    have h1r : 1 - x ≤ 1 - r := by linarith [hr.2]
    have hle : r ^ N / (1 - r) ≤ r ^ N / (1 - x) :=
      div_le_div_of_nonneg_left (pow_nonneg hr.1 _) h1x h1r
    linarith

theorem MConst_decomp :
    MConst = (15 / 2 : ℝ) * Real.log ((1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ))) +
      (1 / 2 : ℝ) * Real.log ((1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ))) -
      (1 / 2 : ℝ) * (-Real.log (1 - (1 / 49152 : ℝ))) := by
  have h1 : (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = 2 := by norm_num
  have h2 : (1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ)) = 3 / 2 := by norm_num
  have h3 : (1 : ℝ) - 1 / 49152 = 49151 / 49152 := by norm_num
  rw [h1, h2, h3, Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num)]
  have h49152 : (49152 : ℝ) = 3 * (2 : ℝ) ^ (14 : ℕ) := by norm_num
  rw [h49152, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  unfold MConst
  push_cast
  ring

end C57c
