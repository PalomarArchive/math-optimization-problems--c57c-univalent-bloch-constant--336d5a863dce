module

public import UnivalentBloch.Normalization
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex


@[expose] public section

namespace C57c

open Complex Metric Set Filter Topology Real MeasureTheory
open scoped Classical


lemma isSimplyConnected_ball (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsSimplyConnected (ball c r) := by
  have : ContractibleSpace (ball c r) :=
    (convex_ball c r).contractibleSpace (nonempty_ball.mpr hr)
  exact SimplyConnectedSpace.ofContractible _

lemma holomorphic_exists_pow_root {c : ℂ} {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball c r)) (hg0 : ∀ z ∈ ball c r, g z ≠ 0)
    {n : ℕ} (hn : n ≠ 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c r) ∧ ∀ z ∈ ball c r, h z ^ n = g z := by
  have h0 : (0 : ℂ) ∉ g '' ball c r := by
    rintro ⟨z, hz, hgz⟩; exact hg0 z hz hgz
  obtain ⟨h, hcont, hpow⟩ := Complex.exists_continuousOn_pow_eq
    (isSimplyConnected_ball c hr) isOpen_ball hg.continuousOn h0 hn
  refine ⟨h, ?_, fun z _ => hpow z⟩
  intro z hz
  have hhz : h z ≠ 0 := by
    intro h0z
    have := hpow z
    rw [h0z, zero_pow hn] at this
    exact hg0 z hz this.symm
  have hgn : HasStrictDerivAt (fun w : ℂ => w ^ n) ((n : ℂ) * (h z) ^ (n - 1)) (h z) := by
    simpa using hasStrictDerivAt_pow n (h z)
  have hpow_ne : ((n : ℂ) * (h z) ^ (n - 1)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hn) (pow_ne_zero _ hhz)
  have hgloc : AnalyticAt ℂ g z := hg.analyticAt (isOpen_ball.mem_nhds hz)
  have hgstrict : HasStrictDerivAt g (deriv g z) z := hgloc.hasStrictDerivAt
  have hinv := hgn.to_localInverse hpow_ne
  have hcomp : HasStrictDerivAt (fun w => (hgn.localInverse (· ^ n) _ (h z) hpow_ne) (g w))
      (((n : ℂ) * (h z) ^ (n - 1))⁻¹ * deriv g z) z := by
    have heq : g z = (h z) ^ n := (hpow z).symm
    rw [← heq] at hinv
    exact hinv.comp z hgstrict
  have hev : (fun w => (hgn.localInverse (· ^ n) _ (h z) hpow_ne) (g w)) =ᶠ[𝓝 z] h := by
    have hcont_at : ContinuousAt h z := hcont.continuousAt (isOpen_ball.mem_nhds hz)
    have hleft := hgn.eventually_left_inverse hpow_ne
    filter_upwards [hcont_at.eventually hleft] with w hw
    simpa [hpow w] using hw
  exact (hcomp.congr_of_eventuallyEq hev).hasDerivAt.differentiableAt.differentiableWithinAt

lemma holomorphic_exists_sqrt_one {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 r)) (hg0 : ∀ z ∈ ball 0 r, g z ≠ 0) (hg1 : g 0 = 1) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 r) ∧ h 0 = 1 ∧ ∀ z ∈ ball 0 r, h z ^ 2 = g z := by
  obtain ⟨h, hdiff, hsq⟩ := holomorphic_exists_pow_root hr hg hg0 two_ne_zero
  have h0sq : h 0 ^ 2 = 1 := by rw [hsq 0 (mem_ball_self hr), hg1]
  rcases sq_eq_one_iff.mp h0sq with h1 | hm1
  · exact ⟨h, hdiff, h1, hsq⟩
  · refine ⟨fun z => -h z, hdiff.neg, by simp [hm1], fun z hz => ?_⟩
    rw [neg_sq, hsq z hz]

theorem holomorphic_injOn_deriv_ne_zero {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    deriv f z₀ ≠ 0 := by
  intro hd0
  set F : ℂ → ℂ := fun z => f z - f z₀
  have hFan : AnalyticAt ℂ F z₀ :=
    (hf.analyticAt (hU.mem_nhds hz₀)).sub analyticAt_const
  have hnotzero : ¬ (∀ᶠ z in 𝓝 z₀, F z = 0) := by
    intro hev
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp (hev.and (hU.mem_nhds hz₀))
    have hpt : z₀ + ((δ / 2 : ℝ) : ℂ) ∈ ball z₀ δ := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
    have h1 := hδ_sub (mem_ball.mp hpt)
    have hFeq : f (z₀ + ((δ / 2 : ℝ) : ℂ)) = f z₀ := sub_eq_zero.mp h1.1
    have hzeq := hinj h1.2 hz₀ hFeq
    have : ((δ / 2 : ℝ) : ℂ) = 0 := by linear_combination hzeq
    have : δ / 2 = 0 := Complex.ofReal_eq_zero.mp this
    linarith
  obtain ⟨n, g, hgan, hg0, heq⟩ :=
    (AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff hFan).mpr hnotzero
  have hn_ge2 : 2 ≤ n := by
    by_contra hlt
    have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl
    · have h0 : F z₀ = g z₀ := by simpa using heq.self_of_nhds
      simp [F] at h0; exact hg0 h0.symm
    · have hF' : deriv F z₀ = g z₀ := by
        have hmul : HasDerivAt (fun z => (z - z₀) * g z) (1 * g z₀ + (z₀ - z₀) * deriv g z₀) z₀ :=
          ((hasDerivAt_id z₀).sub_const z₀).fun_mul hgan.differentiableAt.hasDerivAt
        have hF'eq : deriv F z₀ = deriv (fun z => (z - z₀) * g z) z₀ :=
          Filter.EventuallyEq.deriv_eq (heq.mono fun z hz => by simpa [pow_one, smul_eq_mul] using hz)
        rw [hF'eq, hmul.deriv]; ring
      have hF'0 : deriv F z₀ = 0 := by
        have h := ((hf.differentiableAt (hU.mem_nhds hz₀)).hasDerivAt.sub_const (f z₀)).deriv
        change deriv F z₀ = deriv f z₀ at h
        rw [h, hd0]
      exact hg0 (hF' ▸ hF'0)
  have hn_ne : n ≠ 0 := by omega
  have hgnz : ∀ᶠ z in 𝓝 z₀, g z ≠ 0 := hgan.continuousAt.eventually_ne hg0
  have hgdiff_ev : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ g z :=
    (hgan.eventually_analyticAt).mono fun z hz => hz.differentiableAt
  have hU_ev : ∀ᶠ z in 𝓝 z₀, z ∈ U := hU.mem_nhds hz₀
  have hall := hU_ev.and (hgnz.and (hgdiff_ev.and heq))
  obtain ⟨r, hr_pos, hr_prop⟩ := Metric.eventually_nhds_iff.mp hall
  have hgdiff : DifferentiableOn ℂ g (ball z₀ r) := fun z hz =>
    (hr_prop (mem_ball.mp hz)).2.2.1.differentiableWithinAt
  have hgnz_ball : ∀ z ∈ ball z₀ r, g z ≠ 0 := fun z hz =>
    (hr_prop (mem_ball.mp hz)).2.1
  obtain ⟨h, hdiff, hpow⟩ := holomorphic_exists_pow_root hr_pos hgdiff hgnz_ball hn_ne
  set ψ : ℂ → ℂ := fun z => (z - z₀) * h z
  have hh0 : h z₀ ≠ 0 := by
    intro h0; have := hpow z₀ (mem_ball_self hr_pos)
    rw [h0, zero_pow hn_ne] at this; exact hg0 this.symm
  have hψ_strict : HasStrictDerivAt ψ (h z₀) z₀ := by
    have hha : HasStrictDerivAt h (deriv h z₀) z₀ :=
      (hdiff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr_pos))).hasStrictDerivAt
    have h1 : HasStrictDerivAt (fun z : ℂ => z - z₀) 1 z₀ := (hasStrictDerivAt_id z₀).sub_const z₀
    simpa [ψ] using h1.fun_mul hha
  have hnhds : ψ '' ball z₀ r ∈ 𝓝 (ψ z₀) := by
    rw [← hψ_strict.map_nhds_eq hh0]
    exact Filter.image_mem_map (isOpen_ball.mem_nhds (mem_ball_self hr_pos))
  have hψ0 : ψ z₀ = 0 := by simp [ψ]
  rw [hψ0] at hnhds
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  set ζ : ℂ := Complex.exp ((2 * Real.pi / (n : ℝ) : ℝ) * I)
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    have harg := Complex.exp_eq_one_iff.mp h1
    rcases harg with ⟨k, hk⟩
    have him : 2 * Real.pi / (n : ℝ) = (k : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hk
      simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at this
      linarith
    have hpi : 0 < 2 * Real.pi := by positivity
    have hkn : (1 : ℝ) / (n : ℝ) = (k : ℝ) := by
      have : (2 * Real.pi) * (1 / (n : ℝ)) = (2 * Real.pi) * (k : ℝ) := by
        calc (2 * Real.pi) * (1 / (n : ℝ)) = 2 * Real.pi / (n : ℝ) := by ring
          _ = (k : ℝ) * (2 * Real.pi) := him
          _ = (2 * Real.pi) * (k : ℝ) := by ring
      exact mul_left_cancel₀ hpi.ne' this
    have hk_pos : (0 : ℝ) < (k : ℝ) := by rw [← hkn]; positivity
    have hk_lt1 : (k : ℝ) < 1 := by
      rw [← hkn, div_lt_one (by positivity : (0 : ℝ) < (n : ℝ))]
      exact_mod_cast (show 1 < n by omega)
    have hk1 : (1 : ℤ) ≤ k := by
      by_contra hle
      have hk0 : k ≤ 0 := by omega
      have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      linarith
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith
  have hζ_pow : ζ ^ n = 1 := by
    simp only [ζ, ← Complex.exp_nat_mul]
    have hn_c : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hn_ne)
    have heq_arg : (n : ℂ) * (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * I) = (2 * Real.pi : ℂ) * I := by
      push_cast; field_simp [hn_c]
    rw [heq_arg, Complex.exp_two_pi_mul_I]
  set w₁ : ℂ := ((ε / 2 : ℝ) : ℂ)
  set w₂ : ℂ := ((ε / 2 : ℝ) : ℂ) * ζ
  have hw₁ : w₁ ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  have hw₂ : w₂ ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, hζ_norm, mul_one,
      Real.norm_of_nonneg (by linarith)]
    linarith
  obtain ⟨z₁, hz₁, hψ₁⟩ := hε_sub hw₁
  obtain ⟨z₂, hz₂, hψ₂⟩ := hε_sub hw₂
  have hz₁_ne_z₂ : z₁ ≠ z₂ := by
    intro hzeq
    rw [hzeq] at hψ₁
    have hw_eq : w₁ = w₂ := hψ₁.symm.trans hψ₂
    have hw1_ne : w₁ ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have : w₁ * 1 = w₁ * ζ := by rw [mul_one]; exact hw_eq
    exact hζ_ne1 (mul_left_cancel₀ hw1_ne this).symm
  have hpow_eq : F z₁ = F z₂ := by
    have h1 := (hr_prop (mem_ball.mp hz₁)).2.2.2
    have h2 := (hr_prop (mem_ball.mp hz₂)).2.2.2
    have hp1 : F z₁ = (ψ z₁) ^ n := by
      rw [h1, smul_eq_mul, ← hpow z₁ hz₁, mul_pow]
    have hp2 : F z₂ = (ψ z₂) ^ n := by
      rw [h2, smul_eq_mul, ← hpow z₂ hz₂, mul_pow]
    rw [hp1, hp2, hψ₁, hψ₂]
    simp only [w₁, w₂, mul_pow, hζ_pow, mul_one]
  have hf_eq : f z₁ = f z₂ := sub_left_inj.mp hpow_eq
  exact hz₁_ne_z₂ (hinj (hr_prop (mem_ball.mp hz₁)).1 (hr_prop (mem_ball.mp hz₂)).1 hf_eq)


noncomputable def pi2ToComplexCLM : (Fin 2 → ℝ) ≃L[ℝ] ℂ :=
  { toFun := fun x => Complex.equivRealProdCLM.symm (x 0, x 1)
    invFun := fun w => ![w.re, w.im]
    map_add' := fun x y => by apply Complex.ext <;> simp
    map_smul' := fun r x => by apply Complex.ext <;> simp
    left_inv := fun x => by ext i; fin_cases i <;> simp
    right_inv := fun w => by apply Complex.ext <;> simp
    continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_apply 0).prodMk (continuous_apply 1))
    continuous_invFun := continuous_pi fun i => by
      fin_cases i
      · exact Complex.continuous_re
      · exact Complex.continuous_im }

@[simp] lemma pi2ToComplexCLM_apply (x : Fin 2 → ℝ) :
    pi2ToComplexCLM x = ⟨x 0, x 1⟩ := by
  apply Complex.ext <;> rfl

@[simp] lemma pi2ToComplexCLM_symm_apply_zero (w : ℂ) :
    pi2ToComplexCLM.symm w 0 = w.re := rfl

@[simp] lemma pi2ToComplexCLM_symm_apply_one (w : ℂ) :
    pi2ToComplexCLM.symm w 1 = w.im := rfl

lemma det_complex_mul (c : ℂ) :
    (c • (1 : ℂ →L[ℝ] ℂ)).toLinearMap.det = ‖c‖ ^ 2 := by
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] ℂ := pi2ToComplexCLM.toLinearEquiv
  have hdet : (c • (1 : ℂ →L[ℝ] ℂ)).toLinearMap.det =
      (e.symm.toLinearMap.comp ((c • (1 : ℂ →L[ℝ] ℂ)).toLinearMap.comp e.toLinearMap)).det :=
    (LinearMap.det_conj _ e.symm).symm
  rw [hdet, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)), Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      (e.symm.toLinearMap.comp ((c • (1 : ℂ →L[ℝ] ℂ)).toLinearMap.comp e.toLinearMap)) 0 0 = c.re := by
    simp [e]
  have h10 : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      (e.symm.toLinearMap.comp ((c • (1 : ℂ →L[ℝ] ℂ)).toLinearMap.comp e.toLinearMap)) 1 0 = c.im := by
    simp [e]
  have h01 : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      (e.symm.toLinearMap.comp ((c • (1 : ℂ →L[ℝ] ℂ)).toLinearMap.comp e.toLinearMap)) 0 1 = -c.im := by
    simp [e]
  have h11 : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      (e.symm.toLinearMap.comp ((c • (1 : ℂ →L[ℝ] ℂ)).toLinearMap.comp e.toLinearMap)) 1 1 = c.re := by
    simp [e]
  rw [h00, h10, h01, h11, Complex.sq_norm, Complex.normSq_apply]
  ring

noncomputable def smoothCutoff (r r' t : ℝ) : ℝ :=
  if t ≤ r then 0
  else if r' ≤ t then 1
  else
    let u := (t - r) / (r' - r)
    3 * u ^ 2 - 2 * u ^ 3

noncomputable def smoothCutoffDeriv (r r' t : ℝ) : ℝ :=
  if t ≤ r then 0
  else if r' ≤ t then 0
  else
    let u := (t - r) / (r' - r)
    6 * u * (1 - u) / (r' - r)

lemma smoothCutoff_bounds {r r' : ℝ} (hrr' : r < r') (t : ℝ) :
    0 ≤ smoothCutoff r r' t ∧ smoothCutoff r r' t ≤ 1 := by
  unfold smoothCutoff
  split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h1 h2
    have hd : 0 < r' - r := sub_pos.mpr hrr'
    set u := (t - r) / (r' - r)
    have hu0 : 0 < u := div_pos (sub_pos.mpr h1) hd
    have hu1 : u < 1 := (div_lt_one hd).mpr (by linarith)
    constructor
    · nlinarith [sq_nonneg u]
    · have : 1 - (3 * u ^ 2 - 2 * u ^ 3) = (1 - u) ^ 2 * (1 + 2 * u) := by ring
      nlinarith [sq_nonneg (1 - u)]

lemma smoothCutoffDeriv_nonneg {r r' : ℝ} (hrr' : r < r') (t : ℝ) :
    0 ≤ smoothCutoffDeriv r r' t := by
  unfold smoothCutoffDeriv
  split_ifs with h1 h2
  · exact le_rfl
  · exact le_rfl
  · push Not at h1 h2
    have hd : 0 < r' - r := sub_pos.mpr hrr'
    set u := (t - r) / (r' - r)
    have hu0 : 0 < u := div_pos (sub_pos.mpr h1) hd
    have hu1 : u < 1 := (div_lt_one hd).mpr (by linarith)
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hu0.le) (by linarith)) hd.le

lemma continuous_smoothCutoffDeriv {r r' : ℝ} (hrr' : r < r') :
    Continuous (smoothCutoffDeriv r r') := by
  have hd : r' - r ≠ 0 := (sub_pos.mpr hrr').ne'
  set g : ℝ → ℝ := fun t =>
    let u := max 0 (min 1 ((t - r) / (r' - r)))
    6 * u * (1 - u) / (r' - r)
  have hg_cont : Continuous g := by fun_prop
  have heq : smoothCutoffDeriv r r' = g := by
    ext t
    unfold smoothCutoffDeriv
    dsimp only [g]
    have hd_pos : 0 < r' - r := sub_pos.mpr hrr'
    split_ifs with h1 h2
    · have hu : (t - r) / (r' - r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd_pos.le
      have : max 0 (min 1 ((t - r) / (r' - r))) = 0 := by
        rw [min_eq_right (by linarith), max_eq_left hu]
      rw [this]; ring
    · have hu : 1 ≤ (t - r) / (r' - r) := (one_le_div hd_pos).mpr (by linarith)
      have : max 0 (min 1 ((t - r) / (r' - r))) = 1 := by
        rw [min_eq_left hu, max_eq_right zero_le_one]
      rw [this]; ring
    · push Not at h1 h2
      have hu0 : 0 ≤ (t - r) / (r' - r) := div_nonneg (by linarith) hd_pos.le
      have hu1 : (t - r) / (r' - r) ≤ 1 := (div_le_one hd_pos).mpr (by linarith)
      rw [min_eq_right hu1, max_eq_right hu0]
  rw [heq]; exact hg_cont

lemma hasDerivAt_smoothCutoff {r r' : ℝ} (hrr' : r < r') (t : ℝ) :
    HasDerivAt (smoothCutoff r r') (smoothCutoffDeriv r r' t) t := by
  have hd : 0 < r' - r := sub_pos.mpr hrr'
  set p : ℝ → ℝ := fun x =>
    let u := (x - r) / (r' - r)
    3 * u ^ 2 - 2 * u ^ 3
  have hp_deriv : ∀ x : ℝ, HasDerivAt p (6 * ((x - r) / (r' - r)) * (1 - (x - r) / (r' - r)) / (r' - r)) x := by
    intro x
    have hu : HasDerivAt (fun y : ℝ => (y - r) / (r' - r)) (1 / (r' - r)) x := by
      simpa using ((hasDerivAt_id x).sub_const r).div_const (r' - r)
    have h2 := (hu.pow 2).const_mul (3 : ℝ)
    have h3 := (hu.pow 3).const_mul (2 : ℝ)
    convert h2.fun_sub h3 using 1
    have hne : r' - r ≠ 0 := hd.ne'
    have hval : 6 * ((x - r) / (r' - r)) * (1 - (x - r) / (r' - r)) / (r' - r) =
        3 * (2 * ((x - r) / (r' - r)) ^ 1 * (1 / (r' - r))) -
        2 * (3 * ((x - r) / (r' - r)) ^ 2 * (1 / (r' - r))) := by
      field_simp [hne]; ring
    simpa [pow_one] using hval
  by_cases hlt : t < r
  · have hev : smoothCutoff r r' =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hlt] with x hx
      simp [smoothCutoff, hx.le]
    have h0 : smoothCutoffDeriv r r' t = 0 := by simp [smoothCutoffDeriv, hlt.le]
    rw [h0]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  by_cases hgt : r' < t
  · have hev : smoothCutoff r r' =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [lt_mem_nhds hgt] with x hx
      have h1 : ¬ (x ≤ r) := not_le.mpr (lt_trans hrr' hx)
      simp [smoothCutoff, h1, hx.le]
    have h0 : smoothCutoffDeriv r r' t = 0 := by
      have h1 : ¬ (t ≤ r) := not_le.mpr (lt_trans hrr' hgt)
      simp [smoothCutoffDeriv, h1, hgt.le]
    rw [h0]; exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
  by_cases hmid : r < t ∧ t < r'
  · have hev : smoothCutoff r r' =ᶠ[𝓝 t] p := by
      filter_upwards [Ioo_mem_nhds hmid.1 hmid.2] with x hx
      simp [smoothCutoff, p, not_le.mpr hx.1, not_le.mpr hx.2]
    have hdv : smoothCutoffDeriv r r' t = 6 * ((t - r) / (r' - r)) * (1 - (t - r) / (r' - r)) / (r' - r) := by
      simp [smoothCutoffDeriv, not_le.mpr hmid.1, not_le.mpr hmid.2]
    rw [hdv]; exact (hp_deriv t).congr_of_eventuallyEq hev
  push Not at hlt hgt
  have hbd : t = r ∨ t = r' := by
    rcases lt_or_eq_of_le hlt with h1 | h1
    · rcases lt_or_eq_of_le hgt with h2 | h2
      · exact False.elim (hmid ⟨h1, h2⟩)
      · exact Or.inr h2
    · exact Or.inl h1.symm
  rcases hbd with htr | htr'
  · rw [htr]
    have hdv : smoothCutoffDeriv r r' r = 0 := by simp [smoothCutoffDeriv]
    rw [hdv, hasDerivAt_iff_tendsto_slope_zero]
    have hpr : p r = 0 := by simp [p]
    have hp0 : HasDerivAt p 0 r := by simpa using hp_deriv r
    rw [hasDerivAt_iff_tendsto_slope_zero] at hp0
    have hbound : ∀ᶠ x in 𝓝[≠] (0 : ℝ), ‖x⁻¹ • (smoothCutoff r r' (r + x) - smoothCutoff r r' r)‖ ≤
        ‖x⁻¹ • (p (r + x) - p r)‖ := by
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show -(r' - r) < 0 by linarith) (show 0 < r' - r by linarith))] with x hx
      by_cases hx0 : x ≤ 0
      · have hzero : smoothCutoff r r' (r + x) = 0 := by
          unfold smoothCutoff; exact ite_eq_left_iff.mpr fun h => False.elim (h (by linarith))
        have hr0 : smoothCutoff r r' r = 0 := by
          unfold smoothCutoff; exact ite_eq_left_iff.mpr fun h => False.elim (h le_rfl)
        rw [hzero, hr0, sub_self, smul_zero, norm_zero]
        exact norm_nonneg _
      · push Not at hx0
        have h1 : ¬ (r + x ≤ r) := by linarith
        have h2 : ¬ (r' ≤ r + x) := by linarith [hx.2]
        have heq1 : smoothCutoff r r' (r + x) = p (r + x) := by
          unfold smoothCutoff
          rw [ite_eq_right_iff.mpr fun h => False.elim (h1 h),
            ite_eq_right_iff.mpr fun h => False.elim (h2 h)]
        have heq2 : smoothCutoff r r' r = p r := by
          rw [hpr]; unfold smoothCutoff; exact ite_eq_left_iff.mpr fun h => False.elim (h le_rfl)
        rw [heq1, heq2]
    exact squeeze_zero_norm' hbound (by simpa using hp0.norm)
  · rw [htr']
    have hdv : smoothCutoffDeriv r r' r' = 0 := by
      unfold smoothCutoffDeriv
      rw [ite_eq_right_iff.mpr fun h => False.elim ((not_le.mpr hrr') h),
        ite_eq_left_iff.mpr fun h => False.elim (h le_rfl)]
    rw [hdv, hasDerivAt_iff_tendsto_slope_zero]
    have hpr' : p r' = 1 := by simp [p, div_self hd.ne']; ring
    have hp0 : HasDerivAt p 0 r' := by
      have := hp_deriv r'
      rw [div_self hd.ne'] at this
      simpa using this
    rw [hasDerivAt_iff_tendsto_slope_zero] at hp0
    have hbound : ∀ᶠ x in 𝓝[≠] (0 : ℝ), ‖x⁻¹ • (smoothCutoff r r' (r' + x) - smoothCutoff r r' r')‖ ≤
        ‖x⁻¹ • (p (r' + x) - p r')‖ := by
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show -(r' - r) < 0 by linarith) (show 0 < r' - r by linarith))] with x hx
      by_cases hx0 : 0 ≤ x
      · have h1 : ¬ (r' + x ≤ r) := by linarith
        have h2 : r' ≤ r' + x := by linarith
        have heq1 : smoothCutoff r r' (r' + x) = 1 := by
          unfold smoothCutoff
          rw [ite_eq_right_iff.mpr fun h => False.elim (h1 h),
            ite_eq_left_iff.mpr fun h => False.elim (h h2)]
        have heq2 : smoothCutoff r r' r' = 1 := by
          unfold smoothCutoff
          rw [ite_eq_right_iff.mpr fun h => False.elim ((not_le.mpr hrr') h),
            ite_eq_left_iff.mpr fun h => False.elim (h le_rfl)]
        rw [heq1, heq2, sub_self, smul_zero, norm_zero]
        exact norm_nonneg _
      · push Not at hx0
        have h1 : ¬ (r' + x ≤ r) := by linarith [hx.1]
        have h2 : ¬ (r' ≤ r' + x) := by linarith
        have heq1 : smoothCutoff r r' (r' + x) = p (r' + x) := by
          unfold smoothCutoff
          rw [ite_eq_right_iff.mpr fun h => False.elim (h1 h),
            ite_eq_right_iff.mpr fun h => False.elim (h2 h)]
        have heq2 : smoothCutoff r r' r' = p r' := by
          rw [hpr']; unfold smoothCutoff
          rw [ite_eq_right_iff.mpr fun h => False.elim ((not_le.mpr hrr') h),
            ite_eq_left_iff.mpr fun h => False.elim (h le_rfl)]
        rw [heq1, heq2]
    exact squeeze_zero_norm' hbound (by simpa using hp0.norm)

lemma integral_smoothCutoffDeriv {r r' : ℝ} (hrr' : r < r') :
    ∫ t in r..r', smoothCutoffDeriv r r' t = 1 := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_smoothCutoff hrr' t)
    ((continuous_smoothCutoffDeriv hrr').intervalIntegrable r r')
  rw [hint]
  have h1 : smoothCutoff r r' r' = 1 := by
    unfold smoothCutoff; rw [ite_eq_right_iff.mpr fun h => False.elim ((not_le.mpr hrr') h),
      ite_eq_left_iff.mpr fun h => False.elim (h le_rfl)]
  have h0 : smoothCutoff r r' r = 0 := by
    unfold smoothCutoff; exact ite_eq_left_iff.mpr fun h => False.elim (h le_rfl)
  rw [h1, h0, sub_zero]


theorem cutoff_divergence_nonneg {Ω : Set ℂ} (hΩ : IsOpen Ω) {Q : ℂ → ℂ}
    (hQ : DifferentiableOn ℂ Q Ω) {R : ℝ} (hR : 0 < R)
    {η : ℂ → ℝ} {η' : ℂ → (ℂ →L[ℝ] ℝ)}
    (hη_deriv : ∀ w : ℂ, HasFDerivAt η (η' w) w)
    (hη'_cont : Continuous η')
    (hη_bnd : ∀ w : ℂ, 0 ≤ η w ∧ η w ≤ 1)
    (hη_bdry : ∀ w : ℂ, (R ≤ |w.re| ∨ R ≤ |w.im|) → η w = 1)
    {U_pole : Set ℂ} (hUpole_open : IsOpen U_pole) (hUpole_cov : Ωᶜ ⊆ U_pole)
    (hη_pole : ∀ w ∈ U_pole, η w = 1) :
    0 ≤ ∫ w in {w : ℂ | w.re ∈ Icc (-R) R ∧ w.im ∈ Icc (-R) R},
      (if w ∈ Ω then η' w (Q w * starRingEnd ℂ (deriv Q w)) else 0) := by
  set V : ℂ → ℂ := fun w => if w ∈ Ω then ((1 - η w : ℝ) : ℂ) * (Q w * starRingEnd ℂ (deriv Q w)) else 0
  have hQ'_diff : DifferentiableOn ℂ (deriv Q) Ω := hQ.deriv hΩ
  have hη_cont : Continuous η := continuous_iff_continuousAt.mpr fun w => (hη_deriv w).continuousAt
  have hV_zero_pole : ∀ w ∈ U_pole, V w = 0 := by
    intro w hw
    simp only [V]
    split_ifs with hmem
    · rw [hη_pole w hw, sub_self]; simp
    · rfl
  set G : ℂ → ℂ := fun w => Q w * starRingEnd ℂ (deriv Q w)
  have hG_fderiv : ∀ w ∈ Ω,
      HasFDerivAt G
        ((deriv Q w * starRingEnd ℂ (deriv Q w)) • (1 : ℂ →L[ℝ] ℂ) +
          (Q w * starRingEnd ℂ (deriv (deriv Q) w)) • Complex.conjCLE.toContinuousLinearMap) w := by
    intro w hw
    have h1 : HasFDerivAt Q (deriv Q w • (1 : ℂ →L[ℝ] ℂ)) w :=
      ((hQ.differentiableAt (hΩ.mem_nhds hw)).hasDerivAt).complexToReal_fderiv
    have h2_c : HasFDerivAt (deriv Q) (deriv (deriv Q) w • (1 : ℂ →L[ℝ] ℂ)) w :=
      ((hQ'_diff.differentiableAt (hΩ.mem_nhds hw)).hasDerivAt).complexToReal_fderiv
    have h2 : HasFDerivAt (fun z => starRingEnd ℂ (deriv Q z))
        (Complex.conjCLE.toContinuousLinearMap.comp (deriv (deriv Q) w • (1 : ℂ →L[ℝ] ℂ))) w :=
      Complex.conjCLE.hasFDerivAt.comp w h2_c
    have hmul := h1.fun_mul h2
    convert hmul using 1
    ext u
    simp only [add_apply, smul_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul, map_mul]
    ring
  set V' : ℂ → (ℂ →L[ℝ] ℂ) := fun w =>
    if w ∈ Ω then
      ((-η' w).smulRight (G w)) +
      (1 - η w) • ((deriv Q w * starRingEnd ℂ (deriv Q w)) • (1 : ℂ →L[ℝ] ℂ) +
        (Q w * starRingEnd ℂ (deriv (deriv Q) w)) • Complex.conjCLE.toContinuousLinearMap)
    else 0
  have hV_fderiv : ∀ w : ℂ, HasFDerivAt V (V' w) w := by
    intro w
    by_cases hw : w ∈ Ω
    · have hev : V =ᶠ[𝓝 w] fun z => (1 - η z) • G z := by
        filter_upwards [hΩ.mem_nhds hw] with z hz
        simp [V, G, hz, Complex.real_smul]
      have h1 : HasFDerivAt (fun z => 1 - η z) (-η' w) w := by
        simpa using (hasFDerivAt_const (1 : ℝ) w).fun_sub (hη_deriv w)
      have hprod := h1.smul (hG_fderiv w hw)
      have hV'eq : V' w = (1 - η w) • ((deriv Q w * starRingEnd ℂ (deriv Q w)) • (1 : ℂ →L[ℝ] ℂ) +
          (Q w * starRingEnd ℂ (deriv (deriv Q) w)) • Complex.conjCLE.toContinuousLinearMap) +
          (-η' w).smulRight (G w) := by
        simp only [V', hw, ↓reduceIte, add_comm]
      rw [hV'eq]
      exact hprod.congr_of_eventuallyEq hev
    · have hw_pole : w ∈ U_pole := hUpole_cov hw
      have hev : V =ᶠ[𝓝 w] fun _ => (0 : ℂ) := by
        filter_upwards [hUpole_open.mem_nhds hw_pole] with z hz
        exact hV_zero_pole z hz
      have hV'0 : V' w = 0 := by simp [V', hw]
      rw [hV'0]
      exact (hasFDerivAt_const (0 : ℂ) w).congr_of_eventuallyEq hev
  have hdiv_eq : ∀ w : ℂ,
      (V' w 1).re + (V' w I).im =
        if w ∈ Ω then (1 - η w) * (2 * ‖deriv Q w‖ ^ 2) - η' w (G w) else 0 := by
    intro w
    by_cases hw : w ∈ Ω
    · simp only [V', hw, ↓reduceIte, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        neg_apply, one_apply_eq_self, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
        Complex.real_smul, smul_eq_mul]
      have hη_lin : η' w (G w) = η' w 1 * (G w).re + η' w I * (G w).im := by
        have hGdecomp : G w = (G w).re • (1 : ℂ) + (G w).im • I := by
          apply Complex.ext <;> simp [Complex.real_smul]
        conv_lhs => rw [hGdecomp]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        ring
      have hmul_conj : deriv Q w * starRingEnd ℂ (deriv Q w) = ((‖deriv Q w‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hmul_conj, hη_lin]
      simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.conj_I, -Complex.ofReal_pow]
      ring
    · simp [V', hw]
  have hdiv_cont : Continuous (fun w : ℂ => (V' w 1).re + (V' w I).im) := by
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : w ∈ Ω
    · have hev : (fun z => (V' z 1).re + (V' z I).im) =ᶠ[𝓝 w]
          fun z => (1 - η z) * (2 * ‖deriv Q z‖ ^ 2) - η' z (G z) := by
        filter_upwards [hΩ.mem_nhds hw] with z hz
        rw [hdiv_eq z]; simp [hz]
      refine ContinuousAt.congr ?_ hev.symm
      have hQc : ContinuousAt Q w := (hQ.differentiableAt (hΩ.mem_nhds hw)).continuousAt
      have hQ'c : ContinuousAt (deriv Q) w := (hQ'_diff.differentiableAt (hΩ.mem_nhds hw)).continuousAt
      have hGc : ContinuousAt G w := hQc.mul (Complex.continuous_conj.continuousAt.comp hQ'c)
      have hη'ev : ContinuousAt (fun z => η' z (G z)) w :=
        (isBoundedBilinearMap_apply.continuous.continuousAt.comp
          (hη'_cont.continuousAt.prodMk hGc))
      exact ((continuousAt_const.sub hη_cont.continuousAt).mul
        (continuousAt_const.mul (hQ'c.norm.pow 2))).sub hη'ev
    · have hw_pole : w ∈ U_pole := hUpole_cov hw
      have hev : (fun z => (V' z 1).re + (V' z I).im) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
        filter_upwards [hUpole_open.mem_nhds hw_pole] with z hz
        have hV0_ev : V =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
          filter_upwards [hUpole_open.mem_nhds hz] with u hu; exact hV_zero_pole u hu
        have h0' : HasFDerivAt V (0 : ℂ →L[ℝ] ℂ) z :=
          (hasFDerivAt_const (0 : ℂ) z).congr_of_eventuallyEq hV0_ev
        have hV'0 : V' z = 0 := (hV_fderiv z).unique h0'
        simp [hV'0]
      exact continuousAt_const.congr hev.symm
  let a : Fin 2 → ℝ := fun _ => -R
  let b : Fin 2 → ℝ := fun _ => R
  have hab : a ≤ b := fun _ => by linarith
  let f : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x =>
    match i with
    | 0 => (V (pi2ToComplexCLM x)).re
    | 1 => (V (pi2ToComplexCLM x)).im
  let f' : Fin 2 → (Fin 2 → ℝ) → ((Fin 2 → ℝ) →L[ℝ] ℝ) := fun i x =>
    match i with
    | 0 => Complex.reCLM.comp ((V' (pi2ToComplexCLM x)).comp pi2ToComplexCLM.toContinuousLinearMap)
    | 1 => Complex.imCLM.comp ((V' (pi2ToComplexCLM x)).comp pi2ToComplexCLM.toContinuousLinearMap)
  have hf_fderiv : ∀ x : Fin 2 → ℝ, ∀ i : Fin 2, HasFDerivAt (f i) (f' i x) x := by
    intro x i
    have hVcomp : HasFDerivAt (fun y => V (pi2ToComplexCLM y))
        ((V' (pi2ToComplexCLM x)).comp pi2ToComplexCLM.toContinuousLinearMap) x :=
      (hV_fderiv (pi2ToComplexCLM x)).comp x pi2ToComplexCLM.hasFDerivAt
    fin_cases i
    · exact Complex.reCLM.hasFDerivAt.comp x hVcomp
    · exact Complex.imCLM.hasFDerivAt.comp x hVcomp
  have hf_cont : ∀ i : Fin 2, ContinuousOn (f i) (Icc a b) := fun i =>
    (continuous_iff_continuousAt.mpr fun x => (hf_fderiv x i).continuousAt).continuousOn
  have hsum_eq : ∀ x : Fin 2 → ℝ,
      (∑ i : Fin 2, f' i x (Pi.single i 1)) =
        (V' (pi2ToComplexCLM x) 1).re + (V' (pi2ToComplexCLM x) I).im := by
    intro x
    rw [Fin.sum_univ_two]
    have h0 : pi2ToComplexCLM (Pi.single 0 1) = 1 := by apply Complex.ext <;> simp
    have h1 : pi2ToComplexCLM (Pi.single 1 1) = I := by apply Complex.ext <;> simp
    simp [f', h0, h1]
  have hi_int : IntegrableOn (fun x => ∑ i : Fin 2, f' i x (Pi.single i 1)) (Icc a b) := by
    have hcont : Continuous (fun x => ∑ i : Fin 2, f' i x (Pi.single i 1)) := by
      simp_rw [hsum_eq]
      exact hdiv_cont.comp pi2ToComplexCLM.continuous
    exact hcont.continuousOn.integrableOn_Icc
  have hdiv_thm := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
    a b hab f f' ∅ countable_empty hf_cont (fun x _ => hf_fderiv x) hi_int
  have hbdry_zero : ∀ i : Fin 2,
      (∫ x in Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i), f i (Fin.insertNth i (b i) x)) -
      (∫ x in Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i), f i (Fin.insertNth i (a i) x)) = 0 := by
    intro i
    have hfront : ∀ x, f i (Fin.insertNth i (b i) x) = 0 := by
      intro x
      fin_cases i
      · have hη1 : η (pi2ToComplexCLM (Fin.insertNth 0 (b 0) x)) = 1 :=
          hη_bdry _ (Or.inl (by simp [b, abs_of_pos hR]))
        have hV0 : V (pi2ToComplexCLM (Fin.insertNth 0 (b 0) x)) = 0 := by
          simp only [V, hη1, sub_self, Complex.ofReal_zero, zero_mul, ite_self]
        change (V (pi2ToComplexCLM (Fin.insertNth 0 (b 0) x))).re = 0
        rw [hV0]; rfl
      · have hη1 : η (pi2ToComplexCLM (Fin.insertNth 1 (b 1) x)) = 1 :=
          hη_bdry _ (Or.inr (by simp [b, abs_of_pos hR]))
        have hV0 : V (pi2ToComplexCLM (Fin.insertNth 1 (b 1) x)) = 0 := by
          simp only [V, hη1, sub_self, Complex.ofReal_zero, zero_mul, ite_self]
        change (V (pi2ToComplexCLM (Fin.insertNth 1 (b 1) x))).im = 0
        rw [hV0]; rfl
    have hback : ∀ x, f i (Fin.insertNth i (a i) x) = 0 := by
      intro x
      fin_cases i
      · have hη1 : η (pi2ToComplexCLM (Fin.insertNth 0 (a 0) x)) = 1 :=
          hη_bdry _ (Or.inl (by simp [a, abs_of_pos hR]))
        have hV0 : V (pi2ToComplexCLM (Fin.insertNth 0 (a 0) x)) = 0 := by
          simp only [V, hη1, sub_self, Complex.ofReal_zero, zero_mul, ite_self]
        change (V (pi2ToComplexCLM (Fin.insertNth 0 (a 0) x))).re = 0
        rw [hV0]; rfl
      · have hη1 : η (pi2ToComplexCLM (Fin.insertNth 1 (a 1) x)) = 1 :=
          hη_bdry _ (Or.inr (by simp [a, abs_of_pos hR]))
        have hV0 : V (pi2ToComplexCLM (Fin.insertNth 1 (a 1) x)) = 0 := by
          simp only [V, hη1, sub_self, Complex.ofReal_zero, zero_mul, ite_self]
        change (V (pi2ToComplexCLM (Fin.insertNth 1 (a 1) x))).im = 0
        rw [hV0]; rfl
    simp [hfront, hback]
  have hzero_pi : (∫ x in Icc a b, (V' (pi2ToComplexCLM x) 1).re + (V' (pi2ToComplexCLM x) I).im) = 0 := by
    simp_rw [← hsum_eq]
    rw [hdiv_thm]
    exact Finset.sum_eq_zero fun i _ => hbdry_zero i
  set S : Set ℂ := {w : ℂ | w.re ∈ Icc (-R) R ∧ w.im ∈ Icc (-R) R}
  have hS_pre : Complex.measurableEquivPi ⁻¹' Icc a b = S := by
    ext w
    simp only [mem_preimage, mem_Icc, S, mem_ofPred_eq, a, b]
    constructor
    · intro ⟨hlo, hhi⟩
      exact ⟨⟨hlo 0, hhi 0⟩, ⟨hlo 1, hhi 1⟩⟩
    · intro ⟨hre, him⟩
      refine ⟨fun i => ?_, fun i => ?_⟩ <;> (fin_cases i <;> simp [hre.1, hre.2, him.1, him.2])
  have hpi_symm : ∀ w : ℂ, pi2ToComplexCLM (Complex.measurableEquivPi w) = w := by
    intro w; apply Complex.ext <;> simp [Complex.measurableEquivPi_apply]
  have hzero_C : (∫ w in S, (V' w 1).re + (V' w I).im) = 0 := by
    have hmp := Complex.volume_preserving_equiv_pi
    have hme := Complex.measurableEquivPi.measurableEmbedding
    have := hmp.setIntegral_preimage_emb hme (fun x => (V' (pi2ToComplexCLM x) 1).re + (V' (pi2ToComplexCLM x) I).im) (Icc a b)
    rw [hS_pre] at this
    simp_rw [hpi_symm] at this
    rw [this, hzero_pi]
  have hS_compact : IsCompact S := by
    have hS_eq : S = Complex.equivRealProdCLM ⁻¹' (Icc (-R) R ×ˢ Icc (-R) R) := by
      ext w
      exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
    rw [hS_eq]
    exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  have h1_cont : Continuous (fun w : ℂ => if w ∈ Ω then (1 - η w) * (2 * ‖deriv Q w‖ ^ 2) else 0) := by
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : w ∈ Ω
    · have hev : (fun z => if z ∈ Ω then (1 - η z) * (2 * ‖deriv Q z‖ ^ 2) else 0) =ᶠ[𝓝 w]
          fun z => (1 - η z) * (2 * ‖deriv Q z‖ ^ 2) := by
        filter_upwards [hΩ.mem_nhds hw] with z hz; simp [hz]
      have hQ'c : ContinuousAt (deriv Q) w := (hQ'_diff.differentiableAt (hΩ.mem_nhds hw)).continuousAt
      exact ((continuousAt_const.sub hη_cont.continuousAt).mul
        (continuousAt_const.mul (hQ'c.norm.pow 2))).congr hev.symm
    · have hw_pole : w ∈ U_pole := hUpole_cov hw
      have hev : (fun z => if z ∈ Ω then (1 - η z) * (2 * ‖deriv Q z‖ ^ 2) else 0) =ᶠ[𝓝 w]
          fun _ => (0 : ℝ) := by
        filter_upwards [hUpole_open.mem_nhds hw_pole] with z hz
        split_ifs <;> simp [hη_pole z hz]
      exact continuousAt_const.congr hev.symm
  have h2_cont : Continuous (fun w : ℂ => if w ∈ Ω then η' w (G w) else 0) := by
    have hsub : (fun w : ℂ => if w ∈ Ω then η' w (G w) else 0) =
        fun w => (if w ∈ Ω then (1 - η w) * (2 * ‖deriv Q w‖ ^ 2) else 0) -
          ((V' w 1).re + (V' w I).im) := by
      ext w; rw [hdiv_eq w]; split_ifs <;> ring
    rw [hsub]
    exact h1_cont.sub hdiv_cont
  have h1_int : IntegrableOn (fun w : ℂ => if w ∈ Ω then (1 - η w) * (2 * ‖deriv Q w‖ ^ 2) else 0) S :=
    h1_cont.continuousOn.integrableOn_compact hS_compact
  have h2_int : IntegrableOn (fun w : ℂ => if w ∈ Ω then η' w (G w) else 0) S :=
    h2_cont.continuousOn.integrableOn_compact hS_compact
  have hdiff_eq : (∫ w in S, (V' w 1).re + (V' w I).im) =
      (∫ w in S, if w ∈ Ω then (1 - η w) * (2 * ‖deriv Q w‖ ^ 2) else 0) -
      (∫ w in S, if w ∈ Ω then η' w (G w) else 0) := by
    rw [← integral_sub h1_int h2_int]
    refine setIntegral_congr_fun hS_compact.measurableSet fun w _ => ?_
    rw [hdiv_eq w]; split_ifs <;> ring
  have hnonneg : 0 ≤ ∫ w in S, if w ∈ Ω then (1 - η w) * (2 * ‖deriv Q w‖ ^ 2) else 0 := by
    refine setIntegral_nonneg hS_compact.measurableSet fun w _ => ?_
    split_ifs
    · exact mul_nonneg (by linarith [(hη_bnd w).2]) (by positivity)
    · exact le_rfl
  linarith


lemma integral_exp_int_mul_I (k : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (((k : ℝ) * θ : ℝ) * I) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul]
    push_cast; ring
  · have hkc : ((k : ℝ) : ℂ) * I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (Int.cast_ne_zero.mpr hk)) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ => Complex.exp (((k : ℝ) * t : ℝ) * I) / (((k : ℝ) : ℂ) * I))
          (Complex.exp (((k : ℝ) * θ : ℝ) * I)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => ((k : ℝ) * t : ℂ) * I) (((k : ℝ) : ℂ) * I) θ := by
        have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
        have := (hid.const_mul ((k : ℝ) : ℂ)).mul_const I
        simpa using this
      have h2 := (h1.cexp).div_const (((k : ℝ) : ℂ) * I)
      convert h2 using 1
      · ext t; push_cast; rfl
      · push_cast; field_simp [hkc]
    have hcont : Continuous (fun t : ℝ => Complex.exp (((k : ℝ) * t : ℝ) * I)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-Real.pi) Real.pi)]
    have hpi : Complex.exp (((k : ℝ) * Real.pi : ℝ) * I) = Complex.exp (((k : ℝ) * (-Real.pi) : ℝ) * I) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨k, ?_⟩
      push_cast; ring
    rw [hpi, sub_self]

theorem circle_parseval_radial_le {r₁ : ℝ} (_hr₁ : 0 < r₁)
    {m : ℕ} {α : ℕ → ℂ} {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 r₁))
    (hg : ∀ z ∈ ball 0 r₁ \ {0}, g z = (∑ k ∈ Finset.Icc 1 m, α k * z ^ (-(k : ℤ))) + h z)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < r₁) (N : ℕ) :
    (∫ θ in (-Real.pi)..Real.pi,
        -(let z := (ρ : ℂ) * Complex.exp ((θ : ℂ) * I)
          (z * starRingEnd ℂ (g z) * deriv g z).re)) ≤
      2 * Real.pi *
        ((∑ k ∈ Finset.Icc 1 m, (k : ℝ) * ‖α k‖ ^ 2 * ρ ^ (-(2 * (k : ℤ)))) -
          ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖taylorCoeff h n‖ ^ 2 * ρ ^ (2 * n)) := by
  have hρ_sub : closedBall (0 : ℂ) ρ ⊆ ball 0 r₁ := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz; rw [mem_ball_zero_iff]; exact lt_of_le_of_lt hz hρ1
  have hP_deriv : ∀ z : ℂ, z ≠ 0 →
      HasDerivAt (fun w : ℂ => ∑ k ∈ Finset.Icc 1 m, α k * w ^ (-(k : ℤ)))
        (∑ k ∈ Finset.Icc 1 m, (-(k : ℂ)) * α k * z ^ (-(k : ℤ) - 1)) z := by
    intro z hz
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hp := (hasDerivAt_zpow (-(k : ℤ)) z (Or.inl hz)).const_mul (α k)
    convert hp using 1
    push_cast; ring
  have hzg'_eq : ∀ z ∈ ball 0 r₁ \ {0},
      z * deriv g z = (∑ k ∈ Finset.Icc 1 m, (-(k : ℂ)) * α k * z ^ (-(k : ℤ))) + z * deriv h z := by
    intro z hz
    have hz_ne : z ≠ 0 := hz.2
    have hopen : IsOpen (ball (0 : ℂ) r₁ \ {0}) := isOpen_ball.sdiff isClosed_singleton
    have hev : g =ᶠ[𝓝 z] fun w => (∑ k ∈ Finset.Icc 1 m, α k * w ^ (-(k : ℤ))) + h w := by
      filter_upwards [hopen.mem_nhds hz] with w hw; exact hg w hw
    have hh' := (hh.differentiableAt (isOpen_ball.mem_nhds hz.1)).hasDerivAt
    have hd := (hP_deriv z hz_ne).fun_add hh'
    rw [hev.deriv_eq, hd.deriv, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hzpow : z * z ^ (-(k : ℤ) - 1) = z ^ (-(k : ℤ)) := by
      rw [mul_comm, ← zpow_add_one₀ hz_ne]; congr 1; omega
    calc z * (-(k : ℂ) * α k * z ^ (-(k : ℤ) - 1))
        = -(k : ℂ) * α k * (z * z ^ (-(k : ℤ) - 1)) := by ring
      _ = -(k : ℂ) * α k * z ^ (-(k : ℤ)) := by rw [hzpow]
  obtain ⟨R₀, hR₀_gt, hR₀_lt⟩ := exists_between hρ1
  have hR₀_pos : 0 < R₀ := lt_trans hρ0 hR₀_gt
  have hdiff_R₀ : DiffContOnCl ℂ h (ball 0 R₀) := by
    refine ⟨hh.mono (ball_subset_ball hR₀_lt.le), ?_⟩
    rw [closure_ball (0 : ℂ) hR₀_pos.ne']
    exact hh.continuousOn.mono fun z hz => by
      rw [mem_closedBall_zero_iff] at hz; rw [mem_ball_zero_iff]; exact lt_of_le_of_lt hz hR₀_lt
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) R₀).exists_bound_of_continuousOn
    (hdiff_R₀.continuousOn.mono (by rw [closure_ball (0 : ℂ) hR₀_pos.ne']; exact sphere_subset_closedBall))
  have hC_nn : 0 ≤ C := le_trans (norm_nonneg _) (hC ((R₀ : ℂ)) (by simp [abs_of_pos hR₀_pos]))
  have hcoeff_bnd : ∀ n : ℕ, ‖taylorCoeff h n‖ ≤ C / R₀ ^ n := by
    intro n
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR₀_pos hdiff_R₀ hC
    have hfpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    rw [taylorCoeff, norm_mul, norm_inv, Complex.norm_natCast]
    calc (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n h 0‖
        ≤ (n.factorial : ℝ)⁻¹ * ((n.factorial : ℝ) * C / R₀ ^ n) :=
          mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hfpos.le)
      _ = C / R₀ ^ n := by field_simp [hfpos.ne']
  set b : ℕ → ℂ := taylorCoeff h
  set hM : ℕ → ℂ → ℂ := fun M z => ∑ n ∈ Finset.range M, b n * z ^ n
  set dhM : ℕ → ℂ → ℂ := fun M z => ∑ n ∈ Finset.range M, (n : ℂ) * b n * z ^ n
  have hr_ratio : ρ / R₀ < 1 := (div_lt_one hR₀_pos).mpr hR₀_gt
  have hr_ratio_nn : 0 ≤ ρ / R₀ := div_nonneg hρ0.le hR₀_pos.le
  have hh_tend : TendstoUniformlyOn hM h atTop (sphere 0 ρ) := by
    have hsum_u : Summable (fun n : ℕ => C * (ρ / R₀) ^ n) :=
      (summable_geometric_of_lt_one hr_ratio_nn hr_ratio).mul_left C
    have hdom : ∀ n : ℕ, ∀ z ∈ sphere (0 : ℂ) ρ, ‖b n * z ^ n‖ ≤ C * (ρ / R₀) ^ n := by
      intro n z hz
      rw [mem_sphere_zero_iff_norm] at hz
      rw [norm_mul, norm_pow, hz, div_pow]
      calc ‖b n‖ * ρ ^ n ≤ (C / R₀ ^ n) * ρ ^ n := mul_le_mul_of_nonneg_right (hcoeff_bnd n) (pow_nonneg hρ0.le _)
        _ = C * (ρ ^ n / R₀ ^ n) := by ring
    have htu := tendstoUniformlyOn_tsum_nat hsum_u hdom
    refine htu.congr_right fun z hz => ?_
    have hz_ball : z ∈ ball (0 : ℂ) r₁ := hρ_sub (sphere_subset_closedBall hz)
    have hhs := Complex.hasSum_taylorSeries_on_ball (hh.mono (ball_subset_ball hR₀_lt.le))
      (by rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hR₀_gt)
    have hhs' : HasSum (fun n : ℕ => b n * z ^ n) (h z) := by
      convert hhs using 1; ext n; simp [b, taylorCoeff, smul_eq_mul]; ring
    exact hhs'.tsum_eq
  have hdh_tend : TendstoUniformlyOn dhM (fun z => z * deriv h z) atTop (sphere 0 ρ) := by
    have hsum_u : Summable (fun n : ℕ => C * ((n : ℝ) * (ρ / R₀) ^ n)) :=
      (summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hr_ratio_nn])).mul_left C |>.congr (fun n => by simp [pow_one])
    have hdom : ∀ n : ℕ, ∀ z ∈ sphere (0 : ℂ) ρ, ‖(n : ℂ) * b n * z ^ n‖ ≤ C * ((n : ℝ) * (ρ / R₀) ^ n) := by
      intro n z hz
      rw [mem_sphere_zero_iff_norm] at hz
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, hz, div_pow]
      calc (n : ℝ) * ‖b n‖ * ρ ^ n ≤ (n : ℝ) * (C / R₀ ^ n) * ρ ^ n :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcoeff_bnd n) (Nat.cast_nonneg n)) (pow_nonneg hρ0.le _)
        _ = C * ((n : ℝ) * (ρ ^ n / R₀ ^ n)) := by ring
    have htu := tendstoUniformlyOn_tsum_nat hsum_u hdom
    refine htu.congr_right fun z hz => ?_
    have hz_ball : z ∈ ball (0 : ℂ) R₀ := by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hR₀_gt
    have hhs := Complex.hasSum_taylorSeries_on_ball ((hh.deriv isOpen_ball).mono (ball_subset_ball hR₀_lt.le)) hz_ball
    have hhs_shift : HasSum (fun n : ℕ => (n : ℂ) * b n * z ^ n) (z * deriv h z) := by
      have h1 : HasSum (fun n : ℕ => z * (((n.factorial : ℂ)⁻¹ • z ^ n • iteratedDeriv n (deriv h) 0))) (z * deriv h z) := by
        simpa only [sub_zero] using hhs.mul_left z
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
      convert h1 using 1
      ext n
      have hit : iteratedDeriv (n + 1) h 0 = iteratedDeriv n (deriv h) 0 :=
        congrFun (iteratedDeriv_succ' (f := h) (n := n)) 0
      simp only [b, taylorCoeff, hit, Nat.factorial_succ, Nat.cast_mul, smul_eq_mul]
      have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hn1, hnf]; ring
    exact hhs_shift.tsum_eq
  set P : ℂ → ℂ := fun z => ∑ k ∈ Finset.Icc 1 m, α k * z ^ (-(k : ℤ))
  set dP : ℂ → ℂ := fun z => ∑ k ∈ Finset.Icc 1 m, (-(k : ℂ)) * α k * z ^ (-(k : ℤ))
  set eθ : ℝ → ℂ := fun θ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * I)
  have heθ_sphere : ∀ θ : ℝ, eθ θ ∈ sphere (0 : ℂ) ρ := fun θ => by
    simp [eθ, abs_of_pos hρ0]
  have hM_eval : ∀ M : ℕ,
      (∫ θ in (-Real.pi)..Real.pi,
        starRingEnd ℂ (P (eθ θ) + hM M (eθ θ)) * (dP (eθ θ) + dhM M (eθ θ))) =
      ((2 * Real.pi : ℝ) : ℂ) *
        ((∑ k ∈ Finset.Icc 1 m, (-(k : ℂ)) * ((‖α k‖ ^ 2 : ℝ) : ℂ) * ((ρ ^ (-(2 * (k : ℤ))) : ℝ) : ℂ)) +
          ∑ n ∈ Finset.range M, (n : ℂ) * ((‖b n‖ ^ 2 : ℝ) : ℂ) * ((ρ ^ (2 * n) : ℝ) : ℂ)) := by
    intro M
    have hconj_eθ : ∀ θ : ℝ, starRingEnd ℂ (eθ θ) = (ρ : ℂ) * Complex.exp ((-(θ : ℝ) : ℂ) * I) := by
      intro θ
      simp [eθ, ← Complex.exp_conj]
    have hexp_zpow : ∀ (θ : ℝ) (j : ℤ), (eθ θ) ^ j = ((ρ ^ j : ℝ) : ℂ) * Complex.exp (((j : ℝ) * θ : ℝ) * I) := by
      intro θ j
      simp only [eθ, mul_zpow, ← Complex.exp_int_mul, Complex.ofReal_zpow]
      congr 2; push_cast; ring
    have hexp_pow : ∀ (θ : ℝ) (n : ℕ), (eθ θ) ^ n = ((ρ ^ n : ℝ) : ℂ) * Complex.exp (((n : ℝ) * θ : ℝ) * I) := by
      intro θ n
      simpa using hexp_zpow θ (n : ℤ)
    have hconj_zpow : ∀ (θ : ℝ) (j : ℤ),
        starRingEnd ℂ ((eθ θ) ^ j) = ((ρ ^ j : ℝ) : ℂ) * Complex.exp (((-(j : ℝ)) * θ : ℝ) * I) := by
      intro θ j
      rw [hexp_zpow, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2; simp
    have hconj_pow : ∀ (θ : ℝ) (n : ℕ),
        starRingEnd ℂ ((eθ θ) ^ n) = ((ρ ^ n : ℝ) : ℂ) * Complex.exp (((-(n : ℝ)) * θ : ℝ) * I) := by
      intro θ n
      simpa using hconj_zpow θ (n : ℤ)
    have hsplit : ∀ θ : ℝ,
        starRingEnd ℂ (P (eθ θ) + hM M (eθ θ)) * (dP (eθ θ) + dhM M (eθ θ)) =
        (∑ j ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Icc 1 m,
            starRingEnd ℂ (α j) * (-(k : ℂ) * α k) * ((ρ ^ (-(j : ℤ) - (k : ℤ)) : ℝ) : ℂ) *
              Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ * I)) +
        (∑ j ∈ Finset.Icc 1 m, ∑ n ∈ Finset.range M,
            starRingEnd ℂ (α j) * ((n : ℂ) * b n) * ((ρ ^ (-(j : ℤ) + (n : ℤ)) : ℝ) : ℂ) *
              Complex.exp ((((j : ℤ) + (n : ℤ) : ℤ) : ℝ) * θ * I)) +
        (∑ n ∈ Finset.range M, ∑ k ∈ Finset.Icc 1 m,
            starRingEnd ℂ (b n) * (-(k : ℂ) * α k) * ((ρ ^ ((n : ℤ) - (k : ℤ)) : ℝ) : ℂ) *
              Complex.exp (((-(n : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ * I)) +
        (∑ n ∈ Finset.range M, ∑ l ∈ Finset.range M,
            starRingEnd ℂ (b n) * ((l : ℂ) * b l) * ((ρ ^ (n + l) : ℝ) : ℂ) *
              Complex.exp ((((l : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ * I)) := by
      intro θ
      have hquad : starRingEnd ℂ (P (eθ θ) + hM M (eθ θ)) * (dP (eθ θ) + dhM M (eθ θ)) =
          starRingEnd ℂ (P (eθ θ)) * dP (eθ θ) + starRingEnd ℂ (P (eθ θ)) * dhM M (eθ θ) +
          starRingEnd ℂ (hM M (eθ θ)) * dP (eθ θ) + starRingEnd ℂ (hM M (eθ θ)) * dhM M (eθ θ) := by
        rw [map_add]; ring
      rw [hquad]
      simp only [P, dP, hM, dhM, map_sum, map_mul]
      have hsum_prod : ∀ (s₁ s₂ : Finset ℕ) (f₁ f₂ : ℕ → ℂ),
          (∑ i ∈ s₁, f₁ i) * (∑ j ∈ s₂, f₂ j) = ∑ i ∈ s₁, ∑ j ∈ s₂, f₁ i * f₂ j := by
        intro s₁ s₂ f₁ f₂
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.mul_sum s₂ f₂ (f₁ i)
      rw [hsum_prod, hsum_prod, hsum_prod, hsum_prod]
      congr 1; congr 1; congr 1
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [hconj_zpow, hexp_zpow]
        have hρ_add : ((ρ ^ (-(j : ℤ)) : ℝ) : ℂ) * ((ρ ^ (-(k : ℤ)) : ℝ) : ℂ) = ((ρ ^ (-(j : ℤ) - (k : ℤ)) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← zpow_add₀ hρ0.ne']; rfl
        have hexp_m : Complex.exp (((-((-(j : ℤ) : ℤ) : ℝ)) * θ : ℝ) * I) * Complex.exp (((((-(k : ℤ) : ℤ) : ℝ)) * θ : ℝ) * I) =
            Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ * I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [← hρ_add, ← hexp_m]; ring
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n _ => ?_
        rw [hconj_zpow, hexp_pow]
        have hρ_add : ((ρ ^ (-(j : ℤ)) : ℝ) : ℂ) * ((ρ ^ n : ℝ) : ℂ) = ((ρ ^ (-(j : ℤ) + (n : ℤ)) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← zpow_natCast ρ n, ← zpow_add₀ hρ0.ne']
        have hexp_m : Complex.exp (((-((-(j : ℤ) : ℤ) : ℝ)) * θ : ℝ) * I) * Complex.exp (((n : ℝ) * θ : ℝ) * I) =
            Complex.exp ((((j : ℤ) + (n : ℤ) : ℤ) : ℝ) * θ * I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [← hρ_add, ← hexp_m]; ring
      · refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_
        rw [hconj_pow, hexp_zpow]
        have hρ_add : ((ρ ^ n : ℝ) : ℂ) * ((ρ ^ (-(k : ℤ)) : ℝ) : ℂ) = ((ρ ^ ((n : ℤ) - (k : ℤ)) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← zpow_natCast ρ n, ← zpow_add₀ hρ0.ne']; rfl
        have hexp_m : Complex.exp (((-(n : ℝ)) * θ : ℝ) * I) * Complex.exp (((((-(k : ℤ) : ℤ) : ℝ)) * θ : ℝ) * I) =
            Complex.exp (((-(n : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ * I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [← hρ_add, ← hexp_m]; ring
      · refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun l _ => ?_
        rw [hconj_pow, hexp_pow]
        have hρ_add : ((ρ ^ n : ℝ) : ℂ) * ((ρ ^ l : ℝ) : ℂ) = ((ρ ^ (n + l) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← pow_add]
        have hexp_m : Complex.exp (((-(n : ℝ)) * θ : ℝ) * I) * Complex.exp (((l : ℝ) * θ : ℝ) * I) =
            Complex.exp ((((l : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ * I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [← hρ_add, ← hexp_m]; ring
    simp_rw [hsplit]
    have hint_sum : ∀ (s : Finset ℕ) (F : ℕ → ℝ → ℂ),
        (∀ i ∈ s, IntervalIntegrable (F i) volume (-Real.pi) Real.pi) →
        (∫ θ in (-Real.pi)..Real.pi, ∑ i ∈ s, F i θ) = ∑ i ∈ s, ∫ θ in (-Real.pi)..Real.pi, F i θ := by
      intro s F hF
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hFa : IntervalIntegrable (F a) volume (-Real.pi) Real.pi := hF a (Finset.mem_insert_self a s)
        have hFs : IntervalIntegrable (fun θ => ∑ i ∈ s, F i θ) volume (-Real.pi) Real.pi := by
          have : (fun θ => ∑ i ∈ s, F i θ) = ∑ i ∈ s, F i := by ext θ; simp
          rw [this]
          exact IntervalIntegrable.sum s fun i hi => hF i (Finset.mem_insert_of_mem hi)
        simp_rw [Finset.sum_insert ha]
        rw [intervalIntegral.integral_add hFa hFs, ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]
    have hint_c : ∀ (c : ℂ) (q : ℤ),
        IntervalIntegrable (fun θ : ℝ => c * Complex.exp (((q : ℝ) * θ : ℝ) * I)) volume (-Real.pi) Real.pi :=
      fun c q => (by fun_prop : Continuous fun θ : ℝ => c * Complex.exp (((q : ℝ) * θ : ℝ) * I)).intervalIntegrable _ _
    have hA_int : ∀ (s₁ s₂ : Finset ℕ) (c : ℕ → ℕ → ℂ) (q : ℕ → ℕ → ℤ),
        IntervalIntegrable
          (fun θ : ℝ => ∑ i ∈ s₁, ∑ j ∈ s₂, c i j * Complex.exp ((((q i j : ℤ) : ℝ) * θ : ℝ) * I)) volume (-Real.pi) Real.pi := by
      intro s₁ s₂ c q
      have : (fun θ : ℝ => ∑ i ∈ s₁, ∑ j ∈ s₂, c i j * Complex.exp ((((q i j : ℤ) : ℝ) * θ : ℝ) * I)) =
          ∑ i ∈ s₁, ∑ j ∈ s₂, fun θ : ℝ => c i j * Complex.exp ((((q i j : ℤ) : ℝ) * θ : ℝ) * I) := by
        ext θ; simp
      rw [this]
      exact IntervalIntegrable.sum s₁ fun i _ => IntervalIntegrable.sum s₂ fun j _ => hint_c (c i j) (q i j)
    have hint_sum_sum : ∀ (s₁ s₂ : Finset ℕ) (c : ℕ → ℕ → ℂ) (q : ℕ → ℕ → ℤ),
        (∫ θ in (-Real.pi)..Real.pi, ∑ i ∈ s₁, ∑ j ∈ s₂, c i j * Complex.exp ((((q i j : ℤ) : ℝ) * θ : ℝ) * I)) =
        ∑ i ∈ s₁, ∑ j ∈ s₂, c i j * (if q i j = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0) := by
      intro s₁ s₂ c q
      rw [hint_sum s₁ (fun i θ => ∑ j ∈ s₂, c i j * Complex.exp ((((q i j : ℤ) : ℝ) * θ : ℝ) * I)) (fun i _ => by
        have : (fun θ : ℝ => ∑ j ∈ s₂, c i j * Complex.exp ((((q i j : ℤ) : ℝ) * θ : ℝ) * I)) =
            ∑ j ∈ s₂, fun θ : ℝ => c i j * Complex.exp ((((q i j : ℤ) : ℝ) * θ : ℝ) * I) := by ext θ; simp
        rw [this]; exact IntervalIntegrable.sum s₂ fun j _ => hint_c (c i j) (q i j))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hint_sum s₂ (fun j θ => c i j * Complex.exp ((((q i j : ℤ) : ℝ) * θ : ℝ) * I)) (fun j _ => hint_c (c i j) (q i j))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
    let c1 : ℕ → ℕ → ℂ := fun j k =>
      starRingEnd ℂ (α j) * (-(k : ℂ) * α k) * ((ρ ^ (-(j : ℤ) - (k : ℤ)) : ℝ) : ℂ)
    let q1 : ℕ → ℕ → ℤ := fun j k => (j : ℤ) - (k : ℤ)
    let c2 : ℕ → ℕ → ℂ := fun j n =>
      starRingEnd ℂ (α j) * ((n : ℂ) * b n) * ((ρ ^ (-(j : ℤ) + (n : ℤ)) : ℝ) : ℂ)
    let q2 : ℕ → ℕ → ℤ := fun j n => (j : ℤ) + (n : ℤ)
    let c3 : ℕ → ℕ → ℂ := fun n k =>
      starRingEnd ℂ (b n) * (-(k : ℂ) * α k) * ((ρ ^ ((n : ℤ) - (k : ℤ)) : ℝ) : ℂ)
    let q3 : ℕ → ℕ → ℤ := fun n k => -(n : ℤ) - (k : ℤ)
    let c4 : ℕ → ℕ → ℂ := fun n l =>
      starRingEnd ℂ (b n) * ((l : ℂ) * b l) * ((ρ ^ (n + l) : ℝ) : ℂ)
    let q4 : ℕ → ℕ → ℤ := fun n l => (l : ℤ) - (n : ℤ)
    have hInt1 := hA_int (Finset.Icc 1 m) (Finset.Icc 1 m) c1 q1
    have hInt2 := hA_int (Finset.Icc 1 m) (Finset.range M) c2 q2
    have hInt3 := hA_int (Finset.range M) (Finset.Icc 1 m) c3 q3
    have hInt4 := hA_int (Finset.range M) (Finset.range M) c4 q4
    have hI1 := hint_sum_sum (Finset.Icc 1 m) (Finset.Icc 1 m) c1 q1
    have hI2 := hint_sum_sum (Finset.Icc 1 m) (Finset.range M) c2 q2
    have hI3 := hint_sum_sum (Finset.range M) (Finset.Icc 1 m) c3 q3
    have hI4 := hint_sum_sum (Finset.range M) (Finset.range M) c4 q4
    simp_rw [← Complex.ofReal_mul]
    rw [intervalIntegral.integral_add ((hInt1.add hInt2).add hInt3) hInt4,
      intervalIntegral.integral_add (hInt1.add hInt2) hInt3,
      intervalIntegral.integral_add hInt1 hInt2, hI1, hI2, hI3, hI4]
    dsimp only [c1, q1, c2, q2, c3, q3, c4, q4]
    have hT2 : (∑ j ∈ Finset.Icc 1 m, ∑ n ∈ Finset.range M,
        starRingEnd ℂ (α j) * ((n : ℂ) * b n) * ((ρ ^ (-(j : ℤ) + (n : ℤ)) : ℝ) : ℂ) *
          (if (j : ℤ) + (n : ℤ) = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun n _ => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]; ring
    have hT3 : (∑ n ∈ Finset.range M, ∑ k ∈ Finset.Icc 1 m,
        starRingEnd ℂ (b n) * (-(k : ℂ) * α k) * ((ρ ^ ((n : ℤ) - (k : ℤ)) : ℝ) : ℂ) *
          (if -(n : ℤ) - (k : ℤ) = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]; ring
    have hT1 : (∑ j ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Icc 1 m,
        starRingEnd ℂ (α j) * (-(k : ℂ) * α k) * ((ρ ^ (-(j : ℤ) - (k : ℤ)) : ℝ) : ℂ) *
          (if (j : ℤ) - (k : ℤ) = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0)) =
        ((2 * Real.pi : ℝ) : ℂ) *
          ∑ k ∈ Finset.Icc 1 m, (-(k : ℂ)) * ((‖α k‖ ^ 2 : ℝ) : ℂ) * ((ρ ^ (-(2 * (k : ℤ))) : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.sum_eq_single j]
      · simp only [sub_self, ↓reduceIte]
        have hc : starRingEnd ℂ (α j) * α j = ((‖α j‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h2j : -(j : ℤ) - (j : ℤ) = -(2 * (j : ℤ)) := by omega
        rw [h2j]
        calc starRingEnd ℂ (α j) * (-(j : ℂ) * α j) * ((ρ ^ (-(2 * (j : ℤ))) : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)
            = ((2 * Real.pi : ℝ) : ℂ) * (-(j : ℂ) * (starRingEnd ℂ (α j) * α j) * ((ρ ^ (-(2 * (j : ℤ))) : ℝ) : ℂ)) := by ring
          _ = _ := by rw [hc]
      · intro k _ hkj; rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]; ring
      · intro hj'; exact False.elim (hj' hj)
    have hT4 : (∑ n ∈ Finset.range M, ∑ l ∈ Finset.range M,
        starRingEnd ℂ (b n) * ((l : ℂ) * b l) * ((ρ ^ (n + l) : ℝ) : ℂ) *
          (if (l : ℤ) - (n : ℤ) = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0)) =
        ((2 * Real.pi : ℝ) : ℂ) *
          ∑ n ∈ Finset.range M, (n : ℂ) * ((‖b n‖ ^ 2 : ℝ) : ℂ) * ((ρ ^ (2 * n) : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.sum_eq_single n]
      · simp only [sub_self, ↓reduceIte]
        have hc : starRingEnd ℂ (b n) * b n = ((‖b n‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h2n : n + n = 2 * n := by omega
        rw [h2n]
        calc starRingEnd ℂ (b n) * ((n : ℂ) * b n) * ((ρ ^ (2 * n) : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)
            = ((2 * Real.pi : ℝ) : ℂ) * ((n : ℂ) * (starRingEnd ℂ (b n) * b n) * ((ρ ^ (2 * n) : ℝ) : ℂ)) := by ring
          _ = _ := by rw [hc]
      · intro l _ hln; rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]; ring
      · intro hn'; exact False.elim (hn' hn)
    rw [hT1, hT2, hT3, hT4, add_zero, add_zero, mul_add]
  have heθ_ne : ∀ θ : ℝ, eθ θ ≠ 0 := fun θ h0 => by
    have := heθ_sphere θ; rw [mem_sphere_zero_iff_norm, h0, norm_zero] at this; linarith
  have hPc_cont : Continuous (fun θ => P (eθ θ)) := by
    have heθ_cont : Continuous eθ := by fun_prop
    have hsum : ∀ s : Finset ℕ, Continuous fun θ => ∑ k ∈ s, α k * (eθ θ) ^ (-(k : ℤ)) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuous_const.mul (heθ_cont.zpow₀ (-(a : ℤ)) fun θ => Or.inl (heθ_ne θ))).add ih
    exact hsum (Finset.Icc 1 m)
  have hdPc_cont : Continuous (fun θ => dP (eθ θ)) := by
    have heθ_cont : Continuous eθ := by fun_prop
    have hsum : ∀ s : Finset ℕ, Continuous fun θ => ∑ k ∈ s, (-(k : ℂ)) * α k * (eθ θ) ^ (-(k : ℤ)) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuous_const.mul (heθ_cont.zpow₀ (-(a : ℤ)) fun θ => Or.inl (heθ_ne θ))).add ih
    exact hsum (Finset.Icc 1 m)
  have htu_prod : TendstoUniformlyOn
      (fun M θ => -(starRingEnd ℂ (P (eθ θ) + hM M (eθ θ)) * (dP (eθ θ) + dhM M (eθ θ))).re)
      (fun θ => -(starRingEnd ℂ (g (eθ θ)) * (eθ θ * deriv g (eθ θ))).re)
      atTop (uIcc (-Real.pi) Real.pi) := by
    have htu1 : TendstoUniformlyOn (fun M θ => hM M (eθ θ)) (fun θ => h (eθ θ)) atTop (uIcc (-Real.pi) Real.pi) := by
      rw [Metric.tendstoUniformlyOn_iff] at hh_tend ⊢
      intro ε hε
      filter_upwards [hh_tend ε hε] with M hMe θ _
      exact hMe (eθ θ) (heθ_sphere θ)
    have htu2 : TendstoUniformlyOn (fun M θ => dhM M (eθ θ)) (fun θ => eθ θ * deriv h (eθ θ)) atTop (uIcc (-Real.pi) Real.pi) := by
      rw [Metric.tendstoUniformlyOn_iff] at hdh_tend ⊢
      intro ε hε
      filter_upwards [hdh_tend ε hε] with M hMe θ _
      exact hMe (eθ θ) (heθ_sphere θ)
    have htu_A : TendstoUniformlyOn (fun M θ => starRingEnd ℂ (P (eθ θ) + hM M (eθ θ)))
        (fun θ => starRingEnd ℂ (g (eθ θ))) atTop (uIcc (-Real.pi) Real.pi) := by
      have h1 : TendstoUniformlyOn (fun M θ => P (eθ θ) + hM M (eθ θ))
          (fun θ => P (eθ θ) + h (eθ θ)) atTop (uIcc (-Real.pi) Real.pi) := by
        rw [Metric.tendstoUniformlyOn_iff] at htu1 ⊢
        intro ε hε
        filter_upwards [htu1 ε hε] with M hMe θ hθ
        simpa [dist_eq_norm] using hMe θ hθ
      have h2 := Complex.conjCLE.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformlyOn h1
      refine h2.congr_right fun θ _ => ?_
      have hmem : eθ θ ∈ ball (0 : ℂ) r₁ \ {0} := by
        refine ⟨hρ_sub (sphere_subset_closedBall (heθ_sphere θ)), ?_⟩
        intro h0; have := heθ_sphere θ; rw [mem_sphere_zero_iff_norm, h0, norm_zero] at this; linarith
      simp [hg (eθ θ) hmem, P]
    have htu_B : TendstoUniformlyOn (fun M θ => dP (eθ θ) + dhM M (eθ θ))
        (fun θ => eθ θ * deriv g (eθ θ)) atTop (uIcc (-Real.pi) Real.pi) := by
      have h1 : TendstoUniformlyOn (fun M θ => dP (eθ θ) + dhM M (eθ θ))
          (fun θ => dP (eθ θ) + eθ θ * deriv h (eθ θ)) atTop (uIcc (-Real.pi) Real.pi) := by
        rw [Metric.tendstoUniformlyOn_iff] at htu2 ⊢
        intro ε hε
        filter_upwards [htu2 ε hε] with M hMe θ hθ
        simpa [dist_eq_norm] using hMe θ hθ
      refine h1.congr_right fun θ _ => ?_
      have hmem : eθ θ ∈ ball (0 : ℂ) r₁ \ {0} := by
        refine ⟨hρ_sub (sphere_subset_closedBall (heθ_sphere θ)), ?_⟩
        intro h0; have := heθ_sphere θ; rw [mem_sphere_zero_iff_norm, h0, norm_zero] at this; linarith
      simp [hzg'_eq (eθ θ) hmem, dP]
    have hA_cont : ContinuousOn (fun θ => starRingEnd ℂ (g (eθ θ))) (uIcc (-Real.pi) Real.pi) := by
      have hc : ContinuousOn (fun θ => P (eθ θ) + h (eθ θ)) (uIcc (-Real.pi) Real.pi) :=
        hPc_cont.continuousOn.add (hh.continuousOn.comp (by fun_prop : Continuous eθ).continuousOn
          fun θ _ => hρ_sub (sphere_subset_closedBall (heθ_sphere θ)))
      refine (Complex.continuous_conj.continuousOn.comp hc (mapsTo_image _ _)).congr fun θ _ => ?_
      have hmem : eθ θ ∈ ball (0 : ℂ) r₁ \ {0} := by
        refine ⟨hρ_sub (sphere_subset_closedBall (heθ_sphere θ)), ?_⟩
        intro h0; have := heθ_sphere θ; rw [mem_sphere_zero_iff_norm, h0, norm_zero] at this; linarith
      simp [hg (eθ θ) hmem, P]
    have hB_cont : ContinuousOn (fun θ => eθ θ * deriv g (eθ θ)) (uIcc (-Real.pi) Real.pi) := by
      have hc : ContinuousOn (fun θ => dP (eθ θ) + eθ θ * deriv h (eθ θ)) (uIcc (-Real.pi) Real.pi) :=
        hdPc_cont.continuousOn.add ((by fun_prop : Continuous eθ).continuousOn.mul
          ((hh.deriv isOpen_ball).continuousOn.comp (by fun_prop : Continuous eθ).continuousOn
            fun θ _ => hρ_sub (sphere_subset_closedBall (heθ_sphere θ))))
      refine hc.congr fun θ _ => ?_
      have hmem : eθ θ ∈ ball (0 : ℂ) r₁ \ {0} := by
        refine ⟨hρ_sub (sphere_subset_closedBall (heθ_sphere θ)), ?_⟩
        intro h0; have := heθ_sphere θ; rw [mem_sphere_zero_iff_norm, h0, norm_zero] at this; linarith
      simp [hzg'_eq (eθ θ) hmem, dP]
    have htu_mul : TendstoUniformlyOn
        (fun M θ => starRingEnd ℂ (P (eθ θ) + hM M (eθ θ)) * (dP (eθ θ) + dhM M (eθ θ)))
        (fun θ => starRingEnd ℂ (g (eθ θ)) * (eθ θ * deriv g (eθ θ)))
        atTop (uIcc (-Real.pi) Real.pi) := by
      obtain ⟨MA, hMA⟩ := isCompact_uIcc.exists_bound_of_continuousOn hA_cont
      obtain ⟨MB, hMB⟩ := isCompact_uIcc.exists_bound_of_continuousOn hB_cont
      have hMA_nn : 0 ≤ MA := le_trans (norm_nonneg _) (hMA 0 (by simp [Real.pi_pos.le]))
      have hMB_nn : 0 ≤ MB := le_trans (norm_nonneg _) (hMB 0 (by simp [Real.pi_pos.le]))
      rw [Metric.tendstoUniformlyOn_iff] at htu_A htu_B ⊢
      intro ε hε
      set δ : ℝ := min 1 (ε / (2 * (MA + MB + 1)))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
      filter_upwards [htu_A δ hδ_pos, htu_B δ hδ_pos] with M hA hB θ hθ
      have hdA : ‖starRingEnd ℂ (P (eθ θ) + hM M (eθ θ)) - starRingEnd ℂ (g (eθ θ))‖ < δ := by
        simpa [dist_eq_norm, norm_sub_rev] using hA θ hθ
      have hdB : ‖(dP (eθ θ) + dhM M (eθ θ)) - (eθ θ * deriv g (eθ θ))‖ < δ := by
        simpa [dist_eq_norm, norm_sub_rev] using hB θ hθ
      have hB_le : ‖dP (eθ θ) + dhM M (eθ θ)‖ ≤ MB + 1 := by
        have h1 := hMB θ hθ
        have h2 : ‖dP (eθ θ) + dhM M (eθ θ)‖ ≤ ‖eθ θ * deriv g (eθ θ)‖ + ‖(dP (eθ θ) + dhM M (eθ θ)) - (eθ θ * deriv g (eθ θ))‖ :=
          norm_le_insert' _ _
        linarith [min_le_left (1 : ℝ) (ε / (2 * (MA + MB + 1)))]
      rw [dist_eq_norm, norm_sub_rev]
      have hid : starRingEnd ℂ (P (eθ θ) + hM M (eθ θ)) * (dP (eθ θ) + dhM M (eθ θ)) -
          starRingEnd ℂ (g (eθ θ)) * (eθ θ * deriv g (eθ θ)) =
          (starRingEnd ℂ (P (eθ θ) + hM M (eθ θ)) - starRingEnd ℂ (g (eθ θ))) * (dP (eθ θ) + dhM M (eθ θ)) +
          starRingEnd ℂ (g (eθ θ)) * ((dP (eθ θ) + dhM M (eθ θ)) - (eθ θ * deriv g (eθ θ))) := by ring
      rw [hid]
      have htri : ‖(starRingEnd ℂ (P (eθ θ) + hM M (eθ θ)) - starRingEnd ℂ (g (eθ θ))) * (dP (eθ θ) + dhM M (eθ θ)) +
            starRingEnd ℂ (g (eθ θ)) * ((dP (eθ θ) + dhM M (eθ θ)) - (eθ θ * deriv g (eθ θ)))‖ ≤
            ‖starRingEnd ℂ (P (eθ θ) + hM M (eθ θ)) - starRingEnd ℂ (g (eθ θ))‖ * ‖dP (eθ θ) + dhM M (eθ θ)‖ +
            ‖starRingEnd ℂ (g (eθ θ))‖ * ‖(dP (eθ θ) + dhM M (eθ θ)) - (eθ θ * deriv g (eθ θ))‖ := by
        calc _ ≤ ‖(starRingEnd ℂ (P (eθ θ) + hM M (eθ θ)) - starRingEnd ℂ (g (eθ θ))) * (dP (eθ θ) + dhM M (eθ θ))‖ +
              ‖starRingEnd ℂ (g (eθ θ)) * ((dP (eθ θ) + dhM M (eθ θ)) - (eθ θ * deriv g (eθ θ)))‖ := norm_add_le _ _
          _ = _ := by rw [norm_mul, norm_mul]
      calc ‖_‖ ≤ _ := htri
        _ ≤ δ * (MB + 1) + MA * δ := by
            gcongr; exact hMA θ hθ
        _ = δ * (MA + MB + 1) := by ring
        _ ≤ (ε / (2 * (MA + MB + 1))) * (MA + MB + 1) := by
            gcongr; exact min_le_right _ _
        _ = ε / 2 := by field_simp [(show MA + MB + 1 ≠ 0 by linarith)]
        _ < ε := by linarith
    have hlin : UniformContinuous (fun z : ℂ => -z.re) :=
      _root_.uniformContinuous_neg.comp Complex.reCLM.uniformContinuous
    exact hlin.comp_tendstoUniformlyOn htu_mul
  have hcont_fM : ∀ M : ℕ, Continuous (fun θ : ℝ =>
      -(starRingEnd ℂ (P (eθ θ) + hM M (eθ θ)) * (dP (eθ θ) + dhM M (eθ θ))).re) := by
    intro M
    have hhMc : Continuous (fun θ => hM M (eθ θ)) := by fun_prop
    have hdhMc : Continuous (fun θ => dhM M (eθ θ)) := by fun_prop
    exact (Complex.continuous_re.comp ((Complex.continuous_conj.comp (hPc_cont.add hhMc)).mul (hdPc_cont.add hdhMc))).neg
  have hcont_lim : ContinuousOn (fun θ : ℝ =>
      -(starRingEnd ℂ (g (eθ θ)) * (eθ θ * deriv g (eθ θ))).re) (uIcc (-Real.pi) Real.pi) :=
    htu_prod.continuousOn ((Eventually.of_forall fun M => (hcont_fM M).continuousOn).frequently)
  have hint_tend : Tendsto (fun M => ∫ θ in (-Real.pi)..Real.pi,
        -(starRingEnd ℂ (P (eθ θ) + hM M (eθ θ)) * (dP (eθ θ) + dhM M (eθ θ))).re)
      atTop
      (𝓝 (∫ θ in (-Real.pi)..Real.pi,
        -(starRingEnd ℂ (g (eθ θ)) * (eθ θ * deriv g (eθ θ))).re)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.tendstoUniformlyOn_iff] at htu_prod
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (htu_prod (ε / (4 * Real.pi)) (div_pos hε (by positivity)))
    refine ⟨M₀, fun M hMM₀ => ?_⟩
    rw [dist_eq_norm, ← intervalIntegral.integral_sub ((hcont_fM M).intervalIntegrable _ _)
      (hcont_lim.intervalIntegrable)]
    have hle : ‖∫ θ in (-Real.pi)..Real.pi,
        (-(starRingEnd ℂ (P (eθ θ) + hM M (eθ θ)) * (dP (eθ θ) + dhM M (eθ θ))).re -
          -(starRingEnd ℂ (g (eθ θ)) * (eθ θ * deriv g (eθ θ))).re)‖ ≤
        (ε / (4 * Real.pi)) * |Real.pi - (-Real.pi)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_
      have hθu : θ ∈ uIcc (-Real.pi) Real.pi := by
        rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ
        rw [uIcc_of_le (by linarith [Real.pi_pos])]
        exact ⟨hθ.1.le, hθ.2⟩
      have hd := hM₀ M hMM₀ θ hθu
      rw [dist_eq_norm, norm_sub_rev] at hd
      exact hd.le
    have habs : |Real.pi - (-Real.pi)| = 2 * Real.pi := by
      rw [sub_neg_eq_add, abs_of_pos (by linarith [Real.pi_pos])]; ring
    rw [habs] at hle
    have hval : (ε / (4 * Real.pi)) * (2 * Real.pi) = ε / 2 := by field_simp [Real.pi_pos.ne']; ring
    linarith
  have hle_ev : ∀ᶠ M in atTop,
      (∫ θ in (-Real.pi)..Real.pi,
        -(starRingEnd ℂ (P (eθ θ) + hM M (eθ θ)) * (dP (eθ θ) + dhM M (eθ θ))).re) ≤
      2 * Real.pi *
        ((∑ k ∈ Finset.Icc 1 m, (k : ℝ) * ‖α k‖ ^ 2 * ρ ^ (-(2 * (k : ℤ)))) -
          ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖taylorCoeff h n‖ ^ 2 * ρ ^ (2 * n)) := by
    filter_upwards [eventually_ge_atTop (N + 1)] with M hMN
    have hint_re : (∫ θ in (-Real.pi)..Real.pi,
        -(starRingEnd ℂ (P (eθ θ) + hM M (eθ θ)) * (dP (eθ θ) + dhM M (eθ θ))).re) =
        -((∫ θ in (-Real.pi)..Real.pi,
          starRingEnd ℂ (P (eθ θ) + hM M (eθ θ)) * (dP (eθ θ) + dhM M (eθ θ))).re) := by
      rw [intervalIntegral.integral_neg]
      have hc : IntervalIntegrable (fun θ => starRingEnd ℂ (P (eθ θ) + hM M (eθ θ)) * (dP (eθ θ) + dhM M (eθ θ)))
          volume (-Real.pi) Real.pi :=
        ((Complex.continuous_conj.comp (hPc_cont.add (by fun_prop))).mul (hdPc_cont.add (by fun_prop))).intervalIntegrable _ _
      have := Complex.reCLM.intervalIntegral_comp_comm hc
      simpa using congrArg Neg.neg this
    rw [hint_re, hM_eval M]
    have hre_val : (((2 * Real.pi : ℝ) : ℂ) *
        ((∑ k ∈ Finset.Icc 1 m, (-(k : ℂ)) * ((‖α k‖ ^ 2 : ℝ) : ℂ) * ((ρ ^ (-(2 * (k : ℤ))) : ℝ) : ℂ)) +
          ∑ n ∈ Finset.range M, (n : ℂ) * ((‖b n‖ ^ 2 : ℝ) : ℂ) * ((ρ ^ (2 * n) : ℝ) : ℂ))).re =
        2 * Real.pi *
        ((∑ k ∈ Finset.Icc 1 m, -(k : ℝ) * ‖α k‖ ^ 2 * ρ ^ (-(2 * (k : ℤ)))) +
          ∑ n ∈ Finset.range M, (n : ℝ) * ‖b n‖ ^ 2 * ρ ^ (2 * n)) := by
      rw [Complex.re_ofReal_mul, Complex.add_re, Complex.re_sum, Complex.re_sum]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        have : (-(k : ℂ)) * ((‖α k‖ ^ 2 : ℝ) : ℂ) * ((ρ ^ (-(2 * (k : ℤ))) : ℝ) : ℂ) =
            ((-(k : ℝ) * ‖α k‖ ^ 2 * ρ ^ (-(2 * (k : ℤ))) : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re]
      · refine Finset.sum_congr rfl fun n _ => ?_
        have : (n : ℂ) * ((‖b n‖ ^ 2 : ℝ) : ℂ) * ((ρ ^ (2 * n) : ℝ) : ℂ) =
            (((n : ℝ) * ‖b n‖ ^ 2 * ρ ^ (2 * n) : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re]
    rw [hre_val]
    have hsub : Finset.Icc 1 N ⊆ Finset.range M := fun n hn => by
      rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
    have hmono : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖b n‖ ^ 2 * ρ ^ (2 * n) ≤
        ∑ n ∈ Finset.range M, (n : ℝ) * ‖b n‖ ^ 2 * ρ ^ (2 * n) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => by positivity
    have hneg_sum : ∑ k ∈ Finset.Icc 1 m, -(k : ℝ) * ‖α k‖ ^ 2 * ρ ^ (-(2 * (k : ℤ))) =
        -(∑ k ∈ Finset.Icc 1 m, (k : ℝ) * ‖α k‖ ^ 2 * ρ ^ (-(2 * (k : ℤ)))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hneg_sum]
    have hpi : 0 ≤ 2 * Real.pi := by positivity
    nlinarith
  have hlim_le := le_of_tendsto hint_tend hle_ev
  refine le_trans (le_of_eq ?_) hlim_le
  refine intervalIntegral.integral_congr fun θ _ => ?_
  dsimp only [eθ]
  congr 1; congr 1; ring

end C57c
