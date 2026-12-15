module

public import UnivalentBloch.AreaCore


@[expose] public section

namespace C57c

open Complex Metric Set Filter Topology Real MeasureTheory
open scoped Classical


lemma hasFDerivAt_complex_norm {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ => ‖w‖)
      ((1 / ‖z‖) • (z.re • Complex.reCLM + z.im • Complex.imCLM)) z := by
  have hsq : HasFDerivAt (fun w : ℂ => w.re * w.re + w.im * w.im)
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
    have h1 := (Complex.reCLM.hasFDerivAt (x := z)).fun_mul (Complex.reCLM.hasFDerivAt (x := z))
    have h2 := (Complex.imCLM.hasFDerivAt (x := z)).fun_mul (Complex.imCLM.hasFDerivAt (x := z))
    have hL : (2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM =
        (Complex.reCLM z • Complex.reCLM + Complex.reCLM z • Complex.reCLM) +
        (Complex.imCLM z • Complex.imCLM + Complex.imCLM z • Complex.imCLM) := by
      ext u; simp; ring
    rw [hL]
    exact h1.fun_add h2
  have hpos : 0 < z.re * z.re + z.im * z.im := by
    have := Complex.normSq_pos.mpr hz; rw [Complex.normSq_apply] at this; exact this
  have hrt := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hpos.ne')).comp_hasFDerivAt z hsq
  have heq : (fun x : ℝ => x ^ (1 / 2 : ℝ)) ∘ (fun w : ℂ => w.re * w.re + w.im * w.im) = fun w : ℂ => ‖w‖ := by
    ext w; simp only [Function.comp_apply]; rw [← Real.sqrt_eq_rpow, Complex.norm_def, Complex.normSq_apply]
  rw [heq] at hrt
  have hL : (1 / ‖z‖) • (z.re • Complex.reCLM + z.im • Complex.imCLM) =
      (1 / 2 * (z.re * z.re + z.im * z.im) ^ (1 / 2 - 1 : ℝ)) •
        ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) := by
    ext u
    have hnz : ‖z‖ = Real.sqrt (z.re * z.re + z.im * z.im) := by
      rw [Complex.norm_def, Complex.normSq_apply]
    have hpow : (z.re * z.re + z.im * z.im) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (z.re * z.re + z.im * z.im))⁻¹ := by
      have : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
      rw [this, Real.rpow_neg hpos.le, Real.sqrt_eq_rpow]
    simp only [smul_apply, add_apply, smul_eq_mul, hnz, hpow]
    have hsqrt_ne : Real.sqrt (z.re * z.re + z.im * z.im) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hsqrt_ne]
  rw [hL]
  exact hrt

theorem annulus_cutoff_pullback_le {r r' r₁ : ℝ} (hr0 : 0 < r) (hrr' : r < r') (hr'1 : r' < r₁)
    {φ Q h : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hφ_diff : DifferentiableOn ℂ φ (ball 0 r₁ \ {0}))
    (hφ_inj : InjOn φ (ball 0 r₁ \ {0}))
    (hφ_maps : φ '' (ball 0 r₁ \ {0}) ⊆ Ω)
    (hQ_diff : DifferentiableOn ℂ Q Ω)
    {η : ℂ → ℝ} {η' : ℂ → (ℂ →L[ℝ] ℝ)}
    (hη_deriv : ∀ w ∈ φ '' (ball 0 r₁ \ {0}), HasFDerivAt η (η' w) w)
    (hη_eq : ∀ z ∈ ball 0 r₁ \ {0}, η (φ z) = 1 - smoothCutoff r r' ‖z‖)
    {m : ℕ} {α : ℕ → ℂ}
    (hh_diff : DifferentiableOn ℂ h (ball 0 r₁))
    (hg_eq : ∀ z ∈ ball 0 r₁ \ {0}, Q (φ z) = (∑ k ∈ Finset.Icc 1 m, α k * z ^ (-(k : ℤ))) + h z)
    (N : ℕ) :
    (∫ w in φ '' {z : ℂ | r < ‖z‖ ∧ ‖z‖ < r'}, η' w (Q w * starRingEnd ℂ (deriv Q w))) ≤
      2 * Real.pi *
        ((∑ k ∈ Finset.Icc 1 m, (k : ℝ) * ‖α k‖ ^ 2 * r ^ (-(2 * (k : ℤ)))) -
          ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖taylorCoeff h n‖ ^ 2 * r ^ (2 * n)) := by
  set A : Set ℂ := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < r'}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hA_sub : A ⊆ ball (0 : ℂ) r₁ \ {0} := by
    intro z hz
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]; exact lt_trans hz.2 hr'1
    · intro h0; rw [mem_singleton_iff] at h0; rw [h0] at hz; simp only [A, mem_ofPred_eq, norm_zero] at hz; linarith [hz.1]
  have hU_open : IsOpen (ball (0 : ℂ) r₁ \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hφ_fderiv : ∀ z ∈ A, HasFDerivWithinAt φ (deriv φ z • (1 : ℂ →L[ℝ] ℂ)) A z := fun z hz =>
    ((hφ_diff.differentiableAt (hU_open.mem_nhds (hA_sub hz))).hasDerivAt.complexToReal_fderiv).hasFDerivWithinAt
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    hA_open.measurableSet hφ_fderiv (hφ_inj.mono hA_sub)
    (fun w => η' w (Q w * starRingEnd ℂ (deriv Q w)))
  rw [hcov]
  set g : ℂ → ℂ := fun z => Q (φ z)
  have hpt : ∀ z ∈ A,
      |(deriv φ z • (1 : ℂ →L[ℝ] ℂ)).toLinearMap.det| •
        η' (φ z) (Q (φ z) * starRingEnd ℂ (deriv Q (φ z))) =
      -(smoothCutoffDeriv r r' ‖z‖ / ‖z‖) * (z * starRingEnd ℂ (g z) * deriv g z).re := by
    intro z hz
    have hzU : z ∈ ball (0 : ℂ) r₁ \ {0} := hA_sub hz
    have hz_ne : z ≠ 0 := hzU.2
    have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hdet : |(deriv φ z • (1 : ℂ →L[ℝ] ℂ)).toLinearMap.det| = ‖deriv φ z‖ ^ 2 := by
      rw [det_complex_mul, abs_of_nonneg (sq_nonneg _)]
    rw [hdet, smul_eq_mul]
    have h1 : HasFDerivAt (fun ζ => η (φ ζ))
        ((η' (φ z)).comp (deriv φ z • (1 : ℂ →L[ℝ] ℂ))) z :=
      (hη_deriv (φ z) (mem_image_of_mem φ hzU)).comp z
        ((hφ_diff.differentiableAt (hU_open.mem_nhds hzU)).hasDerivAt.complexToReal_fderiv)
    have h2 : HasFDerivAt (fun ζ : ℂ => 1 - smoothCutoff r r' ‖ζ‖)
        ((-smoothCutoffDeriv r r' ‖z‖) •
          ((1 / ‖z‖) • (z.re • Complex.reCLM + z.im • Complex.imCLM))) z := by
      have hc := (hasDerivAt_smoothCutoff hrr' ‖z‖).comp_hasFDerivAt z (hasFDerivAt_complex_norm hz_ne)
      have hL : (-smoothCutoffDeriv r r' ‖z‖) • ((1 / ‖z‖) • (z.re • Complex.reCLM + z.im • Complex.imCLM)) =
          0 - smoothCutoffDeriv r r' ‖z‖ • ((1 / ‖z‖) • (z.re • Complex.reCLM + z.im • Complex.imCLM)) := by
        ext u; simp; ring
      rw [hL]
      exact (hasFDerivAt_const (1 : ℝ) z).fun_sub hc
    have hev : (fun ζ => η (φ ζ)) =ᶠ[𝓝 z] fun ζ => 1 - smoothCutoff r r' ‖ζ‖ := by
      filter_upwards [hU_open.mem_nhds hzU] with ζ hζ; exact hη_eq ζ hζ
    have hfd_eq : (η' (φ z)).comp (deriv φ z • (1 : ℂ →L[ℝ] ℂ)) =
        (-smoothCutoffDeriv r r' ‖z‖) •
          ((1 / ‖z‖) • (z.re • Complex.reCLM + z.im • Complex.imCLM)) :=
      (h1.congr_of_eventuallyEq hev.symm).unique h2
    set u : ℂ := starRingEnd ℂ (deriv φ z) * (Q (φ z) * starRingEnd ℂ (deriv Q (φ z)))
    have happ := congrArg (fun L : ℂ →L[ℝ] ℝ => L u) hfd_eq
    have hlhs : ((η' (φ z)).comp (deriv φ z • (1 : ℂ →L[ℝ] ℂ))) u =
        ‖deriv φ z‖ ^ 2 * η' (φ z) (Q (φ z) * starRingEnd ℂ (deriv Q (φ z))) := by
      simp only [ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self, smul_eq_mul, u]
      have hmul : deriv φ z * (starRingEnd ℂ (deriv φ z) * (Q (φ z) * starRingEnd ℂ (deriv Q (φ z)))) =
          (‖deriv φ z‖ ^ 2 : ℝ) • (Q (φ z) * starRingEnd ℂ (deriv Q (φ z))) := by
        rw [Complex.real_smul]
        have hc : deriv φ z * starRingEnd ℂ (deriv φ z) = ((‖deriv φ z‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc deriv φ z * (starRingEnd ℂ (deriv φ z) * (Q (φ z) * starRingEnd ℂ (deriv Q (φ z))))
            = (deriv φ z * starRingEnd ℂ (deriv φ z)) * (Q (φ z) * starRingEnd ℂ (deriv Q (φ z))) := by ring
          _ = _ := by rw [hc]
      rw [hmul, map_smul, smul_eq_mul]
    have hg'_val : deriv g z = deriv Q (φ z) * deriv φ z := by
      have hQd := (hQ_diff.differentiableAt (hΩ.mem_nhds (hφ_maps (mem_image_of_mem φ hzU)))).hasDerivAt
      have hφd := (hφ_diff.differentiableAt (hU_open.mem_nhds hzU)).hasDerivAt
      exact (hQd.comp z hφd).deriv
    have hu_eq : u = g z * starRingEnd ℂ (deriv g z) := by
      simp only [u, g, hg'_val, map_mul]; ring
    have hre_u : z.re * u.re + z.im * u.im = (z * starRingEnd ℂ (g z) * deriv g z).re := by
      have hc : (starRingEnd ℂ z * u).re = z.re * u.re + z.im * u.im := by
        simp [Complex.mul_re]
      rw [← hc, hu_eq]
      have hconj_eq : (starRingEnd ℂ z * (g z * starRingEnd ℂ (deriv g z))).re =
          (starRingEnd ℂ (starRingEnd ℂ z * (g z * starRingEnd ℂ (deriv g z)))).re :=
        (Complex.conj_re _).symm
      rw [hconj_eq]
      simp only [map_mul, starRingEnd_self_apply]
      congr 1; ring
    rw [hlhs] at happ
    rw [happ]
    simp only [smul_apply, add_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    rw [hre_u]
    ring
  rw [setIntegral_congr_fun hA_open.measurableSet hpt]
  set F : ℂ → ℝ := fun z => -(smoothCutoffDeriv r r' ‖z‖ / ‖z‖) * (z * starRingEnd ℂ (g z) * deriv g z).re
  have hF_polar : (∫ z in A, F z) =
      ∫ p in Ioo r r' ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 * F (Complex.polarCoord.symm p) := by
    rw [← MeasureTheory.integral_indicator hA_open.measurableSet, ← Complex.integral_comp_polarCoord_symm]
    have hsub_t : Ioo r r' ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
      rintro ⟨ρ, θ⟩ ⟨hρ, hθ⟩
      exact ⟨lt_trans hr0 hρ.1, hθ⟩
    have hcongr : ∀ p ∈ polarCoord.target,
        p.1 • A.indicator F (Complex.polarCoord.symm p) =
        (Ioo r r' ×ˢ Ioo (-Real.pi) Real.pi).indicator (fun q => q.1 * F (Complex.polarCoord.symm q)) p := by
      rintro ⟨ρ, θ⟩ ⟨hρ_pos, hθ⟩
      have hnorm : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hρ_pos]
      by_cases hmem : ρ ∈ Ioo r r'
      · have hA_mem : Complex.polarCoord.symm (ρ, θ) ∈ A := by
          simp only [A, mem_ofPred_eq, hnorm]; exact hmem
        have hP_mem : (ρ, θ) ∈ Ioo r r' ×ˢ Ioo (-Real.pi) Real.pi := ⟨hmem, hθ⟩
        rw [Set.indicator_of_mem hA_mem, Set.indicator_of_mem hP_mem, smul_eq_mul]
      · have hA_nmem : Complex.polarCoord.symm (ρ, θ) ∉ A := by
          simp only [A, mem_ofPred_eq, hnorm]; exact hmem
        have hP_nmem : (ρ, θ) ∉ Ioo r r' ×ˢ Ioo (-Real.pi) Real.pi := fun h => hmem h.1
        rw [Set.indicator_of_notMem hA_nmem, Set.indicator_of_notMem hP_nmem, smul_zero]
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
      setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      inter_eq_right.mpr hsub_t]
  rw [hF_polar]
  set e : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)
  have he_eq : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p = e p := fun p => by
    simp [Complex.polarCoord_symm_apply, e, Complex.exp_mul_I]
  have hintegrand_eq : ∀ p ∈ Ioo r r' ×ˢ Ioo (-Real.pi) Real.pi,
      p.1 * F (Complex.polarCoord.symm p) =
      smoothCutoffDeriv r r' p.1 * (-(e p * starRingEnd ℂ (g (e p)) * deriv g (e p)).re) := by
    rintro ⟨ρ, θ⟩ ⟨hρ, _⟩
    have hρ_pos : 0 < ρ := lt_trans hr0 hρ.1
    have hnorm : ‖e (ρ, θ)‖ = ρ := by
      rw [← he_eq, Complex.norm_polarCoord_symm, abs_of_pos hρ_pos]
    simp only [F, he_eq, hnorm]
    field_simp [hρ_pos.ne']
  rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hintegrand_eq]
  have hK_cont : ContinuousOn
      (fun p : ℝ × ℝ => smoothCutoffDeriv r r' p.1 * (-(e p * starRingEnd ℂ (g (e p)) * deriv g (e p)).re))
      (Icc r r' ×ˢ Icc (-Real.pi) Real.pi) := by
    have he_maps : MapsTo e (Icc r r' ×ˢ Icc (-Real.pi) Real.pi) (ball 0 r₁ \ {0}) := by
      rintro ⟨ρ, θ⟩ ⟨hρ, _⟩
      have hρ_pos : 0 < ρ := lt_of_lt_of_le hr0 hρ.1
      have hn : ‖e (ρ, θ)‖ = ρ := by simp [e, abs_of_pos hρ_pos]
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, hn]; exact lt_of_le_of_lt hρ.2 hr'1
      · intro h0; rw [h0, norm_zero] at hn; linarith
    have hg_diff : DifferentiableOn ℂ g (ball 0 r₁ \ {0}) :=
      hQ_diff.comp hφ_diff fun z hz => hφ_maps (mem_image_of_mem φ hz)
    have hg_cont : ContinuousOn (fun p => g (e p)) (Icc r r' ×ˢ Icc (-Real.pi) Real.pi) :=
      hg_diff.continuousOn.comp (by fun_prop : Continuous e).continuousOn he_maps
    have hg'_cont : ContinuousOn (fun p => deriv g (e p)) (Icc r r' ×ˢ Icc (-Real.pi) Real.pi) :=
      (hg_diff.deriv hU_open).continuousOn.comp (by fun_prop : Continuous e).continuousOn he_maps
    have h1 : ContinuousOn (fun p : ℝ × ℝ => smoothCutoffDeriv r r' p.1) (Icc r r' ×ˢ Icc (-Real.pi) Real.pi) :=
      ((continuous_smoothCutoffDeriv hrr').comp continuous_fst).continuousOn
    have h2 : ContinuousOn (fun p : ℝ × ℝ => -(e p * starRingEnd ℂ (g (e p)) * deriv g (e p)).re)
        (Icc r r' ×ˢ Icc (-Real.pi) Real.pi) :=
      (Complex.continuous_re.continuousOn.comp
        (((by fun_prop : Continuous e).continuousOn.mul (Complex.continuous_conj.continuousOn.comp hg_cont (mapsTo_image _ _))).mul hg'_cont)
        (mapsTo_image _ _)).neg
    exact h1.mul h2
  have hprod_int : IntegrableOn
      (fun p : ℝ × ℝ => smoothCutoffDeriv r r' p.1 * (-(e p * starRingEnd ℂ (g (e p)) * deriv g (e p)).re))
      (Ioo r r' ×ˢ Ioo (-Real.pi) Real.pi) :=
    (hK_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ (by simpa [Measure.volume_eq_prod] using hprod_int)]
  have houter_eq : (∫ ρ in Ioo r r', ∫ θ in Ioo (-Real.pi) Real.pi,
        smoothCutoffDeriv r r' ρ * (-(e (ρ, θ) * starRingEnd ℂ (g (e (ρ, θ))) * deriv g (e (ρ, θ))).re)) =
      ∫ ρ in r..r', smoothCutoffDeriv r r' ρ *
        (∫ θ in (-Real.pi)..Real.pi, -(e (ρ, θ) * starRingEnd ℂ (g (e (ρ, θ))) * deriv g (e (ρ, θ))).re) := by
    rw [intervalIntegral.integral_of_le hrr'.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ _ => ?_
    rw [MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [houter_eq]
  set C_rhs : ℝ := 2 * Real.pi *
    ((∑ k ∈ Finset.Icc 1 m, (k : ℝ) * ‖α k‖ ^ 2 * r ^ (-(2 * (k : ℤ)))) -
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖taylorCoeff h n‖ ^ 2 * r ^ (2 * n))
  have houter_int : IntervalIntegrable
      (fun ρ => smoothCutoffDeriv r r' ρ *
        (∫ θ in (-Real.pi)..Real.pi, -(e (ρ, θ) * starRingEnd ℂ (g (e (ρ, θ))) * deriv g (e (ρ, θ))).re))
      volume r r' := by
    have hprod_int' : Integrable
        (fun p : ℝ × ℝ => smoothCutoffDeriv r r' p.1 * (-(e p * starRingEnd ℂ (g (e p)) * deriv g (e p)).re))
        ((volume.restrict (Ioo r r')).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
      simpa [IntegrableOn, Measure.volume_eq_prod, Measure.prod_restrict] using hprod_int
    have h1 : IntegrableOn
        (fun ρ => ∫ θ in Ioo (-Real.pi) Real.pi,
          smoothCutoffDeriv r r' ρ * (-(e (ρ, θ) * starRingEnd ℂ (g (e (ρ, θ))) * deriv g (e (ρ, θ))).re))
        (Ioo r r') volume := hprod_int'.integral_prod_left
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hrr'.le]
    refine IntegrableOn.congr_fun h1 (fun ρ _ => ?_) measurableSet_Ioo
    rw [MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hrhs_int : IntervalIntegrable (fun ρ => smoothCutoffDeriv r r' ρ * C_rhs) volume r r' :=
    ((continuous_smoothCutoffDeriv hrr').mul continuous_const).intervalIntegrable r r'
  have hmono : (∫ ρ in r..r', smoothCutoffDeriv r r' ρ *
        (∫ θ in (-Real.pi)..Real.pi, -(e (ρ, θ) * starRingEnd ℂ (g (e (ρ, θ))) * deriv g (e (ρ, θ))).re)) ≤
      ∫ ρ in r..r', smoothCutoffDeriv r r' ρ * C_rhs := by
    refine intervalIntegral.integral_mono_on hrr'.le houter_int hrhs_int fun ρ hρ => ?_
    have hρ0 : 0 < ρ := lt_of_lt_of_le hr0 hρ.1
    have hρ1 : ρ < r₁ := lt_of_le_of_lt hρ.2 hr'1
    have hcp := circle_parseval_radial_le (lt_trans (lt_trans hr0 hrr') hr'1) hh_diff hg_eq hρ0 hρ1 N
    have hsum_k : (∑ k ∈ Finset.Icc 1 m, (k : ℝ) * ‖α k‖ ^ 2 * ρ ^ (-(2 * (k : ℤ)))) ≤
        ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * ‖α k‖ ^ 2 * r ^ (-(2 * (k : ℤ))) := by
      refine Finset.sum_le_sum fun k _ => ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [zpow_neg, zpow_neg]
      have hpow : r ^ (2 * (k : ℤ)) ≤ ρ ^ (2 * (k : ℤ)) := by
        have h2k : (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) := by push_cast; ring
        rw [h2k, zpow_natCast, zpow_natCast]
        exact pow_le_pow_left₀ hr0.le hρ.1 (2 * k)
      exact inv_anti₀ (zpow_pos hr0 _) hpow
    have hsum_n : (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖taylorCoeff h n‖ ^ 2 * r ^ (2 * n)) ≤
        ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖taylorCoeff h n‖ ^ 2 * ρ ^ (2 * n) := by
      refine Finset.sum_le_sum fun n _ => ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ hr0.le hρ.1 (2 * n)
    have hinner_le : (∫ θ in (-Real.pi)..Real.pi,
        -(e (ρ, θ) * starRingEnd ℂ (g (e (ρ, θ))) * deriv g (e (ρ, θ))).re) ≤ C_rhs := by
      have hpi : 0 ≤ 2 * Real.pi := by positivity
      calc _ ≤ 2 * Real.pi * ((∑ k ∈ Finset.Icc 1 m, (k : ℝ) * ‖α k‖ ^ 2 * ρ ^ (-(2 * (k : ℤ)))) -
              ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖taylorCoeff h n‖ ^ 2 * ρ ^ (2 * n)) := hcp
        _ ≤ C_rhs := mul_le_mul_of_nonneg_left (by linarith) hpi
    exact mul_le_mul_of_nonneg_left hinner_le (smoothCutoffDeriv_nonneg hrr' ρ)
  calc _ ≤ ∫ ρ in r..r', smoothCutoffDeriv r r' ρ * C_rhs := hmono
    _ = (∫ ρ in r..r', smoothCutoffDeriv r r' ρ) * C_rhs := intervalIntegral.integral_mul_const _ _
    _ = 1 * C_rhs := by rw [integral_smoothCutoffDeriv hrr']
    _ = C_rhs := one_mul _


lemma exists_global_c1_cutoff {r r' : ℝ} (hr0 : 0 < r) (hrr' : r < r')
    {U_dom : Set ℂ} (hU_open : IsOpen U_dom)
    {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ U_dom) (hφ_inj : InjOn φ U_dom)
    (hK_closed : IsClosed (φ '' (U_dom ∩ closedBall 0 r'))) :
    ∃ (η : ℂ → ℝ) (η' : ℂ → (ℂ →L[ℝ] ℝ)),
      (∀ w, HasFDerivAt η (η' w) w) ∧
      Continuous η' ∧
      (∀ w, 0 ≤ η w ∧ η w ≤ 1) ∧
      (∀ z ∈ U_dom, η (φ z) = 1 - smoothCutoff r r' ‖z‖) ∧
      (∀ w, w ∉ φ '' (U_dom ∩ closedBall 0 r') → η w = 0) ∧
      (∀ w, w ∉ φ '' (U_dom ∩ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < r'}) → η' w = 0) := by
  set K : Set ℂ := φ '' (U_dom ∩ closedBall 0 r')
  set η : ℂ → ℝ := fun w =>
    if h : ∃ z ∈ U_dom, φ z = w then 1 - smoothCutoff r r' ‖Classical.choose h‖ else 0
  have hη_phi : ∀ z ∈ U_dom, η (φ z) = 1 - smoothCutoff r r' ‖z‖ := by
    intro z hz
    have hex : ∃ ζ ∈ U_dom, φ ζ = φ z := ⟨z, hz, rfl⟩
    simp only [η, hex, ↓reduceDIte]
    have hch := Classical.choose_spec hex
    rw [hφ_inj hch.1 hz hch.2]
  have hη_outK : ∀ w ∉ K, η w = 0 := by
    intro w hw
    by_cases hex : ∃ z ∈ U_dom, φ z = w
    · obtain ⟨z, hz, rfl⟩ := hex
      rw [hη_phi z hz]
      have hz_gt : r' < ‖z‖ := by
        by_contra hle; push Not at hle
        exact hw ⟨z, ⟨hz, mem_closedBall_zero_iff.mpr hle⟩, rfl⟩
      have hsc : smoothCutoff r r' ‖z‖ = 1 := by
        unfold smoothCutoff
        rw [ite_eq_right_iff.mpr fun h => False.elim (by linarith),
          ite_eq_left_iff.mpr fun h => False.elim (h hz_gt.le)]
      rw [hsc, sub_self]
    · simp only [η, hex, ↓reduceDIte]
  have hη_bnd : ∀ w, 0 ≤ η w ∧ η w ≤ 1 := by
    intro w
    by_cases hex : ∃ z ∈ U_dom, φ z = w
    · obtain ⟨z, hz, rfl⟩ := hex
      rw [hη_phi z hz]
      have hb := smoothCutoff_bounds hrr' ‖z‖
      constructor <;> linarith
    · simp only [η, hex, ↓reduceDIte]; exact ⟨le_rfl, zero_le_one⟩
  set η' : ℂ → (ℂ →L[ℝ] ℝ) := fun w =>
    if h : ∃ z ∈ U_dom, φ z = w then
      let z := Classical.choose h
      if z = 0 then 0
      else
        ((-smoothCutoffDeriv r r' ‖z‖) •
          ((1 / ‖z‖) • (z.re • Complex.reCLM + z.im • Complex.imCLM))).comp
          ((deriv φ z)⁻¹ • (1 : ℂ →L[ℝ] ℂ))
    else 0
  have hη_fderiv_in : ∀ z₀ ∈ U_dom, HasFDerivAt η (η' (φ z₀)) (φ z₀) := by
    intro z₀ hz₀
    have hd_ne : deriv φ z₀ ≠ 0 := holomorphic_injOn_deriv_ne_zero hU_open hφ_diff hφ_inj hz₀
    have hφ_strict : HasStrictDerivAt φ (deriv φ z₀) z₀ :=
      (hφ_diff.analyticAt (hU_open.mem_nhds hz₀)).hasStrictDerivAt
    set ψ := hφ_strict.localInverse φ (deriv φ z₀) z₀ hd_ne
    have hψ_at : ψ (φ z₀) = z₀ := (hφ_strict.eventually_left_inverse hd_ne).self_of_nhds
    have hψ_strict : HasStrictDerivAt ψ (deriv φ z₀)⁻¹ (φ z₀) := hφ_strict.to_localInverse hd_ne
    have hψ_right : ∀ᶠ w in 𝓝 (φ z₀), φ (ψ w) = w := hφ_strict.eventually_right_inverse hd_ne
    have hψ_inU : ∀ᶠ w in 𝓝 (φ z₀), ψ w ∈ U_dom := by
      have hcont : ContinuousAt ψ (φ z₀) := hψ_strict.hasDerivAt.continuousAt
      exact hcont.eventually (by rw [hψ_at]; exact hU_open.mem_nhds hz₀)
    have hη_ev : η =ᶠ[𝓝 (φ z₀)] fun w => 1 - smoothCutoff r r' ‖ψ w‖ := by
      filter_upwards [hψ_inU, hψ_right] with w hwU hwR
      conv_lhs => rw [← hwR]
      exact hη_phi (ψ w) hwU
    have hex : ∃ z ∈ U_dom, φ z = φ z₀ := ⟨z₀, hz₀, rfl⟩
    have hch_eq : Classical.choose hex = z₀ :=
      hφ_inj (Classical.choose_spec hex).1 hz₀ (Classical.choose_spec hex).2
    by_cases hz0 : z₀ = 0
    ·
      have hψ_small : ∀ᶠ w in 𝓝 (φ z₀), ‖ψ w‖ < r := by
        have hcont : ContinuousAt ψ (φ z₀) := hψ_strict.hasDerivAt.continuousAt
        have h0 : ‖ψ (φ z₀)‖ < r := by rw [hψ_at, hz0, norm_zero]; exact hr0
        exact hcont.norm.eventually (gt_mem_nhds h0)
      have hη_one : η =ᶠ[𝓝 (φ z₀)] fun _ => (1 : ℝ) := by
        filter_upwards [hη_ev, hψ_small] with w hw1 hw2
        rw [hw1]
        have hsc : smoothCutoff r r' ‖ψ w‖ = 0 := by
          unfold smoothCutoff; exact ite_eq_left_iff.mpr fun h => False.elim (h hw2.le)
        rw [hsc, sub_zero]
      have hη'0 : η' (φ z₀) = 0 := by
        show (if h : ∃ z ∈ U_dom, φ z = φ z₀ then
          let z := Classical.choose h
          if z = 0 then 0 else _ else 0) = 0
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        dsimp only
        rw [hch_eq]
        exact ite_eq_left_iff.mpr fun h => False.elim (h hz0)
      rw [hη'0]
      exact (hasFDerivAt_const (1 : ℝ) (φ z₀)).congr_of_eventuallyEq hη_one
    · have hnorm_d : HasFDerivAt (fun ζ : ℂ => 1 - smoothCutoff r r' ‖ζ‖)
          ((-smoothCutoffDeriv r r' ‖z₀‖) •
            ((1 / ‖z₀‖) • (z₀.re • Complex.reCLM + z₀.im • Complex.imCLM))) z₀ := by
        have hc := (hasDerivAt_smoothCutoff hrr' ‖z₀‖).comp_hasFDerivAt z₀ (hasFDerivAt_complex_norm hz0)
        have hL : (-smoothCutoffDeriv r r' ‖z₀‖) • ((1 / ‖z₀‖) • (z₀.re • Complex.reCLM + z₀.im • Complex.imCLM)) =
            0 - smoothCutoffDeriv r r' ‖z₀‖ • ((1 / ‖z₀‖) • (z₀.re • Complex.reCLM + z₀.im • Complex.imCLM)) := by
          ext u; simp; ring
        rw [hL]
        exact (hasFDerivAt_const (1 : ℝ) z₀).fun_sub hc
      have hcomp := (hψ_at ▸ hnorm_d).comp (φ z₀) hψ_strict.hasDerivAt.complexToReal_fderiv
      rw [hψ_at] at hcomp
      have hη'eq : η' (φ z₀) =
          ((-smoothCutoffDeriv r r' ‖z₀‖) •
            ((1 / ‖z₀‖) • (z₀.re • Complex.reCLM + z₀.im • Complex.imCLM))).comp
            ((deriv φ z₀)⁻¹ • (1 : ℂ →L[ℝ] ℂ)) := by
        simp only [η', hex, ↓reduceDIte, hch_eq, hz0, ↓reduceIte]
      rw [hη'eq]
      exact hcomp.congr_of_eventuallyEq hη_ev
  have hη_fderiv : ∀ w : ℂ, HasFDerivAt η (η' w) w := by
    intro w
    by_cases hex : ∃ z ∈ U_dom, φ z = w
    · obtain ⟨z, hz, rfl⟩ := hex
      exact hη_fderiv_in z hz
    · have hwK : w ∉ K := by
        rintro ⟨z, ⟨hz, _⟩, rfl⟩; exact hex ⟨z, hz, rfl⟩
      have hev : η =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
        filter_upwards [hK_closed.isOpen_compl.mem_nhds hwK] with u hu
        exact hη_outK u hu
      have hη'0 : η' w = 0 := by simp only [η', hex, ↓reduceDIte]
      rw [hη'0]
      exact (hasFDerivAt_const (0 : ℝ) w).congr_of_eventuallyEq hev
  have hη'_out : ∀ w, w ∉ φ '' (U_dom ∩ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < r'}) → η' w = 0 := by
    intro w hw
    by_cases hex : ∃ z ∈ U_dom, φ z = w
    · obtain ⟨z, hz, rfl⟩ := hex
      have hex' : ∃ ζ ∈ U_dom, φ ζ = φ z := ⟨z, hz, rfl⟩
      have hch_eq : Classical.choose hex' = z :=
        hφ_inj (Classical.choose_spec hex').1 hz (Classical.choose_spec hex').2
      simp only [η', hex', ↓reduceDIte, hch_eq]
      split_ifs with hz0
      · rfl
      · have hnot : ¬ (r < ‖z‖ ∧ ‖z‖ < r') := fun h => hw ⟨z, ⟨hz, h⟩, rfl⟩
        have hsd0 : smoothCutoffDeriv r r' ‖z‖ = 0 := by
          unfold smoothCutoffDeriv
          by_cases h1 : ‖z‖ ≤ r
          · exact ite_eq_left_iff.mpr fun h => False.elim (h h1)
          · push Not at h1
            have h2 : r' ≤ ‖z‖ := not_lt.mp fun hlt => hnot ⟨h1, hlt⟩
            rw [ite_eq_right_iff.mpr fun h => False.elim ((not_le.mpr h1) h),
              ite_eq_left_iff.mpr fun h => False.elim (h h2)]
        simp [hsd0]
    · simp only [η', hex, ↓reduceDIte]
  have hη'_cont : Continuous η' := by
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hex : ∃ z₀ ∈ U_dom, φ z₀ = w
    · obtain ⟨z₀, hz₀, rfl⟩ := hex
      have hd_ne : deriv φ z₀ ≠ 0 := holomorphic_injOn_deriv_ne_zero hU_open hφ_diff hφ_inj hz₀
      have hφ_strict : HasStrictDerivAt φ (deriv φ z₀) z₀ :=
        (hφ_diff.analyticAt (hU_open.mem_nhds hz₀)).hasStrictDerivAt
      set ψ := hφ_strict.localInverse φ (deriv φ z₀) z₀ hd_ne
      have hψ_at : ψ (φ z₀) = z₀ := (hφ_strict.eventually_left_inverse hd_ne).self_of_nhds
      have hψ_strict : HasStrictDerivAt ψ (deriv φ z₀)⁻¹ (φ z₀) := hφ_strict.to_localInverse hd_ne
      have hψ_right : ∀ᶠ u in 𝓝 (φ z₀), φ (ψ u) = u := hφ_strict.eventually_right_inverse hd_ne
      have hψc : ContinuousAt ψ (φ z₀) := hψ_strict.hasDerivAt.continuousAt
      have hψ_inU : ∀ᶠ u in 𝓝 (φ z₀), ψ u ∈ U_dom :=
        hψc.eventually (by rw [hψ_at]; exact hU_open.mem_nhds hz₀)
      by_cases hz0 : z₀ = 0
      · have hψ_small : ∀ᶠ u in 𝓝 (φ z₀), ‖ψ u‖ < r := by
          have h0 : ‖ψ (φ z₀)‖ < r := by rw [hψ_at, hz0, norm_zero]; exact hr0
          exact hψc.norm.eventually (gt_mem_nhds h0)
        have hev0 : η' =ᶠ[𝓝 (φ z₀)] fun _ => (0 : ℂ →L[ℝ] ℝ) := by
          filter_upwards [hψ_inU, hψ_right, hψ_small] with u huU huR huS
          apply hη'_out u
          rintro ⟨z, ⟨hzU, hzA⟩, hzu⟩
          have : z = ψ u := hφ_inj hzU huU (hzu.trans huR.symm)
          rw [this] at hzA; linarith [hzA.1]
        exact continuousAt_const.congr hev0.symm
      · have hψ_ne0 : ∀ᶠ u in 𝓝 (φ z₀), ψ u ≠ 0 :=
          hψc.eventually (by rw [hψ_at]; exact isOpen_ne.mem_nhds hz0)
        have hformula : η' =ᶠ[𝓝 (φ z₀)] fun u =>
            ((-smoothCutoffDeriv r r' ‖ψ u‖) •
              ((1 / ‖ψ u‖) • ((ψ u).re • Complex.reCLM + (ψ u).im • Complex.imCLM))).comp
              ((deriv φ (ψ u))⁻¹ • (1 : ℂ →L[ℝ] ℂ)) := by
          filter_upwards [hψ_inU, hψ_right, hψ_ne0] with u huU huR huNe
          have hexu : ∃ z ∈ U_dom, φ z = u := ⟨ψ u, huU, huR⟩
          have hchu : Classical.choose hexu = ψ u :=
            hφ_inj (Classical.choose_spec hexu).1 huU ((Classical.choose_spec hexu).2.trans huR.symm)
          simp only [η', hexu, ↓reduceDIte, hchu, huNe, ↓reduceIte]
        refine ContinuousAt.congr ?_ hformula.symm
        have hψn_ne : ‖ψ (φ z₀)‖ ≠ 0 := norm_ne_zero_iff.mpr (by rw [hψ_at]; exact hz0)
        have hdφc : ContinuousAt (fun u => deriv φ (ψ u)) (φ z₀) :=
          ((hφ_diff.deriv hU_open).differentiableAt (hU_open.mem_nhds (by rw [hψ_at]; exact hz₀))).continuousAt.comp hψc
        have hdφ_ne : deriv φ (ψ (φ z₀)) ≠ 0 := by rw [hψ_at]; exact hd_ne
        have hL1 : ContinuousAt (fun u =>
            (-smoothCutoffDeriv r r' ‖ψ u‖) •
              ((1 / ‖ψ u‖) • ((ψ u).re • Complex.reCLM + (ψ u).im • Complex.imCLM))) (φ z₀) := by
          have hc1 : ContinuousAt (fun u => -smoothCutoffDeriv r r' ‖ψ u‖) (φ z₀) :=
            ((continuous_smoothCutoffDeriv hrr').neg.continuousAt.comp hψc.norm)
          have hc2 : ContinuousAt (fun u => 1 / ‖ψ u‖) (φ z₀) :=
            continuousAt_const.div hψc.norm hψn_ne
          have hc3 : ContinuousAt (fun u => (ψ u).re • Complex.reCLM + (ψ u).im • Complex.imCLM) (φ z₀) :=
            ((Complex.continuous_re.continuousAt.comp hψc).smul continuousAt_const).add
              ((Complex.continuous_im.continuousAt.comp hψc).smul continuousAt_const)
          exact hc1.smul (hc2.smul hc3)
        have hL2 : ContinuousAt (fun u => (deriv φ (ψ u))⁻¹ • (1 : ℂ →L[ℝ] ℂ)) (φ z₀) :=
          (hdφc.inv₀ hdφ_ne).smul continuousAt_const
        exact hL1.clm_comp hL2
    · have hwK : w ∉ K := by rintro ⟨z, ⟨hz, _⟩, rfl⟩; exact hex ⟨z, hz, rfl⟩
      have hev0 : η' =ᶠ[𝓝 w] fun _ => (0 : ℂ →L[ℝ] ℝ) := by
        filter_upwards [hK_closed.isOpen_compl.mem_nhds hwK] with u hu
        apply hη'_out u
        rintro ⟨z, ⟨hzU, hzA⟩, rfl⟩
        exact hu ⟨z, ⟨hzU, mem_closedBall_zero_iff.mpr hzA.2.le⟩, rfl⟩
      exact continuousAt_const.congr hev0.symm
  exact ⟨η, η', hη_fderiv, hη'_cont, hη_bnd, hη_phi, hη_outK, hη'_out⟩

lemma inv_holomorphic_closed_and_large {ψ : ℂ → ℂ}
    (hψ_diff : DifferentiableOn ℂ ψ (ball 0 1)) (hψ_inj : InjOn ψ (ball 0 1))
    (hψ0 : ψ 0 = 0) {r r' : ℝ} (hr0 : 0 < r) (hrr' : r < r') (hr'1 : r' < 1) :
    IsClosed ((fun z => (ψ z)⁻¹) '' ((ball 0 1 \ {0}) ∩ closedBall 0 r')) ∧
    ∃ R : ℝ, 0 < R ∧ ∀ w : ℂ, R ≤ ‖w‖ → ∃ z ∈ ball 0 r \ {0}, (ψ z)⁻¹ = w := by
  have hψ_ne : ∀ z ∈ ball 0 1 \ {0}, ψ z ≠ 0 := by
    intro z hz h0
    exact hz.2 (hψ_inj hz.1 (mem_ball_self zero_lt_one) (h0.trans hψ0.symm))
  have hcl_sub : closedBall (0 : ℂ) r' ⊆ ball 0 1 := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz; rw [mem_ball_zero_iff]; exact lt_of_le_of_lt hz hr'1
  have hK_closed : IsClosed ((fun z => (ψ z)⁻¹) '' ((ball 0 1 \ {0}) ∩ closedBall 0 r')) := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r').exists_bound_of_continuousOn
        (hψ_diff.continuousOn.mono hcl_sub)
      have hM_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      refine ⟨1 / max M 1, div_pos zero_lt_one hM_pos, fun u hu => ?_⟩
      rintro ⟨z, ⟨hzU, hzcl⟩, rfl⟩
      rw [mem_ball_zero_iff, norm_inv] at hu
      have hψ_pos : 0 < ‖ψ z‖ := norm_pos_iff.mpr (hψ_ne z hzU)
      have hle : ‖ψ z‖ ≤ max M 1 := le_trans (hM z hzcl) (le_max_left _ _)
      have : 1 / max M 1 ≤ (‖ψ z‖)⁻¹ := by
        rw [one_div]; exact inv_anti₀ hψ_pos hle
      linarith
    ·
      have hcomp : IsCompact (ψ '' closedBall 0 r') :=
        (isCompact_closedBall (0 : ℂ) r').image_of_continuousOn (hψ_diff.continuousOn.mono hcl_sub)
      have hwinv_not : w⁻¹ ∉ ψ '' closedBall 0 r' := by
        rintro ⟨z, hzcl, hzeq⟩
        have hz_ne : z ≠ 0 := by
          intro h0; rw [h0, hψ0] at hzeq; exact inv_ne_zero hw0 hzeq.symm
        exact hw ⟨z, ⟨⟨hcl_sub hzcl, hz_ne⟩, hzcl⟩, by dsimp only; rw [hzeq, inv_inv]⟩
      have hinv_cont : ContinuousAt (fun u : ℂ => u⁻¹) w := continuousAt_inv₀ hw0
      have hmem : ∀ᶠ u in 𝓝 w, u⁻¹ ∈ (ψ '' closedBall 0 r')ᶜ ∧ u ≠ 0 :=
        (hinv_cont.eventually (hcomp.isClosed.isOpen_compl.mem_nhds hwinv_not)).and
          (isOpen_ne.mem_nhds hw0)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hmem
      refine ⟨δ, hδ_pos, fun u hu => ?_⟩
      have hu' := hδ (mem_ball.mp hu)
      rintro ⟨z, ⟨_, hzcl⟩, rfl⟩
      exact hu'.1 ⟨z, hzcl, (inv_inv (ψ z)).symm⟩
  have hψ'0 : deriv ψ 0 ≠ 0 := holomorphic_injOn_deriv_ne_zero isOpen_ball hψ_diff hψ_inj (mem_ball_self zero_lt_one)
  have hψ_strict : HasStrictDerivAt ψ (deriv ψ 0) 0 :=
    (hψ_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasStrictDerivAt
  have hnhds0 : ψ '' ball 0 r ∈ 𝓝 (0 : ℂ) := by
    have h0 : ψ '' ball 0 r ∈ 𝓝 (ψ 0) := by
      rw [← hψ_strict.map_nhds_eq hψ'0]
      exact Filter.image_mem_map (isOpen_ball.mem_nhds (mem_ball_self hr0))
    rwa [hψ0] at h0
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hnhds0
  refine ⟨hK_closed, 1 / ε + 1, by positivity, fun w hw => ?_⟩
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hw
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
  have hwinv_ball : w⁻¹ ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, norm_inv]
    have hlt : 1 / ε < ‖w‖ := by linarith
    have : ‖w‖⁻¹ < (1 / ε)⁻¹ := inv_strictAnti₀ (by positivity) hlt
    simpa [one_div] using this
  obtain ⟨z, hz_ball, hψz⟩ := hε_sub hwinv_ball
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, hψ0] at hψz; exact inv_ne_zero hw_ne hψz.symm
  exact ⟨z, ⟨hz_ball, hz_ne⟩, by rw [hψz, inv_inv]⟩


theorem exterior_area_theorem {ψ Q h : ℂ → ℂ}
    (hψ_diff : DifferentiableOn ℂ ψ (ball 0 1)) (hψ_inj : InjOn ψ (ball 0 1)) (hψ0 : ψ 0 = 0)
    (hQ_diff : Differentiable ℂ Q)
    {m : ℕ} {α : ℕ → ℂ}
    (hh_diff : DifferentiableOn ℂ h (ball 0 1))
    (hg_eq : ∀ z ∈ ball 0 1 \ {0}, Q (ψ z)⁻¹ = (∑ k ∈ Finset.Icc 1 m, α k * z ^ (-(k : ℤ))) + h z)
    (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖taylorCoeff h n‖ ^ 2) ≤
      ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * ‖α k‖ ^ 2 := by
  set φ : ℂ → ℂ := fun z => (ψ z)⁻¹
  have hψ_ne : ∀ z ∈ ball 0 1 \ {0}, ψ z ≠ 0 := fun z hz h0 =>
    hz.2 (hψ_inj hz.1 (mem_ball_self zero_lt_one) (h0.trans hψ0.symm))
  have hφ_diff : DifferentiableOn ℂ φ (ball 0 1 \ {0}) := fun z hz =>
    ((hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz.1)).inv (hψ_ne z hz)).differentiableWithinAt
  have hφ_inj : InjOn φ (ball 0 1 \ {0}) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have : ψ z₁ = ψ z₂ := by
      have := congrArg Inv.inv heq; simpa [φ] using this
    exact hψ_inj hz₁.1 hz₂.1 this
  have hfor_r : ∀ r ∈ Ioo (0 : ℝ) 1,
      (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖taylorCoeff h n‖ ^ 2 * r ^ (2 * n)) ≤
        ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * ‖α k‖ ^ 2 * r ^ (-(2 * (k : ℤ))) := by
    intro r hr
    set r' : ℝ := (r + 1) / 2
    have hrr' : r < r' := by simp only [r']; linarith [hr.2]
    have hr'1 : r' < 1 := by simp only [r']; linarith [hr.2]
    obtain ⟨hK_closed, R₀, hR₀_pos, hR₀_cov⟩ :=
      inv_holomorphic_closed_and_large hψ_diff hψ_inj hψ0 hr.1 hrr' hr'1
    have hU_open : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
    obtain ⟨η, η', hη_deriv, hη'_cont, hη_bnd, hη_phi, _, hη'_out⟩ :=
      exists_global_c1_cutoff hr.1 hrr' hU_open hφ_diff hφ_inj hK_closed
    have hcl_sub : closedBall (0 : ℂ) r' \ ball (0 : ℂ) r ⊆ ball (0 : ℂ) 1 \ {0} := by
      intro z hz
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff]; exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz.1) hr'1
      · intro h0; apply hz.2; rw [h0]; exact mem_ball_self hr.1
    have hcomp_ann : IsCompact (closedBall (0 : ℂ) r' \ ball (0 : ℂ) r) :=
      (isCompact_closedBall (0 : ℂ) r').diff isOpen_ball
    obtain ⟨M_ann, hM_ann⟩ := hcomp_ann.exists_bound_of_continuousOn (hφ_diff.continuousOn.mono hcl_sub)
    set R : ℝ := max R₀ (max M_ann 1) + 1
    have hR_pos : 0 < R := by
      have : 0 < max M_ann 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      linarith [le_max_right R₀ (max M_ann 1)]
    have hη_bdry : ∀ w : ℂ, (R ≤ |w.re| ∨ R ≤ |w.im|) → η w = 1 := by
      intro w hw
      have hwn : R₀ ≤ ‖w‖ := by
        have hR0 : R₀ ≤ R := by linarith [le_max_left R₀ (max M_ann 1)]
        rcases hw with hre | him
        · exact le_trans hR0 (le_trans hre (Complex.abs_re_le_norm w))
        · exact le_trans hR0 (le_trans him (Complex.abs_im_le_norm w))
      obtain ⟨z, hz, rfl⟩ := hR₀_cov w hwn
      have hzU : z ∈ ball (0 : ℂ) 1 \ {0} := ⟨ball_subset_ball hr.2.le hz.1, hz.2⟩
      rw [hη_phi z hzU]
      have hzn : ‖z‖ ≤ r := (mem_ball_zero_iff.mp hz.1).le
      have hsc : smoothCutoff r r' ‖z‖ = 0 := by
        unfold smoothCutoff; exact ite_eq_left_iff.mpr fun h => False.elim (h hzn)
      rw [hsc, sub_zero]
    have hdiv := cutoff_divergence_nonneg isOpen_univ hQ_diff.differentiableOn hR_pos
      hη_deriv hη'_cont hη_bnd hη_bdry isOpen_empty (by simp) (fun _ h => False.elim h)
    set S : Set ℂ := {w : ℂ | w.re ∈ Icc (-R) R ∧ w.im ∈ Icc (-R) R}
    set A : Set ℂ := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < r'}
    have hA_sub : A ⊆ ball (0 : ℂ) 1 \ {0} := fun z hz =>
      ⟨by rw [mem_ball_zero_iff]; exact lt_trans hz.2 hr'1,
       fun h0 => by rw [mem_singleton_iff] at h0; rw [h0] at hz; simp only [A, mem_ofPred_eq, norm_zero] at hz; linarith [hz.1, hr.1]⟩
    have hφA_sub_S : φ '' A ⊆ S := by
      rintro _ ⟨z, hz, rfl⟩
      have hz_ann : z ∈ closedBall (0 : ℂ) r' \ ball (0 : ℂ) r :=
        ⟨mem_closedBall_zero_iff.mpr hz.2.le, fun h => by rw [mem_ball_zero_iff] at h; linarith [hz.1]⟩
      have hle : ‖φ z‖ ≤ M_ann := hM_ann z hz_ann
      have hleR : ‖φ z‖ ≤ R := by
        have : M_ann ≤ max M_ann 1 := le_max_left _ _
        have : max M_ann 1 ≤ max R₀ (max M_ann 1) := le_max_right _ _
        linarith
      exact ⟨abs_le.mp (le_trans (Complex.abs_re_le_norm _) hleR),
             abs_le.mp (le_trans (Complex.abs_im_le_norm _) hleR)⟩
    have hS_meas : MeasurableSet S := by
      have hSeq : S = Complex.equivRealProdCLM ⁻¹' (Icc (-R) R ×ˢ Icc (-R) R) := by
        ext w; exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
      rw [hSeq]
      exact (measurableSet_Icc.prod measurableSet_Icc).preimage Complex.equivRealProdCLM.continuous.measurable
    simp only [mem_univ, ↓reduceIte] at hdiv
    have hS_eq_φA : (∫ w in S, η' w (Q w * starRingEnd ℂ (deriv Q w))) =
        ∫ w in φ '' A, η' w (Q w * starRingEnd ℂ (deriv Q w)) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS_meas hφA_sub_S fun w hw => ?_
      have hnot : w ∉ φ '' ((ball (0 : ℂ) 1 \ {0}) ∩ A) := by
        rintro ⟨z, ⟨_, hzA⟩, rfl⟩; exact hw.2 ⟨z, hzA, rfl⟩
      rw [hη'_out w hnot]; simp
    have hdiv' : 0 ≤ ∫ w in φ '' A, η' w (Q w * starRingEnd ℂ (deriv Q w)) := hS_eq_φA ▸ hdiv
    have hpull := annulus_cutoff_pullback_le hr.1 hrr' hr'1 isOpen_univ hφ_diff hφ_inj
      (subset_univ _) hQ_diff.differentiableOn (fun w _ => hη_deriv w) hη_phi hh_diff hg_eq N
    have hpi : 0 < 2 * Real.pi := by positivity
    nlinarith
  have htend_l : Tendsto (fun r : ℝ => ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖taylorCoeff h n‖ ^ 2 * r ^ (2 * n))
      (𝓝[<] (1 : ℝ)) (𝓝 (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖taylorCoeff h n‖ ^ 2)) := by
    have hc : Continuous (fun r : ℝ => ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖taylorCoeff h n‖ ^ 2 * r ^ (2 * n)) := by
      fun_prop
    simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have htend_r : Tendsto (fun r : ℝ => ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * ‖α k‖ ^ 2 * r ^ (-(2 * (k : ℤ))))
      (𝓝[<] (1 : ℝ)) (𝓝 (∑ k ∈ Finset.Icc 1 m, (k : ℝ) * ‖α k‖ ^ 2)) := by
    have hc : ContinuousAt (fun r : ℝ => ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * ‖α k‖ ^ 2 * r ^ (-(2 * (k : ℤ)))) 1 := by
      have hsum : ∀ s : Finset ℕ, ContinuousAt (fun r : ℝ => ∑ k ∈ s, (k : ℝ) * ‖α k‖ ^ 2 * r ^ (-(2 * (k : ℤ)))) 1 := fun s => by
        induction s using Finset.induction_on with
        | empty => simpa using continuousAt_const
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (continuousAt_const.mul (continuousAt_id.zpow₀ _ (Or.inl one_ne_zero))).add ih
      exact hsum (Finset.Icc 1 m)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto htend_l htend_r (by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact hfor_r r hr)

theorem bieberbach_eilenberg_area_theorem {ψ h : ℂ → ℂ}
    (hψ_diff : DifferentiableOn ℂ ψ (ball 0 1)) (hψ_inj : InjOn ψ (ball 0 1))
    (hψ0 : ψ 0 = 0)
    (hBE : ∀ z₁ ∈ ball 0 1, ∀ z₂ ∈ ball 0 1, ψ z₁ * ψ z₂ ≠ 1)
    (hh_diff : DifferentiableOn ℂ h (ball 0 1))
    (hg_eq : ∀ z ∈ ball 0 1 \ {0}, deriv ψ 0 / ψ z - deriv ψ 0 * ψ z = z ^ (-(1 : ℤ)) + h z)
    (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖taylorCoeff h n‖ ^ 2) ≤ 1 := by
  set d₁ : ℂ := deriv ψ 0
  set Q : ℂ → ℂ := fun w => d₁ / w - d₁ * w
  set Ω : Set ℂ := {w : ℂ | w ≠ 0}
  have hΩ_open : IsOpen Ω := isOpen_ne
  have hQ_diff : DifferentiableOn ℂ Q Ω := fun w hw =>
    ((differentiableAt_const d₁).div differentiableAt_id hw).sub
      ((differentiableAt_const d₁).mul differentiableAt_id) |>.differentiableWithinAt
  have hψ_ne : ∀ z ∈ ball 0 1 \ {0}, ψ z ≠ 0 := fun z hz h0 =>
    hz.2 (hψ_inj hz.1 (mem_ball_self zero_lt_one) (h0.trans hψ0.symm))
  set φ₂ : ℂ → ℂ := fun z => (ψ z)⁻¹
  have hφ₂_diff : DifferentiableOn ℂ φ₂ (ball 0 1 \ {0}) := fun z hz =>
    ((hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz.1)).inv (hψ_ne z hz)).differentiableWithinAt
  have hφ₂_inj : InjOn φ₂ (ball 0 1 \ {0}) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have : ψ z₁ = ψ z₂ := by have := congrArg Inv.inv heq; simpa [φ₂] using this
    exact hψ_inj hz₁.1 hz₂.1 this
  have hdisj : Disjoint (ψ '' ball 0 1) (φ₂ '' (ball 0 1 \ {0})) := by
    rw [Set.disjoint_left]
    rintro w ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    have hprod : ψ z₁ * ψ z₂ = 1 := by
      have : ψ z₁ = (ψ z₂)⁻¹ := heq.symm
      rw [this, inv_mul_cancel₀ (hψ_ne z₂ hz₂)]
    exact hBE z₁ hz₁ z₂ hz₂.1 hprod
  have hfor_r : ∀ r ∈ Ioo (0 : ℝ) 1,
      (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖taylorCoeff h n‖ ^ 2 * r ^ (2 * n)) ≤ r ^ (-(2 : ℤ)) := by
    intro r hr
    set r' : ℝ := (r + 1) / 2
    have hrr' : r < r' := by simp only [r']; linarith [hr.2]
    have hr'1 : r' < 1 := by simp only [r']; linarith [hr.2]
    have hU1_open : IsOpen (ball (0 : ℂ) 1) := isOpen_ball
    have hU2_open : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
    have hcl_sub1 : ball (0 : ℂ) 1 ∩ closedBall 0 r' = closedBall 0 r' :=
      inter_eq_right.mpr fun z hz => by
        rw [mem_closedBall_zero_iff] at hz; rw [mem_ball_zero_iff]; exact lt_of_le_of_lt hz hr'1
    have hK1_closed : IsClosed (ψ '' (ball 0 1 ∩ closedBall 0 r')) := by
      rw [hcl_sub1]
      exact ((isCompact_closedBall (0 : ℂ) r').image_of_continuousOn
        (hψ_diff.continuousOn.mono fun z hz => by
          rw [mem_closedBall_zero_iff] at hz; rw [mem_ball_zero_iff]; exact lt_of_le_of_lt hz hr'1)).isClosed
    obtain ⟨η₁, η₁', hη₁_deriv, hη₁'_cont, hη₁_bnd, hη₁_phi, hη₁_outK, hη₁'_out⟩ :=
      exists_global_c1_cutoff hr.1 hrr' hU1_open hψ_diff hψ_inj hK1_closed
    obtain ⟨hK2_closed, R₀, hR₀_pos, hR₀_cov⟩ :=
      inv_holomorphic_closed_and_large hψ_diff hψ_inj hψ0 hr.1 hrr' hr'1
    obtain ⟨η₂, η₂', hη₂_deriv, hη₂'_cont, hη₂_bnd, hη₂_phi, hη₂_outK, hη₂'_out⟩ :=
      exists_global_c1_cutoff hr.1 hrr' hU2_open hφ₂_diff hφ₂_inj hK2_closed
    set η : ℂ → ℝ := fun w => η₁ w + η₂ w
    set η' : ℂ → (ℂ →L[ℝ] ℝ) := fun w => η₁' w + η₂' w
    have hη_deriv : ∀ w, HasFDerivAt η (η' w) w := fun w => (hη₁_deriv w).fun_add (hη₂_deriv w)
    have hη'_cont : Continuous η' := hη₁'_cont.add hη₂'_cont
    have hη_bnd : ∀ w, 0 ≤ η w ∧ η w ≤ 1 := by
      intro w
      by_cases hw1 : w ∈ ψ '' (ball 0 1 ∩ closedBall 0 r')
      · have hw2 : w ∉ φ₂ '' ((ball 0 1 \ {0}) ∩ closedBall 0 r') := by
          intro h2
          have h1' : w ∈ ψ '' ball 0 1 := by
            rcases hw1 with ⟨z, ⟨hz, _⟩, rfl⟩; exact ⟨z, hz, rfl⟩
          have h2' : w ∈ φ₂ '' (ball 0 1 \ {0}) := by
            rcases h2 with ⟨z, ⟨hz, _⟩, rfl⟩; exact ⟨z, hz, rfl⟩
          exact Set.disjoint_left.mp hdisj h1' h2'
        have h02 : η₂ w = 0 := hη₂_outK w hw2
        simp [η, h02, hη₁_bnd w]
      · have h01 : η₁ w = 0 := hη₁_outK w hw1
        simp [η, h01, hη₂_bnd w]
    set U_pole : Set ℂ := ψ '' ball 0 r
    have hUpole_open : IsOpen U_pole := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨z, hz, rfl⟩
      have hd_ne := holomorphic_injOn_deriv_ne_zero hU1_open hψ_diff hψ_inj (ball_subset_ball hr.2.le hz)
      have hst := (hψ_diff.analyticAt (hU1_open.mem_nhds (ball_subset_ball hr.2.le hz))).hasStrictDerivAt
      rw [← hst.map_nhds_eq hd_ne]
      exact Filter.image_mem_map (isOpen_ball.mem_nhds hz)
    have hUpole_cov : Ωᶜ ⊆ U_pole := by
      intro w hw
      have hw0 : w = 0 := by simpa [Ω] using hw
      rw [hw0]; exact ⟨0, mem_ball_self hr.1, hψ0⟩
    have hη_pole : ∀ w ∈ U_pole, η w = 1 := by
      rintro _ ⟨z, hz, rfl⟩
      have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr.2.le hz
      have h1 : η₁ (ψ z) = 1 := by
        rw [hη₁_phi z hz1]
        have hzn : ‖z‖ ≤ r := (mem_ball_zero_iff.mp hz).le
        have hsc : smoothCutoff r r' ‖z‖ = 0 := by
          unfold smoothCutoff; exact ite_eq_left_iff.mpr fun h => False.elim (h hzn)
        rw [hsc, sub_zero]
      have h2 : η₂ (ψ z) = 0 := hη₂_outK (ψ z) fun h =>
        Set.disjoint_left.mp hdisj ⟨z, hz1, rfl⟩ (by rcases h with ⟨ζ, ⟨hζ, _⟩, heq⟩; exact ⟨ζ, hζ, heq⟩)
      simp [η, h1, h2]
    have hcomp_ann : IsCompact (closedBall (0 : ℂ) r' \ ball (0 : ℂ) r) :=
      (isCompact_closedBall (0 : ℂ) r').diff isOpen_ball
    have hcl_sub2 : closedBall (0 : ℂ) r' \ ball (0 : ℂ) r ⊆ ball (0 : ℂ) 1 \ {0} := fun z hz =>
      ⟨by rw [mem_ball_zero_iff]; exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz.1) hr'1,
       fun h0 => hz.2 (by rw [h0]; exact mem_ball_self hr.1)⟩
    obtain ⟨M1, hM1⟩ := hcomp_ann.exists_bound_of_continuousOn
      (hψ_diff.continuousOn.mono fun z hz => (hcl_sub2 hz).1)
    obtain ⟨M2, hM2⟩ := hcomp_ann.exists_bound_of_continuousOn (hφ₂_diff.continuousOn.mono hcl_sub2)
    set R : ℝ := max R₀ (max M1 (max M2 1)) + 1
    have hR_pos : 0 < R := by
      have : 0 < max M2 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have : 0 < max M1 (max M2 1) := lt_of_lt_of_le this (le_max_right _ _)
      linarith [le_max_right R₀ (max M1 (max M2 1))]
    have hη_bdry : ∀ w : ℂ, (R ≤ |w.re| ∨ R ≤ |w.im|) → η w = 1 := by
      intro w hw
      have hwn : R₀ ≤ ‖w‖ := by
        have hR0 : R₀ ≤ R := by linarith [le_max_left R₀ (max M1 (max M2 1))]
        rcases hw with hre | him
        · exact le_trans hR0 (le_trans hre (Complex.abs_re_le_norm w))
        · exact le_trans hR0 (le_trans him (Complex.abs_im_le_norm w))
      obtain ⟨z, hz, rfl⟩ := hR₀_cov w hwn
      have hz2 : z ∈ ball (0 : ℂ) 1 \ {0} := ⟨ball_subset_ball hr.2.le hz.1, hz.2⟩
      have h2 : η₂ (φ₂ z) = 1 := by
        rw [hη₂_phi z hz2]
        have hzn : ‖z‖ ≤ r := (mem_ball_zero_iff.mp hz.1).le
        have hsc : smoothCutoff r r' ‖z‖ = 0 := by
          unfold smoothCutoff; exact ite_eq_left_iff.mpr fun h => False.elim (h hzn)
        rw [hsc, sub_zero]
      have h1 : η₁ (φ₂ z) = 0 := hη₁_outK (φ₂ z) fun h =>
        Set.disjoint_left.mp hdisj (by rcases h with ⟨ζ, ⟨hζ, _⟩, heq⟩; exact ⟨ζ, hζ, heq⟩) ⟨z, hz2, rfl⟩
      change η₁ (φ₂ z) + η₂ (φ₂ z) = 1
      rw [h1, h2]; ring
    have hdiv := cutoff_divergence_nonneg hΩ_open hQ_diff hR_pos
      hη_deriv hη'_cont hη_bnd hη_bdry hUpole_open hUpole_cov hη_pole
    set S : Set ℂ := {w : ℂ | w.re ∈ Icc (-R) R ∧ w.im ∈ Icc (-R) R}
    set A : Set ℂ := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < r'}
    have hA_open : IsOpen A :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hA_sub2 : A ⊆ ball (0 : ℂ) 1 \ {0} := fun z hz =>
      ⟨by rw [mem_ball_zero_iff]; exact lt_trans hz.2 hr'1,
       fun h0 => by rw [mem_singleton_iff] at h0; rw [h0] at hz; simp only [A, mem_ofPred_eq, norm_zero] at hz; linarith [hz.1, hr.1]⟩
    have hA_sub1 : A ⊆ ball (0 : ℂ) 1 := fun z hz => (hA_sub2 hz).1
    have hψA_open : IsOpen (ψ '' A) := by
      rw [isOpen_iff_mem_nhds]; rintro _ ⟨z, hz, rfl⟩
      have hd := holomorphic_injOn_deriv_ne_zero hU1_open hψ_diff hψ_inj (hA_sub1 hz)
      have hst := (hψ_diff.analyticAt (hU1_open.mem_nhds (hA_sub1 hz))).hasStrictDerivAt
      rw [← hst.map_nhds_eq hd]; exact Filter.image_mem_map (hA_open.mem_nhds hz)
    have hφ₂A_open : IsOpen (φ₂ '' A) := by
      rw [isOpen_iff_mem_nhds]; rintro _ ⟨z, hz, rfl⟩
      have hd := holomorphic_injOn_deriv_ne_zero hU2_open hφ₂_diff hφ₂_inj (hA_sub2 hz)
      have hst := (hφ₂_diff.analyticAt (hU2_open.mem_nhds (hA_sub2 hz))).hasStrictDerivAt
      rw [← hst.map_nhds_eq hd]; exact Filter.image_mem_map (hA_open.mem_nhds hz)
    have hdisjA : Disjoint (ψ '' A) (φ₂ '' A) :=
      hdisj.mono (image_mono hA_sub1) (image_mono hA_sub2)
    have hψA_sub_S : ψ '' A ⊆ S := by
      rintro _ ⟨z, hz, rfl⟩
      have hle : ‖ψ z‖ ≤ M1 := hM1 z ⟨mem_closedBall_zero_iff.mpr hz.2.le,
        fun h => by rw [mem_ball_zero_iff] at h; linarith [hz.1]⟩
      have hleR : ‖ψ z‖ ≤ R := by
        have := le_max_left M1 (max M2 1); have := le_max_right R₀ (max M1 (max M2 1)); linarith
      exact ⟨abs_le.mp (le_trans (Complex.abs_re_le_norm _) hleR),
             abs_le.mp (le_trans (Complex.abs_im_le_norm _) hleR)⟩
    have hφ₂A_sub_S : φ₂ '' A ⊆ S := by
      rintro _ ⟨z, hz, rfl⟩
      have hle : ‖φ₂ z‖ ≤ M2 := hM2 z ⟨mem_closedBall_zero_iff.mpr hz.2.le,
        fun h => by rw [mem_ball_zero_iff] at h; linarith [hz.1]⟩
      have hleR : ‖φ₂ z‖ ≤ R := by
        have := le_max_left M2 1; have := le_max_right M1 (max M2 1)
        have := le_max_right R₀ (max M1 (max M2 1)); linarith
      exact ⟨abs_le.mp (le_trans (Complex.abs_re_le_norm _) hleR),
             abs_le.mp (le_trans (Complex.abs_im_le_norm _) hleR)⟩
    have hψA_sub_Ω : ψ '' A ⊆ Ω := by
      rintro _ ⟨z, hz, rfl⟩; exact hψ_ne z (hA_sub2 hz)
    have hφ₂A_sub_Ω : φ₂ '' A ⊆ Ω := by
      rintro _ ⟨z, hz, rfl⟩; exact inv_ne_zero (hψ_ne z (hA_sub2 hz))
    set F_int : ℂ → ℝ := fun w => if w ∈ Ω then η' w (Q w * starRingEnd ℂ (deriv Q w)) else 0
    have hS_meas : MeasurableSet S := by
      have hSeq : S = Complex.equivRealProdCLM ⁻¹' (Icc (-R) R ×ˢ Icc (-R) R) := by
        ext w; exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
      rw [hSeq]
      exact (measurableSet_Icc.prod measurableSet_Icc).preimage Complex.equivRealProdCLM.continuous.measurable
    have hS_eq : (∫ w in S, F_int w) = (∫ w in ψ '' A ∪ φ₂ '' A, F_int w) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS_meas
        (union_subset hψA_sub_S hφ₂A_sub_S) fun w hw => ?_
      have h1 : η₁' w = 0 := hη₁'_out w fun ⟨z, ⟨_, hzA⟩, hzw⟩ => hw.2 (Or.inl ⟨z, hzA, hzw⟩)
      have h2 : η₂' w = 0 := hη₂'_out w fun ⟨z, ⟨_, hzA⟩, hzw⟩ => hw.2 (Or.inr ⟨z, hzA, hzw⟩)
      simp [F_int, η', h1, h2]
    have hF_int_S : IntegrableOn F_int S := by
      have hS_comp : IsCompact S := by
        have hSeq : S = Complex.equivRealProdCLM ⁻¹' (Icc (-R) R ×ˢ Icc (-R) R) := by
          ext w; exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
        rw [hSeq]
        exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
      have hF_cont : Continuous F_int := by
        rw [continuous_iff_continuousAt]
        intro w
        by_cases hw : w ∈ Ω
        · have hev : F_int =ᶠ[𝓝 w] fun u => η' u (Q u * starRingEnd ℂ (deriv Q u)) := by
            filter_upwards [hΩ_open.mem_nhds hw] with u hu; simp [F_int, hu]
          have hQc := (hQ_diff.differentiableAt (hΩ_open.mem_nhds hw)).continuousAt
          have hQ'c := ((hQ_diff.deriv hΩ_open).differentiableAt (hΩ_open.mem_nhds hw)).continuousAt
          have hGc := hQc.mul (Complex.continuous_conj.continuousAt.comp hQ'c)
          exact (isBoundedBilinearMap_apply.continuous.continuousAt.comp
            (hη'_cont.continuousAt.prodMk hGc)).congr hev.symm
        · have hev : F_int =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
            filter_upwards [hUpole_open.mem_nhds (hUpole_cov hw)] with u hu
            have hev1 : η =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
              filter_upwards [hUpole_open.mem_nhds hu] with v hv; exact hη_pole v hv
            have h0 : η' u = 0 := (hη_deriv u).unique ((hasFDerivAt_const (1 : ℝ) u).congr_of_eventuallyEq hev1)
            simp [F_int, h0]
          exact continuousAt_const.congr hev.symm
      exact hF_cont.continuousOn.integrableOn_compact hS_comp
    have hdiv1 : 0 ≤ (∫ w in ψ '' A, F_int w) + ∫ w in φ₂ '' A, F_int w := by
      have hdiv0 : 0 ≤ ∫ w in S, F_int w := by
        refine le_trans hdiv (le_of_eq ?_)
        refine setIntegral_congr_fun hS_meas fun w _ => ?_
        by_cases hw : w ∈ Ω <;> simp [F_int, hw]
      rw [hS_eq, setIntegral_union hdisjA hφ₂A_open.measurableSet
        (hF_int_S.mono_set hψA_sub_S) (hF_int_S.mono_set hφ₂A_sub_S)] at hdiv0
      exact hdiv0
    have hI1_eq : (∫ w in ψ '' A, F_int w) = ∫ w in ψ '' A, η₁' w (Q w * starRingEnd ℂ (deriv Q w)) := by
      refine setIntegral_congr_fun hψA_open.measurableSet fun w hw => ?_
      have h2 : η₂' w = 0 := hη₂'_out w fun ⟨z, ⟨hz2, _⟩, hzw⟩ =>
        Set.disjoint_left.mp hdisj (image_mono hA_sub1 hw) ⟨z, hz2, hzw⟩
      simp [F_int, hψA_sub_Ω hw, η', h2]
    have hI2_eq : (∫ w in φ₂ '' A, F_int w) = ∫ w in φ₂ '' A, η₂' w (Q w * starRingEnd ℂ (deriv Q w)) := by
      refine setIntegral_congr_fun hφ₂A_open.measurableSet fun w hw => ?_
      have h1 : η₁' w = 0 := hη₁'_out w fun ⟨z, ⟨hz1, _⟩, hzw⟩ =>
        Set.disjoint_left.mp hdisj ⟨z, hz1, hzw⟩ (image_mono hA_sub2 hw)
      simp [F_int, hφ₂A_sub_Ω hw, η', h1]
    rw [hI1_eq, hI2_eq] at hdiv1
    have hpull1 := annulus_cutoff_pullback_le hr.1 hrr' hr'1 hΩ_open
      (hψ_diff.mono sdiff_subset) (hψ_inj.mono sdiff_subset)
      (by rintro _ ⟨z, hz, rfl⟩; exact hψ_ne z hz) hQ_diff
      (fun w _ => hη₁_deriv w) (fun z hz => hη₁_phi z hz.1)
      hh_diff (m := 1) (α := fun _ => (1 : ℂ))
      (fun z hz => by simp [Q, hg_eq z hz]) N
    have hpull2 := annulus_cutoff_pullback_le hr.1 hrr' hr'1 hΩ_open
      hφ₂_diff hφ₂_inj
      (by rintro _ ⟨z, hz, rfl⟩; exact inv_ne_zero (hψ_ne z hz)) hQ_diff
      (fun w _ => hη₂_deriv w) hη₂_phi
      hh_diff.neg (m := 1) (α := fun _ => (-1 : ℂ))
      (fun z hz => by
        have hodd : Q (φ₂ z) = -Q (ψ z) := by
          simp only [Q, φ₂, div_eq_mul_inv, inv_inv]; ring
        rw [hodd]
        have := hg_eq z hz
        simp only [Finset.Icc_self, Finset.sum_singleton, neg_mul, one_mul, Pi.neg_apply]
        simp only [Q] at this ⊢
        linear_combination -this) N
    have hcoeff_neg : ∀ n : ℕ, ‖taylorCoeff (-h) n‖ ^ 2 = ‖taylorCoeff h n‖ ^ 2 := by
      intro n
      have : iteratedDeriv n (-h) 0 = -iteratedDeriv n h 0 := by
        have : iteratedDeriv n (fun z => -h z) = fun z => -iteratedDeriv n h z := by
          induction n with
          | zero => rfl
          | succ k ih =>
            ext z; rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]; exact deriv.neg
        exact congrFun this 0
      simp [taylorCoeff, this]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, norm_one, norm_neg,
      one_pow, one_mul, mul_one] at hpull1 hpull2
    simp only [hcoeff_neg] at hpull2
    have hpi : 0 < 2 * Real.pi := by positivity
    nlinarith
  have htend_l : Tendsto (fun r : ℝ => ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖taylorCoeff h n‖ ^ 2 * r ^ (2 * n))
      (𝓝[<] (1 : ℝ)) (𝓝 (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖taylorCoeff h n‖ ^ 2)) := by
    have hc : Continuous (fun r : ℝ => ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖taylorCoeff h n‖ ^ 2 * r ^ (2 * n)) := by
      fun_prop
    simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have htend_r : Tendsto (fun r : ℝ => r ^ (-(2 : ℤ))) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hc : ContinuousAt (fun r : ℝ => r ^ (-(2 : ℤ))) 1 :=
      continuousAt_id.zpow₀ _ (Or.inl one_ne_zero)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto htend_l htend_r (by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact hfor_r r hr)

end C57c
