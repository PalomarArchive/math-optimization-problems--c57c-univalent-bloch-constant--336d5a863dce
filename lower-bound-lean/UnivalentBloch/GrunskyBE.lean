module

public import UnivalentBloch.AreaTheorems


@[expose] public section

namespace C57c

open Complex Metric Set Filter Topology Real


lemma taylorCoeff_zero (f : ℂ → ℂ) : taylorCoeff f 0 = f 0 := by
  simp [taylorCoeff]

lemma taylorCoeff_one (f : ℂ → ℂ) : taylorCoeff f 1 = deriv f 0 := by
  simp [taylorCoeff]

lemma taylorCoeff_add {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1)) (k : ℕ) :
    taylorCoeff (fun z => f z + g z) k = taylorCoeff f k + taylorCoeff g k := by
  have h1 : AnalyticAt ℂ f 0 := hf.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have h2 : AnalyticAt ℂ g 0 := hg.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have hsum : iteratedDeriv k (fun z => f z + g z) 0 = iteratedDeriv k f 0 + iteratedDeriv k g 0 := by
    have : iteratedDeriv k (f + g) 0 = iteratedDeriv k f 0 + iteratedDeriv k g 0 :=
      iteratedDeriv_add (h1.contDiffAt.of_le le_top) (h2.contDiffAt.of_le le_top)
    exact this
  simp only [taylorCoeff, hsum, mul_add]

lemma taylorCoeff_const_mul {f : ℂ → ℂ} (c : ℂ) (k : ℕ) :
    taylorCoeff (fun z => c * f z) k = c * taylorCoeff f k := by
  have h : iteratedDeriv k (fun z => c * f z) 0 = c * iteratedDeriv k f 0 := by
    simp
  simp only [taylorCoeff, h]; ring

lemma iteratedDeriv_const_succ_zero (m : ℕ) :
    ∀ c : ℂ, iteratedDeriv (m + 1) (fun _ : ℂ => c) 0 = 0 := by
  induction m with
  | zero => intro c; simp [iteratedDeriv_succ]
  | succ k ih =>
    intro c
    rw [iteratedDeriv_succ', show deriv (fun _ : ℂ => c) = fun _ => (0 : ℂ) by ext z; simp]
    exact ih 0

lemma taylorCoeff_const (c : ℂ) (k : ℕ) :
    taylorCoeff (fun _ => c) k = if k = 0 then c else 0 := by
  cases k with
  | zero => simp [taylorCoeff]
  | succ m => simp [taylorCoeff, iteratedDeriv_const_succ_zero m c]

lemma taylorCoeff_mul {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1)) (k : ℕ) :
    taylorCoeff (fun z => f z * g z) k =
      ∑ i ∈ Finset.range (k + 1), taylorCoeff f i * taylorCoeff g (k - i) := by
  have h1 : ContDiffAt ℂ k f 0 :=
    (hf.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).contDiffAt.of_le le_top
  have h2 : ContDiffAt ℂ k g 0 :=
    (hg.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).contDiffAt.of_le le_top
  have hmul : iteratedDeriv k (fun z => f z * g z) 0 =
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * iteratedDeriv i f 0 * iteratedDeriv (k - i) g 0 := by
    simpa [Pi.mul_def] using iteratedDeriv_mul h1 h2
  simp only [taylorCoeff, hmul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hchoose : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) = (k.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hif : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hkmf : ((k - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
  field_simp [hkf, hif, hkmf]
  linear_combination iteratedDeriv i f 0 * iteratedDeriv (k - i) g 0 * hchoose

lemma taylorCoeff_id_mul {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (k : ℕ) :
    taylorCoeff (fun z => z * f z) (k + 1) = taylorCoeff f k := by
  change taylorCoeff (fun z => id z * f z) (k + 1) = taylorCoeff f k
  rw [taylorCoeff_mul differentiableOn_id hf (k + 1)]
  have hid : ∀ i : ℕ, taylorCoeff id i = if i = 1 then 1 else 0 := by
    intro i
    cases i with
    | zero => simp [taylorCoeff]
    | succ m =>
      cases m with
      | zero => simp [taylorCoeff]
      | succ j =>
        have : iteratedDeriv (j + 2) (id : ℂ → ℂ) 0 = 0 := by
          rw [iteratedDeriv_succ', show deriv (id : ℂ → ℂ) = fun _ => (1 : ℂ) by ext z; simp,
            iteratedDeriv_const_succ_zero j 1]
        simp [taylorCoeff, this]
  rw [Finset.sum_eq_single 1]
  · simp [hid 1]
  · intro i _ hi1; simp [hid i, hi1]
  · intro h1; exfalso; exact h1 (Finset.mem_range.mpr (by omega))

lemma taylorCoeff_congr_ball {f g : ℂ → ℂ} (h : ∀ z ∈ ball 0 1, f z = g z) (k : ℕ) :
    taylorCoeff f k = taylorCoeff g k := by
  have hev : f =ᶠ[𝓝 (0 : ℂ)] g := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz; exact h z hz
  simp only [taylorCoeff, hev.iteratedDeriv_eq]

lemma taylorCoeff_comp_scale {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {c : ℂ} (hc : ‖c‖ ≤ 1) (k : ℕ) :
    taylorCoeff (fun z => f (c * z)) k = c ^ k * taylorCoeff f k := by
  have hgen : ∀ n : ℕ, ∀ z ∈ ball 0 1,
      iteratedDeriv n (fun w => f (c * w)) z = c ^ n * iteratedDeriv n f (c * z) := by
    intro n
    induction n with
    | zero => intro z _; simp
    | succ m ih =>
      intro z hz
      have hev : iteratedDeriv m (fun w => f (c * w)) =ᶠ[𝓝 z] fun w => c ^ m * iteratedDeriv m f (c * w) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw; exact ih w hw
      rw [iteratedDeriv_succ, hev.deriv_eq, iteratedDeriv_succ]
      have hcz : c * z ∈ ball 0 1 := by
        rw [mem_ball_zero_iff] at hz ⊢; rw [norm_mul]
        calc ‖c‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg z)
          _ < 1 := by linarith
      have hd1 := ((iteratedDeriv_differentiableOn hf m).differentiableAt (isOpen_ball.mem_nhds hcz)).hasDerivAt
      have hd2 : HasDerivAt (fun w : ℂ => c * w) c z := by simpa using (hasDerivAt_id z).const_mul c
      have hd3 := (hd1.comp z hd2).const_mul (c ^ m)
      have hderiv : deriv (fun w => c ^ m * iteratedDeriv m f (c * w)) z =
          c ^ m * (deriv (iteratedDeriv m f) (c * z) * c) := by
        simpa only [Function.comp_def] using hd3.deriv
      rw [hderiv, pow_succ]; ring
  have h0 := hgen k 0 (mem_ball_self zero_lt_one)
  simp only [taylorCoeff, h0, mul_zero]; ring

lemma taylorCoeff_comp_sq {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (m : ℕ) :
    taylorCoeff (fun z => f (z ^ 2)) (2 * m) = taylorCoeff f m ∧
    taylorCoeff (fun z => f (z ^ 2)) (2 * m + 1) = 0 := by
  induction m generalizing f with
  | zero =>
    constructor
    · simp [taylorCoeff]
    · have hd1 : HasDerivAt f (deriv f 0) 0 :=
        (hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
      have hd1' : HasDerivAt f (deriv f 0) ((0 : ℂ) ^ 2) := by simpa using hd1
      have hd2 : HasDerivAt (fun z : ℂ => z ^ 2) 0 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).fun_pow 2
      have hcomp : HasDerivAt (fun z : ℂ => f (z ^ 2)) (deriv f 0 * 0) 0 := by
        simpa only [Function.comp_def, sq, mul_zero] using
          HasDerivAt.comp (h := fun w : ℂ => w ^ 2) (0 : ℂ) hd1' hd2
      simp [taylorCoeff, hcomp.deriv]
  | succ m ih =>
    set g : ℂ → ℂ := dslope f 0
    have hg : DifferentiableOn ℂ g (ball 0 1) :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hf
    have hf_eq : ∀ w : ℂ, f w = f 0 + w * g w := fun w => by
      have := sub_smul_dslope f 0 w
      simpa [g, smul_eq_mul] using eq_add_of_sub_eq' this.symm
    have hgsq_diff : DifferentiableOn ℂ (fun z : ℂ => g (z ^ 2)) (ball 0 1) := fun z hz => by
      have hz2 : z ^ 2 ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff] at hz ⊢; rw [norm_pow]; nlinarith [norm_nonneg z]
      have hsq_at : DifferentiableAt ℂ (fun w : ℂ => w ^ 2) z := (differentiableAt_id (x := z)).fun_pow 2
      exact (DifferentiableAt.comp (f := fun w : ℂ => w ^ 2) z
        (hg.differentiableAt (isOpen_ball.mem_nhds hz2)) hsq_at).differentiableWithinAt
    have hshift : ∀ k : ℕ, taylorCoeff (fun z => f (z ^ 2)) (k + 2) = taylorCoeff (fun z => g (z ^ 2)) k := by
      intro k
      have heq : ∀ z ∈ ball (0 : ℂ) 1, f (z ^ 2) = f 0 + z * (z * g (z ^ 2)) := fun z _ => by
        rw [hf_eq (z ^ 2)]; ring
      have hzg : DifferentiableOn ℂ (fun z : ℂ => z * g (z ^ 2)) (ball 0 1) :=
        differentiableOn_id.fun_mul hgsq_diff
      rw [taylorCoeff_congr_ball heq (k + 2),
        taylorCoeff_add (f := fun _ => f 0) (g := fun z => z * (z * g (z ^ 2)))
          (differentiableOn_const _) (differentiableOn_id.fun_mul hzg) (k + 2),
        taylorCoeff_const, ite_eq_right_iff.mpr (by omega), zero_add,
        taylorCoeff_id_mul (f := fun z => z * g (z ^ 2)) hzg (k + 1),
        taylorCoeff_id_mul hgsq_diff k]
    have hfg : taylorCoeff f (m + 1) = taylorCoeff g m := by
      rw [taylorCoeff_congr_ball (fun w _ => hf_eq w) (m + 1),
        taylorCoeff_add (f := fun _ => f 0) (g := fun w => w * g w)
          (differentiableOn_const _) (differentiableOn_id.fun_mul hg) (m + 1),
        taylorCoeff_const, ite_eq_right_iff.mpr (by omega), zero_add, taylorCoeff_id_mul hg m]
    obtain ⟨he, ho⟩ := ih hg
    exact ⟨by rw [show 2 * (m + 1) = 2 * m + 2 by omega, hshift, he, hfg],
           by rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, hshift, ho]⟩


theorem grunsky_2x2_contraction {F hF : ℂ → ℂ}
    (_hF_diff : DifferentiableOn ℂ F (ball 0 1)) (hF_inj : InjOn F (ball 0 1))
    (_hF0 : F 0 = 0)
    (hhF_diff : DifferentiableOn ℂ hF (ball 0 1))
    (hhF_mul : ∀ z ∈ ball 0 1, F z * hF z = z)
    {A Q J : ℂ}
    (hc0 : taylorCoeff hF 0 = 1) (hc1 : taylorCoeff hF 1 = -A)
    (hc2 : taylorCoeff hF 2 = Q) (hc3 : taylorCoeff hF 3 = J)
    (x₁ x₂ : ℂ) :
    let m11 : ℂ := -A / 2
    let m12 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ) * (Q / 2 - A ^ 2 / 8)
    let m22 : ℂ := (3 / 2 : ℂ) * J - A ^ 3 / 8
    ‖m11 * x₁ + m12 * x₂‖ ^ 2 + ‖m12 * x₁ + m22 * x₂‖ ^ 2 ≤ ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
  intro m11 m12 m22
  have hhF_ne : ∀ z ∈ ball 0 1, hF z ≠ 0 := by
    intro z hz h0
    by_cases hz0 : z = 0
    · rw [hz0] at h0; have := taylorCoeff_zero hF; rw [hc0, h0] at this; exact one_ne_zero this
    · have := hhF_mul z hz; rw [h0, mul_zero] at this; exact hz0 this.symm
  have hhF0 : hF 0 = 1 := by rw [← taylorCoeff_zero hF, hc0]
  obtain ⟨sF, hsF_diff, hsF0, hsF_sq⟩ := holomorphic_exists_sqrt_one zero_lt_one hhF_diff hhF_ne hhF0
  have hsF_ne : ∀ z ∈ ball 0 1, sF z ≠ 0 := fun z hz h0 => by
    have := hsF_sq z hz; rw [h0, zero_pow two_ne_zero] at this; exact hhF_ne z hz this.symm
  have hs0 : taylorCoeff sF 0 = 1 := by rw [taylorCoeff_zero, hsF0]
  have hs_mul : ∀ k : ℕ, taylorCoeff hF k = ∑ i ∈ Finset.range (k + 1), taylorCoeff sF i * taylorCoeff sF (k - i) := by
    intro k
    rw [← taylorCoeff_mul hsF_diff hsF_diff k]
    exact taylorCoeff_congr_ball (fun z hz => by rw [← hsF_sq z hz, sq]) k
  have hs1 : taylorCoeff sF 1 = -A / 2 := by
    have h := hs_mul 1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, hs0, hc1] at h
    linear_combination -h / 2
  have hs2 : taylorCoeff sF 2 = Q / 2 - A ^ 2 / 8 := by
    have h := hs_mul 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 by rfl, hs0, hs1, hc2] at h
    linear_combination -h / 2
  have hs3 : taylorCoeff sF 3 = J / 2 + A * Q / 4 - A ^ 3 / 16 := by
    have h := hs_mul 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, hs0, hs1, hs2, hc3] at h
    linear_combination -h / 2
  set ψ : ℂ → ℂ := fun z => z / sF (z ^ 2)
  have hsq_mem : ∀ z ∈ ball (0 : ℂ) 1, z ^ 2 ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢; rw [norm_pow]; nlinarith [norm_nonneg z]
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) := fun z hz => by
    have hsq_at : DifferentiableAt ℂ (fun w : ℂ => w ^ 2) z := (differentiableAt_id (x := z)).fun_pow 2
    have hs : DifferentiableAt ℂ (fun w : ℂ => sF (w ^ 2)) z :=
      DifferentiableAt.comp (f := fun w : ℂ => w ^ 2) z
        (hsF_diff.differentiableAt (isOpen_ball.mem_nhds (hsq_mem z hz))) hsq_at
    exact ((differentiableAt_id (x := z)).fun_div hs (hsF_ne _ (hsq_mem z hz))).differentiableWithinAt
  have hψ_sq : ∀ z ∈ ball (0 : ℂ) 1, ψ z ^ 2 = F (z ^ 2) := by
    intro z hz
    simp only [ψ, div_pow, hsF_sq _ (hsq_mem z hz)]
    have h1 := hhF_mul (z ^ 2) (hsq_mem z hz)
    have h2 := hhF_ne (z ^ 2) (hsq_mem z hz)
    field_simp [h2]
    linear_combination -h1
  have hψ_inj : InjOn ψ (ball 0 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hF_eq : F (z₁ ^ 2) = F (z₂ ^ 2) := by
      rw [← hψ_sq z₁ hz₁, ← hψ_sq z₂ hz₂, heq]
    have hsq_eq : z₁ ^ 2 = z₂ ^ 2 := hF_inj (hsq_mem z₁ hz₁) (hsq_mem z₂ hz₂) hF_eq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
    · exact hpos
    ·
      have hψ_odd : ψ z₁ = -ψ z₂ := by
        simp only [ψ, hneg, neg_sq, neg_div]
      have hψ0 : ψ z₂ = 0 := by linear_combination (hψ_odd - heq) / 2
      have hz2_0 : z₂ = 0 := by
        simp only [ψ, div_eq_zero_iff] at hψ0
        exact hψ0.resolve_right (hsF_ne _ (hsq_mem z₂ hz₂))
      rw [hneg, hz2_0, neg_zero]
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  set c₁ : ℂ := -A / 2
  set l₁ : ℂ := x₁
  set l₃ : ℂ := ((Real.sqrt 3 : ℝ) : ℂ) * x₂
  set QF : ℂ → ℂ := fun w => l₁ * w + (l₃ / 3) * (w ^ 3 - 3 * c₁ * w)
  have hQF_diff : Differentiable ℂ QF := by fun_prop
  set s : ℂ → ℂ := fun z => sF (z ^ 2)
  have hs_diff : DifferentiableOn ℂ s (ball 0 1) := fun z hz => by
    have hsq_at : DifferentiableAt ℂ (fun w : ℂ => w ^ 2) z := (differentiableAt_id (x := z)).fun_pow 2
    exact (DifferentiableAt.comp (f := fun w : ℂ => w ^ 2) z
      (hsF_diff.differentiableAt (isOpen_ball.mem_nhds (hsq_mem z hz))) hsq_at).differentiableWithinAt
  set s3 : ℂ → ℂ := fun z => s z ^ 3
  have hs3_diff : DifferentiableOn ℂ s3 (ball 0 1) := hs_diff.fun_pow 3
  set Pnum : ℂ → ℂ := fun z =>
    l₁ * z ^ 2 * s z + (l₃ / 3) * (s3 z - 3 * c₁ * z ^ 2 * s z) - (l₃ / 3) - l₁ * z ^ 2
  have hPnum_diff : DifferentiableOn ℂ Pnum (ball 0 1) := by
    have hz2 : DifferentiableOn ℂ (fun z : ℂ => z ^ 2) (ball 0 1) := differentiableOn_id.fun_pow 2
    exact ((((differentiableOn_const l₁).fun_mul hz2).fun_mul hs_diff).fun_add
      ((differentiableOn_const (l₃ / 3)).fun_mul (hs3_diff.fun_sub (((differentiableOn_const (3 * c₁)).fun_mul hz2).fun_mul hs_diff)))).fun_sub
      (differentiableOn_const (l₃ / 3)) |>.fun_sub ((differentiableOn_const l₁).fun_mul hz2)
  have hs_t0 : taylorCoeff s 0 = 1 := by simpa [hs0] using (taylorCoeff_comp_sq hsF_diff 0).1
  have hs_t1 : taylorCoeff s 1 = 0 := (taylorCoeff_comp_sq hsF_diff 0).2
  have hs_t2 : taylorCoeff s 2 = c₁ := by simpa [hs1, c₁] using (taylorCoeff_comp_sq hsF_diff 1).1
  have hs_t3 : taylorCoeff s 3 = 0 := (taylorCoeff_comp_sq hsF_diff 1).2
  have hs_t4 : taylorCoeff s 4 = Q / 2 - A ^ 2 / 8 := by simpa [hs2] using (taylorCoeff_comp_sq hsF_diff 2).1
  have hs_t5 : taylorCoeff s 5 = 0 := (taylorCoeff_comp_sq hsF_diff 2).2
  have hs_t6 : taylorCoeff s 6 = J / 2 + A * Q / 4 - A ^ 3 / 16 := by simpa [hs3] using (taylorCoeff_comp_sq hsF_diff 3).1
  set s2 : ℂ → ℂ := fun z => s z * s z
  have hs2_diff : DifferentiableOn ℂ s2 (ball 0 1) := hs_diff.mul hs_diff
  have hs2_t : ∀ k : ℕ, taylorCoeff s2 k = ∑ i ∈ Finset.range (k + 1), taylorCoeff s i * taylorCoeff s (k - i) :=
    fun k => taylorCoeff_mul hs_diff hs_diff k
  have hs3_t : ∀ k : ℕ, taylorCoeff s3 k = ∑ i ∈ Finset.range (k + 1), taylorCoeff s2 i * taylorCoeff s (k - i) := by
    intro k
    have heq : ∀ z ∈ ball (0 : ℂ) 1, s3 z = s2 z * s z := fun z _ => by simp only [s3, s2]; ring
    rw [taylorCoeff_congr_ball heq k, taylorCoeff_mul hs2_diff hs_diff k]
  have hs2_0 : taylorCoeff s2 0 = 1 := by simp [hs2_t 0, hs_t0]
  have hs2_1 : taylorCoeff s2 1 = 0 := by simp [hs2_t 1, Finset.sum_range_succ, hs_t0, hs_t1]
  have hs2_2 : taylorCoeff s2 2 = 2 * c₁ := by
    simp [hs2_t 2, Finset.sum_range_succ, hs_t0, hs_t1, hs_t2]; ring
  have hs2_3 : taylorCoeff s2 3 = 0 := by
    simp [hs2_t 3, Finset.sum_range_succ, hs_t0, hs_t1, hs_t2, hs_t3]
  have hs2_4 : taylorCoeff s2 4 = 2 * (Q / 2 - A ^ 2 / 8) + c₁ ^ 2 := by
    simp [hs2_t 4, Finset.sum_range_succ, hs_t0, hs_t1, hs_t2, hs_t3, hs_t4]; ring
  have hs2_5 : taylorCoeff s2 5 = 0 := by
    simp [hs2_t 5, Finset.sum_range_succ, hs_t0, hs_t1, hs_t2, hs_t3, hs_t4, hs_t5]
  have hs2_6 : taylorCoeff s2 6 = 2 * (J / 2 + A * Q / 4 - A ^ 3 / 16) + 2 * c₁ * (Q / 2 - A ^ 2 / 8) := by
    simp [hs2_t 6, Finset.sum_range_succ, hs_t0, hs_t1, hs_t2, hs_t3, hs_t4, hs_t5, hs_t6]; ring
  have hs3_0 : taylorCoeff s3 0 = 1 := by simp [hs3_t 0, hs2_0, hs_t0]
  have hs3_1 : taylorCoeff s3 1 = 0 := by simp [hs3_t 1, Finset.sum_range_succ, hs2_0, hs2_1, hs_t0, hs_t1]
  have hs3_2 : taylorCoeff s3 2 = 3 * c₁ := by
    simp [hs3_t 2, Finset.sum_range_succ, hs2_0, hs2_1, hs2_2, hs_t0, hs_t1, hs_t2]; ring
  have hs3_4 : taylorCoeff s3 4 = 3 * (Q / 2 - A ^ 2 / 8) + 3 * c₁ ^ 2 := by
    simp [hs3_t 4, Finset.sum_range_succ, hs2_0, hs2_1, hs2_2, hs2_3, hs2_4, hs_t0, hs_t1, hs_t2, hs_t3, hs_t4]; ring
  have hs3_6 : taylorCoeff s3 6 = 3 * (J / 2 + A * Q / 4 - A ^ 3 / 16) + 6 * c₁ * (Q / 2 - A ^ 2 / 8) + c₁ ^ 3 := by
    simp [hs3_t 6, Finset.sum_range_succ, hs2_0, hs2_1, hs2_2, hs2_3, hs2_4, hs2_5, hs2_6,
      hs_t0, hs_t1, hs_t2, hs_t3, hs_t4, hs_t5, hs_t6]; ring
  set q1 : ℂ → ℂ := dslope Pnum 0
  set q2 : ℂ → ℂ := dslope q1 0
  set H : ℂ → ℂ := dslope q2 0
  have hq1_diff : DifferentiableOn ℂ q1 (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hPnum_diff
  have hq2_diff : DifferentiableOn ℂ q2 (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hq1_diff
  have hH_diff : DifferentiableOn ℂ H (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hq2_diff
  have hPnum_tc : ∀ k : ℕ, taylorCoeff Pnum k =
      (if k ≥ 2 then (l₁ - l₃ * c₁) * taylorCoeff s (k - 2) else 0) +
      (l₃ / 3) * taylorCoeff s3 k -
      (if k = 0 then l₃ / 3 else 0) -
      (if k = 2 then l₁ else 0) := by
    intro k
    have hPeq : ∀ z ∈ ball (0 : ℂ) 1,
        Pnum z = ((l₁ - l₃ * c₁) * (z * (z * s z)) + (l₃ / 3) * s3 z) +
          ((-(l₃ / 3)) + (-l₁) * (z * (z * 1))) := fun z _ => by
      simp only [Pnum]; ring
    rw [taylorCoeff_congr_ball hPeq k]
    have hd_zzs : DifferentiableOn ℂ (fun z : ℂ => z * (z * s z)) (ball 0 1) :=
      differentiableOn_id.fun_mul (differentiableOn_id.fun_mul hs_diff)
    have hd_zz1 : DifferentiableOn ℂ (fun z : ℂ => z * (z * (1 : ℂ))) (ball 0 1) :=
      differentiableOn_id.fun_mul (differentiableOn_id.fun_mul (differentiableOn_const 1))
    rw [taylorCoeff_add
          (f := fun z => (l₁ - l₃ * c₁) * (z * (z * s z)) + (l₃ / 3) * s3 z)
          (g := fun z => -(l₃ / 3) + (-l₁) * (z * (z * 1)))
          (((differentiableOn_const _).fun_mul hd_zzs).fun_add ((differentiableOn_const _).fun_mul hs3_diff))
          ((differentiableOn_const _).fun_add ((differentiableOn_const _).fun_mul hd_zz1)) k,
      taylorCoeff_add
          (f := fun z => (l₁ - l₃ * c₁) * (z * (z * s z)))
          (g := fun z => (l₃ / 3) * s3 z)
          ((differentiableOn_const _).fun_mul hd_zzs) ((differentiableOn_const _).fun_mul hs3_diff) k,
      taylorCoeff_add
          (f := fun _ => -(l₃ / 3))
          (g := fun z => (-l₁) * (z * (z * 1)))
          (differentiableOn_const _) ((differentiableOn_const _).fun_mul hd_zz1) k,
      taylorCoeff_const_mul, taylorCoeff_const_mul, taylorCoeff_const_mul, taylorCoeff_const]
    have hzz : ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f (ball 0 1) →
        taylorCoeff (fun z => z * (z * f z)) k = if k ≥ 2 then taylorCoeff f (k - 2) else 0 := by
      intro f hf
      cases k with
      | zero => simp [taylorCoeff]
      | succ k1 =>
        rw [taylorCoeff_id_mul (f := fun z => z * f z) (differentiableOn_id.fun_mul hf) k1]
        cases k1 with
        | zero => simp [taylorCoeff]
        | succ k2 =>
          rw [taylorCoeff_id_mul hf k2]
          simp
    rw [hzz s hs_diff, hzz (fun _ => (1 : ℂ)) (differentiableOn_const 1), taylorCoeff_const]
    cases k with
    | zero => simp; ring
    | succ k1 =>
      cases k1 with
      | zero => simp
      | succ k2 =>
        cases k2 with
        | zero => simp; ring
        | succ k3 => simp
  have hP0 : Pnum 0 = 0 := by
    have := hPnum_tc 0; rw [taylorCoeff_zero] at this; simp [hs3_0] at this; exact this
  have hP1 : deriv Pnum 0 = 0 := by
    have := hPnum_tc 1; rw [taylorCoeff_one] at this; simp [hs3_1] at this; exact this
  have hP2 : taylorCoeff Pnum 2 = 0 := by
    have := hPnum_tc 2; simp [hs_t0, hs3_2] at this; linear_combination this
  have hq1_0 : q1 0 = 0 := by simp [q1, dslope_same, hP1]
  have hP_eq_z2q2 : ∀ z : ℂ, Pnum z = z * (z * q2 z) := by
    intro z
    have h1 : z * q1 z = Pnum z - Pnum 0 := by simpa [q1, smul_eq_mul] using sub_smul_dslope Pnum 0 z
    have h2 : z * q2 z = q1 z - q1 0 := by simpa [q2, smul_eq_mul] using sub_smul_dslope q1 0 z
    rw [hP0, sub_zero] at h1; rw [hq1_0, sub_zero] at h2
    rw [← h1, ← h2]
  have hq2_0 : q2 0 = 0 := by
    have htc := taylorCoeff_congr_ball (fun z _ => hP_eq_z2q2 z) 2
    rw [hP2, taylorCoeff_id_mul (f := fun z => z * q2 z) (differentiableOn_id.fun_mul hq2_diff) 1,
      taylorCoeff_id_mul hq2_diff 0, taylorCoeff_zero] at htc
    exact htc.symm
  have hP_eq_z3H : ∀ z : ℂ, Pnum z = z * (z * (z * H z)) := by
    intro z
    have h3 : z * H z = q2 z - q2 0 := by simpa [H, smul_eq_mul] using sub_smul_dslope q2 0 z
    rw [hq2_0, sub_zero] at h3
    rw [hP_eq_z2q2 z, ← h3]
  have hH_t1 : taylorCoeff H 1 = m11 * x₁ + m12 * x₂ := by
    have htc := taylorCoeff_congr_ball (fun z _ => hP_eq_z3H z) 4
    rw [taylorCoeff_id_mul (f := fun z => z * (z * H z))
          (differentiableOn_id.fun_mul (differentiableOn_id.fun_mul hH_diff)) 3,
      taylorCoeff_id_mul (f := fun z => z * H z) (differentiableOn_id.fun_mul hH_diff) 2,
      taylorCoeff_id_mul hH_diff 1] at htc
    rw [← htc, hPnum_tc 4]
    simp only [show 4 ≥ 2 by omega, ↓reduceIte, show 4 - 2 = 2 by rfl,
      show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 2 by omega, hs_t2, hs3_4]
    simp only [m11, m12, l₁, l₃, c₁]
    ring
  have hH_t3 : ((Real.sqrt 3 : ℝ) : ℂ) * taylorCoeff H 3 = m12 * x₁ + m22 * x₂ := by
    have htc := taylorCoeff_congr_ball (fun z _ => hP_eq_z3H z) 6
    rw [taylorCoeff_id_mul (f := fun z => z * (z * H z))
          (differentiableOn_id.fun_mul (differentiableOn_id.fun_mul hH_diff)) 5,
      taylorCoeff_id_mul (f := fun z => z * H z) (differentiableOn_id.fun_mul hH_diff) 4,
      taylorCoeff_id_mul hH_diff 3] at htc
    rw [← htc, hPnum_tc 6]
    simp only [show 6 ≥ 2 by omega, ↓reduceIte, show 6 - 2 = 4 by rfl,
      show (6 : ℕ) ≠ 0 by omega, show (6 : ℕ) ≠ 2 by omega, hs_t4, hs3_6]
    have hs3sq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    simp only [m12, m22, l₁, l₃, c₁]
    linear_combination (J / 2 - A ^ 3 / 24) * x₂ * hs3sq
  set α : ℕ → ℂ := fun k => if k = 1 then l₁ else if k = 3 then l₃ / 3 else 0
  have hQF_laurent : ∀ z ∈ ball 0 1 \ {0},
      QF (ψ z)⁻¹ = (∑ k ∈ Finset.Icc 1 3, α k * z ^ (-(k : ℤ))) + H z := by
    intro z hz
    have hz_ne : z ≠ 0 := hz.2
    have hinv : (ψ z)⁻¹ = s z / z := by simp [ψ, s]
    have hsum : (∑ k ∈ Finset.Icc 1 3, α k * z ^ (-(k : ℤ))) = l₁ / z + (l₃ / 3) / z ^ 3 := by
      have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
      rw [hIcc]
      simp [α, zpow_neg]; ring
    rw [hinv, hsum]
    have hP := hP_eq_z3H z
    have hH_val : H z = Pnum z / z ^ 3 := by
      field_simp [hz_ne]; linear_combination -hP
    rw [hH_val]
    simp only [QF, Pnum, s3]
    field_simp [hz_ne]
    ring
  have harea := exterior_area_theorem hψ_diff hψ_inj hψ0 hQF_diff hH_diff hQF_laurent 3
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc3] at harea
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    OfNat.ofNat_ne_one, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
    Nat.cast_one, Nat.cast_ofNat, α, ↓reduceIte, norm_zero, zero_pow two_ne_zero, mul_zero,
    one_mul] at harea
  have h3_norm : 3 * ‖taylorCoeff H 3‖ ^ 2 = ‖m12 * x₁ + m22 * x₂‖ ^ 2 := by
    rw [← hH_t3, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 3), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hrhs_norm : ‖l₁‖ ^ 2 + 3 * ‖l₃ / 3‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
    simp only [l₁, l₃, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 3), div_pow, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have h3n : ‖(3 : ℂ)‖ = 3 := by norm_num
    rw [h3n]; ring
  rw [hH_t1] at harea
  have h2_nn : 0 ≤ 2 * ‖taylorCoeff H 2‖ ^ 2 := by positivity
  linarith


theorem univalentBloch_a4_bound {F : ℂ → ℂ} (hF : InUnivalentBlochClass F)
    {s : ℝ} (hs : 0 ≤ s) (ha3 : taylorCoeff F 3 = -(s : ℂ)) :
    ‖taylorCoeff F 4‖ ≤ 2 / 3 - s ^ 2 / 2 := by
  set a := taylorCoeff F 4
  set g : ℂ → ℂ := dslope F 0
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hF.1
  have hg_mul : ∀ z : ℂ, z * g z = F z := fun z => by
    have := sub_smul_dslope F 0 z; rw [hF.2.2.1, sub_zero] at this; simpa [g, smul_eq_mul] using this
  have hg0 : g 0 = 1 := by simp [g, dslope_same, hF.2.2.2.1]
  have hg_ne : ∀ z ∈ ball 0 1, g z ≠ 0 := by
    intro z hz h0
    by_cases hz0 : z = 0
    · rw [hz0, hg0] at h0; exact one_ne_zero h0
    · have hFz : F z = 0 := by rw [← hg_mul z, h0, mul_zero]
      exact hz0 (hF.2.1 hz (mem_ball_self zero_lt_one) (hFz.trans hF.2.2.1.symm))
  set hF_inv : ℂ → ℂ := fun z => (g z)⁻¹
  have hhF_diff : DifferentiableOn ℂ hF_inv (ball 0 1) := fun z hz =>
    ((hg_diff.differentiableAt (isOpen_ball.mem_nhds hz)).inv (hg_ne z hz)).differentiableWithinAt
  have hhF_mul : ∀ z ∈ ball 0 1, F z * hF_inv z = z := fun z hz => by
    rw [← hg_mul z]; simp only [hF_inv]; field_simp [hg_ne z hz]
  have hgt : ∀ k : ℕ, taylorCoeff g k = taylorCoeff F (k + 1) := fun k => by
    rw [← taylorCoeff_id_mul hg_diff k]
    exact taylorCoeff_congr_ball (fun z _ => hg_mul z) (k + 1)
  have hg_0 : taylorCoeff g 0 = 1 := by rw [taylorCoeff_zero, hg0]
  have hg_1 : taylorCoeff g 1 = 0 := by rw [hgt 1, univalentBloch_taylorCoeff_two_zero hF]
  have hg_2 : taylorCoeff g 2 = -(s : ℂ) := by rw [hgt 2, ha3]
  have hg_3 : taylorCoeff g 3 = a := by rw [hgt 3]
  have hgh : ∀ k : ℕ, (if k = 0 then (1 : ℂ) else 0) =
      ∑ i ∈ Finset.range (k + 1), taylorCoeff g i * taylorCoeff hF_inv (k - i) := by
    intro k
    rw [← taylorCoeff_mul hg_diff hhF_diff k, ← taylorCoeff_const (1 : ℂ) k]
    exact taylorCoeff_congr_ball (fun z hz => by simp [hF_inv, mul_inv_cancel₀ (hg_ne z hz)]) k
  have hc0 : taylorCoeff hF_inv 0 = 1 := by simp [taylorCoeff_zero, hF_inv, hg0]
  have hc1 : taylorCoeff hF_inv 1 = -0 := by
    have h := hgh 1; simp [Finset.sum_range_succ, hg_0, hg_1, hc0] at h; linear_combination -h
  have hc2 : taylorCoeff hF_inv 2 = (s : ℂ) := by
    have h := hgh 2; simp [Finset.sum_range_succ, hg_0, hg_1, hg_2, hc0, hc1] at h; linear_combination -h
  have hc3 : taylorCoeff hF_inv 3 = -a := by
    have h := hgh 3; simp [Finset.sum_range_succ, hg_0, hg_1, hg_2, hg_3, hc0, hc1, hc2] at h; linear_combination -h
  set θ : ℝ := if a = 0 then 0 else Complex.arg (-a) / 2
  set u : ℂ := Complex.exp ((θ : ℂ) * I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hu_prop : -a * starRingEnd ℂ u = (‖a‖ : ℂ) * u := by
    by_cases ha0 : a = 0
    · simp [ha0]
    · have hna : -a = (‖a‖ : ℂ) * Complex.exp ((Complex.arg (-a) : ℂ) * I) := by
        simpa [norm_neg] using (Complex.norm_mul_exp_arg_mul_I (-a)).symm
      have hconj : starRingEnd ℂ u = Complex.exp ((-(θ : ℝ) : ℂ) * I) := by
        simp [u, ← Complex.exp_conj]
      rw [hna, hconj, mul_assoc, ← Complex.exp_add]
      congr 1; simp only [u, θ, ha0, ↓reduceIte]; congr 1; push_cast; ring
  set b : ℝ := Real.sqrt 3 / 2 * s
  have hb_nn : 0 ≤ b := by positivity
  have hcon := grunsky_2x2_contraction hF.1 hF.2.1 hF.2.2.1 hhF_diff hhF_mul hc0 hc1 hc2 hc3
    ((b : ℂ) * u) (starRingEnd ℂ u)
  simp only [neg_zero, zero_div, zero_pow (show 2 ≠ 0 by omega), zero_pow (show 3 ≠ 0 by omega),
    sub_zero, zero_mul, zero_add] at hcon
  have hm12 : ((Real.sqrt 3 : ℝ) : ℂ) * ((s : ℂ) / 2) = (b : ℂ) := by
    simp only [b]; push_cast; ring
  rw [hm12] at hcon
  have h1_norm : ‖(b : ℂ) * starRingEnd ℂ u‖ ^ 2 = b ^ 2 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_conj, hu_norm, mul_one,
      Real.norm_of_nonneg hb_nn]
  have h2_val : (b : ℂ) * ((b : ℂ) * u) + (3 / 2 : ℂ) * (-a) * starRingEnd ℂ u =
      ((b ^ 2 + (3 / 2 : ℝ) * ‖a‖ : ℝ) : ℂ) * u := by
    have hmul : (3 / 2 : ℂ) * (-a) * starRingEnd ℂ u = (3 / 2 : ℂ) * ((‖a‖ : ℂ) * u) := by
      rw [mul_assoc, hu_prop]
    rw [hmul]; push_cast; ring
  have h2_norm : ‖(b : ℂ) * ((b : ℂ) * u) + (3 / 2 : ℂ) * (-a) * starRingEnd ℂ u‖ ^ 2 =
      (b ^ 2 + (3 / 2 : ℝ) * ‖a‖) ^ 2 := by
    rw [h2_val, norm_mul, hu_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hx1_norm : ‖(b : ℂ) * u‖ ^ 2 = b ^ 2 := by
    rw [norm_mul, Complex.norm_real, hu_norm, mul_one, Real.norm_of_nonneg hb_nn]
  have hx2_norm : ‖starRingEnd ℂ u‖ ^ 2 = 1 := by rw [Complex.norm_conj, hu_norm, one_pow]
  rw [h1_norm, h2_norm, hx1_norm, hx2_norm] at hcon
  have hsq_le : (b ^ 2 + (3 / 2 : ℝ) * ‖a‖) ^ 2 ≤ 1 := by linarith
  have hsum_le : b ^ 2 + (3 / 2 : ℝ) * ‖a‖ ≤ 1 := by
    nlinarith [sq_nonneg (b ^ 2 + (3 / 2 : ℝ) * ‖a‖ - 1), norm_nonneg a]
  have hb2 : b ^ 2 = 3 / 4 * s ^ 2 := by
    simp only [b, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  rw [hb2] at hsum_le
  linarith

noncomputable def evalP2Real (s u v ex ey ρ : ℝ) (az bz gz dz : ℤ) : ℝ :=
  let Az : ℝ := (az * az - bz * bz : ℤ)
  let Bz : ℝ := (az * gz - bz * dz : ℤ)
  let Cz : ℝ := (gz * gz - dz * dz : ℤ)
  let Ez : ℝ := (az * dz + bz * gz : ℤ)
  let Fz : ℝ := (2 * gz * dz : ℤ)
  let Nz : ℝ := (az * az + bz * bz + 3 * (gz * gz + dz * dz) : ℤ)
  let c2 : ℝ := ex ^ 2 - ey ^ 2
  let s2 : ℝ := 2 * ex * ey
  let c3 : ℝ := c2 * ex - s2 * ey
  let s3 : ℝ := c2 * ey + s2 * ex
  let dr : ℝ := u * c3 - v * s3
  let di : ℝ := u * s3 + v * c3
  let V : ℝ := Nz + 3 * qConst * Bz + 3 * tConst ^ 2 * s * (Bz * c2 - Ez * s2) -
    (9 / 2 : ℝ) * tConst ^ 3 * (Cz * dr - Fz * di)
  let H : ℝ := tConst + (qConst / tConst) * ρ ^ 2
  8 * ρ ^ 3 * V - 4 * ρ ^ 2 * H * Az - 6 * ρ * H ^ 2 * Bz - 3 * H ^ 3 * Cz

theorem univalentBloch_P2_nonneg {F : ℂ → ℂ} (hF : InUnivalentBlochClass F)
    {s : ℝ} (ha3 : taylorCoeff F 3 = -(s : ℂ))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρM : ρ < MConst)
    {e : ℂ} (he : ‖e‖ = 1) (homit : ((ρ : ℂ) * e) ∉ F '' ball 0 1)
    (az bz gz dz : ℤ) :
    0 ≤ evalP2Real s (taylorCoeff F 4).re (taylorCoeff F 4).im e.re e.im ρ az bz gz dz := by
  have ht_pos : (0 : ℝ) < tConst := by unfold tConst; norm_num
  have ht_lt1 : tConst < 1 := by unfold tConst; norm_num
  have ht_ne : (tConst : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  have hM_pos : (0 : ℝ) < MConst := lt_trans hρ0 hρM
  have he_ne : e ≠ 0 := by intro h0; rw [h0, norm_zero] at he; norm_num at he
  have he_conj_mul : starRingEnd ℂ e * e = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, he]; norm_num
  set g : ℂ → ℂ := fun ζ => starRingEnd ℂ e * F ((tConst : ℂ) * e * ζ) / (tConst : ℂ)
  have hteζ_in : ∀ ζ ∈ ball (0 : ℂ) 1, (tConst : ℂ) * e * ζ ∈ ball 0 1 := fun ζ hζ => by
    rw [mem_ball_zero_iff] at hζ ⊢
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, he, mul_one]
    nlinarith
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) := fun ζ hζ => by
    have h1 := (hF.1.differentiableAt (isOpen_ball.mem_nhds (hteζ_in ζ hζ))).comp ζ
      (differentiableAt_id.const_mul ((tConst : ℂ) * e))
    exact ((h1.const_mul (starRingEnd ℂ e)).div_const (tConst : ℂ)).differentiableWithinAt
  have hg_inj : InjOn g (ball 0 1) := by
    intro ζ₁ hζ₁ ζ₂ hζ₂ hgeq
    have h1 : starRingEnd ℂ e * F ((tConst : ℂ) * e * ζ₁) = starRingEnd ℂ e * F ((tConst : ℂ) * e * ζ₂) :=
      (div_left_inj₀ ht_ne).mp hgeq
    have h2 : F ((tConst : ℂ) * e * ζ₁) = F ((tConst : ℂ) * e * ζ₂) :=
      mul_left_cancel₀ (by simpa using he_ne) h1
    have h3 := hF.2.1 (hteζ_in ζ₁ hζ₁) (hteζ_in ζ₂ hζ₂) h2
    exact mul_left_cancel₀ (mul_ne_zero ht_ne he_ne) h3
  have hg0 : g 0 = 0 := by simp [g, hF.2.2.1]
  have hg_bnd : ∀ ζ ∈ ball (0 : ℂ) 1, ‖g ζ‖ < MConst / tConst := fun ζ hζ => by
    simp only [g, norm_div, norm_mul, Complex.norm_conj, he, one_mul,
      Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have heζ : e * ζ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff] at hζ ⊢; rw [norm_mul, he, one_mul]; exact hζ
    have hlt := univalentBloch_scaled_norm_lt_M hF heζ
    rw [mul_assoc]
    exact div_lt_div_of_pos_right hlt ht_pos
  have hg_omit : ∀ ζ ∈ ball (0 : ℂ) 1, g ζ ≠ ((ρ / tConst : ℝ) : ℂ) := by
    intro ζ hζ heq
    apply homit
    refine ⟨(tConst : ℂ) * e * ζ, hteζ_in ζ hζ, ?_⟩
    have h1 : starRingEnd ℂ e * F ((tConst : ℂ) * e * ζ) = (ρ : ℂ) := by
      have : starRingEnd ℂ e * F ((tConst : ℂ) * e * ζ) / (tConst : ℂ) = (ρ : ℂ) / (tConst : ℂ) := by
        simpa [g] using heq
      exact (div_left_inj₀ ht_ne).mp this
    calc F ((tConst : ℂ) * e * ζ) = (e * starRingEnd ℂ e) * F ((tConst : ℂ) * e * ζ) := by
          rw [mul_comm e, he_conj_mul, one_mul]
      _ = e * (starRingEnd ℂ e * F ((tConst : ℂ) * e * ζ)) := by ring
      _ = (ρ : ℂ) * e := by rw [h1]; ring
  set A_r : ℝ := tConst / ρ + (qConst / tConst) * ρ
  set A : ℂ := (A_r : ℂ)
  set qC : ℂ := (qConst : ℂ)
  have hden_ne : ∀ ζ ∈ ball (0 : ℂ) 1, 1 - A * g ζ + qC * g ζ ^ 2 ≠ 0 := by
    intro ζ hζ
    have hfac : 1 - A * g ζ + qC * g ζ ^ 2 =
        (1 - ((tConst / ρ : ℝ) : ℂ) * g ζ) * (1 - (((qConst / tConst) * ρ : ℝ) : ℂ) * g ζ) := by
      simp only [A, A_r, qC]; push_cast
      field_simp [ht_ne, Complex.ofReal_ne_zero.mpr hρ0.ne']; ring
    rw [hfac]
    refine mul_ne_zero ?_ ?_
    · intro h0
      have : g ζ = ((ρ / tConst : ℝ) : ℂ) := by
        have h1 : ((tConst / ρ : ℝ) : ℂ) * g ζ = 1 := by linear_combination -h0
        have htr : ((tConst / ρ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos ht_pos hρ0).ne'
        push_cast at h1 ⊢
        field_simp [ht_ne, Complex.ofReal_ne_zero.mpr hρ0.ne'] at h1 ⊢
        linear_combination h1
      exact hg_omit ζ hζ this
    · intro h0
      have h1 : (((qConst / tConst) * ρ : ℝ) : ℂ) * g ζ = 1 := by linear_combination -h0
      have hnorm : ‖(((qConst / tConst) * ρ : ℝ) : ℂ) * g ζ‖ < 1 := by
        rw [norm_mul, Complex.norm_real]
        have hqpos : 0 < qConst := by unfold qConst; positivity
        rw [Real.norm_of_nonneg (by positivity)]
        have hlt := hg_bnd ζ hζ
        have hcalc : (qConst / tConst) * ρ * (MConst / tConst) = ρ / MConst := by
          unfold qConst; field_simp [ht_pos.ne', hM_pos.ne']
        have hlt1 : (qConst / tConst) * ρ * ‖g ζ‖ < (qConst / tConst) * ρ * (MConst / tConst) :=
          mul_lt_mul_of_pos_left hlt (by positivity)
        rw [hcalc] at hlt1
        have : ρ / MConst < 1 := (div_lt_one hM_pos).mpr hρM
        linarith
      rw [h1, norm_one] at hnorm
      linarith
  set G : ℂ → ℂ := fun ζ => g ζ / (1 - A * g ζ + qC * g ζ ^ 2)
  have hG_diff : DifferentiableOn ℂ G (ball 0 1) := fun ζ hζ => by
    have hgd := hg_diff.differentiableAt (isOpen_ball.mem_nhds hζ)
    have hdd := ((differentiableAt_const (1 : ℂ)).sub ((differentiableAt_const A).mul hgd)).add
      ((differentiableAt_const qC).mul (hgd.pow 2))
    exact (hgd.div hdd (hden_ne ζ hζ)).differentiableWithinAt
  have hG_inj : InjOn G (ball 0 1) := by
    intro ζ₁ hζ₁ ζ₂ hζ₂ hGeq
    have hd1 := hden_ne ζ₁ hζ₁
    have hd2 := hden_ne ζ₂ hζ₂
    have hcross : g ζ₁ * (1 - A * g ζ₂ + qC * g ζ₂ ^ 2) = g ζ₂ * (1 - A * g ζ₁ + qC * g ζ₁ ^ 2) :=
      (div_eq_div_iff hd1 hd2).mp hGeq
    have hfac : (g ζ₁ - g ζ₂) * (1 - qC * g ζ₁ * g ζ₂) = 0 := by linear_combination hcross
    have hq_ne : 1 - qC * g ζ₁ * g ζ₂ ≠ 0 := by
      intro h0
      have h1 : qC * g ζ₁ * g ζ₂ = 1 := by linear_combination -h0
      have hnorm : ‖qC * g ζ₁ * g ζ₂‖ < 1 := by
        rw [norm_mul, norm_mul]
        have hqpos : 0 < qConst := by unfold qConst; positivity
        have hqnorm : ‖qC‖ = qConst := by
          simp only [qC, Complex.norm_real, Real.norm_of_nonneg hqpos.le]
        rw [hqnorm]
        have hlt1 := hg_bnd ζ₁ hζ₁
        have hlt2 := hg_bnd ζ₂ hζ₂
        have hprod : ‖g ζ₁‖ * ‖g ζ₂‖ < (MConst / tConst) * (MConst / tConst) :=
          mul_lt_mul'' hlt1 hlt2 (norm_nonneg _) (norm_nonneg _)
        have hmul := mul_lt_mul_of_pos_left hprod hqpos
        have hq1 : qConst * ((MConst / tConst) * (MConst / tConst)) = 1 := by
          unfold qConst; field_simp [ht_pos.ne', hM_pos.ne']
        linarith
      rw [h1, norm_one] at hnorm; linarith
    exact hg_inj hζ₁ hζ₂ (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hq_ne))
  have hG0 : G 0 = 0 := by simp [G, hg0]
  set dg : ℂ → ℂ := dslope g 0
  have hdg_diff : DifferentiableOn ℂ dg (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hg_diff
  have hdg_mul : ∀ ζ : ℂ, ζ * dg ζ = g ζ := fun ζ => by
    have := sub_smul_dslope g 0 ζ; rw [hg0, sub_zero] at this; simpa [dg, smul_eq_mul] using this
  have htc_g : ∀ k : ℕ, taylorCoeff g k =
      starRingEnd ℂ e * (((tConst : ℂ) * e) ^ k * taylorCoeff F k) / (tConst : ℂ) := by
    intro k
    have hscale : taylorCoeff (fun ζ => F (((tConst : ℂ) * e) * ζ)) k = ((tConst : ℂ) * e) ^ k * taylorCoeff F k :=
      taylorCoeff_comp_scale hF.1 (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, he, mul_one]; exact ht_lt1.le) k
    have heq : g = fun ζ => (starRingEnd ℂ e / (tConst : ℂ)) * F (((tConst : ℂ) * e) * ζ) := by
      ext ζ; simp only [g]; ring
    rw [heq, taylorCoeff_const_mul, hscale]; ring
  have hdg_tc : ∀ k : ℕ, taylorCoeff dg k = taylorCoeff g (k + 1) := fun k => by
    rw [← taylorCoeff_id_mul hdg_diff k]; exact taylorCoeff_congr_ball (fun ζ _ => hdg_mul ζ) (k + 1)
  have hdg0 : dg 0 = 1 := by
    have := hdg_tc 0; rw [taylorCoeff_zero, htc_g 1, taylorCoeff_one, hF.2.2.2.1] at this
    rw [this]; field_simp [ht_ne]; exact he_conj_mul
  have hdg_ne : ∀ ζ ∈ ball (0 : ℂ) 1, dg ζ ≠ 0 := by
    intro ζ hζ h0
    by_cases hζ0 : ζ = 0
    · rw [hζ0, hdg0] at h0; exact one_ne_zero h0
    · have : g ζ = 0 := by rw [← hdg_mul ζ, h0, mul_zero]
      exact hζ0 (hg_inj hζ (mem_ball_self zero_lt_one) (this.trans hg0.symm))
  set hG : ℂ → ℂ := fun ζ => (dg ζ)⁻¹ - A * ζ + qC * ζ * g ζ
  have hhG_diff : DifferentiableOn ℂ hG (ball 0 1) := by
    have hinv : DifferentiableOn ℂ (fun ζ => (dg ζ)⁻¹) (ball 0 1) := fun ζ hζ =>
      ((hdg_diff.differentiableAt (isOpen_ball.mem_nhds hζ)).inv (hdg_ne ζ hζ)).differentiableWithinAt
    exact (hinv.sub ((differentiableOn_const A).mul differentiableOn_id)).add
      (((differentiableOn_const qC).mul differentiableOn_id).mul hg_diff)
  have hhG_mul : ∀ ζ ∈ ball (0 : ℂ) 1, G ζ * hG ζ = ζ := fun ζ hζ => by
    have hd1 := hden_ne ζ hζ
    have hd2 := hdg_ne ζ hζ
    have hgm := hdg_mul ζ
    simp only [G, hG]
    rw [← hgm] at hd1 ⊢
    rw [div_mul_eq_mul_div, div_eq_iff hd1]
    field_simp [hd2]
  have hdg_0 : taylorCoeff dg 0 = 1 := by rw [taylorCoeff_zero, hdg0]
  have hdg_1 : taylorCoeff dg 1 = 0 := by
    rw [hdg_tc 1, htc_g 2, univalentBloch_taylorCoeff_two_zero hF]; simp
  have hdg_2 : taylorCoeff dg 2 = -((tConst : ℂ) ^ 2 * (s : ℂ) * e ^ 2) := by
    rw [hdg_tc 2, htc_g 3, ha3]
    have : starRingEnd ℂ e * ((tConst * e) ^ 3 * -(s : ℂ)) / (tConst : ℂ) =
        -((tConst : ℂ) ^ 2 * (s : ℂ) * e ^ 2 * (starRingEnd ℂ e * e)) := by
      field_simp [ht_ne]
    rw [this, he_conj_mul, mul_one]
  have hdg_3 : taylorCoeff dg 3 = (tConst : ℂ) ^ 3 * taylorCoeff F 4 * e ^ 3 := by
    rw [hdg_tc 3, htc_g 4]
    have : starRingEnd ℂ e * ((tConst * e) ^ 4 * taylorCoeff F 4) / (tConst : ℂ) =
        (tConst : ℂ) ^ 3 * taylorCoeff F 4 * e ^ 3 * (starRingEnd ℂ e * e) := by
      field_simp [ht_ne]
    rw [this, he_conj_mul, mul_one]
  set invdg : ℂ → ℂ := fun ζ => (dg ζ)⁻¹
  have hinvdg_diff : DifferentiableOn ℂ invdg (ball 0 1) := fun ζ hζ =>
    ((hdg_diff.differentiableAt (isOpen_ball.mem_nhds hζ)).inv (hdg_ne ζ hζ)).differentiableWithinAt
  have hinv_rel : ∀ k : ℕ, (if k = 0 then (1 : ℂ) else 0) =
      ∑ i ∈ Finset.range (k + 1), taylorCoeff dg i * taylorCoeff invdg (k - i) := fun k => by
    rw [← taylorCoeff_mul hdg_diff hinvdg_diff k, ← taylorCoeff_const (1 : ℂ) k]
    exact taylorCoeff_congr_ball (fun ζ hζ => by simp [invdg, mul_inv_cancel₀ (hdg_ne ζ hζ)]) k
  have hi0 : taylorCoeff invdg 0 = 1 := by simp [taylorCoeff_zero, invdg, hdg0]
  have hi1 : taylorCoeff invdg 1 = 0 := by
    have h := hinv_rel 1; simp [Finset.sum_range_succ, hdg_0, hdg_1, hi0] at h; linear_combination -h
  have hi2 : taylorCoeff invdg 2 = (tConst : ℂ) ^ 2 * (s : ℂ) * e ^ 2 := by
    have h := hinv_rel 2; simp [Finset.sum_range_succ, hdg_0, hdg_1, hdg_2, hi0, hi1] at h; linear_combination -h
  have hi3 : taylorCoeff invdg 3 = -((tConst : ℂ) ^ 3 * taylorCoeff F 4 * e ^ 3) := by
    have h := hinv_rel 3; simp [Finset.sum_range_succ, hdg_0, hdg_1, hdg_2, hdg_3, hi0, hi1, hi2] at h; linear_combination -h
  have hhG_tc : ∀ k : ℕ, taylorCoeff hG k =
      taylorCoeff invdg k + (if k = 1 then -A else 0) +
      (if k ≥ 2 then qC * taylorCoeff dg (k - 2) else 0) := by
    intro k
    have heq : ∀ ζ ∈ ball (0 : ℂ) 1, hG ζ = (invdg ζ + (-A) * (ζ * 1)) + qC * (ζ * (ζ * dg ζ)) := fun ζ _ => by
      simp only [hG, invdg, ← hdg_mul ζ]; ring
    rw [taylorCoeff_congr_ball heq k]
    have hd1 : DifferentiableOn ℂ (fun ζ : ℂ => ζ * (1 : ℂ)) (ball 0 1) :=
      differentiableOn_id.fun_mul (differentiableOn_const 1)
    have hd2 : DifferentiableOn ℂ (fun ζ : ℂ => ζ * (ζ * dg ζ)) (ball 0 1) :=
      differentiableOn_id.fun_mul (differentiableOn_id.fun_mul hdg_diff)
    rw [taylorCoeff_add
          (f := fun z => invdg z + (-A) * (z * 1))
          (g := fun z => qC * (z * (z * dg z)))
          (hinvdg_diff.fun_add ((differentiableOn_const _).fun_mul hd1))
          ((differentiableOn_const _).fun_mul hd2) k,
      taylorCoeff_add
          (f := invdg)
          (g := fun z => (-A) * (z * 1))
          hinvdg_diff ((differentiableOn_const _).fun_mul hd1) k,
      taylorCoeff_const_mul, taylorCoeff_const_mul]
    cases k with
    | zero => simp [taylorCoeff]
    | succ k1 =>
      rw [taylorCoeff_id_mul (differentiableOn_const 1) k1, taylorCoeff_const,
        taylorCoeff_id_mul (f := fun z => z * dg z) (differentiableOn_id.fun_mul hdg_diff) k1]
      cases k1 with
      | zero => simp [taylorCoeff]
      | succ k2 =>
        rw [taylorCoeff_id_mul hdg_diff k2]; simp
  set Q_c : ℂ := qC + (tConst : ℂ) ^ 2 * (s : ℂ) * e ^ 2
  set J_c : ℂ := -((tConst : ℂ) ^ 3 * taylorCoeff F 4 * e ^ 3)
  have hG_c0 : taylorCoeff hG 0 = 1 := by simp [hhG_tc 0, hi0]
  have hG_c1 : taylorCoeff hG 1 = -A := by simp [hhG_tc 1, hi1]
  have hG_c2 : taylorCoeff hG 2 = Q_c := by simp [hhG_tc 2, hi2, hdg_0, Q_c]; ring
  have hG_c3 : taylorCoeff hG 3 = J_c := by simp [hhG_tc 3, hi3, hdg_1, J_c]
  set z₁ : ℂ := ⟨(az : ℝ), (bz : ℝ)⟩
  set z₂ : ℂ := ⟨(gz : ℝ), (dz : ℝ)⟩
  set x₁ : ℂ := z₁
  set x₂ : ℂ := ((Real.sqrt 3 : ℝ) : ℂ) * z₂
  have hcon := grunsky_2x2_contraction hG_diff hG_inj hG0 hhG_diff hhG_mul hG_c0 hG_c1 hG_c2 hG_c3 x₁ x₂
  set m11 : ℂ := -A / 2
  set m12 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ) * (Q_c / 2 - A ^ 2 / 8)
  set m22 : ℂ := (3 / 2 : ℂ) * J_c - A ^ 3 / 8
  set y₁ : ℂ := m11 * x₁ + m12 * x₂
  set y₂ : ℂ := m12 * x₁ + m22 * x₂
  have hquad_nonneg : 0 ≤ (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) + (x₁ * y₁ + x₂ * y₂).re := by
    have hcs : |(x₁ * y₁ + x₂ * y₂).re| ≤ ‖x₁‖ * ‖y₁‖ + ‖x₂‖ * ‖y₂‖ :=
      le_trans (Complex.abs_re_le_norm _) (le_trans (norm_add_le _ _) (by rw [norm_mul, norm_mul]))
    have ham : 2 * (‖x₁‖ * ‖y₁‖ + ‖x₂‖ * ‖y₂‖) ≤ (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) + (‖y₁‖ ^ 2 + ‖y₂‖ ^ 2) := by
      nlinarith [sq_nonneg (‖x₁‖ - ‖y₁‖), sq_nonneg (‖x₂‖ - ‖y₂‖)]
    have hab := (abs_le.mp hcs).1
    linarith
  have h8ρ3 : 0 < 8 * ρ ^ 3 := by positivity
  have hid : 8 * ρ ^ 3 * ((‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) + (x₁ * y₁ + x₂ * y₂).re) =
      evalP2Real s (taylorCoeff F 4).re (taylorCoeff F 4).im e.re e.im ρ az bz gz dz := by
    have hx1sq : ‖x₁‖ ^ 2 = (az : ℝ) ^ 2 + (bz : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [x₁, z₁]; ring
    have hx2sq : ‖x₂‖ ^ 2 = 3 * ((gz : ℝ) ^ 2 + (dz : ℝ) ^ 2) := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3),
        Real.sq_sqrt (by norm_num), Complex.sq_norm, Complex.normSq_apply]
      simp [z₂]; ring
    have hs3c : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hxy : x₁ * y₁ + x₂ * y₂ =
        (-A / 2) * z₁ ^ 2 + ((3 : ℝ) : ℂ) * (Q_c - A ^ 2 / 4) * (z₁ * z₂) +
        ((9 / 2 : ℝ) : ℂ) * J_c * z₂ ^ 2 - ((3 / 8 : ℝ) : ℂ) * A ^ 3 * z₂ ^ 2 := by
      simp only [y₁, y₂, m11, m12, m22, x₁, x₂]
      push_cast
      linear_combination (2 * (Q_c / 2 - A ^ 2 / 8) * z₁ * z₂ +
        ((3 / 2 : ℂ) * J_c - A ^ 3 / 8) * z₂ ^ 2) * hs3c
    rw [hx1sq, hx2sq, hxy]
    simp only [evalP2Real, A, A_r, Q_c, J_c, qC, z₁, z₂,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, pow_two, pow_three,
      Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    have hdiv2 : ∀ w : ℂ, (w / 2).re = w.re / 2 ∧ (w / 2).im = w.im / 2 := fun w =>
      ⟨by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re],
       by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]⟩
    have hdiv4 : ∀ w : ℂ, (w / 4).re = w.re / 4 ∧ (w / 4).im = w.im / 4 := fun w =>
      ⟨by rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re],
       by rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]⟩
    simp only [hdiv2, hdiv4, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
      Complex.mul_re, Complex.mul_im]
    field_simp [hρ0.ne', ht_pos.ne']
    ring
  rw [← hid]
  exact mul_nonneg h8ρ3.le hquad_nonneg


theorem univalentBloch_BE_le_one {F : ℂ → ℂ} (hF : InUnivalentBlochClass F)
    {s : ℝ} (ha3 : taylorCoeff F 3 = -(s : ℂ))
    {ρ₁ ρ₂ : ℝ} (hρ₁0 : 0 < ρ₁) (hρ₁M : ρ₁ < MConst) (hρ₂0 : 0 < ρ₂) (hρ₂M : ρ₂ < MConst)
    {e₁ e₂ : ℂ} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (hneq : (ρ₁ : ℂ) * e₁ ≠ (ρ₂ : ℂ) * e₂)
    (homit₁ : ((ρ₁ : ℂ) * e₁) ∉ F '' ball 0 1)
    (homit₂ : ((ρ₂ : ℂ) * e₂) ∉ F '' ball 0 1)
    (hDne : ((tConst / ρ₁ + (qConst / tConst) * ρ₁ : ℝ) : ℂ) * starRingEnd ℂ e₁ -
            ((tConst / ρ₂ + (qConst / tConst) * ρ₂ : ℝ) : ℂ) * starRingEnd ℂ e₂ ≠ 0) :
    let α₁ : ℂ := ((tConst / ρ₁ + (qConst / tConst) * ρ₁ : ℝ) : ℂ) * starRingEnd ℂ e₁
    let α₂ : ℂ := ((tConst / ρ₂ + (qConst / tConst) * ρ₂ : ℝ) : ℂ) * starRingEnd ℂ e₂
    let γ₁ : ℂ := (qConst : ℂ) * (starRingEnd ℂ e₁) ^ 2
    let γ₂ : ℂ := (qConst : ℂ) * (starRingEnd ℂ e₂) ^ 2
    let D : ℂ := α₁ - α₂
    let S : ℂ := α₁ + α₂
    let gp : ℂ := γ₁ + γ₂
    let gm : ℂ := γ₁ - γ₂
    let r_be : ℂ := gm / D
    let Q1 : ℂ := S / 2 - r_be
    let E : ℂ := gp / 2 - r_be * Q1
    let gm11 : ℂ := ((tConst ^ 2 * s : ℝ) : ℂ) - D ^ 2 / 8 + E
    let gm21 : ℂ := -((tConst ^ 3 : ℝ) : ℂ) * taylorCoeff F 4 - (D ^ 2 / 8) * Q1 + r_be * E
    ‖gm11‖ ^ 2 + 2 * ‖gm21‖ ^ 2 ≤ 1 := by
  intro α₁ α₂ γ₁ γ₂ D S gp gm r_be Q1 E gm11 gm21
  have ht_pos : (0 : ℝ) < tConst := by unfold tConst; norm_num
  have ht_lt1 : tConst < 1 := by unfold tConst; norm_num
  have ht_ne : (tConst : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  have hM_pos : (0 : ℝ) < MConst := lt_trans hρ₁0 hρ₁M
  have hM_ne : (MConst : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
  have hq_val : (qConst : ℂ) = ((tConst : ℂ) / (MConst : ℂ)) ^ 2 := by
    unfold qConst; push_cast; rfl
  set u : ℂ → ℂ := fun ζ => F ((tConst : ℂ) * ζ) / (MConst : ℂ)
  set g : ℂ → ℂ := fun ζ => F ((tConst : ℂ) * ζ) / (tConst : ℂ)
  set a₁ : ℂ := (ρ₁ : ℂ) * e₁ / (MConst : ℂ)
  set a₂ : ℂ := (ρ₂ : ℂ) * e₂ / (MConst : ℂ)
  have ha₁_norm : ‖a₁‖ < 1 := by
    simp only [a₁, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₁0.le,
      Real.norm_of_nonneg hM_pos.le, he₁, mul_one]
    exact (div_lt_one hM_pos).mpr hρ₁M
  have ha₂_norm : ‖a₂‖ < 1 := by
    simp only [a₂, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₂0.le,
      Real.norm_of_nonneg hM_pos.le, he₂, mul_one]
    exact (div_lt_one hM_pos).mpr hρ₂M
  have ha₁_ne : a₁ ≠ 0 := div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ₁0.ne')
    (by intro h; rw [h, norm_zero] at he₁; norm_num at he₁)) hM_ne
  have ha₂_ne : a₂ ≠ 0 := div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ₂0.ne')
    (by intro h; rw [h, norm_zero] at he₂; norm_num at he₂)) hM_ne
  have ha12_ne : a₁ ≠ a₂ := fun h => hneq ((div_left_inj₀ hM_ne).mp h)
  have hu_maps : ∀ ζ ∈ ball (0 : ℂ) 1, u ζ ∈ ball 0 1 := fun ζ hζ => by
    rw [mem_ball_zero_iff]; simp only [u, norm_div, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
    exact (div_lt_one hM_pos).mpr (univalentBloch_scaled_norm_lt_M hF hζ)
  have hu_diff : DifferentiableOn ℂ u (ball 0 1) := fun ζ hζ => by
    have htζ : (tConst : ℂ) * ζ ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hζ ⊢; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]; nlinarith
    exact (((hF.1.differentiableAt (isOpen_ball.mem_nhds htζ)).comp ζ
      (differentiableAt_id.const_mul (tConst : ℂ))).div_const (MConst : ℂ)).differentiableWithinAt
  have hu_inj : InjOn u (ball 0 1) := by
    intro ζ₁ hζ₁ ζ₂ hζ₂ heq
    have ht1 : (tConst : ℂ) * ζ₁ ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hζ₁ ⊢; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]; nlinarith
    have ht2 : (tConst : ℂ) * ζ₂ ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hζ₂ ⊢; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]; nlinarith
    exact mul_left_cancel₀ ht_ne (hF.2.1 ht1 ht2 ((div_left_inj₀ hM_ne).mp heq))
  have hu_omit₁ : ∀ ζ ∈ ball (0 : ℂ) 1, u ζ ≠ a₁ := fun ζ hζ h => by
    have htζ : (tConst : ℂ) * ζ ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hζ ⊢; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]; nlinarith
    exact homit₁ ⟨(tConst : ℂ) * ζ, htζ, (div_left_inj₀ hM_ne).mp h⟩
  have hu_omit₂ : ∀ ζ ∈ ball (0 : ℂ) 1, u ζ ≠ a₂ := fun ζ hζ h => by
    have htζ : (tConst : ℂ) * ζ ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hζ ⊢; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]; nlinarith
    exact homit₂ ⟨(tConst : ℂ) * ζ, htζ, (div_left_inj₀ hM_ne).mp h⟩
  set q1_fn : ℂ → ℂ := fun w => (1 - w / a₁) * (1 - starRingEnd ℂ a₁ * w)
  set q2_fn : ℂ → ℂ := fun w => (1 - w / a₂) * (1 - starRingEnd ℂ a₂ * w)
  have hq1_eq_g : ∀ ζ : ℂ, q1_fn (u ζ) = 1 - α₁ * g ζ + γ₁ * g ζ ^ 2 := by
    intro ζ
    have hc1 : starRingEnd ℂ e₁ * e₁ = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, he₁]; norm_num
    have h1 : u ζ = (tConst : ℂ) / (MConst : ℂ) * g ζ := by simp only [u, g]; field_simp [ht_ne, hM_ne]
    have hρ1_ne : (ρ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ₁0.ne'
    have he1_ne : e₁ ≠ 0 := by intro h; rw [h, norm_zero] at he₁; norm_num at he₁
    have hfrac : ((tConst : ℂ) / (MConst : ℂ) * g ζ) / ((ρ₁ : ℂ) * e₁ / (MConst : ℂ)) =
        (tConst : ℂ) / (ρ₁ : ℂ) * starRingEnd ℂ e₁ * g ζ := by
      rw [← mul_one ((tConst : ℂ) / (MConst : ℂ) * g ζ), ← hc1]
      field_simp [hρ1_ne, he1_ne, hM_ne]
    simp only [q1_fn, a₁, α₁, γ₁, h1, map_div₀, map_mul, Complex.conj_ofReal]
    rw [hfrac]
    push_cast
    rw [hq_val]
    field_simp [hρ1_ne, hM_ne, ht_ne]
    ring
  have hq2_eq_g : ∀ ζ : ℂ, q2_fn (u ζ) = 1 - α₂ * g ζ + γ₂ * g ζ ^ 2 := by
    intro ζ
    have hc2 : starRingEnd ℂ e₂ * e₂ = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, he₂]; norm_num
    have h1 : u ζ = (tConst : ℂ) / (MConst : ℂ) * g ζ := by simp only [u, g]; field_simp [ht_ne, hM_ne]
    have hρ2_ne : (ρ₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ₂0.ne'
    have he2_ne : e₂ ≠ 0 := by intro h; rw [h, norm_zero] at he₂; norm_num at he₂
    have hfrac : ((tConst : ℂ) / (MConst : ℂ) * g ζ) / ((ρ₂ : ℂ) * e₂ / (MConst : ℂ)) =
        (tConst : ℂ) / (ρ₂ : ℂ) * starRingEnd ℂ e₂ * g ζ := by
      rw [← mul_one ((tConst : ℂ) / (MConst : ℂ) * g ζ), ← hc2]
      field_simp [hρ2_ne, he2_ne, hM_ne]
    simp only [q2_fn, a₂, α₂, γ₂, h1, map_div₀, map_mul, Complex.conj_ofReal]
    rw [hfrac]
    push_cast
    rw [hq_val]
    field_simp [hρ2_ne, hM_ne, ht_ne]
    ring
  have hq1_ne : ∀ ζ ∈ ball (0 : ℂ) 1, q1_fn (u ζ) ≠ 0 := fun ζ hζ => by
    refine mul_ne_zero (sub_ne_zero.mpr fun h => hu_omit₁ ζ hζ ((div_eq_one_iff_eq ha₁_ne).mp h.symm)) ?_
    intro h
    have h1 : starRingEnd ℂ a₁ * u ζ = 1 := by linear_combination -h
    have hn : ‖starRingEnd ℂ a₁ * u ζ‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      have hu1 : ‖u ζ‖ < 1 := mem_ball_zero_iff.mp (hu_maps ζ hζ)
      nlinarith [norm_nonneg a₁, norm_nonneg (u ζ)]
    rw [h1, norm_one] at hn; linarith
  have hq2_ne : ∀ ζ ∈ ball (0 : ℂ) 1, q2_fn (u ζ) ≠ 0 := fun ζ hζ => by
    refine mul_ne_zero (sub_ne_zero.mpr fun h => hu_omit₂ ζ hζ ((div_eq_one_iff_eq ha₂_ne).mp h.symm)) ?_
    intro h
    have h1 : starRingEnd ℂ a₂ * u ζ = 1 := by linear_combination -h
    have hn : ‖starRingEnd ℂ a₂ * u ζ‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      have hu1 : ‖u ζ‖ < 1 := mem_ball_zero_iff.mp (hu_maps ζ hζ)
      nlinarith [norm_nonneg a₂, norm_nonneg (u ζ)]
    rw [h1, norm_one] at hn; linarith
  have hrat_inj : InjOn (fun w => q2_fn w / q1_fn w) (ball 0 1 \ {a₁}) := by
    set b : ℂ := mobiusDisk (-a₁) a₂
    have hb_norm : ‖b‖ < 1 := by
      simpa [mem_ball_zero_iff] using mobiusDisk_mapsTo_ball (by simpa using ha₁_norm)
        (mem_ball_zero_iff.mpr ha₂_norm)
    have hb_ne : b ≠ 0 := by
      intro hb0
      have h1 := mobiusDisk_comp_neg (a := -a₁) (w := a₂) (by simpa using ha₁_norm) ha₂_norm
      rw [neg_neg] at h1
      change mobiusDisk a₁ b = a₂ at h1
      rw [hb0] at h1
      simp [mobiusDisk] at h1
      exact ha12_ne h1
    have ha₂_eq : a₂ = mobiusDisk a₁ b := by
      have := mobiusDisk_comp_neg (a := -a₁) (w := a₂) (by simpa using ha₁_norm) ha₂_norm
      simpa [b] using this.symm
    have h1a1 : 1 - starRingEnd ℂ a₁ * a₁ ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      have hsq : ‖a₁‖ ^ 2 = a₁.re ^ 2 + a₁.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      simp [Complex.mul_re] at hre; nlinarith [norm_nonneg a₁]
    have hd_b1 : 1 + starRingEnd ℂ a₁ * b ≠ 0 := mobiusDisk_denom_ne_zero ha₁_norm hb_norm.le
    have hd_b2 : 1 + a₁ * starRingEnd ℂ b ≠ 0 := by
      intro h0; apply hd_b1
      have := congrArg (starRingEnd ℂ) h0; simpa [mul_comm] using this
    set κ : ℂ := -a₁ / (a₂ * (1 + starRingEnd ℂ a₁ * b) * (1 + a₁ * starRingEnd ℂ b))
    have hκ_ne : κ ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha₁_ne) (mul_ne_zero (mul_ne_zero ha₂_ne hd_b1) hd_b2)
    have hformula : ∀ z ∈ ball (0 : ℂ) 1 \ {0},
        q2_fn (mobiusDisk a₁ z) / q1_fn (mobiusDisk a₁ z) =
          κ * (b / z + starRingEnd ℂ b * z - (1 + starRingEnd ℂ b * b)) := by
      intro z hz
      have hz_ne : z ≠ 0 := hz.2
      have hdz : 1 + starRingEnd ℂ a₁ * z ≠ 0 := mobiusDisk_denom_ne_zero ha₁_norm (mem_ball_zero_iff.mp hz.1).le
      have hq1_val : q1_fn (mobiusDisk a₁ z) =
          -((1 - starRingEnd ℂ a₁ * a₁) ^ 2 * z) / (a₁ * (1 + starRingEnd ℂ a₁ * z) ^ 2) := by
        have hdz' : 1 + z * starRingEnd ℂ a₁ ≠ 0 := by rw [mul_comm]; exact hdz
        rw [eq_div_iff (mul_ne_zero ha₁_ne (pow_ne_zero 2 hdz))]
        simp only [q1_fn, mobiusDisk]; field_simp [ha₁_ne, hdz, hdz']; ring
      have hq2_val : q2_fn (mobiusDisk a₁ z) =
          ((1 - starRingEnd ℂ a₁ * a₁) ^ 2 * (b - z) * (1 - starRingEnd ℂ b * z)) /
            (a₂ * (1 + starRingEnd ℂ a₁ * b) * (1 + a₁ * starRingEnd ℂ b) * (1 + starRingEnd ℂ a₁ * z) ^ 2) := by
        have h1 : 1 - mobiusDisk a₁ z / a₂ =
            ((1 - starRingEnd ℂ a₁ * a₁) * (b - z)) / (a₂ * (1 + starRingEnd ℂ a₁ * b) * (1 + starRingEnd ℂ a₁ * z)) := by
          conv_lhs => rw [ha₂_eq]
          simp only [mobiusDisk]
          have hba1 : b + a₁ ≠ 0 := by
            intro h0; rw [ha₂_eq, mobiusDisk, h0, zero_div] at ha₂_ne; exact ha₂_ne rfl
          field_simp [hdz, hd_b1, hba1]
          rw [ha₂_eq, mobiusDisk]; field_simp [hd_b1]; ring
        have h2 : 1 - starRingEnd ℂ a₂ * mobiusDisk a₁ z =
            ((1 - starRingEnd ℂ a₁ * a₁) * (1 - starRingEnd ℂ b * z)) /
              ((1 + a₁ * starRingEnd ℂ b) * (1 + starRingEnd ℂ a₁ * z)) := by
          conv_lhs => rw [ha₂_eq]
          simp only [mobiusDisk, map_div₀, map_add, map_one, map_mul, starRingEnd_self_apply]
          have hd_b2'' : 1 + starRingEnd ℂ b * a₁ ≠ 0 := by rw [mul_comm]; exact hd_b2
          field_simp [hdz, hd_b2, hd_b2'']; ring
        simp only [q2_fn, h1, h2]; field_simp [ha₂_ne, hd_b1, hd_b2, hdz]
      rw [hq1_val, hq2_val]
      simp only [κ]
      field_simp [h1a1, hz_ne, ha₁_ne, ha₂_ne, hd_b1, hd_b2, hdz]
      ring
    intro w₁ hw₁ w₂ hw₂ hqeq
    set z₁ := mobiusDisk (-a₁) w₁
    set z₂ := mobiusDisk (-a₁) w₂
    have hz₁_ball : z₁ ∈ ball (0 : ℂ) 1 := mobiusDisk_mapsTo_ball (by simpa using ha₁_norm) hw₁.1
    have hz₂_ball : z₂ ∈ ball (0 : ℂ) 1 := mobiusDisk_mapsTo_ball (by simpa using ha₁_norm) hw₂.1
    have hw₁_eq : w₁ = mobiusDisk a₁ z₁ := by
      simpa [z₁] using (mobiusDisk_comp_neg (a := -a₁) (w := w₁) (by simpa using ha₁_norm) (mem_ball_zero_iff.mp hw₁.1)).symm
    have hw₂_eq : w₂ = mobiusDisk a₁ z₂ := by
      simpa [z₂] using (mobiusDisk_comp_neg (a := -a₁) (w := w₂) (by simpa using ha₁_norm) (mem_ball_zero_iff.mp hw₂.1)).symm
    have hz₁_ne : z₁ ≠ 0 := fun h0 => hw₁.2 (by rw [hw₁_eq, h0]; simp [mobiusDisk])
    have hz₂_ne : z₂ ≠ 0 := fun h0 => hw₂.2 (by rw [hw₂_eq, h0]; simp [mobiusDisk])
    dsimp only at hqeq
    rw [hw₁_eq, hw₂_eq, hformula z₁ ⟨hz₁_ball, hz₁_ne⟩, hformula z₂ ⟨hz₂_ball, hz₂_ne⟩] at hqeq
    have hlin := mul_left_cancel₀ hκ_ne hqeq
    have hdiff : b / z₁ + starRingEnd ℂ b * z₁ = b / z₂ + starRingEnd ℂ b * z₂ := by linear_combination hlin
    have hfac : (z₁ - z₂) * (starRingEnd ℂ b * z₁ * z₂ - b) = 0 := by
      have : (b / z₁ + starRingEnd ℂ b * z₁ - (b / z₂ + starRingEnd ℂ b * z₂)) * (z₁ * z₂) = 0 := by
        rw [hdiff, sub_self, zero_mul]
      field_simp [hz₁_ne, hz₂_ne] at this
      linear_combination this
    have hne_fac : starRingEnd ℂ b * z₁ * z₂ - b ≠ 0 := by
      intro h0
      have heq_b : starRingEnd ℂ b * z₁ * z₂ = b := sub_eq_zero.mp h0
      have hnorm : ‖starRingEnd ℂ b * z₁ * z₂‖ < ‖b‖ := by
        rw [norm_mul, norm_mul, Complex.norm_conj]
        have h1 : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁_ball
        have h2 : ‖z₂‖ < 1 := mem_ball_zero_iff.mp hz₂_ball
        have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb_ne
        have hzz : ‖z₁‖ * ‖z₂‖ < 1 := by nlinarith [norm_nonneg z₁, norm_nonneg z₂]
        calc ‖b‖ * ‖z₁‖ * ‖z₂‖ = ‖b‖ * (‖z₁‖ * ‖z₂‖) := by ring
          _ < ‖b‖ * 1 := mul_lt_mul_of_pos_left hzz hbpos
          _ = ‖b‖ := mul_one _
      rw [heq_b] at hnorm; exact lt_irrefl _ hnorm
    have hz12 : z₁ = z₂ := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne_fac)
    rw [hw₁_eq, hw₂_eq, hz12]
  set H : ℂ → ℂ := fun ζ => q2_fn (u ζ) / q1_fn (u ζ)
  have hH_diff : DifferentiableOn ℂ H (ball 0 1) := fun ζ hζ => by
    have hud := hu_diff.differentiableAt (isOpen_ball.mem_nhds hζ)
    have hq1d : DifferentiableAt ℂ (fun ξ => q1_fn (u ξ)) ζ :=
      ((differentiableAt_const 1).sub (hud.div_const a₁)).mul
        ((differentiableAt_const 1).sub ((differentiableAt_const _).mul hud))
    have hq2d : DifferentiableAt ℂ (fun ξ => q2_fn (u ξ)) ζ :=
      ((differentiableAt_const 1).sub (hud.div_const a₂)).mul
        ((differentiableAt_const 1).sub ((differentiableAt_const _).mul hud))
    exact (hq2d.div hq1d (hq1_ne ζ hζ)).differentiableWithinAt
  have hH_ne : ∀ ζ ∈ ball (0 : ℂ) 1, H ζ ≠ 0 := fun ζ hζ => div_ne_zero (hq2_ne ζ hζ) (hq1_ne ζ hζ)
  have hH0 : H 0 = 1 := by simp [H, q1_fn, q2_fn, u, hF.2.2.1]
  have hH_inj : InjOn H (ball 0 1) := fun ζ₁ hζ₁ ζ₂ hζ₂ heq =>
    hu_inj hζ₁ hζ₂ (hrat_inj ⟨hu_maps ζ₁ hζ₁, hu_omit₁ ζ₁ hζ₁⟩ ⟨hu_maps ζ₂ hζ₂, hu_omit₁ ζ₂ hζ₂⟩ heq)
  obtain ⟨φ, hφ_diff, hφ0, hφ_sq⟩ := holomorphic_exists_sqrt_one zero_lt_one hH_diff hH_ne hH0
  have hφ_sum_ne : ∀ ζ₁ ∈ ball (0 : ℂ) 1, ∀ ζ₂ ∈ ball (0 : ℂ) 1, φ ζ₁ + φ ζ₂ ≠ 0 := by
    intro ζ₁ hζ₁ ζ₂ hζ₂ h0
    have hneg : φ ζ₁ = -φ ζ₂ := eq_neg_of_add_eq_zero_left h0
    have hHeq : H ζ₁ = H ζ₂ := by rw [← hφ_sq ζ₁ hζ₁, ← hφ_sq ζ₂ hζ₂, hneg, neg_sq]
    have hzeq := hH_inj hζ₁ hζ₂ hHeq
    rw [hzeq] at hneg
    have hφ20 : φ ζ₂ = 0 := by linear_combination hneg / 2
    have := hφ_sq ζ₂ hζ₂; rw [hφ20, zero_pow two_ne_zero] at this
    exact hH_ne ζ₂ hζ₂ this.symm
  have hφ_add1_ne : ∀ ζ ∈ ball (0 : ℂ) 1, φ ζ + 1 ≠ 0 := fun ζ hζ => by
    simpa [hφ0] using hφ_sum_ne ζ hζ 0 (mem_ball_self zero_lt_one)
  set ψ : ℂ → ℂ := fun ζ => (φ ζ - 1) / (φ ζ + 1)
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) := fun ζ hζ => by
    have hφd := hφ_diff.differentiableAt (isOpen_ball.mem_nhds hζ)
    exact ((hφd.sub_const 1).div (hφd.add_const 1) (hφ_add1_ne ζ hζ)).differentiableWithinAt
  have hψ0 : ψ 0 = 0 := by simp [ψ, hφ0]
  have hψ_inj : InjOn ψ (ball 0 1) := by
    intro ζ₁ hζ₁ ζ₂ hζ₂ heq
    have h1 := hφ_add1_ne ζ₁ hζ₁
    have h2 := hφ_add1_ne ζ₂ hζ₂
    have hcr := (div_eq_div_iff h1 h2).mp heq
    have hφeq : φ ζ₁ = φ ζ₂ := by linear_combination hcr / 2
    exact hH_inj hζ₁ hζ₂ (by rw [← hφ_sq ζ₁ hζ₁, ← hφ_sq ζ₂ hζ₂, hφeq])
  have hψ_BE : ∀ ζ₁ ∈ ball (0 : ℂ) 1, ∀ ζ₂ ∈ ball (0 : ℂ) 1, ψ ζ₁ * ψ ζ₂ ≠ 1 := by
    intro ζ₁ hζ₁ ζ₂ hζ₂ h1
    have hd1 := hφ_add1_ne ζ₁ hζ₁
    have hd2 := hφ_add1_ne ζ₂ hζ₂
    simp only [ψ] at h1
    rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hd1 hd2)] at h1
    exact hφ_sum_ne ζ₁ hζ₁ ζ₂ hζ₂ (by linear_combination -h1 / 2)
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) := fun ζ hζ => by
    have htζ : (tConst : ℂ) * ζ ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hζ ⊢; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]; nlinarith
    exact (((hF.1.differentiableAt (isOpen_ball.mem_nhds htζ)).comp ζ
      (differentiableAt_id.const_mul (tConst : ℂ))).div_const (tConst : ℂ)).differentiableWithinAt
  have hg_tc : ∀ k : ℕ, taylorCoeff g k = (tConst : ℂ) ^ k * taylorCoeff F k / (tConst : ℂ) := by
    intro k
    have heq : g = fun ζ => (tConst : ℂ)⁻¹ * F ((tConst : ℂ) * ζ) := by ext ζ; simp [g]; ring
    rw [heq, taylorCoeff_const_mul, taylorCoeff_comp_scale hF.1 (by rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]; exact ht_lt1.le) k]
    ring
  have hg0 : g 0 = 0 := by simp [g, hF.2.2.1]
  have hg'0 : deriv g 0 = 1 := by
    rw [← taylorCoeff_one, hg_tc 1, taylorCoeff_one, hF.2.2.2.1]; field_simp [ht_ne]
  have hH'0 : deriv H 0 = D := by
    have hq1_0 : q1_fn (u 0) = 1 := by simp [q1_fn, u, hF.2.2.1]
    have hq2_0 : q2_fn (u 0) = 1 := by simp [q2_fn, u, hF.2.2.1]
    have hgd0 : HasDerivAt g 1 0 := hg'0 ▸ (hg_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    have hdq1 : HasDerivAt (fun ζ => q1_fn (u ζ)) (-α₁) 0 := by
      have heq : (fun ζ => q1_fn (u ζ)) = fun ζ => 1 - α₁ * g ζ + γ₁ * g ζ ^ 2 := funext hq1_eq_g
      rw [heq]
      have h1 := ((hasDerivAt_const 0 (1 : ℂ)).fun_sub (hgd0.const_mul α₁)).fun_add ((hgd0.fun_pow 2).const_mul γ₁)
      simpa [hg0] using h1
    have hdq2 : HasDerivAt (fun ζ => q2_fn (u ζ)) (-α₂) 0 := by
      have heq : (fun ζ => q2_fn (u ζ)) = fun ζ => 1 - α₂ * g ζ + γ₂ * g ζ ^ 2 := funext hq2_eq_g
      rw [heq]
      have h1 := ((hasDerivAt_const 0 (1 : ℂ)).fun_sub (hgd0.const_mul α₂)).fun_add ((hgd0.fun_pow 2).const_mul γ₂)
      simpa [hg0] using h1
    have hdH := hdq2.fun_div hdq1 (by rw [hq1_0]; exact one_ne_zero)
    have : deriv H 0 = (-α₂ * 1 - 1 * (-α₁)) / 1 ^ 2 := by
      simpa [H, hq1_0, hq2_0] using hdH.deriv
    rw [this]; simp [D]; ring
  have hφ'0 : deriv φ 0 = D / 2 := by
    have hφd := (hφ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    have hsqd : HasDerivAt (fun ζ => φ ζ ^ 2) (2 * φ 0 * deriv φ 0) 0 := by
      simpa [pow_one] using hφd.fun_pow 2
    have hev : (fun ζ => φ ζ ^ 2) =ᶠ[𝓝 (0 : ℂ)] H := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with ζ hζ; exact hφ_sq ζ hζ
    have : deriv H 0 = 2 * φ 0 * deriv φ 0 := by rw [← hev.deriv_eq, hsqd.deriv]
    rw [hH'0, hφ0] at this; linear_combination -this / 2
  have hψ'0 : deriv ψ 0 = D / 4 := by
    have hφd := (hφ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    have hdψ := (hφd.sub_const 1).fun_div (hφd.add_const 1) (by rw [hφ0]; norm_num)
    have : deriv ψ 0 = (deriv φ 0 * (φ 0 + 1) - (φ 0 - 1) * deriv φ 0) / (φ 0 + 1) ^ 2 := hdψ.deriv
    rw [this, hφ0, hφ'0]; ring
  set dg : ℂ → ℂ := dslope g 0
  have hdg_diff : DifferentiableOn ℂ dg (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hg_diff
  have hdg_mul : ∀ ζ : ℂ, ζ * dg ζ = g ζ := fun ζ => by
    have := sub_smul_dslope g 0 ζ; rw [hg0, sub_zero] at this; simpa [dg, smul_eq_mul] using this
  have hdg0 : dg 0 = 1 := by simp [dg, dslope_same, hg'0]
  have hdg_ne : ∀ ζ ∈ ball (0 : ℂ) 1, dg ζ ≠ 0 := by
    intro ζ hζ h0
    by_cases hζ0 : ζ = 0
    · rw [hζ0, hdg0] at h0; exact one_ne_zero h0
    · have : g ζ = 0 := by rw [← hdg_mul ζ, h0, mul_zero]
      have : u ζ = 0 := by simp [u, g, div_eq_zero_iff] at this ⊢; exact Or.inl (this.resolve_right ht_pos.ne')
      exact hζ0 (hu_inj hζ (mem_ball_self zero_lt_one) (by simp [this, u, hF.2.2.1]))
  have hq2_sub_q1 : ∀ ζ : ℂ, q2_fn (u ζ) - q1_fn (u ζ) = D * g ζ * (1 - r_be * g ζ) := fun ζ => by
    rw [hq1_eq_g ζ, hq2_eq_g ζ]
    have hD_rbe : D * r_be = gm := mul_div_cancel₀ gm hDne
    simp only [D, gm] at hD_rbe ⊢
    linear_combination g ζ ^ 2 * hD_rbe
  have h1rg_ne : ∀ ζ ∈ ball (0 : ℂ) 1, 1 - r_be * g ζ ≠ 0 := by
    intro ζ hζ h0
    by_cases hζ0 : ζ = 0
    · rw [hζ0, hg0, mul_zero, sub_zero] at h0; exact one_ne_zero h0
    · have hsub0 : q2_fn (u ζ) - q1_fn (u ζ) = 0 := by rw [hq2_sub_q1 ζ, h0, mul_zero]
      have hH1 : H ζ = 1 := (div_eq_one_iff_eq (hq1_ne ζ hζ)).mpr (sub_eq_zero.mp hsub0)
      exact hζ0 (hH_inj hζ (mem_ball_self zero_lt_one) (hH1.trans hH0.symm))
  set L : ℂ → ℂ := fun ζ => (φ ζ * q1_fn (u ζ)) / (dg ζ * (1 - r_be * g ζ))
  have hL_diff : DifferentiableOn ℂ L (ball 0 1) := fun ζ hζ => by
    have hq1d : DifferentiableAt ℂ (fun ξ => q1_fn (u ξ)) ζ := by
      have heq : (fun ξ => q1_fn (u ξ)) = fun ξ => 1 - α₁ * g ξ + γ₁ * g ξ ^ 2 := funext hq1_eq_g
      rw [heq]
      have hgd := hg_diff.differentiableAt (isOpen_ball.mem_nhds hζ)
      exact ((differentiableAt_const 1).sub ((differentiableAt_const α₁).mul hgd)).add
        ((differentiableAt_const γ₁).mul (hgd.pow 2))
    have hnum := (hφ_diff.differentiableAt (isOpen_ball.mem_nhds hζ)).mul hq1d
    have hden := (hdg_diff.differentiableAt (isOpen_ball.mem_nhds hζ)).mul
      ((differentiableAt_const 1).sub ((differentiableAt_const r_be).mul (hg_diff.differentiableAt (isOpen_ball.mem_nhds hζ))))
    exact (hnum.div hden (mul_ne_zero (hdg_ne ζ hζ) (h1rg_ne ζ hζ))).differentiableWithinAt
  have hL0 : L 0 = 1 := by simp [L, hφ0, q1_fn, u, hF.2.2.1, hdg0, hg0]
  set h_be : ℂ → ℂ := dslope L 0
  have hh_be_diff : DifferentiableOn ℂ h_be (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hL_diff
  have hL_eq : ∀ ζ : ℂ, L ζ = 1 + ζ * h_be ζ := fun ζ => by
    have := sub_smul_dslope L 0 ζ; rw [hL0] at this
    simpa [h_be, smul_eq_mul] using eq_add_of_sub_eq' this.symm
  have hQ_eq : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0},
      deriv ψ 0 / ψ ζ - deriv ψ 0 * ψ ζ = ζ ^ (-(1 : ℤ)) + h_be ζ := by
    intro ζ hζ
    have hζ1 : ζ ∈ ball (0 : ℂ) 1 := hζ.1
    have hζ0 : ζ ≠ 0 := hζ.2
    have hφ1_ne : φ ζ - 1 ≠ 0 := by
      intro h0
      have hφ1 : φ ζ = 1 := sub_eq_zero.mp h0
      have hH1 : H ζ = 1 := by rw [← hφ_sq ζ hζ1, hφ1, one_pow]
      exact hζ0 (hH_inj hζ1 (mem_ball_self zero_lt_one) (hH1.trans hH0.symm))
    have hφp1_ne : φ ζ + 1 ≠ 0 := hφ_add1_ne ζ hζ1
    have hψ_ne : ψ ζ ≠ 0 := div_ne_zero hφ1_ne hφp1_ne
    have hHsub : H ζ - 1 = (D * g ζ * (1 - r_be * g ζ)) / q1_fn (u ζ) := by
      simp only [H]
      rw [div_sub_one (hq1_ne ζ hζ1), hq2_sub_q1 ζ]
    have hlhs : deriv ψ 0 / ψ ζ - deriv ψ 0 * ψ ζ = L ζ / ζ := by
      rw [hψ'0]
      have h1 : (D / 4) / ψ ζ - (D / 4) * ψ ζ = D * φ ζ / (H ζ - 1) := by
        simp only [ψ]
        have hH_eq : H ζ - 1 = (φ ζ - 1) * (φ ζ + 1) := by rw [← hφ_sq ζ hζ1]; ring
        rw [hH_eq]
        field_simp [hφ1_ne, hφp1_ne]; ring
      rw [h1, hHsub]
      simp only [L]
      have hgm := hdg_mul ζ
      have h1rg := h1rg_ne ζ hζ1
      have hDne' : D ≠ 0 := hDne
      rw [← hgm] at h1rg ⊢
      field_simp [hDne', hζ0, hdg_ne ζ hζ1, h1rg, hq1_ne ζ hζ1]
    rw [hlhs, hL_eq ζ, zpow_neg_one]
    field_simp [hζ0]
  have hbe_area := bieberbach_eilenberg_area_theorem hψ_diff hψ_inj hψ0 hψ_BE hh_be_diff hQ_eq 2
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc2] at hbe_area
  simp only [Finset.sum_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
    Finset.sum_singleton, Nat.cast_one, Nat.cast_ofNat, one_mul] at hbe_area
  set M_fn : ℂ → ℂ := fun ζ => L ζ * (dg ζ * (1 - r_be * g ζ))
  have hM_diff : DifferentiableOn ℂ M_fn (ball 0 1) :=
    hL_diff.mul (hdg_diff.mul ((differentiableOn_const 1).sub ((differentiableOn_const r_be).mul hg_diff)))
  have hM_sq : ∀ ζ ∈ ball (0 : ℂ) 1, M_fn ζ * M_fn ζ = q1_fn (u ζ) * q2_fn (u ζ) := by
    intro ζ hζ
    have hM_val : M_fn ζ = φ ζ * q1_fn (u ζ) := by
      simp only [M_fn, L]; field_simp [hdg_ne ζ hζ, h1rg_ne ζ hζ]
    rw [hM_val]
    have h1 : (φ ζ * q1_fn (u ζ)) * (φ ζ * q1_fn (u ζ)) = H ζ * q1_fn (u ζ) ^ 2 := by
      rw [← hφ_sq ζ hζ]; ring
    rw [h1]; simp only [H]; field_simp [hq1_ne ζ hζ]
  have hdg_tc : ∀ k : ℕ, taylorCoeff dg k = taylorCoeff g (k + 1) := fun k => by
    rw [← taylorCoeff_id_mul hdg_diff k]; exact taylorCoeff_congr_ball (fun ζ _ => hdg_mul ζ) (k + 1)
  have hdg_0 : taylorCoeff dg 0 = 1 := by rw [taylorCoeff_zero, hdg0]
  have hdg_1 : taylorCoeff dg 1 = 0 := by
    rw [hdg_tc 1, hg_tc 2, univalentBloch_taylorCoeff_two_zero hF]; simp
  have hdg_2 : taylorCoeff dg 2 = -((tConst ^ 2 * s : ℝ) : ℂ) := by
    rw [hdg_tc 2, hg_tc 3, ha3]; push_cast; field_simp [ht_ne]
  have hdg_3 : taylorCoeff dg 3 = ((tConst ^ 3 : ℝ) : ℂ) * taylorCoeff F 4 := by
    rw [hdg_tc 3, hg_tc 4]; push_cast; field_simp [ht_ne]
  have hg_0 : taylorCoeff g 0 = 0 := by rw [taylorCoeff_zero, hg0]
  have hg_1 : taylorCoeff g 1 = 1 := by rw [taylorCoeff_one, hg'0]
  have hg_2 : taylorCoeff g 2 = 0 := by rw [← hdg_tc 1, hdg_1]
  have hg_3 : taylorCoeff g 3 = -((tConst ^ 2 * s : ℝ) : ℂ) := by rw [← hdg_tc 2, hdg_2]
  set q1g : ℂ → ℂ := fun ζ => 1 - α₁ * g ζ + γ₁ * (g ζ * g ζ)
  set q2g : ℂ → ℂ := fun ζ => 1 - α₂ * g ζ + γ₂ * (g ζ * g ζ)
  have hq1g_diff : DifferentiableOn ℂ q1g (ball 0 1) :=
    ((differentiableOn_const 1).sub ((differentiableOn_const α₁).mul hg_diff)).add
      ((differentiableOn_const γ₁).mul (hg_diff.mul hg_diff))
  have hq2g_diff : DifferentiableOn ℂ q2g (ball 0 1) :=
    ((differentiableOn_const 1).sub ((differentiableOn_const α₂).mul hg_diff)).add
      ((differentiableOn_const γ₂).mul (hg_diff.mul hg_diff))
  have hgg_tc : ∀ k : ℕ, taylorCoeff (fun ζ => g ζ * g ζ) k =
      ∑ i ∈ Finset.range (k + 1), taylorCoeff g i * taylorCoeff g (k - i) :=
    fun k => taylorCoeff_mul hg_diff hg_diff k
  have hgg0 : taylorCoeff (fun ζ => g ζ * g ζ) 0 = 0 := by simp [hgg_tc 0, hg_0]
  have hgg1 : taylorCoeff (fun ζ => g ζ * g ζ) 1 = 0 := by simp [hgg_tc 1, Finset.sum_range_succ, hg_0]
  have hgg2 : taylorCoeff (fun ζ => g ζ * g ζ) 2 = 1 := by simp [hgg_tc 2, Finset.sum_range_succ, hg_0, hg_1]
  have hgg3 : taylorCoeff (fun ζ => g ζ * g ζ) 3 = 0 := by simp [hgg_tc 3, Finset.sum_range_succ, hg_0, hg_1, hg_2]
  have hq1g_tc : ∀ k : ℕ, taylorCoeff q1g k =
      (if k = 0 then (1 : ℂ) else 0) + (-α₁) * taylorCoeff g k + γ₁ * taylorCoeff (fun ζ => g ζ * g ζ) k := by
    intro k
    have heq : ∀ ζ ∈ ball (0 : ℂ) 1, q1g ζ = ((1 : ℂ) + (-α₁) * g ζ) + γ₁ * (g ζ * g ζ) := fun ζ _ => by simp [q1g]; ring
    rw [taylorCoeff_congr_ball heq k,
      taylorCoeff_add
        (f := fun z => (1 : ℂ) + (-α₁) * g z)
        (g := fun z => γ₁ * (g z * g z))
        ((differentiableOn_const 1).fun_add ((differentiableOn_const _).fun_mul hg_diff))
        ((differentiableOn_const _).fun_mul (hg_diff.fun_mul hg_diff)) k,
      taylorCoeff_add
        (f := fun _ => (1 : ℂ))
        (g := fun z => (-α₁) * g z)
        (differentiableOn_const 1) ((differentiableOn_const _).fun_mul hg_diff) k,
      taylorCoeff_const, taylorCoeff_const_mul, taylorCoeff_const_mul]
  have hq2g_tc : ∀ k : ℕ, taylorCoeff q2g k =
      (if k = 0 then (1 : ℂ) else 0) + (-α₂) * taylorCoeff g k + γ₂ * taylorCoeff (fun ζ => g ζ * g ζ) k := by
    intro k
    have heq : ∀ ζ ∈ ball (0 : ℂ) 1, q2g ζ = ((1 : ℂ) + (-α₂) * g ζ) + γ₂ * (g ζ * g ζ) := fun ζ _ => by simp [q2g]; ring
    rw [taylorCoeff_congr_ball heq k,
      taylorCoeff_add
        (f := fun z => (1 : ℂ) + (-α₂) * g z)
        (g := fun z => γ₂ * (g z * g z))
        ((differentiableOn_const 1).fun_add ((differentiableOn_const _).fun_mul hg_diff))
        ((differentiableOn_const _).fun_mul (hg_diff.fun_mul hg_diff)) k,
      taylorCoeff_add
        (f := fun _ => (1 : ℂ))
        (g := fun z => (-α₂) * g z)
        (differentiableOn_const 1) ((differentiableOn_const _).fun_mul hg_diff) k,
      taylorCoeff_const, taylorCoeff_const_mul, taylorCoeff_const_mul]
  have hMsq_tc : ∀ k : ℕ,
      ∑ i ∈ Finset.range (k + 1), taylorCoeff M_fn i * taylorCoeff M_fn (k - i) =
      ∑ i ∈ Finset.range (k + 1), taylorCoeff q1g i * taylorCoeff q2g (k - i) := fun k => by
    rw [← taylorCoeff_mul hM_diff hM_diff k, ← taylorCoeff_mul hq1g_diff hq2g_diff k]
    exact taylorCoeff_congr_ball (fun ζ hζ => by
      rw [hM_sq ζ hζ, hq1_eq_g ζ, hq2_eq_g ζ]; simp only [q1g, q2g, sq]) k
  have hM0 : taylorCoeff M_fn 0 = 1 := by simp [taylorCoeff_zero, M_fn, hL0, hdg0, hg0]
  have hM1 : taylorCoeff M_fn 1 = -S / 2 := by
    have h := hMsq_tc 1
    simp [Finset.sum_range_succ, hM0, hq1g_tc, hq2g_tc, hg_0, hg_1, hgg0, hgg1] at h
    simp only [S]; linear_combination h / 2
  have hM2 : taylorCoeff M_fn 2 = gp / 2 - D ^ 2 / 8 := by
    have h := hMsq_tc 2
    simp [Finset.sum_range_succ, hM0, hM1, hq1g_tc, hq2g_tc, hg_0, hg_1, hg_2, hgg0, hgg1, hgg2] at h
    simp only [gp, D, S] at h ⊢; linear_combination h / 2
  have hM3 : taylorCoeff M_fn 3 = (S / 2) * ((tConst ^ 2 * s : ℝ) : ℂ) + (S / 2) * (gp / 2 - D ^ 2 / 8) -
      (α₁ * γ₂ + α₂ * γ₁) / 2 := by
    have h := hMsq_tc 3
    simp [Finset.sum_range_succ, hM0, hM1, hM2, hq1g_tc, hq2g_tc, hg_0, hg_1, hg_2, hg_3, hgg0, hgg1, hgg2, hgg3] at h
    simp only [S, gp, D] at h ⊢; push_cast at h ⊢; linear_combination h / 2
  set B_fn : ℂ → ℂ := fun ζ => dg ζ * (1 - r_be * g ζ)
  have hB_diff : DifferentiableOn ℂ B_fn (ball 0 1) :=
    hdg_diff.mul ((differentiableOn_const 1).sub ((differentiableOn_const r_be).mul hg_diff))
  have h1rg_tc : ∀ k : ℕ, taylorCoeff (fun ζ => 1 - r_be * g ζ) k =
      (if k = 0 then (1 : ℂ) else 0) + (-r_be) * taylorCoeff g k := by
    intro k
    have heq : ∀ ζ ∈ ball (0 : ℂ) 1, 1 - r_be * g ζ = 1 + (-r_be) * g ζ := fun ζ _ => by ring
    rw [taylorCoeff_congr_ball heq k,
      taylorCoeff_add (f := fun _ => (1 : ℂ)) (g := fun z => (-r_be) * g z)
        (differentiableOn_const 1) ((differentiableOn_const _).fun_mul hg_diff) k,
      taylorCoeff_const, taylorCoeff_const_mul]
  have hB_tc : ∀ k : ℕ, taylorCoeff B_fn k =
      ∑ i ∈ Finset.range (k + 1), taylorCoeff dg i * taylorCoeff (fun ζ => 1 - r_be * g ζ) (k - i) :=
    fun k => taylorCoeff_mul hdg_diff ((differentiableOn_const 1).sub ((differentiableOn_const r_be).mul hg_diff)) k
  have hB0 : taylorCoeff B_fn 0 = 1 := by simp [hB_tc 0, hdg_0, h1rg_tc, hg_0]
  have hB1 : taylorCoeff B_fn 1 = -r_be := by
    simp [hB_tc 1, Finset.sum_range_succ, hdg_0, hdg_1, h1rg_tc, hg_0, hg_1]
  have hB2 : taylorCoeff B_fn 2 = -((tConst ^ 2 * s : ℝ) : ℂ) := by
    simp [hB_tc 2, Finset.sum_range_succ, hdg_0, hdg_1, hdg_2, h1rg_tc, hg_0, hg_1, hg_2]
  have hB3 : taylorCoeff B_fn 3 = ((tConst ^ 3 : ℝ) : ℂ) * taylorCoeff F 4 + 2 * r_be * ((tConst ^ 2 * s : ℝ) : ℂ) := by
    simp [hB_tc 3, Finset.sum_range_succ, hdg_0, hdg_1, hdg_2, hdg_3, h1rg_tc, hg_0, hg_1, hg_2, hg_3]; ring
  have hLB_tc : ∀ k : ℕ, taylorCoeff M_fn k =
      ∑ i ∈ Finset.range (k + 1), taylorCoeff L i * taylorCoeff B_fn (k - i) :=
    fun k => taylorCoeff_mul hL_diff hB_diff k
  have hL_0 : taylorCoeff L 0 = 1 := by rw [taylorCoeff_zero, hL0]
  have hL_1 : taylorCoeff L 1 = -Q1 := by
    have h := hLB_tc 1
    simp [Finset.sum_range_succ, hM1, hL_0, hB0, hB1] at h
    simp only [Q1]; linear_combination -h
  have hL_2 : taylorCoeff L 2 = gm11 := by
    have h := hLB_tc 2
    simp [Finset.sum_range_succ, hM2, hL_0, hL_1, hB0, hB1, hB2] at h
    simp only [gm11, E]; push_cast at h ⊢; linear_combination -h
  have hL_3 : taylorCoeff L 3 = gm21 := by
    have h := hLB_tc 3
    simp [Finset.sum_range_succ, hM3, hL_0, hL_1, hL_2, hB0, hB1, hB2, hB3] at h
    have hrel_ag : α₁ * γ₂ + α₂ * γ₁ = (S * gp - D * gm) / 2 := by simp only [S, gp, D, gm]; ring
    have hD_rbe : D * r_be = gm := mul_div_cancel₀ gm hDne
    rw [hrel_ag, ← hD_rbe] at h
    simp only [gm21, gm11, E, Q1] at h ⊢
    push_cast at h ⊢
    linear_combination -h
  have hh_be_tc : ∀ n : ℕ, taylorCoeff h_be n = taylorCoeff L (n + 1) := by
    intro n
    have heq := taylorCoeff_congr_ball (fun ζ _ => hL_eq ζ) (n + 1)
    rw [taylorCoeff_add (f := fun _ => (1 : ℂ)) (g := fun z => z * h_be z)
        (differentiableOn_const 1) (differentiableOn_id.fun_mul hh_be_diff) (n + 1),
      taylorCoeff_const, taylorCoeff_id_mul hh_be_diff n] at heq
    simpa using heq.symm
  rw [hh_be_tc 1, hh_be_tc 2, hL_2, hL_3] at hbe_area
  exact hbe_area

end C57c
