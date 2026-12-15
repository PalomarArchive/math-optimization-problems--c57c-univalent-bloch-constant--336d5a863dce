module

public import UnivalentBloch.IntervalSound


@[expose] public section

namespace C57c

open Complex Metric Set Real


noncomputable def evalBEReal (s u v e1x e1y p1 e2x e2y p2 : ℝ) : ℝ :=
  let A1 : ℝ := tConst / p1 + (qConst / tConst) * p1
  let A2 : ℝ := tConst / p2 + (qConst / tConst) * p2
  let α₁ : ℂ := ⟨A1 * e1x, -(A1 * e1y)⟩
  let α₂ : ℂ := ⟨A2 * e2x, -(A2 * e2y)⟩
  let γ₁ : ℂ := ⟨qConst * (e1x ^ 2 - e1y ^ 2), qConst * (-2 * (e1x * e1y))⟩
  let γ₂ : ℂ := ⟨qConst * (e2x ^ 2 - e2y ^ 2), qConst * (-2 * (e2x * e2y))⟩
  let D : ℂ := α₁ - α₂
  let S : ℂ := α₁ + α₂
  let gp : ℂ := γ₁ + γ₂
  let gm : ℂ := γ₁ - γ₂
  let r_be : ℂ := gm / D
  let Q1 : ℂ := S / 2 - r_be
  let E : ℂ := gp / 2 - r_be * Q1
  let gm11 : ℂ := ((tConst ^ 2 * s : ℝ) : ℂ) - D ^ 2 / 8 + E
  let gm21 : ℂ := -((tConst ^ 3 : ℝ) : ℂ) * (⟨u, v⟩ : ℂ) - (D ^ 2 / 8) * Q1 + r_be * E
  ‖gm11‖ ^ 2 + 2 * ‖gm21‖ ^ 2 - 1

theorem univalentBloch_BE_evalBEReal_le_zero {F : ℂ → ℂ} (hF : InUnivalentBlochClass F)
    {s : ℝ} (ha3 : taylorCoeff F 3 = -(s : ℂ))
    {ρ₁ ρ₂ : ℝ} (hρ₁0 : 0 < ρ₁) (hρ₁M : ρ₁ < MConst) (hρ₂0 : 0 < ρ₂) (hρ₂M : ρ₂ < MConst)
    {e₁ e₂ : ℂ} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (hneq : (ρ₁ : ℂ) * e₁ ≠ (ρ₂ : ℂ) * e₂)
    (homit₁ : ((ρ₁ : ℂ) * e₁) ∉ F '' ball 0 1)
    (homit₂ : ((ρ₂ : ℂ) * e₂) ∉ F '' ball 0 1)
    (hDne : (⟨(tConst / ρ₁ + (qConst / tConst) * ρ₁) * e₁.re,
              -((tConst / ρ₁ + (qConst / tConst) * ρ₁) * e₁.im)⟩ : ℂ) -
            (⟨(tConst / ρ₂ + (qConst / tConst) * ρ₂) * e₂.re,
              -((tConst / ρ₂ + (qConst / tConst) * ρ₂) * e₂.im)⟩ : ℂ) ≠ 0) :
    evalBEReal s (taylorCoeff F 4).re (taylorCoeff F 4).im e₁.re e₁.im ρ₁ e₂.re e₂.im ρ₂ ≤ 0 := by
  have hα1 : ((tConst / ρ₁ + (qConst / tConst) * ρ₁ : ℝ) : ℂ) * starRingEnd ℂ e₁ =
      ⟨(tConst / ρ₁ + (qConst / tConst) * ρ₁) * e₁.re,
       -((tConst / ρ₁ + (qConst / tConst) * ρ₁) * e₁.im)⟩ := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hα2 : ((tConst / ρ₂ + (qConst / tConst) * ρ₂ : ℝ) : ℂ) * starRingEnd ℂ e₂ =
      ⟨(tConst / ρ₂ + (qConst / tConst) * ρ₂) * e₂.re,
       -((tConst / ρ₂ + (qConst / tConst) * ρ₂) * e₂.im)⟩ := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hγ1 : (qConst : ℂ) * (starRingEnd ℂ e₁) ^ 2 =
      ⟨qConst * (e₁.re ^ 2 - e₁.im ^ 2), qConst * (-2 * (e₁.re * e₁.im))⟩ := by
    apply Complex.ext
    · simp [sq, Complex.mul_re, Complex.mul_im]
    · simp [sq, Complex.mul_re, Complex.mul_im]; ring
  have hγ2 : (qConst : ℂ) * (starRingEnd ℂ e₂) ^ 2 =
      ⟨qConst * (e₂.re ^ 2 - e₂.im ^ 2), qConst * (-2 * (e₂.re * e₂.im))⟩ := by
    apply Complex.ext
    · simp [sq, Complex.mul_re, Complex.mul_im]
    · simp [sq, Complex.mul_re, Complex.mul_im]; ring
  have hDne' : ((tConst / ρ₁ + (qConst / tConst) * ρ₁ : ℝ) : ℂ) * starRingEnd ℂ e₁ -
      ((tConst / ρ₂ + (qConst / tConst) * ρ₂ : ℝ) : ℂ) * starRingEnd ℂ e₂ ≠ 0 := by
    rwa [hα1, hα2]
  have hbe := univalentBloch_BE_le_one hF ha3 hρ₁0 hρ₁M hρ₂0 hρ₂M he₁ he₂ hneq homit₁ homit₂ hDne'
  have ha4 : (⟨(taylorCoeff F 4).re, (taylorCoeff F 4).im⟩ : ℂ) = taylorCoeff F 4 := Complex.eta _
  unfold evalBEReal
  dsimp only at hbe ⊢
  rw [← hα1, ← hα2, ← hγ1, ← hγ2, ha4]
  linarith

lemma evalBEVal_sound {s u v e1x e1y p1 e2x e2y p2 : ℝ}
    {sI uI vI e1xI e1yI p1I e2xI e2yI p2I : Iv}
    (hs : inIv s sI) (hu : inIv u uI) (hv : inIv v vI)
    (he1x : inIv e1x e1xI) (he1y : inIv e1y e1yI) (hp1 : inIv p1 p1I)
    (he2x : inIv e2x e2xI) (he2y : inIv e2y e2yI) (hp2 : inIv p2 p2I)
    (hok : (evalBEVal sI uI vI e1xI e1yI p1I e2xI e2yI p2I).2 = true) :
    inIv (evalBEReal s u v e1x e1y p1 e2x e2y p2)
      (evalBEVal sI uI vI e1xI e1yI p1I e2xI e2yI p2I).1 := by
  suffices h : ∀ res, res = evalBEVal sI uI vI e1xI e1yI p1I e2xI e2yI p2I →
      res.2 = true → inIv (evalBEReal s u v e1x e1y p1 e2x e2y p2) res.1 from
    h _ rfl hok
  intro res hres hok
  unfold evalBEVal at hres
  cases hp0 : (intBle p1I.1 0 || intBle p2I.1 0)
  · rw [hp0] at hres; dsimp only at hres
    simp only [intBle_eq, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at hp0
    obtain ⟨hp1_pos, hp2_pos⟩ := hp0
    set A1I := ivAdd (ivMulPos (ivInv p1I) T_IV) (ivMulPos p1I QT_IV)
    set A2I := ivAdd (ivMulPos (ivInv p2I) T_IV) (ivMulPos p2I QT_IV)
    set al1I : CIv := (ivMul A1I e1xI, ivNeg (ivMul A1I e1yI))
    set al2I : CIv := (ivMul A2I e2xI, ivNeg (ivMul A2I e2yI))
    set ga1I : CIv := (ivMulPos (ivSub (ivSq e1xI) (ivSq e1yI)) Q_IV,
      ivMulPos (ivNeg (ivScaleNat (ivMul e1xI e1yI) 2)) Q_IV)
    set ga2I : CIv := (ivMulPos (ivSub (ivSq e2xI) (ivSq e2yI)) Q_IV,
      ivMulPos (ivNeg (ivScaleNat (ivMul e2xI e2yI) 2)) Q_IV)
    set DI := cSub al1I al2I; set SI := cAdd al1I al2I
    set gpI := cAdd ga1I ga2I; set gmI := cSub ga1I ga2I
    set denI := ivAdd (ivSq DI.1) (ivSq DI.2)
    cases hden0 : intBle denI.1 0
    · rw [hden0] at hres; dsimp only at hres
      simp only [intBle_eq, decide_eq_false_iff_not, not_le] at hden0
      set rhoI := cScalePos (cMulConj gmI DI) (ivInv denI)
      set Q1I := cSub (cDiv2 SI) rhoI
      set EI := cSub (cDiv2 gpI) (cMul rhoI Q1I)
      set D2_8I := cDiv8 (cSq DI)
      set gm11I : CIv := (ivAdd (ivSub (ivMulPos sI T2_IV) D2_8I.1) EI.1, ivAdd (ivNeg D2_8I.2) EI.2)
      set tdqI := cMul D2_8I Q1I; set treI := cMul rhoI EI
      set gm21I : CIv := (ivAdd (ivSub (ivNeg (ivMulPos uI T3_IV)) tdqI.1) treI.1,
        ivAdd (ivSub (ivNeg (ivMulPos vI T3_IV)) tdqI.2) treI.2)
      set n1I := ivAdd (ivSq gm11I.1) (ivSq gm11I.2)
      set n2I := ivAdd (ivSq gm21I.1) (ivSq gm21I.2)
      rw [hres]; dsimp only
      unfold evalBEReal
      extract_lets A1R A2R al1R al2R ga1R ga2R Dc Sc gpc gmc rbeR Q1R ER gm11c gm21c
      have hA1 : inIv A1R A1I := by
        have h1 := inIv_mulPos (inIv_inv hp1 hp1_pos) tConst_in_T_IV (by decide)
        have h2 := inIv_mulPos hp1 qtConst_in_QT_IV (by decide)
        convert inIv_add h1 h2 using 1; dsimp only [A1R]; rw [div_eq_mul_inv]; ring
      have hA2 : inIv A2R A2I := by
        have h1 := inIv_mulPos (inIv_inv hp2 hp2_pos) tConst_in_T_IV (by decide)
        have h2 := inIv_mulPos hp2 qtConst_in_QT_IV (by decide)
        convert inIv_add h1 h2 using 1; dsimp only [A2R]; rw [div_eq_mul_inv]; ring
      have hal1 : inCIv al1R al1I := ⟨inIv_mul hA1 he1x, inIv_neg (inIv_mul hA1 he1y)⟩
      have hal2 : inCIv al2R al2I := ⟨inIv_mul hA2 he2x, inIv_neg (inIv_mul hA2 he2y)⟩
      have hga1 : inCIv ga1R ga1I := by
        refine ⟨?_, ?_⟩
        · convert inIv_mulPos (inIv_sub (inIv_sq he1x) (inIv_sq he1y)) qConst_in_Q_IV (by decide) using 1
          dsimp only [ga1R]; ring
        · have h := inIv_mulPos (inIv_neg (inIv_scaleNat (inIv_mul he1x he1y) 2)) qConst_in_Q_IV (by decide)
          push_cast at h; convert h using 1; dsimp only [ga1R]; ring
      have hga2 : inCIv ga2R ga2I := by
        refine ⟨?_, ?_⟩
        · convert inIv_mulPos (inIv_sub (inIv_sq he2x) (inIv_sq he2y)) qConst_in_Q_IV (by decide) using 1
          dsimp only [ga2R]; ring
        · have h := inIv_mulPos (inIv_neg (inIv_scaleNat (inIv_mul he2x he2y) 2)) qConst_in_Q_IV (by decide)
          push_cast at h; convert h using 1; dsimp only [ga2R]; ring
      have hD : inCIv Dc DI := inCIv_sub hal1 hal2
      have hS : inCIv Sc SI := inCIv_add hal1 hal2
      have hgp : inCIv gpc gpI := inCIv_add hga1 hga2
      have hgm : inCIv gmc gmI := inCIv_sub hga1 hga2
      have hden : inIv (Dc.re ^ 2 + Dc.im ^ 2) denI := inIv_add (inIv_sq hD.1) (inIv_sq hD.2)
      have hinv := inIv_inv hden hden0
      have hinv_nn : 0 ≤ (ivInv denI).1 := by
        unfold ivInv
        cases h1 : denI.1 with
        | negSucc _ => omega
        | ofNat al =>
          cases h2 : denI.2 with
          | negSucc _ => dsimp only; omega
          | ofNat ah =>
            dsimp only
            have hble : Nat.ble 1 al = true :=
              Nat.ble_eq_true_of_le (by rw [h1] at hden0; simp only [Int.ofNat_eq_natCast] at hden0; omega)
            rw [hble]; exact Int.natCast_nonneg _
      have hDc_norm : Dc.re ^ 2 + Dc.im ^ 2 = Complex.normSq Dc := by
        rw [Complex.normSq_apply]; ring
      have hrho_eq : rbeR = (((Dc.re ^ 2 + Dc.im ^ 2)⁻¹ : ℝ) : ℂ) * (gmc * starRingEnd ℂ Dc) := by
        dsimp only [rbeR]; rw [hDc_norm, div_eq_mul_inv, Complex.inv_def]; ring
      have hrho : inCIv rbeR rhoI := by
        rw [hrho_eq]
        exact inCIv_scalePos (inCIv_mulConj hgm hD) hinv hinv_nn
      have hQ1 : inCIv Q1R Q1I := inCIv_sub (inCIv_div2 hS) hrho
      have hE : inCIv ER EI := inCIv_sub (inCIv_div2 hgp) (inCIv_mul hrho hQ1)
      have hD2_8 : inCIv (Dc ^ 2 / 8) D2_8I := inCIv_div8 (inCIv_sq hD)
      have hst2 : inIv (tConst ^ 2 * s) (ivMulPos sI T2_IV) := by
        convert inIv_mulPos hs t2Const_in_T2_IV (by decide) using 1; ring
      have hut3 : inIv (tConst ^ 3 * u) (ivMulPos uI T3_IV) := by
        convert inIv_mulPos hu t3Const_in_T3_IV (by decide) using 1; ring
      have hvt3 : inIv (tConst ^ 3 * v) (ivMulPos vI T3_IV) := by
        convert inIv_mulPos hv t3Const_in_T3_IV (by decide) using 1; ring
      have hgm11 : inCIv gm11c gm11I := by
        refine ⟨?_, ?_⟩
        · have hre : gm11c.re = tConst ^ 2 * s - (Dc ^ 2 / 8).re + ER.re := by
            dsimp only [gm11c]; simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
          rw [hre]; exact inIv_add (inIv_sub hst2 hD2_8.1) hE.1
        · have him : gm11c.im = -(Dc ^ 2 / 8).im + ER.im := by
            dsimp only [gm11c]; simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im]; ring
          rw [him]; exact inIv_add (inIv_neg hD2_8.2) hE.2
      have htdq : inCIv ((Dc ^ 2 / 8) * Q1R) tdqI := inCIv_mul hD2_8 hQ1
      have htre : inCIv (rbeR * ER) treI := inCIv_mul hrho hE
      have hgm21 : inCIv gm21c gm21I := by
        refine ⟨?_, ?_⟩
        · have hre : gm21c.re = -(tConst ^ 3 * u) - ((Dc ^ 2 / 8) * Q1R).re + (rbeR * ER).re := by
            dsimp only [gm21c]
            simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
              Complex.ofReal_re, Complex.ofReal_im]; ring
          rw [hre]; exact inIv_add (inIv_sub (inIv_neg hut3) htdq.1) htre.1
        · have him : gm21c.im = -(tConst ^ 3 * v) - ((Dc ^ 2 / 8) * Q1R).im + (rbeR * ER).im := by
            dsimp only [gm21c]
            simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
              Complex.ofReal_re, Complex.ofReal_im]; ring
          rw [him]; exact inIv_add (inIv_sub (inIv_neg hvt3) htdq.2) htre.2
      have hn1 : inIv (‖gm11c‖ ^ 2) n1I := by
        have h := inIv_add (inIv_sq hgm11.1) (inIv_sq hgm11.2)
        convert h using 1; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hn2 : inIv (‖gm21c‖ ^ 2) n2I := by
        have h := inIv_add (inIv_sq hgm21.1) (inIv_sq hgm21.2)
        convert h using 1; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have h2n2 : inIv (2 * ‖gm21c‖ ^ 2) (ivScaleNat n2I 2) := by
        simpa using inIv_scaleNat hn2 2
      exact inIv_sub (inIv_add hn1 h2n2) inIv_one
    · rw [hden0] at hres; dsimp only at hres; rw [hres] at hok; exact absurd hok (by decide)
  · rw [hp0] at hres; dsimp only at hres; rw [hres] at hok; exact absurd hok (by decide)


abbrev Vec6 := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

def dot6 (d Δ : Vec6) : ℝ :=
  d.1 * Δ.1 + d.2.1 * Δ.2.1 + d.2.2.1 * Δ.2.2.1 +
  d.2.2.2.1 * Δ.2.2.2.1 + d.2.2.2.2.1 * Δ.2.2.2.2.1 + d.2.2.2.2.2 * Δ.2.2.2.2.2

def Jet6Ok (Δ : Vec6) (t : ℝ) (f : ℝ → ℝ) (df : Vec6) (J : Jet6) : Prop :=
  inIv (f t) J.1 ∧
  inIv df.1 J.2.1 ∧ inIv df.2.1 J.2.2.1 ∧ inIv df.2.2.1 J.2.2.2.1 ∧
  inIv df.2.2.2.1 J.2.2.2.2.1 ∧ inIv df.2.2.2.2.1 J.2.2.2.2.2.1 ∧ inIv df.2.2.2.2.2 J.2.2.2.2.2.2 ∧
  HasDerivAt f (dot6 df Δ) t

def CJet6Ok (Δ : Vec6) (t : ℝ) (z : ℝ → ℂ) (dzr dzi : Vec6) (J : CJet6) : Prop :=
  Jet6Ok Δ t (fun ξ => (z ξ).re) dzr J.1 ∧ Jet6Ok Δ t (fun ξ => (z ξ).im) dzi J.2

lemma j6Const_ok {Δ : Vec6} {t c : ℝ} {I : Iv} (hc : inIv c I) :
    Jet6Ok Δ t (fun _ => c) (0, 0, 0, 0, 0, 0) (j6Const I) :=
  ⟨hc, inIv_zero, inIv_zero, inIv_zero, inIv_zero, inIv_zero, inIv_zero,
   by simpa [dot6] using hasDerivAt_const t c⟩

lemma j6Add_ok {Δ : Vec6} {t : ℝ} {f g : ℝ → ℝ} {df dg : Vec6} {I J : Jet6}
    (hf : Jet6Ok Δ t f df I) (hg : Jet6Ok Δ t g dg J) :
    Jet6Ok Δ t (fun ξ => f ξ + g ξ)
      (df.1 + dg.1, df.2.1 + dg.2.1, df.2.2.1 + dg.2.2.1,
       df.2.2.2.1 + dg.2.2.2.1, df.2.2.2.2.1 + dg.2.2.2.2.1, df.2.2.2.2.2 + dg.2.2.2.2.2)
      (j6Add I J) :=
  ⟨inIv_add hf.1 hg.1, inIv_add hf.2.1 hg.2.1, inIv_add hf.2.2.1 hg.2.2.1,
   inIv_add hf.2.2.2.1 hg.2.2.2.1, inIv_add hf.2.2.2.2.1 hg.2.2.2.2.1,
   inIv_add hf.2.2.2.2.2.1 hg.2.2.2.2.2.1, inIv_add hf.2.2.2.2.2.2.1 hg.2.2.2.2.2.2.1,
   by convert hf.2.2.2.2.2.2.2.fun_add hg.2.2.2.2.2.2.2 using 1; unfold dot6; ring⟩

lemma j6Sub_ok {Δ : Vec6} {t : ℝ} {f g : ℝ → ℝ} {df dg : Vec6} {I J : Jet6}
    (hf : Jet6Ok Δ t f df I) (hg : Jet6Ok Δ t g dg J) :
    Jet6Ok Δ t (fun ξ => f ξ - g ξ)
      (df.1 - dg.1, df.2.1 - dg.2.1, df.2.2.1 - dg.2.2.1,
       df.2.2.2.1 - dg.2.2.2.1, df.2.2.2.2.1 - dg.2.2.2.2.1, df.2.2.2.2.2 - dg.2.2.2.2.2)
      (j6Sub I J) :=
  ⟨inIv_sub hf.1 hg.1, inIv_sub hf.2.1 hg.2.1, inIv_sub hf.2.2.1 hg.2.2.1,
   inIv_sub hf.2.2.2.1 hg.2.2.2.1, inIv_sub hf.2.2.2.2.1 hg.2.2.2.2.1,
   inIv_sub hf.2.2.2.2.2.1 hg.2.2.2.2.2.1, inIv_sub hf.2.2.2.2.2.2.1 hg.2.2.2.2.2.2.1,
   by convert hf.2.2.2.2.2.2.2.fun_sub hg.2.2.2.2.2.2.2 using 1; unfold dot6; ring⟩

lemma j6Neg_ok {Δ : Vec6} {t : ℝ} {f : ℝ → ℝ} {df : Vec6} {I : Jet6}
    (hf : Jet6Ok Δ t f df I) :
    Jet6Ok Δ t (fun ξ => -f ξ)
      (-df.1, -df.2.1, -df.2.2.1, -df.2.2.2.1, -df.2.2.2.2.1, -df.2.2.2.2.2)
      (j6Neg I) :=
  ⟨inIv_neg hf.1, inIv_neg hf.2.1, inIv_neg hf.2.2.1, inIv_neg hf.2.2.2.1,
   inIv_neg hf.2.2.2.2.1, inIv_neg hf.2.2.2.2.2.1, inIv_neg hf.2.2.2.2.2.2.1,
   by convert hf.2.2.2.2.2.2.2.fun_neg using 1; unfold dot6; ring⟩

lemma j6ScaleInt_ok {Δ : Vec6} {t : ℝ} {f : ℝ → ℝ} {df : Vec6} {I : Jet6}
    (hf : Jet6Ok Δ t f df I) (k : ℤ) :
    Jet6Ok Δ t (fun ξ => (k : ℝ) * f ξ)
      ((k : ℝ) * df.1, (k : ℝ) * df.2.1, (k : ℝ) * df.2.2.1,
       (k : ℝ) * df.2.2.2.1, (k : ℝ) * df.2.2.2.2.1, (k : ℝ) * df.2.2.2.2.2)
      (j6ScaleInt I k) :=
  ⟨inIv_scaleInt hf.1 k, inIv_scaleInt hf.2.1 k, inIv_scaleInt hf.2.2.1 k,
   inIv_scaleInt hf.2.2.2.1 k, inIv_scaleInt hf.2.2.2.2.1 k,
   inIv_scaleInt hf.2.2.2.2.2.1 k, inIv_scaleInt hf.2.2.2.2.2.2.1 k,
   by convert hf.2.2.2.2.2.2.2.const_mul (k : ℝ) using 1; unfold dot6; ring⟩

lemma j6ScalePos_ok {Δ : Vec6} {t c : ℝ} {f : ℝ → ℝ} {df : Vec6} {I : Jet6} {K : Iv}
    (hf : Jet6Ok Δ t f df I) (hc : inIv c K) (hK : 0 ≤ K.1) :
    Jet6Ok Δ t (fun ξ => f ξ * c)
      (df.1 * c, df.2.1 * c, df.2.2.1 * c, df.2.2.2.1 * c, df.2.2.2.2.1 * c, df.2.2.2.2.2 * c)
      (j6ScalePos I K) :=
  ⟨inIv_mulPos hf.1 hc hK, inIv_mulPos hf.2.1 hc hK, inIv_mulPos hf.2.2.1 hc hK,
   inIv_mulPos hf.2.2.2.1 hc hK, inIv_mulPos hf.2.2.2.2.1 hc hK,
   inIv_mulPos hf.2.2.2.2.2.1 hc hK, inIv_mulPos hf.2.2.2.2.2.2.1 hc hK,
   by convert hf.2.2.2.2.2.2.2.mul_const c using 1; unfold dot6; ring⟩

lemma j6Mul_ok {Δ : Vec6} {t : ℝ} {f g : ℝ → ℝ} {df dg : Vec6} {I J : Jet6}
    (hf : Jet6Ok Δ t f df I) (hg : Jet6Ok Δ t g dg J) :
    Jet6Ok Δ t (fun ξ => f ξ * g ξ)
      (f t * dg.1 + g t * df.1, f t * dg.2.1 + g t * df.2.1,
       f t * dg.2.2.1 + g t * df.2.2.1, f t * dg.2.2.2.1 + g t * df.2.2.2.1,
       f t * dg.2.2.2.2.1 + g t * df.2.2.2.2.1, f t * dg.2.2.2.2.2 + g t * df.2.2.2.2.2)
      (j6Mul I J) :=
  ⟨inIv_mul hf.1 hg.1,
   inIv_add (inIv_mul hf.1 hg.2.1) (inIv_mul hg.1 hf.2.1),
   inIv_add (inIv_mul hf.1 hg.2.2.1) (inIv_mul hg.1 hf.2.2.1),
   inIv_add (inIv_mul hf.1 hg.2.2.2.1) (inIv_mul hg.1 hf.2.2.2.1),
   inIv_add (inIv_mul hf.1 hg.2.2.2.2.1) (inIv_mul hg.1 hf.2.2.2.2.1),
   inIv_add (inIv_mul hf.1 hg.2.2.2.2.2.1) (inIv_mul hg.1 hf.2.2.2.2.2.1),
   inIv_add (inIv_mul hf.1 hg.2.2.2.2.2.2.1) (inIv_mul hg.1 hf.2.2.2.2.2.2.1),
   by convert hf.2.2.2.2.2.2.2.fun_mul hg.2.2.2.2.2.2.2 using 1; unfold dot6; ring⟩

lemma j6Sq_ok {Δ : Vec6} {t : ℝ} {f : ℝ → ℝ} {df : Vec6} {I : Jet6}
    (hf : Jet6Ok Δ t f df I) :
    Jet6Ok Δ t (fun ξ => f ξ ^ 2)
      ((2 : ℝ) * f t * df.1, (2 : ℝ) * f t * df.2.1, (2 : ℝ) * f t * df.2.2.1,
       (2 : ℝ) * f t * df.2.2.2.1, (2 : ℝ) * f t * df.2.2.2.2.1, (2 : ℝ) * f t * df.2.2.2.2.2)
      (j6Sq I) := by
  have h2f : inIv ((2 : ℤ) * f t) (ivScaleInt I.1 2) := inIv_scaleInt hf.1 2
  push_cast at h2f
  refine ⟨inIv_sq hf.1, inIv_mul h2f hf.2.1, inIv_mul h2f hf.2.2.1, inIv_mul h2f hf.2.2.2.1,
    inIv_mul h2f hf.2.2.2.2.1, inIv_mul h2f hf.2.2.2.2.2.1, inIv_mul h2f hf.2.2.2.2.2.2.1, ?_⟩
  convert hf.2.2.2.2.2.2.2.fun_pow 2 using 1; unfold dot6; ring

lemma j6Inv_ok {Δ : Vec6} {t : ℝ} {f : ℝ → ℝ} {df : Vec6} {I : Jet6}
    (hf : Jet6Ok Δ t f df I) (hpos : 0 < I.1.1) :
    Jet6Ok Δ t (fun ξ => (f ξ)⁻¹)
      (-((f t)⁻¹ ^ 2) * df.1, -((f t)⁻¹ ^ 2) * df.2.1, -((f t)⁻¹ ^ 2) * df.2.2.1,
       -((f t)⁻¹ ^ 2) * df.2.2.2.1, -((f t)⁻¹ ^ 2) * df.2.2.2.2.1, -((f t)⁻¹ ^ 2) * df.2.2.2.2.2)
      (j6Inv I) := by
  have hinv := inIv_inv hf.1 hpos
  have hf_pos : 0 < f t := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hpos) ONE_pos_real) hf.1.1
  have hfac := inIv_neg (inIv_sq hinv)
  refine ⟨hinv, inIv_mul hfac hf.2.1, inIv_mul hfac hf.2.2.1, inIv_mul hfac hf.2.2.2.1,
    inIv_mul hfac hf.2.2.2.2.1, inIv_mul hfac hf.2.2.2.2.2.1, inIv_mul hfac hf.2.2.2.2.2.2.1, ?_⟩
  convert hf.2.2.2.2.2.2.2.fun_inv hf_pos.ne' using 1
  unfold dot6; field_simp [hf_pos.ne']; ring

lemma cj6Add_ok {Δ : Vec6} {t : ℝ} {z w : ℝ → ℂ} {dzr dzi dwr dwi : Vec6} {I J : CJet6}
    (hz : CJet6Ok Δ t z dzr dzi I) (hw : CJet6Ok Δ t w dwr dwi J) :
    ∃ r i, CJet6Ok Δ t (fun ξ => z ξ + w ξ) r i (cj6Add I J) :=
  ⟨_, _, ⟨by simpa [Complex.add_re, cj6Add] using j6Add_ok hz.1 hw.1,
          by simpa [Complex.add_im, cj6Add] using j6Add_ok hz.2 hw.2⟩⟩

lemma cj6Sub_ok {Δ : Vec6} {t : ℝ} {z w : ℝ → ℂ} {dzr dzi dwr dwi : Vec6} {I J : CJet6}
    (hz : CJet6Ok Δ t z dzr dzi I) (hw : CJet6Ok Δ t w dwr dwi J) :
    ∃ r i, CJet6Ok Δ t (fun ξ => z ξ - w ξ) r i (cj6Sub I J) :=
  ⟨_, _, ⟨by simpa [Complex.sub_re, cj6Sub] using j6Sub_ok hz.1 hw.1,
          by simpa [Complex.sub_im, cj6Sub] using j6Sub_ok hz.2 hw.2⟩⟩

lemma cj6Mul_ok {Δ : Vec6} {t : ℝ} {z w : ℝ → ℂ} {dzr dzi dwr dwi : Vec6} {I J : CJet6}
    (hz : CJet6Ok Δ t z dzr dzi I) (hw : CJet6Ok Δ t w dwr dwi J) :
    ∃ r i, CJet6Ok Δ t (fun ξ => z ξ * w ξ) r i (cj6Mul I J) :=
  ⟨_, _, ⟨by simpa [Complex.mul_re, cj6Mul] using j6Sub_ok (j6Mul_ok hz.1 hw.1) (j6Mul_ok hz.2 hw.2),
          by simpa [Complex.mul_im, cj6Mul] using j6Add_ok (j6Mul_ok hz.1 hw.2) (j6Mul_ok hz.2 hw.1)⟩⟩

lemma cj6MulConj_ok {Δ : Vec6} {t : ℝ} {z w : ℝ → ℂ} {dzr dzi dwr dwi : Vec6} {I J : CJet6}
    (hz : CJet6Ok Δ t z dzr dzi I) (hw : CJet6Ok Δ t w dwr dwi J) :
    ∃ r i, CJet6Ok Δ t (fun ξ => z ξ * starRingEnd ℂ (w ξ)) r i (cj6MulConj I J) :=
  ⟨_, _, ⟨by simpa [Complex.mul_re, sub_neg_eq_add, cj6MulConj] using j6Add_ok (j6Mul_ok hz.1 hw.1) (j6Mul_ok hz.2 hw.2),
          by simpa [Complex.mul_im, mul_neg, sub_eq_add_neg, add_comm, cj6MulConj] using j6Sub_ok (j6Mul_ok hz.2 hw.1) (j6Mul_ok hz.1 hw.2)⟩⟩

private lemma jet6Ok_congr {Δ : Vec6} {t : ℝ} {f g : ℝ → ℝ} {df : Vec6} {J : Jet6}
    (hf : Jet6Ok Δ t f df J) (hfg : ∀ ξ, g ξ = f ξ) : Jet6Ok Δ t g df J := by
  have h : g = f := funext hfg
  rwa [h]

lemma cj6Sq_ok {Δ : Vec6} {t : ℝ} {z : ℝ → ℂ} {dzr dzi : Vec6} {I : CJet6}
    (hz : CJet6Ok Δ t z dzr dzi I) :
    ∃ r i, CJet6Ok Δ t (fun ξ => z ξ ^ 2) r i (cj6Sq I) :=
  ⟨_, _, ⟨jet6Ok_congr (j6Sub_ok (j6Sq_ok hz.1) (j6Sq_ok hz.2)) fun ξ => by simp [sq, Complex.mul_re],
          jet6Ok_congr (j6ScaleInt_ok (j6Mul_ok hz.1 hz.2) 2) fun ξ => by simp [sq, Complex.mul_im]; ring⟩⟩

lemma cj6ScalePos_ok {Δ : Vec6} {t c : ℝ} {z : ℝ → ℂ} {dzr dzi : Vec6} {I : CJet6} {K : Iv}
    (hz : CJet6Ok Δ t z dzr dzi I) (hc : inIv c K) (hK : 0 ≤ K.1) :
    ∃ r i, CJet6Ok Δ t (fun ξ => ((c : ℂ) * z ξ)) r i (cj6ScalePos I K) :=
  ⟨_, _, ⟨jet6Ok_congr (j6ScalePos_ok hz.1 hc hK) fun ξ => by simp [mul_comm],
          jet6Ok_congr (j6ScalePos_ok hz.2 hc hK) fun ξ => by simp [mul_comm]⟩⟩

theorem evalBECoreJet6_sound {Δ : Vec6} {t : ℝ}
    {s u v : ℝ → ℝ} {ds du dv : Vec6} {sJ uJ vJ : Jet6}
    {al1 al2 ga1 ga2 : ℝ → ℂ} {dal1r dal1i dal2r dal2i dga1r dga1i dga2r dga2i : Vec6}
    {al1J al2J ga1J ga2J : CJet6}
    (hs : Jet6Ok Δ t s ds sJ) (hu : Jet6Ok Δ t u du uJ) (hv : Jet6Ok Δ t v dv vJ)
    (hal1 : CJet6Ok Δ t al1 dal1r dal1i al1J) (hal2 : CJet6Ok Δ t al2 dal2r dal2i al2J)
    (hga1 : CJet6Ok Δ t ga1 dga1r dga1i ga1J) (hga2 : CJet6Ok Δ t ga2 dga2r dga2i ga2J)
    (hok : (evalBECoreJet6 sJ uJ vJ al1J al2J ga1J ga2J).2 = true) :
    al1 t - al2 t ≠ 0 ∧
    ∃ dψ : Vec6, Jet6Ok Δ t (fun ξ =>
      let D := al1 ξ - al2 ξ; let S := al1 ξ + al2 ξ
      let gp := ga1 ξ + ga2 ξ; let gm := ga1 ξ - ga2 ξ
      let r_be := gm / D; let Q1 := S / 2 - r_be; let E := gp / 2 - r_be * Q1
      let gm11 := ((tConst ^ 2 * s ξ : ℝ) : ℂ) - D ^ 2 / 8 + E
      let gm21 := -((tConst ^ 3 : ℝ) : ℂ) * (⟨u ξ, v ξ⟩ : ℂ) - (D ^ 2 / 8) * Q1 + r_be * E
      ‖gm11‖ ^ 2 + 2 * ‖gm21‖ ^ 2 - 1) dψ
      (evalBECoreJet6 sJ uJ vJ al1J al2J ga1J ga2J).1 := by
  suffices h : ∀ res, res = evalBECoreJet6 sJ uJ vJ al1J al2J ga1J ga2J →
      res.2 = true →
      al1 t - al2 t ≠ 0 ∧
      ∃ dψ : Vec6, Jet6Ok Δ t (fun ξ =>
        let D := al1 ξ - al2 ξ; let S := al1 ξ + al2 ξ
        let gp := ga1 ξ + ga2 ξ; let gm := ga1 ξ - ga2 ξ
        let r_be := gm / D; let Q1 := S / 2 - r_be; let E := gp / 2 - r_be * Q1
        let gm11 := ((tConst ^ 2 * s ξ : ℝ) : ℂ) - D ^ 2 / 8 + E
        let gm21 := -((tConst ^ 3 : ℝ) : ℂ) * (⟨u ξ, v ξ⟩ : ℂ) - (D ^ 2 / 8) * Q1 + r_be * E
        ‖gm11‖ ^ 2 + 2 * ‖gm21‖ ^ 2 - 1) dψ res.1 from
    h _ rfl hok
  intro res hres hok
  unfold evalBECoreJet6 at hres
  extract_lets DJ SJ gpJ gmJ denJ invDenJ gmDJ rhoJ Q1J EJ D2_8J gm11J tdqJ treJ gm21J n1J n2J at hres
  split at hres
  · rw [hres] at hok; exact absurd hok (by decide)
  · rename_i hden0
    rw [hres]; dsimp -zeta -zetaHave only
    have hden_pos : 0 < denJ.1.1 := not_le.mp hden0
    let Df : ℝ → ℂ := fun ξ => al1 ξ - al2 ξ
    let Sf : ℝ → ℂ := fun ξ => al1 ξ + al2 ξ
    let gpf : ℝ → ℂ := fun ξ => ga1 ξ + ga2 ξ
    let gmf : ℝ → ℂ := fun ξ => ga1 ξ - ga2 ξ
    let rhof : ℝ → ℂ := fun ξ => gmf ξ / Df ξ
    let Q1f : ℝ → ℂ := fun ξ => Sf ξ / 2 - rhof ξ
    let Ef : ℝ → ℂ := fun ξ => gpf ξ / 2 - rhof ξ * Q1f ξ
    let D2_8f : ℝ → ℂ := fun ξ => Df ξ ^ 2 / 8
    let gm11f : ℝ → ℂ := fun ξ => ((tConst ^ 2 * s ξ : ℝ) : ℂ) - D2_8f ξ + Ef ξ
    let gm21f : ℝ → ℂ := fun ξ => -((tConst ^ 3 : ℝ) : ℂ) * (⟨u ξ, v ξ⟩ : ℂ) - D2_8f ξ * Q1f ξ + rhof ξ * Ef ξ
    obtain ⟨_, _, hD⟩ := cj6Sub_ok hal1 hal2
    obtain ⟨_, _, hS⟩ := cj6Add_ok hal1 hal2
    obtain ⟨_, _, hgp⟩ := cj6Add_ok hga1 hga2
    obtain ⟨_, _, hgm⟩ := cj6Sub_ok hga1 hga2
    have hden : Jet6Ok Δ t (fun ξ => (Df ξ).re ^ 2 + (Df ξ).im ^ 2) _ denJ :=
      j6Add_ok (j6Sq_ok hD.1) (j6Sq_ok hD.2)
    have hD_ne : al1 t - al2 t ≠ 0 := by
      intro h0
      have hval := hden.1.1
      dsimp only [Df] at hval; rw [h0] at hval; simp at hval
      have : (0 : ℝ) < (denJ.1.1 : ℝ) / (ONE : ℝ) :=
        div_pos (Int.cast_pos.mpr hden_pos) ONE_pos_real
      linarith
    refine ⟨hD_ne, ?_⟩
    have hinv : Jet6Ok Δ t (fun ξ => ((Df ξ).re ^ 2 + (Df ξ).im ^ 2)⁻¹) _ invDenJ :=
      j6Inv_ok hden hden_pos
    obtain ⟨_, _, hgmD⟩ := cj6MulConj_ok hgm hD
    have hrho : ∃ r i, CJet6Ok Δ t rhof r i rhoJ :=
      ⟨_, _, ⟨jet6Ok_congr (j6Mul_ok hgmD.1 hinv) fun ξ => by
                dsimp only [rhof, gmf, Df]
                rw [div_eq_mul_inv, Complex.inv_def, Complex.normSq_apply]
                simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
                  Complex.ofReal_re, Complex.ofReal_im, sq]; ring,
              jet6Ok_congr (j6Mul_ok hgmD.2 hinv) fun ξ => by
                dsimp only [rhof, gmf, Df]
                rw [div_eq_mul_inv, Complex.inv_def, Complex.normSq_apply]
                simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
                  Complex.ofReal_re, Complex.ofReal_im, sq]; ring⟩⟩
    obtain ⟨_, _, hrho⟩ := hrho
    obtain ⟨_, _, hS2⟩ := cj6ScalePos_ok hS C1_2_sound (by decide)
    have hS2' : ∃ r i, CJet6Ok Δ t (fun ξ => Sf ξ / 2) r i (cj6ScalePos SJ C1_2) :=
      ⟨_, _, ⟨jet6Ok_congr hS2.1 fun ξ => by dsimp only [Sf]; rw [div_eq_mul_inv]; simp [Complex.mul_re]; ring,
              jet6Ok_congr hS2.2 fun ξ => by dsimp only [Sf]; rw [div_eq_mul_inv]; simp [Complex.mul_im]; ring⟩⟩
    obtain ⟨_, _, hS2'⟩ := hS2'
    obtain ⟨_, _, hQ1⟩ : ∃ r i, CJet6Ok Δ t Q1f r i Q1J := cj6Sub_ok hS2' hrho
    obtain ⟨_, _, hgp2⟩ := cj6ScalePos_ok hgp C1_2_sound (by decide)
    have hgp2' : ∃ r i, CJet6Ok Δ t (fun ξ => gpf ξ / 2) r i (cj6ScalePos gpJ C1_2) :=
      ⟨_, _, ⟨jet6Ok_congr hgp2.1 fun ξ => by dsimp only [gpf]; rw [div_eq_mul_inv]; simp [Complex.mul_re]; ring,
              jet6Ok_congr hgp2.2 fun ξ => by dsimp only [gpf]; rw [div_eq_mul_inv]; simp [Complex.mul_im]; ring⟩⟩
    obtain ⟨_, _, hgp2'⟩ := hgp2'
    obtain ⟨_, _, hrhoQ1⟩ := cj6Mul_ok hrho hQ1
    obtain ⟨_, _, hE⟩ : ∃ r i, CJet6Ok Δ t Ef r i EJ := cj6Sub_ok hgp2' hrhoQ1
    obtain ⟨_, _, hD2⟩ := cj6Sq_ok hD
    obtain ⟨_, _, hD2_8⟩ := cj6ScalePos_ok hD2 C1_8_sound (by decide)
    have hD2_8' : ∃ r i, CJet6Ok Δ t D2_8f r i D2_8J :=
      ⟨_, _, ⟨jet6Ok_congr hD2_8.1 fun ξ => by dsimp only [D2_8f, Df]; rw [div_eq_mul_inv]; simp [Complex.mul_re]; ring,
              jet6Ok_congr hD2_8.2 fun ξ => by dsimp only [D2_8f, Df]; rw [div_eq_mul_inv]; simp [Complex.mul_im]; ring⟩⟩
    obtain ⟨_, _, hD2_8'⟩ := hD2_8'
    have hgm11 : ∃ r i, CJet6Ok Δ t gm11f r i gm11J :=
      ⟨_, _, ⟨jet6Ok_congr (j6Add_ok (j6Sub_ok (j6ScalePos_ok hs t2Const_in_T2_IV (by decide)) hD2_8'.1) hE.1) fun ξ => by
                dsimp only [gm11f]; simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]; ring,
              jet6Ok_congr (j6Add_ok (j6Neg_ok hD2_8'.2) hE.2) fun ξ => by
                dsimp only [gm11f]; simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im]; ring⟩⟩
    obtain ⟨_, _, hgm11⟩ := hgm11
    obtain ⟨_, _, htdq⟩ : ∃ r i, CJet6Ok Δ t (fun ξ => D2_8f ξ * Q1f ξ) r i tdqJ := cj6Mul_ok hD2_8' hQ1
    obtain ⟨_, _, htre⟩ : ∃ r i, CJet6Ok Δ t (fun ξ => rhof ξ * Ef ξ) r i treJ := cj6Mul_ok hrho hE
    have hgm21 : ∃ r i, CJet6Ok Δ t gm21f r i gm21J :=
      ⟨_, _, ⟨jet6Ok_congr (j6Add_ok (j6Sub_ok (j6Neg_ok (j6ScalePos_ok hu t3Const_in_T3_IV (by decide))) htdq.1) htre.1) fun ξ => by
                dsimp only [gm21f]
                simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
                  Complex.ofReal_re, Complex.ofReal_im]; ring,
              jet6Ok_congr (j6Add_ok (j6Sub_ok (j6Neg_ok (j6ScalePos_ok hv t3Const_in_T3_IV (by decide))) htdq.2) htre.2) fun ξ => by
                dsimp only [gm21f]
                simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
                  Complex.ofReal_re, Complex.ofReal_im]; ring⟩⟩
    obtain ⟨_, _, hgm21⟩ := hgm21
    have hn1 : Jet6Ok Δ t (fun ξ => (gm11f ξ).re ^ 2 + (gm11f ξ).im ^ 2) _ n1J :=
      j6Add_ok (j6Sq_ok hgm11.1) (j6Sq_ok hgm11.2)
    have hn2 : Jet6Ok Δ t (fun ξ => (gm21f ξ).re ^ 2 + (gm21f ξ).im ^ 2) _ n2J :=
      j6Add_ok (j6Sq_ok hgm21.1) (j6Sq_ok hgm21.2)
    have hpsi := j6Sub_ok (j6Add_ok hn1 (j6ScaleInt_ok hn2 2)) (j6Const_ok inIv_one)
    exact ⟨_, jet6Ok_congr hpsi fun ξ => by
      dsimp only [gm11f, gm21f, D2_8f, Ef, Q1f, rhof, gmf, gpf, Sf, Df]
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Int.cast_ofNat]
      ring⟩


theorem checkM2Global_sound
    {s u v τ₁ τ₂ ρ₁ ρ₂ p₁ p₂ : ℝ}
    (hs : (255 / 768 : ℝ) ≤ s ∧ s ≤ 1 / 3)
    (hu : 0 ≤ u ∧ u ≤ 1 / 24)
    (hv : 0 ≤ v ∧ v ≤ 1 / 24)
    (hτ1 : -tauCapConst ≤ τ₁ ∧ τ₁ ≤ tauCapConst)
    (hτ2 : -tauCapConst ≤ τ₂ ∧ τ₂ ≤ tauCapConst)
    (hρ1_lo : rhoLoConst ≤ ρ₁) (hρ1_le : ρ₁ ≤ p₁) (hp1_hi : p₁ ≤ rhoHiConst)
    (hρ2_lo : rhoLoConst ≤ ρ₂) (hρ2_le : ρ₂ ≤ p₂) (hp2_hi : p₂ ≤ rhoHiConst) :
    let e1 := arcUnitReal 0 τ₁
    let e2 := arcUnitReal 2 τ₂
    (⟨(tConst / ρ₁ + (qConst / tConst) * ρ₁) * e1.1,
      -((tConst / ρ₁ + (qConst / tConst) * ρ₁) * e1.2)⟩ : ℂ) -
    (⟨(tConst / ρ₂ + (qConst / tConst) * ρ₂) * e2.1,
      -((tConst / ρ₂ + (qConst / tConst) * ρ₂) * e2.2)⟩ : ℂ) ≠ 0 ∧
    evalBEReal s u v e1.1 e1.2 p₁ e2.1 e2.2 p₂ ≤
      evalBEReal s u v e1.1 e1.2 ρ₁ e2.1 e2.2 ρ₂ := by
  have hok := checkM2Global_true
  unfold checkM2Global at hok
  extract_lets sQ uQ vQ tauSym rRange ip A_iv dA_iv at hok
  rcases ha1_eq : arcUnitVal 0 tauSym with ⟨e1x_iv, e1y_iv, inv1_iv⟩
  rcases ha2_eq : arcUnitVal 2 tauSym with ⟨e2x_iv, e2y_iv, inv2_iv⟩
  rw [ha1_eq, ha2_eq] at hok
  dsimp -zeta -zetaHave only at hok
  extract_lets al1_j al2_j ga1_j ga2_j at hok
  rcases hcore_eq : evalBECoreJet6 (j6Const sQ) (j6Const uQ) (j6Const vQ) al1_j al2_j ga1_j ga2_j with ⟨psiJ, ok⟩
  rw [hcore_eq] at hok
  dsimp -zeta -zetaHave only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hcore_ok, hd1_neg⟩, hd2_neg⟩ := hok
  have hsI : inIv s sQ := by
    simp only [inIv, sQ, S_LO, S_W, ivAdd, intAdd_eq, ONE]; norm_num; constructor <;> linarith
  have huI : inIv u uQ := by
    unfold inIv uQ U_W ONE; constructor <;> linarith
  have hvI : inIv v vQ := by
    unfold inIv vQ V_W ONE; constructor <;> linarith
  have hτ1I : inIv τ₁ tauSym := by
    unfold tauCapConst at hτ1; unfold inIv tauSym TAUCAP_IV ONE; constructor <;> linarith
  have hτ2I : inIv τ₂ tauSym := by
    unfold tauCapConst at hτ2; unfold inIv tauSym TAUCAP_IV ONE; constructor <;> linarith
  have ha1 := arcUnitVal_sound 0 hτ1I
  rw [ha1_eq] at ha1; dsimp only at ha1
  have ha2 := arcUnitVal_sound 2 hτ2I
  rw [ha2_eq] at ha2; dsimp only at ha2
  have hr_pos : 0 < rRange.1 := by decide
  have hinR : ∀ r : ℝ, rhoLoConst ≤ r → r ≤ rhoHiConst → inIv r rRange := fun r hlo hhi => by
    unfold rhoLoConst at hlo; unfold rhoHiConst at hhi; unfold inIv rRange RLO_IV RHI_IV ONE; constructor <;> linarith
  have hstep : ∀ (r1 r2 : ℝ → ℝ) (dr1 dr2 : ℝ) (t : ℝ),
      inIv (r1 t) rRange → inIv (r2 t) rRange →
      HasDerivAt r1 dr1 t → HasDerivAt r2 dr2 t →
      (⟨(tConst / r1 t + (qConst / tConst) * r1 t) * (arcUnitReal 0 τ₁).1,
        -((tConst / r1 t + (qConst / tConst) * r1 t) * (arcUnitReal 0 τ₁).2)⟩ : ℂ) -
      (⟨(tConst / r2 t + (qConst / tConst) * r2 t) * (arcUnitReal 2 τ₂).1,
        -((tConst / r2 t + (qConst / tConst) * r2 t) * (arcUnitReal 2 τ₂).2)⟩ : ℂ) ≠ 0 ∧
      ∃ d1 d2 : ℝ, d1 < 0 ∧ d2 < 0 ∧
        HasDerivAt (fun ξ => evalBEReal s u v (arcUnitReal 0 τ₁).1 (arcUnitReal 0 τ₁).2 (r1 ξ)
          (arcUnitReal 2 τ₂).1 (arcUnitReal 2 τ₂).2 (r2 ξ)) (d1 * dr1 + d2 * dr2) t := by
    intro r1 r2 dr1 dr2 t hr1 hr2 hdr1 hdr2
    let Δ : Vec6 := (dr1, dr2, 0, 0, 0, 0)
    have hr1_pos_R : 0 < r1 t := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hr_pos) ONE_pos_real) hr1.1
    have hr2_pos_R : 0 < r2 t := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hr_pos) ONE_pos_real) hr2.1
    have hA_in : ∀ r : ℝ, inIv r rRange →
        inIv (tConst / r + (qConst / tConst) * r) A_iv ∧
        inIv (qConst / tConst - (r⁻¹) ^ 2 * tConst) dA_iv := fun r hr =>
      ⟨by convert inIv_add (inIv_mulPos (inIv_inv hr hr_pos) tConst_in_T_IV (by decide))
            (inIv_mulPos hr qtConst_in_QT_IV (by decide)) using 1; rw [div_eq_mul_inv]; ring,
       inIv_sub qtConst_in_QT_IV (inIv_mulPos (inIv_sq (inIv_inv hr hr_pos)) tConst_in_T_IV (by decide))⟩
    have hA1d : HasDerivAt (fun ξ => tConst / r1 ξ + (qConst / tConst) * r1 ξ)
        ((qConst / tConst - (r1 t)⁻¹ ^ 2 * tConst) * dr1) t := by
      have h := ((hdr1.fun_inv hr1_pos_R.ne').const_mul tConst).fun_add (hdr1.const_mul (qConst / tConst))
      convert h using 1; · ext ξ; rw [div_eq_mul_inv]
      · field_simp [hr1_pos_R.ne']; ring
    have hA2d : HasDerivAt (fun ξ => tConst / r2 ξ + (qConst / tConst) * r2 ξ)
        ((qConst / tConst - (r2 t)⁻¹ ^ 2 * tConst) * dr2) t := by
      have h := ((hdr2.fun_inv hr2_pos_R.ne').const_mul tConst).fun_add (hdr2.const_mul (qConst / tConst))
      convert h using 1; · ext ξ; rw [div_eq_mul_inv]
      · field_simp [hr2_pos_R.ne']; ring
    have hal1 : CJet6Ok Δ t (fun ξ => (⟨(tConst / r1 ξ + (qConst / tConst) * r1 ξ) * (arcUnitReal 0 τ₁).1,
        -((tConst / r1 ξ + (qConst / tConst) * r1 ξ) * (arcUnitReal 0 τ₁).2)⟩ : ℂ))
        ((_, _, _, _, _, _)) ((_, _, _, _, _, _)) al1_j :=
      ⟨⟨inIv_mul (hA_in _ hr1).1 ha1.1, inIv_mul (hA_in _ hr1).2 ha1.1,
        inIv_zero, inIv_zero, inIv_zero, inIv_zero, inIv_zero,
        (hA1d.mul_const (arcUnitReal 0 τ₁).1).congr_deriv (by unfold dot6 Δ; ring)⟩,
       ⟨inIv_neg (inIv_mul (hA_in _ hr1).1 ha1.2.1), inIv_neg (inIv_mul (hA_in _ hr1).2 ha1.2.1),
        inIv_zero, inIv_zero, inIv_zero, inIv_zero, inIv_zero,
        ((hA1d.mul_const (arcUnitReal 0 τ₁).2).fun_neg).congr_deriv (by unfold dot6 Δ; ring)⟩⟩
    have hal2 : CJet6Ok Δ t (fun ξ => (⟨(tConst / r2 ξ + (qConst / tConst) * r2 ξ) * (arcUnitReal 2 τ₂).1,
        -((tConst / r2 ξ + (qConst / tConst) * r2 ξ) * (arcUnitReal 2 τ₂).2)⟩ : ℂ))
        ((_, _, _, _, _, _)) ((_, _, _, _, _, _)) al2_j :=
      ⟨⟨inIv_mul (hA_in _ hr2).1 ha2.1, inIv_zero, inIv_mul (hA_in _ hr2).2 ha2.1,
        inIv_zero, inIv_zero, inIv_zero, inIv_zero,
        (hA2d.mul_const (arcUnitReal 2 τ₂).1).congr_deriv (by unfold dot6 Δ; ring)⟩,
       ⟨inIv_neg (inIv_mul (hA_in _ hr2).1 ha2.2.1), inIv_zero, inIv_neg (inIv_mul (hA_in _ hr2).2 ha2.2.1),
        inIv_zero, inIv_zero, inIv_zero, inIv_zero,
        ((hA2d.mul_const (arcUnitReal 2 τ₂).2).fun_neg).congr_deriv (by unfold dot6 Δ; ring)⟩⟩
    have hga1 : CJet6Ok Δ t (fun _ => (⟨qConst * ((arcUnitReal 0 τ₁).1 ^ 2 - (arcUnitReal 0 τ₁).2 ^ 2),
        qConst * (-2 * ((arcUnitReal 0 τ₁).1 * (arcUnitReal 0 τ₁).2))⟩ : ℂ))
        (0, 0, 0, 0, 0, 0) (0, 0, 0, 0, 0, 0) ga1_j :=
      ⟨j6Const_ok (by convert inIv_mulPos (inIv_sub (inIv_sq ha1.1) (inIv_sq ha1.2.1)) qConst_in_Q_IV (by decide) using 1; ring),
       j6Const_ok (by have h := inIv_mulPos (inIv_scaleInt (inIv_mul ha1.1 ha1.2.1) (-2)) qConst_in_Q_IV (by decide)
                      push_cast at h; convert h using 1; ring)⟩
    have hga2 : CJet6Ok Δ t (fun _ => (⟨qConst * ((arcUnitReal 2 τ₂).1 ^ 2 - (arcUnitReal 2 τ₂).2 ^ 2),
        qConst * (-2 * ((arcUnitReal 2 τ₂).1 * (arcUnitReal 2 τ₂).2))⟩ : ℂ))
        (0, 0, 0, 0, 0, 0) (0, 0, 0, 0, 0, 0) ga2_j :=
      ⟨j6Const_ok (by convert inIv_mulPos (inIv_sub (inIv_sq ha2.1) (inIv_sq ha2.2.1)) qConst_in_Q_IV (by decide) using 1; ring),
       j6Const_ok (by have h := inIv_mulPos (inIv_scaleInt (inIv_mul ha2.1 ha2.2.1) (-2)) qConst_in_Q_IV (by decide)
                      push_cast at h; convert h using 1; ring)⟩
    obtain ⟨hDne, dψ, hdψ⟩ := evalBECoreJet6_sound (j6Const_ok hsI) (j6Const_ok huI) (j6Const_ok hvI)
      hal1 hal2 hga1 hga2 (by rw [hcore_eq]; exact hcore_ok)
    rw [hcore_eq] at hdψ
    have hd1_lt : dψ.1 < 0 := lt_of_le_of_lt hdψ.2.1.2 (div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hd1_neg) ONE_pos_real)
    have hd2_lt : dψ.2.1 < 0 := lt_of_le_of_lt hdψ.2.2.1.2 (div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hd2_neg) ONE_pos_real)
    refine ⟨hDne, dψ.1, dψ.2.1, hd1_lt, hd2_lt, ?_⟩
    exact hdψ.2.2.2.2.2.2.2.congr_deriv (by unfold dot6 Δ; ring)
  have hDne0 := (hstep (fun _ => ρ₁) (fun _ => ρ₂) 0 0 0 (hinR ρ₁ hρ1_lo (le_trans hρ1_le hp1_hi))
    (hinR ρ₂ hρ2_lo (le_trans hρ2_le hp2_hi)) (hasDerivAt_const 0 ρ₁) (hasDerivAt_const 0 ρ₂)).1
  refine ⟨hDne0, ?_⟩
  have hstep1 : evalBEReal s u v (arcUnitReal 0 τ₁).1 (arcUnitReal 0 τ₁).2 p₁
      (arcUnitReal 2 τ₂).1 (arcUnitReal 2 τ₂).2 ρ₂ ≤
      evalBEReal s u v (arcUnitReal 0 τ₁).1 (arcUnitReal 0 τ₁).2 ρ₁
      (arcUnitReal 2 τ₂).1 (arcUnitReal 2 τ₂).2 ρ₂ := by
    let g1 : ℝ → ℝ := fun t => evalBEReal s u v (arcUnitReal 0 τ₁).1 (arcUnitReal 0 τ₁).2
      (ρ₁ + t * (p₁ - ρ₁)) (arcUnitReal 2 τ₂).1 (arcUnitReal 2 τ₂).2 ρ₂
    have hex : ∀ t ∈ Icc (0 : ℝ) 1, ∃ d, d ≤ 0 ∧ HasDerivAt g1 d t := fun t ht => by
      have hrt : rhoLoConst ≤ ρ₁ + t * (p₁ - ρ₁) ∧ ρ₁ + t * (p₁ - ρ₁) ≤ rhoHiConst := by
        constructor <;> nlinarith [ht.1, ht.2]
      obtain ⟨_, d1, d2, hd1, _, hdv⟩ := hstep (fun ξ => ρ₁ + ξ * (p₁ - ρ₁)) (fun _ => ρ₂)
        (p₁ - ρ₁) 0 t (hinR _ hrt.1 hrt.2) (hinR ρ₂ hρ2_lo (le_trans hρ2_le hp2_hi))
        (hasDerivAt_seg ρ₁ p₁ t) (hasDerivAt_const t ρ₂)
      exact ⟨d1 * (p₁ - ρ₁) + d2 * 0, by nlinarith, hdv⟩
    choose g1' hg1'_le hg1'_d using hex
    have h := mvt_upper_bound (φ := g1) (φ' := fun t => if ht : t ∈ Icc (0 : ℝ) 1 then g1' t ht else 0) (E := 0)
      (fun t ht => by simpa [ht] using hg1'_d t ht) (fun t ht => by simpa [ht] using hg1'_le t ht)
    simpa [g1] using h
  have hstep2 : evalBEReal s u v (arcUnitReal 0 τ₁).1 (arcUnitReal 0 τ₁).2 p₁
      (arcUnitReal 2 τ₂).1 (arcUnitReal 2 τ₂).2 p₂ ≤
      evalBEReal s u v (arcUnitReal 0 τ₁).1 (arcUnitReal 0 τ₁).2 p₁
      (arcUnitReal 2 τ₂).1 (arcUnitReal 2 τ₂).2 ρ₂ := by
    let g2 : ℝ → ℝ := fun t => evalBEReal s u v (arcUnitReal 0 τ₁).1 (arcUnitReal 0 τ₁).2 p₁
      (arcUnitReal 2 τ₂).1 (arcUnitReal 2 τ₂).2 (ρ₂ + t * (p₂ - ρ₂))
    have hex : ∀ t ∈ Icc (0 : ℝ) 1, ∃ d, d ≤ 0 ∧ HasDerivAt g2 d t := fun t ht => by
      have hrt : rhoLoConst ≤ ρ₂ + t * (p₂ - ρ₂) ∧ ρ₂ + t * (p₂ - ρ₂) ≤ rhoHiConst := by
        constructor <;> nlinarith [ht.1, ht.2]
      obtain ⟨_, d1, d2, _, hd2, hdv⟩ := hstep (fun _ => p₁) (fun ξ => ρ₂ + ξ * (p₂ - ρ₂))
        0 (p₂ - ρ₂) t (hinR p₁ (le_trans hρ1_lo hρ1_le) hp1_hi) (hinR _ hrt.1 hrt.2)
        (hasDerivAt_const t p₁) (hasDerivAt_seg ρ₂ p₂ t)
      exact ⟨d1 * 0 + d2 * (p₂ - ρ₂), by nlinarith, hdv⟩
    choose g2' hg2'_le hg2'_d using hex
    have h := mvt_upper_bound (φ := g2) (φ' := fun t => if ht : t ∈ Icc (0 : ℝ) 1 then g2' t ht else 0) (E := 0)
      (fun t ht => by simpa [ht] using hg2'_d t ht) (fun t ht => by simpa [ht] using hg2'_le t ht)
    simpa [g2] using h
  exact le_trans hstep2 hstep1

private lemma hasDerivAt_A_of_p {p : ℝ → ℝ} {dp t : ℝ} (hp : HasDerivAt p dp t) (hpos : p t ≠ 0) :
    HasDerivAt (fun ξ => tConst / p ξ + (qConst / tConst) * p ξ)
      ((qConst / tConst - (p t)⁻¹ ^ 2 * tConst) * dp) t := by
  have h := ((hp.fun_inv hpos).const_mul tConst).fun_add (hp.const_mul (qConst / tConst))
  convert h using 1
  · ext ξ; rw [div_eq_mul_inv]
  · field_simp [hpos]; ring

abbrev Vec4 := ℝ × ℝ × ℝ × ℝ

def dot4 (d Δ : Vec4) : ℝ :=
  d.1 * Δ.1 + d.2.1 * Δ.2.1 + d.2.2.1 * Δ.2.2.1 + d.2.2.2 * Δ.2.2.2

def Jet4Ok (Δ : Vec4) (t : ℝ) (f : ℝ → ℝ) (df : Vec4) (J : Jet4) : Prop :=
  inIv (f t) J.1 ∧
  inIv df.1 J.2.1 ∧ inIv df.2.1 J.2.2.1 ∧ inIv df.2.2.1 J.2.2.2.1 ∧ inIv df.2.2.2 J.2.2.2.2 ∧
  HasDerivAt f (dot4 df Δ) t

def CJet4Ok (Δ : Vec4) (t : ℝ) (z : ℝ → ℂ) (dzr dzi : Vec4) (J : CJet4) : Prop :=
  Jet4Ok Δ t (fun ξ => (z ξ).re) dzr J.1 ∧ Jet4Ok Δ t (fun ξ => (z ξ).im) dzi J.2

private lemma jet4Ok_congr {Δ : Vec4} {t : ℝ} {f g : ℝ → ℝ} {df : Vec4} {J : Jet4}
    (hf : Jet4Ok Δ t f df J) (hfg : ∀ ξ, g ξ = f ξ) : Jet4Ok Δ t g df J := by
  have h : g = f := funext hfg
  rwa [h]

private lemma j4Add_ok {Δ : Vec4} {t : ℝ} {f g : ℝ → ℝ} {df dg : Vec4} {I J : Jet4}
    (hf : Jet4Ok Δ t f df I) (hg : Jet4Ok Δ t g dg J) :
    Jet4Ok Δ t (fun ξ => f ξ + g ξ)
      (df.1 + dg.1, df.2.1 + dg.2.1, df.2.2.1 + dg.2.2.1, df.2.2.2 + dg.2.2.2) (j4Add I J) :=
  ⟨inIv_add hf.1 hg.1, inIv_add hf.2.1 hg.2.1, inIv_add hf.2.2.1 hg.2.2.1,
   inIv_add hf.2.2.2.1 hg.2.2.2.1, inIv_add hf.2.2.2.2.1 hg.2.2.2.2.1,
   by convert hf.2.2.2.2.2.fun_add hg.2.2.2.2.2 using 1; unfold dot4; ring⟩

private lemma j4Sub_ok {Δ : Vec4} {t : ℝ} {f g : ℝ → ℝ} {df dg : Vec4} {I J : Jet4}
    (hf : Jet4Ok Δ t f df I) (hg : Jet4Ok Δ t g dg J) :
    Jet4Ok Δ t (fun ξ => f ξ - g ξ)
      (df.1 - dg.1, df.2.1 - dg.2.1, df.2.2.1 - dg.2.2.1, df.2.2.2 - dg.2.2.2) (j4Sub I J) :=
  ⟨inIv_sub hf.1 hg.1, inIv_sub hf.2.1 hg.2.1, inIv_sub hf.2.2.1 hg.2.2.1,
   inIv_sub hf.2.2.2.1 hg.2.2.2.1, inIv_sub hf.2.2.2.2.1 hg.2.2.2.2.1,
   by convert hf.2.2.2.2.2.fun_sub hg.2.2.2.2.2 using 1; unfold dot4; ring⟩

private lemma j4ScaleNat_ok {Δ : Vec4} {t : ℝ} {f : ℝ → ℝ} {df : Vec4} {I : Jet4}
    (hf : Jet4Ok Δ t f df I) (k : ℕ) :
    Jet4Ok Δ t (fun ξ => (k : ℝ) * f ξ)
      ((k : ℝ) * df.1, (k : ℝ) * df.2.1, (k : ℝ) * df.2.2.1, (k : ℝ) * df.2.2.2) (j4ScaleNat I k) :=
  ⟨inIv_scaleNat hf.1 k, inIv_scaleNat hf.2.1 k, inIv_scaleNat hf.2.2.1 k,
   inIv_scaleNat hf.2.2.2.1 k, inIv_scaleNat hf.2.2.2.2.1 k,
   by convert hf.2.2.2.2.2.const_mul (k : ℝ) using 1; unfold dot4; ring⟩

private lemma j4Div2_ok {Δ : Vec4} {t : ℝ} {f : ℝ → ℝ} {df : Vec4} {I : Jet4}
    (hf : Jet4Ok Δ t f df I) :
    Jet4Ok Δ t (fun ξ => f ξ / 2)
      (df.1 / 2, df.2.1 / 2, df.2.2.1 / 2, df.2.2.2 / 2) (j4Div2 I) :=
  ⟨inIv_div2 hf.1, inIv_div2 hf.2.1, inIv_div2 hf.2.2.1,
   inIv_div2 hf.2.2.2.1, inIv_div2 hf.2.2.2.2.1,
   by convert hf.2.2.2.2.2.div_const (2 : ℝ) using 1; unfold dot4; ring⟩

private lemma j4Div8_ok {Δ : Vec4} {t : ℝ} {f : ℝ → ℝ} {df : Vec4} {I : Jet4}
    (hf : Jet4Ok Δ t f df I) :
    Jet4Ok Δ t (fun ξ => f ξ / 8)
      (df.1 / 8, df.2.1 / 8, df.2.2.1 / 8, df.2.2.2 / 8) (j4Div8 I) :=
  ⟨inIv_div8 hf.1, inIv_div8 hf.2.1, inIv_div8 hf.2.2.1,
   inIv_div8 hf.2.2.2.1, inIv_div8 hf.2.2.2.2.1,
   by convert hf.2.2.2.2.2.div_const (8 : ℝ) using 1; unfold dot4; ring⟩

private lemma j4Mul_ok {Δ : Vec4} {t : ℝ} {f g : ℝ → ℝ} {df dg : Vec4} {I J : Jet4}
    (hf : Jet4Ok Δ t f df I) (hg : Jet4Ok Δ t g dg J) :
    Jet4Ok Δ t (fun ξ => f ξ * g ξ)
      (f t * dg.1 + g t * df.1, f t * dg.2.1 + g t * df.2.1,
       f t * dg.2.2.1 + g t * df.2.2.1, f t * dg.2.2.2 + g t * df.2.2.2) (j4Mul I J) :=
  ⟨inIv_mul hf.1 hg.1,
   inIv_add (inIv_mul hf.1 hg.2.1) (inIv_mul hg.1 hf.2.1),
   inIv_add (inIv_mul hf.1 hg.2.2.1) (inIv_mul hg.1 hf.2.2.1),
   inIv_add (inIv_mul hf.1 hg.2.2.2.1) (inIv_mul hg.1 hf.2.2.2.1),
   inIv_add (inIv_mul hf.1 hg.2.2.2.2.1) (inIv_mul hg.1 hf.2.2.2.2.1),
   by convert hf.2.2.2.2.2.fun_mul hg.2.2.2.2.2 using 1; unfold dot4; ring⟩

private lemma j4MulSparse_ok {Δ : Vec4} {t a3 a4 : ℝ} {a b : ℝ → ℝ} {db : Vec4}
    {a0I a3I a4I : Iv} {J : Jet4}
    (ha0 : inIv (a t) a0I) (ha3 : inIv a3 a3I) (ha4 : inIv a4 a4I)
    (hda : HasDerivAt a (a3 * Δ.2.2.1 + a4 * Δ.2.2.2) t)
    (hb : Jet4Ok Δ t b db J) :
    Jet4Ok Δ t (fun ξ => a ξ * b ξ)
      (a t * db.1, a t * db.2.1, a t * db.2.2.1 + b t * a3, a t * db.2.2.2 + b t * a4)
      (j4MulSparse a0I a3I a4I J) :=
  ⟨inIv_mul ha0 hb.1,
   inIv_mul ha0 hb.2.1,
   inIv_mul ha0 hb.2.2.1,
   inIv_add (inIv_mul ha0 hb.2.2.2.1) (inIv_mul hb.1 ha3),
   inIv_add (inIv_mul ha0 hb.2.2.2.2.1) (inIv_mul hb.1 ha4),
   by convert hda.fun_mul hb.2.2.2.2.2 using 1; unfold dot4; ring⟩

private lemma j4Sq_ok {Δ : Vec4} {t : ℝ} {f : ℝ → ℝ} {df : Vec4} {I : Jet4}
    (hf : Jet4Ok Δ t f df I) :
    Jet4Ok Δ t (fun ξ => f ξ ^ 2)
      ((2 : ℝ) * f t * df.1, (2 : ℝ) * f t * df.2.1,
       (2 : ℝ) * f t * df.2.2.1, (2 : ℝ) * f t * df.2.2.2) (j4Sq I) := by
  have h2f : inIv ((2 : ℝ) * f t) (ivScaleNat I.1 2) := by simpa using inIv_scaleNat hf.1 2
  refine ⟨inIv_sq hf.1, inIv_mul h2f hf.2.1, inIv_mul h2f hf.2.2.1,
    inIv_mul h2f hf.2.2.2.1, inIv_mul h2f hf.2.2.2.2.1, ?_⟩
  convert hf.2.2.2.2.2.fun_pow 2 using 1; unfold dot4; ring

private lemma j4Inv_ok {Δ : Vec4} {t : ℝ} {f : ℝ → ℝ} {df : Vec4} {I : Jet4}
    (hf : Jet4Ok Δ t f df I) (hpos : 0 < I.1.1) :
    Jet4Ok Δ t (fun ξ => (f ξ)⁻¹)
      (-((f t)⁻¹ ^ 2) * df.1, -((f t)⁻¹ ^ 2) * df.2.1,
       -((f t)⁻¹ ^ 2) * df.2.2.1, -((f t)⁻¹ ^ 2) * df.2.2.2) (j4Inv I) := by
  have hinv := inIv_inv hf.1 hpos
  have hf_pos : 0 < f t := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hpos) ONE_pos_real) hf.1.1
  have hfac := inIv_neg (inIv_sq hinv)
  refine ⟨hinv, inIv_mul hfac hf.2.1, inIv_mul hfac hf.2.2.1,
    inIv_mul hfac hf.2.2.2.1, inIv_mul hfac hf.2.2.2.2.1, ?_⟩
  convert hf.2.2.2.2.2.fun_inv hf_pos.ne' using 1
  unfold dot4; field_simp [hf_pos.ne']; ring

private lemma cj4Sub_ok {Δ : Vec4} {t : ℝ} {z w : ℝ → ℂ} {dzr dzi dwr dwi : Vec4} {I J : CJet4}
    (hz : CJet4Ok Δ t z dzr dzi I) (hw : CJet4Ok Δ t w dwr dwi J) :
    ∃ r i, CJet4Ok Δ t (fun ξ => z ξ - w ξ) r i (cj4Sub I J) :=
  ⟨_, _, ⟨by simpa [Complex.sub_re, cj4Sub] using j4Sub_ok hz.1 hw.1,
          by simpa [Complex.sub_im, cj4Sub] using j4Sub_ok hz.2 hw.2⟩⟩

private lemma cj4Mul_ok {Δ : Vec4} {t : ℝ} {z w : ℝ → ℂ} {dzr dzi dwr dwi : Vec4} {I J : CJet4}
    (hz : CJet4Ok Δ t z dzr dzi I) (hw : CJet4Ok Δ t w dwr dwi J) :
    ∃ r i, CJet4Ok Δ t (fun ξ => z ξ * w ξ) r i (cj4Mul I J) :=
  ⟨_, _, ⟨by simpa [Complex.mul_re, cj4Mul] using j4Sub_ok (j4Mul_ok hz.1 hw.1) (j4Mul_ok hz.2 hw.2),
          by simpa [Complex.mul_im, cj4Mul] using j4Add_ok (j4Mul_ok hz.1 hw.2) (j4Mul_ok hz.2 hw.1)⟩⟩

private lemma cj4Sq_ok {Δ : Vec4} {t : ℝ} {z : ℝ → ℂ} {dzr dzi : Vec4} {I : CJet4}
    (hz : CJet4Ok Δ t z dzr dzi I) :
    ∃ r i, CJet4Ok Δ t (fun ξ => z ξ ^ 2) r i (cj4Sq I) :=
  ⟨_, _, ⟨jet4Ok_congr (j4Sub_ok (j4Sq_ok hz.1) (j4Sq_ok hz.2)) fun ξ => by simp [sq, Complex.mul_re],
          jet4Ok_congr (j4ScaleNat_ok (j4Mul_ok hz.1 hz.2) 2) fun ξ => by simp [sq, Complex.mul_im]; ring⟩⟩

private lemma cj4Div2_ok {Δ : Vec4} {t : ℝ} {z : ℝ → ℂ} {dzr dzi : Vec4} {I : CJet4}
    (hz : CJet4Ok Δ t z dzr dzi I) :
    ∃ r i, CJet4Ok Δ t (fun ξ => z ξ / 2) r i (cj4Div2 I) :=
  ⟨_, _, ⟨jet4Ok_congr (j4Div2_ok hz.1) fun ξ => by rw [div_eq_mul_inv]; simp; ring,
          jet4Ok_congr (j4Div2_ok hz.2) fun ξ => by rw [div_eq_mul_inv]; simp; ring⟩⟩

private lemma cj4Div8_ok {Δ : Vec4} {t : ℝ} {z : ℝ → ℂ} {dzr dzi : Vec4} {I : CJet4}
    (hz : CJet4Ok Δ t z dzr dzi I) :
    ∃ r i, CJet4Ok Δ t (fun ξ => z ξ / 8) r i (cj4Div8 I) :=
  ⟨_, _, ⟨jet4Ok_congr (j4Div8_ok hz.1) fun ξ => by rw [div_eq_mul_inv]; simp; ring,
          jet4Ok_congr (j4Div8_ok hz.2) fun ξ => by rw [div_eq_mul_inv]; simp; ring⟩⟩

private theorem evalBEGammaJet4_sound {Δ : Vec4} {t : ℝ}
    {sVal uVal vVal : ℝ} {sI uI vI : Iv}
    {Df Sf ga1f ga2f : ℝ → ℂ}
    {dDr dDi dSr dSi : Vec4} {DJ SJ : CJet4}
    {ga1rI ga1iI ga2rI ga2iI g1r3I g1i3I g2r4I g2i4I : Iv}
    {dg1r3 dg1i3 dg2r4 dg2i4 : ℝ}
    (hs : inIv sVal sI) (hu : inIv uVal uI) (hv : inIv vVal vI)
    (hD : CJet4Ok Δ t Df dDr dDi DJ) (hS : CJet4Ok Δ t Sf dSr dSi SJ)
    (hga1r : inIv (ga1f t).re ga1rI) (hga1i : inIv (ga1f t).im ga1iI)
    (hga2r : inIv (ga2f t).re ga2rI) (hga2i : inIv (ga2f t).im ga2iI)
    (hg1r3 : inIv dg1r3 g1r3I) (hg1i3 : inIv dg1i3 g1i3I)
    (hg2r4 : inIv dg2r4 g2r4I) (hg2i4 : inIv dg2i4 g2i4I)
    (hdga1r : HasDerivAt (fun ξ => (ga1f ξ).re) (dg1r3 * Δ.2.2.1) t)
    (hdga1i : HasDerivAt (fun ξ => (ga1f ξ).im) (dg1i3 * Δ.2.2.1) t)
    (hdga2r : HasDerivAt (fun ξ => (ga2f ξ).re) (dg2r4 * Δ.2.2.2) t)
    (hdga2i : HasDerivAt (fun ξ => (ga2f ξ).im) (dg2i4 * Δ.2.2.2) t)
    (hok : (evalBEGammaJet4 sI uI vI DJ SJ ga1rI ga1iI ga2rI ga2iI g1r3I g1i3I g2r4I g2i4I).2 = true) :
    let res := (evalBEGammaJet4 sI uI vI DJ SJ ga1rI ga1iI ga2rI ga2iI g1r3I g1i3I g2r4I g2i4I).1
    let g11rJ := res.1; let g11iJ := res.2.1; let g21rJ := res.2.2.1; let g21iJ := res.2.2.2
    let rhof : ℝ → ℂ := fun ξ => (ga1f ξ - ga2f ξ) / Df ξ
    let Q1f : ℝ → ℂ := fun ξ => Sf ξ / 2 - rhof ξ
    let Ef : ℝ → ℂ := fun ξ => (ga1f ξ + ga2f ξ) / 2 - rhof ξ * Q1f ξ
    let D2_8f : ℝ → ℂ := fun ξ => Df ξ ^ 2 / 8
    let tdqf : ℝ → ℂ := fun ξ => D2_8f ξ * Q1f ξ
    let tref : ℝ → ℂ := fun ξ => rhof ξ * Ef ξ
    (∃ d : Vec4, inIv (tConst ^ 2 * sVal - (D2_8f t).re + (Ef t).re) g11rJ.1 ∧
      inIv d.1 g11rJ.2.1 ∧ inIv d.2.1 g11rJ.2.2.1 ∧ inIv d.2.2.1 g11rJ.2.2.2.1 ∧ inIv d.2.2.2 g11rJ.2.2.2.2 ∧
      HasDerivAt (fun ξ => (Ef ξ).re - (D2_8f ξ).re) (dot4 d Δ) t) ∧
    (∃ d : Vec4, inIv ((Ef t).im - (D2_8f t).im) g11iJ.1 ∧
      inIv d.1 g11iJ.2.1 ∧ inIv d.2.1 g11iJ.2.2.1 ∧ inIv d.2.2.1 g11iJ.2.2.2.1 ∧ inIv d.2.2.2 g11iJ.2.2.2.2 ∧
      HasDerivAt (fun ξ => (Ef ξ).im - (D2_8f ξ).im) (dot4 d Δ) t) ∧
    (∃ d : Vec4, inIv (-(tConst ^ 3 * uVal) - (tdqf t).re + (tref t).re) g21rJ.1 ∧
      inIv d.1 g21rJ.2.1 ∧ inIv d.2.1 g21rJ.2.2.1 ∧ inIv d.2.2.1 g21rJ.2.2.2.1 ∧ inIv d.2.2.2 g21rJ.2.2.2.2 ∧
      HasDerivAt (fun ξ => (tref ξ).re - (tdqf ξ).re) (dot4 d Δ) t) ∧
    (∃ d : Vec4, inIv (-(tConst ^ 3 * vVal) - (tdqf t).im + (tref t).im) g21iJ.1 ∧
      inIv d.1 g21iJ.2.1 ∧ inIv d.2.1 g21iJ.2.2.1 ∧ inIv d.2.2.1 g21iJ.2.2.2.1 ∧ inIv d.2.2.2 g21iJ.2.2.2.2 ∧
      HasDerivAt (fun ξ => (tref ξ).im - (tdqf ξ).im) (dot4 d Δ) t) := by
  suffices h : ∀ out, out = evalBEGammaJet4 sI uI vI DJ SJ ga1rI ga1iI ga2rI ga2iI g1r3I g1i3I g2r4I g2i4I →
      out.2 = true →
      let res := out.1
      let g11rJ := res.1; let g11iJ := res.2.1; let g21rJ := res.2.2.1; let g21iJ := res.2.2.2
      let rhof : ℝ → ℂ := fun ξ => (ga1f ξ - ga2f ξ) / Df ξ
      let Q1f : ℝ → ℂ := fun ξ => Sf ξ / 2 - rhof ξ
      let Ef : ℝ → ℂ := fun ξ => (ga1f ξ + ga2f ξ) / 2 - rhof ξ * Q1f ξ
      let D2_8f : ℝ → ℂ := fun ξ => Df ξ ^ 2 / 8
      let tdqf : ℝ → ℂ := fun ξ => D2_8f ξ * Q1f ξ
      let tref : ℝ → ℂ := fun ξ => rhof ξ * Ef ξ
      (∃ d : Vec4, inIv (tConst ^ 2 * sVal - (D2_8f t).re + (Ef t).re) g11rJ.1 ∧
        inIv d.1 g11rJ.2.1 ∧ inIv d.2.1 g11rJ.2.2.1 ∧ inIv d.2.2.1 g11rJ.2.2.2.1 ∧ inIv d.2.2.2 g11rJ.2.2.2.2 ∧
        HasDerivAt (fun ξ => (Ef ξ).re - (D2_8f ξ).re) (dot4 d Δ) t) ∧
      (∃ d : Vec4, inIv ((Ef t).im - (D2_8f t).im) g11iJ.1 ∧
        inIv d.1 g11iJ.2.1 ∧ inIv d.2.1 g11iJ.2.2.1 ∧ inIv d.2.2.1 g11iJ.2.2.2.1 ∧ inIv d.2.2.2 g11iJ.2.2.2.2 ∧
        HasDerivAt (fun ξ => (Ef ξ).im - (D2_8f ξ).im) (dot4 d Δ) t) ∧
      (∃ d : Vec4, inIv (-(tConst ^ 3 * uVal) - (tdqf t).re + (tref t).re) g21rJ.1 ∧
        inIv d.1 g21rJ.2.1 ∧ inIv d.2.1 g21rJ.2.2.1 ∧ inIv d.2.2.1 g21rJ.2.2.2.1 ∧ inIv d.2.2.2 g21rJ.2.2.2.2 ∧
        HasDerivAt (fun ξ => (tref ξ).re - (tdqf ξ).re) (dot4 d Δ) t) ∧
      (∃ d : Vec4, inIv (-(tConst ^ 3 * vVal) - (tdqf t).im + (tref t).im) g21iJ.1 ∧
        inIv d.1 g21iJ.2.1 ∧ inIv d.2.1 g21iJ.2.2.1 ∧ inIv d.2.2.1 g21iJ.2.2.2.1 ∧ inIv d.2.2.2 g21iJ.2.2.2.2 ∧
        HasDerivAt (fun ξ => (tref ξ).im - (tdqf ξ).im) (dot4 d Δ) t) from
    h _ rfl hok
  intro out hout hok
  unfold evalBEGammaJet4 at hout
  dsimp only at hout
  set denJ := j4Add (j4Sq DJ.1) (j4Sq DJ.2)
  cases hden0 : intBle denJ.1.1 0
  · rw [hden0] at hout; dsimp only at hout
    simp only [intBle_eq, decide_eq_false_iff_not, not_le] at hden0
    set invDenJ := j4Inv denJ
    set gmr0I := ivSub ga1rI ga2rI
    set gmi0I := ivSub ga1iI ga2iI
    set gmD1J := j4Add (j4MulSparse gmr0I g1r3I (ivNeg g2r4I) DJ.1) (j4MulSparse gmi0I g1i3I (ivNeg g2i4I) DJ.2)
    set gmD2J := j4Sub (j4MulSparse gmi0I g1i3I (ivNeg g2i4I) DJ.1) (j4MulSparse gmr0I g1r3I (ivNeg g2r4I) DJ.2)
    set rhoJ : CJet4 := (j4Mul gmD1J invDenJ, j4Mul gmD2J invDenJ)
    set Q1J := cj4Sub (cj4Div2 SJ) rhoJ
    set rQJ := cj4Mul rhoJ Q1J
    set EJ : CJet4 :=
      ((ivSub (ivDiv2 (ivAdd ga1rI ga2rI)) rQJ.1.1, ivNeg rQJ.1.2.1, ivNeg rQJ.1.2.2.1,
        ivSub (ivDiv2 g1r3I) rQJ.1.2.2.2.1, ivSub (ivDiv2 g2r4I) rQJ.1.2.2.2.2),
       (ivSub (ivDiv2 (ivAdd ga1iI ga2iI)) rQJ.2.1, ivNeg rQJ.2.2.1, ivNeg rQJ.2.2.2.1,
        ivSub (ivDiv2 g1i3I) rQJ.2.2.2.2.1, ivSub (ivDiv2 g2i4I) rQJ.2.2.2.2.2))
    set D2_8J := cj4Div8 (cj4Sq DJ)
    set sT2I := ivMulPos sI T2_IV
    set g11rJ : Jet4 :=
      (ivAdd (ivSub sT2I D2_8J.1.1) EJ.1.1, ivSub EJ.1.2.1 D2_8J.1.2.1, ivSub EJ.1.2.2.1 D2_8J.1.2.2.1,
       ivSub EJ.1.2.2.2.1 D2_8J.1.2.2.2.1, ivSub EJ.1.2.2.2.2 D2_8J.1.2.2.2.2)
    set g11iJ : Jet4 := j4Sub EJ.2 D2_8J.2
    set tdqJ := cj4Mul D2_8J Q1J
    set treJ := cj4Mul rhoJ EJ
    set uT3I := ivNeg (ivMulPos uI T3_IV)
    set vT3I := ivNeg (ivMulPos vI T3_IV)
    set g21rJ : Jet4 :=
      (ivAdd (ivSub uT3I tdqJ.1.1) treJ.1.1, ivSub treJ.1.2.1 tdqJ.1.2.1, ivSub treJ.1.2.2.1 tdqJ.1.2.2.1,
       ivSub treJ.1.2.2.2.1 tdqJ.1.2.2.2.1, ivSub treJ.1.2.2.2.2 tdqJ.1.2.2.2.2)
    set g21iJ : Jet4 :=
      (ivAdd (ivSub vT3I tdqJ.2.1) treJ.2.1, ivSub treJ.2.2.1 tdqJ.2.2.1, ivSub treJ.2.2.2.1 tdqJ.2.2.2.1,
       ivSub treJ.2.2.2.2.1 tdqJ.2.2.2.2.1, ivSub treJ.2.2.2.2.2 tdqJ.2.2.2.2.2)
    rw [hout]; dsimp only
    let rhof : ℝ → ℂ := fun ξ => (ga1f ξ - ga2f ξ) / Df ξ
    let Q1f : ℝ → ℂ := fun ξ => Sf ξ / 2 - rhof ξ
    let Ef : ℝ → ℂ := fun ξ => (ga1f ξ + ga2f ξ) / 2 - rhof ξ * Q1f ξ
    let D2_8f : ℝ → ℂ := fun ξ => Df ξ ^ 2 / 8
    let tdqf : ℝ → ℂ := fun ξ => D2_8f ξ * Q1f ξ
    let tref : ℝ → ℂ := fun ξ => rhof ξ * Ef ξ
    have hden : Jet4Ok Δ t (fun ξ => (Df ξ).re ^ 2 + (Df ξ).im ^ 2) _ denJ :=
      j4Add_ok (j4Sq_ok hD.1) (j4Sq_ok hD.2)
    have hinv : Jet4Ok Δ t (fun ξ => ((Df ξ).re ^ 2 + (Df ξ).im ^ 2)⁻¹) _ invDenJ :=
      j4Inv_ok hden hden0
    have hdgmr : HasDerivAt (fun ξ => (ga1f ξ).re - (ga2f ξ).re) (dg1r3 * Δ.2.2.1 + (-dg2r4) * Δ.2.2.2) t :=
      (hdga1r.fun_sub hdga2r).congr_deriv (by ring)
    have hdgmi : HasDerivAt (fun ξ => (ga1f ξ).im - (ga2f ξ).im) (dg1i3 * Δ.2.2.1 + (-dg2i4) * Δ.2.2.2) t :=
      (hdga1i.fun_sub hdga2i).congr_deriv (by ring)
    have hgmD1 : Jet4Ok Δ t (fun ξ => ((ga1f ξ).re - (ga2f ξ).re) * (Df ξ).re +
        ((ga1f ξ).im - (ga2f ξ).im) * (Df ξ).im) _ gmD1J :=
      j4Add_ok (j4MulSparse_ok (inIv_sub hga1r hga2r) hg1r3 (inIv_neg hg2r4) hdgmr hD.1)
        (j4MulSparse_ok (inIv_sub hga1i hga2i) hg1i3 (inIv_neg hg2i4) hdgmi hD.2)
    have hgmD2 : Jet4Ok Δ t (fun ξ => ((ga1f ξ).im - (ga2f ξ).im) * (Df ξ).re -
        ((ga1f ξ).re - (ga2f ξ).re) * (Df ξ).im) _ gmD2J :=
      j4Sub_ok (j4MulSparse_ok (inIv_sub hga1i hga2i) hg1i3 (inIv_neg hg2i4) hdgmi hD.1)
        (j4MulSparse_ok (inIv_sub hga1r hga2r) hg1r3 (inIv_neg hg2r4) hdgmr hD.2)
    have hrho : ∃ r i, CJet4Ok Δ t rhof r i rhoJ :=
      ⟨_, _, ⟨jet4Ok_congr (j4Mul_ok hgmD1 hinv) fun ξ => by
                dsimp only [rhof]; rw [div_eq_mul_inv, Complex.inv_def, Complex.normSq_apply]
                simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
                  Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, sq]; ring,
              jet4Ok_congr (j4Mul_ok hgmD2 hinv) fun ξ => by
                dsimp only [rhof]; rw [div_eq_mul_inv, Complex.inv_def, Complex.normSq_apply]
                simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
                  Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, sq]; ring⟩⟩
    obtain ⟨_, _, hrho⟩ := hrho
    obtain ⟨_, _, hS2⟩ := cj4Div2_ok hS
    obtain ⟨_, _, hQ1⟩ : ∃ r i, CJet4Ok Δ t Q1f r i Q1J := cj4Sub_ok hS2 hrho
    obtain ⟨drQr, drQi, hrQ⟩ := cj4Mul_ok hrho hQ1
    have hE1 : Jet4Ok Δ t (fun ξ => (Ef ξ).re)
        (-drQr.1, -drQr.2.1, dg1r3 / 2 - drQr.2.2.1, dg2r4 / 2 - drQr.2.2.2) EJ.1 := by
      have hre : ∀ ξ, (Ef ξ).re = ((ga1f ξ).re + (ga2f ξ).re) / 2 - (rhof ξ * Q1f ξ).re := fun ξ => by
        dsimp only [Ef]; rw [Complex.sub_re, div_eq_mul_inv]; simp [Complex.mul_re]; ring
      refine jet4Ok_congr ?_ hre
      refine ⟨inIv_sub (inIv_div2 (inIv_add hga1r hga2r)) hrQ.1.1,
        inIv_neg hrQ.1.2.1, inIv_neg hrQ.1.2.2.1,
        inIv_sub (inIv_div2 hg1r3) hrQ.1.2.2.2.1,
        inIv_sub (inIv_div2 hg2r4) hrQ.1.2.2.2.2.1, ?_⟩
      exact (((hdga1r.fun_add hdga2r).div_const 2).fun_sub hrQ.1.2.2.2.2.2).congr_deriv (by unfold dot4; ring)
    have hE2 : Jet4Ok Δ t (fun ξ => (Ef ξ).im)
        (-drQi.1, -drQi.2.1, dg1i3 / 2 - drQi.2.2.1, dg2i4 / 2 - drQi.2.2.2) EJ.2 := by
      have him : ∀ ξ, (Ef ξ).im = ((ga1f ξ).im + (ga2f ξ).im) / 2 - (rhof ξ * Q1f ξ).im := fun ξ => by
        dsimp only [Ef]; rw [Complex.sub_im, div_eq_mul_inv]; simp [Complex.mul_im]; ring
      refine jet4Ok_congr ?_ him
      refine ⟨inIv_sub (inIv_div2 (inIv_add hga1i hga2i)) hrQ.2.1,
        inIv_neg hrQ.2.2.1, inIv_neg hrQ.2.2.2.1,
        inIv_sub (inIv_div2 hg1i3) hrQ.2.2.2.2.1,
        inIv_sub (inIv_div2 hg2i4) hrQ.2.2.2.2.2.1, ?_⟩
      exact (((hdga1i.fun_add hdga2i).div_const 2).fun_sub hrQ.2.2.2.2.2.2).congr_deriv (by unfold dot4; ring)
    have hE : CJet4Ok Δ t Ef _ _ EJ := ⟨hE1, hE2⟩
    obtain ⟨_, _, hD2⟩ := cj4Sq_ok hD
    obtain ⟨_, _, hD2_8⟩ : ∃ r i, CJet4Ok Δ t D2_8f r i D2_8J := cj4Div8_ok hD2
    obtain ⟨_, _, htdq⟩ : ∃ r i, CJet4Ok Δ t tdqf r i tdqJ := cj4Mul_ok hD2_8 hQ1
    obtain ⟨_, _, htre⟩ : ∃ r i, CJet4Ok Δ t tref r i treJ := cj4Mul_ok hrho hE
    have hg11r_sub := j4Sub_ok hE.1 hD2_8.1
    have hg11i_sub := j4Sub_ok hE.2 hD2_8.2
    have hg21r_sub := j4Sub_ok htre.1 htdq.1
    have hg21i_sub := j4Sub_ok htre.2 htdq.2
    have hsT2 : inIv (tConst ^ 2 * sVal) sT2I := by
      convert inIv_mulPos hs t2Const_in_T2_IV (by decide) using 1; ring
    have huT3 : inIv (-(tConst ^ 3 * uVal)) uT3I := by
      convert inIv_neg (inIv_mulPos hu t3Const_in_T3_IV (by decide)) using 1; ring
    have hvT3 : inIv (-(tConst ^ 3 * vVal)) vT3I := by
      convert inIv_neg (inIv_mulPos hv t3Const_in_T3_IV (by decide)) using 1; ring
    refine ⟨⟨_, inIv_add (inIv_sub hsT2 hD2_8.1.1) hE.1.1,
              hg11r_sub.2.1, hg11r_sub.2.2.1, hg11r_sub.2.2.2.1, hg11r_sub.2.2.2.2.1, hg11r_sub.2.2.2.2.2⟩,
            ⟨_, hg11i_sub.1,
              hg11i_sub.2.1, hg11i_sub.2.2.1, hg11i_sub.2.2.2.1, hg11i_sub.2.2.2.2.1, hg11i_sub.2.2.2.2.2⟩,
            ⟨_, inIv_add (inIv_sub huT3 htdq.1.1) htre.1.1,
              hg21r_sub.2.1, hg21r_sub.2.2.1, hg21r_sub.2.2.2.1, hg21r_sub.2.2.2.2.1, hg21r_sub.2.2.2.2.2⟩,
            ⟨_, inIv_add (inIv_sub hvT3 htdq.2.1) htre.2.1,
              hg21i_sub.2.1, hg21i_sub.2.2.1, hg21i_sub.2.2.2.1, hg21i_sub.2.2.2.2.1, hg21i_sub.2.2.2.2.2⟩⟩
  · rw [hden0] at hout; dsimp only at hout; rw [hout] at hok; exact absurd hok (by decide)

private lemma deriv_al1_re_4 (A dA ex ey dpx dpy dpt f1 dx dy dt1 dt2 : ℝ) :
    dA * (dpx * dx + dpy * dy + dpt * (f1 * dt1)) * ex + A * (-ey * (f1 * dt1)) =
    dA * dpx * ex * dx + dA * dpy * ex * dy + (dA * (dpt * f1) * ex + A * (-ey * f1)) * dt1 + 0 * dt2 := by ring

private lemma deriv_al1_im_4 (A dA ex ey dpx dpy dpt f1 dx dy dt1 dt2 : ℝ) :
    -(dA * (dpx * dx + dpy * dy + dpt * (f1 * dt1)) * ey + A * (ex * (f1 * dt1))) =
    -(dA * dpx * ey) * dx + -(dA * dpy * ey) * dy + -(dA * (dpt * f1) * ey + A * (ex * f1)) * dt1 + 0 * dt2 := by ring

private lemma deriv_al2_re_4 (A dA ex ey dpx dpy dpt f2 dx dy dt1 dt2 : ℝ) :
    dA * (dpx * dx + dpy * dy + dpt * (f2 * dt2)) * ex + A * (-ey * (f2 * dt2)) =
    dA * dpx * ex * dx + dA * dpy * ex * dy + 0 * dt1 + (dA * (dpt * f2) * ex + A * (-ey * f2)) * dt2 := by ring

private lemma deriv_al2_im_4 (A dA ex ey dpx dpy dpt f2 dx dy dt1 dt2 : ℝ) :
    -(dA * (dpx * dx + dpy * dy + dpt * (f2 * dt2)) * ey + A * (ex * (f2 * dt2))) =
    -(dA * dpx * ey) * dx + -(dA * dpy * ey) * dy + 0 * dt1 + -(dA * (dpt * f2) * ey + A * (ex * f2)) * dt2 := by ring

private lemma dot4_sub_sparse (a1 a2 a3 b1 b2 b4 dx dy dt1 dt2 : ℝ) :
    (a1 * dx + a2 * dy + a3 * dt1 + 0 * dt2) - (b1 * dx + b2 * dy + 0 * dt1 + b4 * dt2) =
    (a1 - b1) * dx + (a2 - b2) * dy + a3 * dt1 + (-b4) * dt2 := by ring

private lemma dot4_add_sparse (a1 a2 a3 b1 b2 b4 dx dy dt1 dt2 : ℝ) :
    (a1 * dx + a2 * dy + a3 * dt1 + 0 * dt2) + (b1 * dx + b2 * dy + 0 * dt1 + b4 * dt2) =
    (a1 + b1) * dx + (a2 + b2) * dy + a3 * dt1 + b4 * dt2 := by ring

private lemma evalBEReal_eq_split (s u v : ℝ) (al1 al2 ga1 ga2 : ℂ) :
    let D := al1 - al2; let S := al1 + al2
    let gp := ga1 + ga2; let gm := ga1 - ga2
    let r_be := gm / D; let Q1 := S / 2 - r_be; let E := gp / 2 - r_be * Q1
    let D2_8 := D ^ 2 / 8; let tdq := D2_8 * Q1; let tre := r_be * E
    let gm11 := ((tConst ^ 2 * s : ℝ) : ℂ) - D2_8 + E
    let gm21 := -((tConst ^ 3 : ℝ) : ℂ) * (⟨u, v⟩ : ℂ) - tdq + tre
    ‖gm11‖ ^ 2 + 2 * ‖gm21‖ ^ 2 - 1 =
    (tConst ^ 2 * s + (E.re - D2_8.re)) ^ 2 + (E.im - D2_8.im) ^ 2 +
    2 * ((-(tConst ^ 3 * u) + (tre.re - tdq.re)) ^ 2 + (-(tConst ^ 3 * v) + (tre.im - tdq.im)) ^ 2) - 1 := by
  dsimp only
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma add_sub_swap_r (a b c : ℝ) : a + (b - c) = a - c + b := by ring

private lemma deriv_be6d_combine
    (g11r g11i g21r g21i
     a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 e0 e1 e2 e3
     dcx0 dcx1 dcx2 dcy0 dcy1 dcy2 t2 t3 d0 d1 d2 dd dt1 dt2 : ℝ) :
    let dx := dcx0 * (d0 * (1 / 768)) + dcx1 * (d1 * (1 / 24)) + dcx2 * (d2 * (1 / 24)) + dd
    let dy := dcy0 * (d0 * (1 / 768)) + dcy1 * (d1 * (1 / 24)) + dcy2 * (d2 * (1 / 24))
    let g11r2 := 2 * g11r; let g11i2 := 2 * g11i; let g21r4 := 4 * g21r; let g21i4 := 4 * g21i
    g11r2 * (t2 * (d0 * (1 / 768)) + (a0 * dx + a1 * dy + a2 * dt1 + a3 * dt2)) +
    g11i2 * (b0 * dx + b1 * dy + b2 * dt1 + b3 * dt2) +
    2 * (2 * g21r * (-(t3 * (d1 * (1 / 24))) + (c0 * dx + c1 * dy + c2 * dt1 + c3 * dt2)) +
         2 * g21i * (-(t3 * (d2 * (1 / 24))) + (e0 * dx + e1 * dy + e2 * dt1 + e3 * dt2))) =
    ((g11r2 * (t2 + (a0 * dcx0 + a1 * dcy0)) + g11i2 * (b0 * dcx0 + b1 * dcy0) +
      (g21r4 * (c0 * dcx0 + c1 * dcy0) + g21i4 * (e0 * dcx0 + e1 * dcy0))) * (1 / 768)) * d0 +
    ((g11r2 * (a0 * dcx1 + a1 * dcy1) + g11i2 * (b0 * dcx1 + b1 * dcy1) +
      (g21r4 * (-t3 + (c0 * dcx1 + c1 * dcy1)) + g21i4 * (e0 * dcx1 + e1 * dcy1))) * (1 / 24)) * d1 +
    ((g11r2 * (a0 * dcx2 + a1 * dcy2) + g11i2 * (b0 * dcx2 + b1 * dcy2) +
      (g21r4 * (c0 * dcx2 + c1 * dcy2) + g21i4 * (-t3 + (e0 * dcx2 + e1 * dcy2)))) * (1 / 24)) * d2 +
    (g11r2 * a0 + g11i2 * b0 + (g21r4 * c0 + g21i4 * e0)) * dd +
    (g11r2 * a2 + g11i2 * b2 + (g21r4 * c2 + g21i4 * e2)) * dt1 +
    (g11r2 * a3 + g11i2 * b3 + (g21r4 * c3 + g21i4 * e3)) * dt2 := by
  dsimp only; ring

theorem checkSlideBE6D_sound {u0I u1I u2I dI t1I t2I : Iv}
    (hok : checkSlideBE6D u0I u1I u2I dI t1I t2I = true)
    {u0 u1 u2 d τ₁ τ₂ : ℝ}
    (hu0 : inIv u0 u0I) (hu1 : inIv u1 u1I) (hu2 : inIv u2 u2I)
    (hd : inIv d dI) (ht1 : inIv τ₁ t1I) (ht2 : inIv τ₂ t2I) :
    let s := (255 / 768 : ℝ) + u0 * (1 / 768)
    let u := u1 * (1 / 24)
    let v := u2 * (1 / 24)
    let c := centerW26Real s u v
    let e1 := arcUnitReal 0 τ₁
    let e2 := arcUnitReal 2 τ₂
    let p1 := polarPHiReal (c.1 + d) c.2 e1.1 e1.2
    let p2 := polarPHiReal (c.1 + d) c.2 e2.1 e2.2
    0 < evalBEReal s u v e1.1 e1.2 p1 e2.1 e2.2 p2 := by
  have hO := ONE_pos_real
  unfold checkSlideBE6D at hok
  dsimp -zeta -zetaHave only at hok
  extract_lets sI0 uI0 vI0 cxdI0 kap1I dp1xI dp1yI f1I dp1_4I kap2I dp2xI dp2yI f2I dp2_5I
    ip1I ip2I A1I A2I dA1I dA2I dA1xI dA1yI dA1_4I dA2xI dA2yI dA2_5I
    de1x_4I de1y_4I de2x_5I de2y_5I
    a1r0I a1r1I a1r2I a1r3I a1i0I a1i1I a1i2I a1i3I
    a2r0I a2r1I a2r2I a2r4I a2i0I a2i1I a2i2I a2i4I
    DJ SJ ga1rI ga1iI ga2rI ga2iI g1r3I g1i3I g2r4I g2i4I
    g11r2I g11i2I g21r4I g21i4I g3I g4I g5I
    g11r_dsI g11i_dsI g21r_dsI g21i_dsI g0I
    g11r_duI g11i_duI g21r_duI g21i_duI g1I
    g11r_dvI g11i_dvI g21r_dvI g21i_dvI g2I
    smI umI vmI cxm_dI p1mI p2mI E_nat at hok
  split at hok
  · exact absurd hok (by decide)
  · rename_i hguard
    simp only [intBlt_eq, intBle_eq, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, not_le] at hguard
    let cgI0 := centerW26Grad sI0 uI0 vI0
    let a1I0 := arcUnitVal 0 t1I
    let a2I0 := arcUnitVal 2 t2I
    let p1I0 := polarPHiVal cxdI0 cgI0.2.1 a1I0.1 a1I0.2.1
    let p2I0 := polarPHiVal cxdI0 cgI0.2.1 a2I0.1 a2I0.2.1
    have hp1_pos : 0 < p1I0.1.1 := hguard.1.1.1.2
    have hp2_pos : 0 < p2I0.1.1 := hguard.1.2
    split at hok
    · exact absurd hok (by decide)
    · rename_i hcore_ok
      obtain ⟨hm0_pt, hm0_in, hbm0⟩ := baumannMin_sound (G := g0I) hu0
      obtain ⟨hm1_pt, hm1_in, hbm1⟩ := baumannMin_sound (G := g1I) hu1
      obtain ⟨hm2_pt, hm2_in, hbm2⟩ := baumannMin_sound (G := g2I) hu2
      obtain ⟨hmd_pt, hmd_in, hbmd⟩ := baumannMin_sound (G := g3I) hd
      obtain ⟨hmt1_pt, hmt1_in, hbmt1⟩ := baumannMin_sound (G := g4I) ht1
      obtain ⟨hmt2_pt, hmt2_in, hbmt2⟩ := baumannMin_sound (G := g5I) ht2
      let b0 := baumannMin u0I g0I
      let b1 := baumannMin u1I g1I
      let b2 := baumannMin u2I g2I
      let bd := baumannMin dI g3I
      let bt1 := baumannMin t1I g4I
      let bt2 := baumannMin t2I g5I
      let m0 : ℝ := (b0.1 : ℝ) / (ONE : ℝ)
      let m1 : ℝ := (b1.1 : ℝ) / (ONE : ℝ)
      let m2 : ℝ := (b2.1 : ℝ) / (ONE : ℝ)
      let md : ℝ := (bd.1 : ℝ) / (ONE : ℝ)
      let mt1 : ℝ := (bt1.1 : ℝ) / (ONE : ℝ)
      let mt2 : ℝ := (bt2.1 : ℝ) / (ONE : ℝ)
      let γ0 : ℝ → ℝ := fun t => m0 + t * (u0 - m0)
      let γ1 : ℝ → ℝ := fun t => m1 + t * (u1 - m1)
      let γ2 : ℝ → ℝ := fun t => m2 + t * (u2 - m2)
      let γd : ℝ → ℝ := fun t => md + t * (d - md)
      let γt1 : ℝ → ℝ := fun t => mt1 + t * (τ₁ - mt1)
      let γt2 : ℝ → ℝ := fun t => mt2 + t * (τ₂ - mt2)
      let φ : ℝ → ℝ := fun t =>
        let st := (255 / 768 : ℝ) + γ0 t * (1 / 768); let ut := γ1 t * (1 / 24); let vt := γ2 t * (1 / 24)
        let ct := centerW26Real st ut vt
        let e1t := arcUnitReal 0 (γt1 t); let e2t := arcUnitReal 2 (γt2 t)
        let p1t := polarPHiReal (ct.1 + γd t) ct.2 e1t.1 e1t.2
        let p2t := polarPHiReal (ct.1 + γd t) ct.2 e2t.1 e2t.2
        evalBEReal st ut vt e1t.1 e1t.2 p1t e2t.1 e2t.2 p2t
      have hex_d : ∀ t ∈ Icc (0 : ℝ) 1, ∃ dφ : ℝ, -((E_nat : ℝ) / (ONE : ℝ)) ≤ dφ ∧ HasDerivAt φ dφ t := by
        intro t ht
        have hγ0 := inIv_seg hu0 hm0_in ht; have hγ1 := inIv_seg hu1 hm1_in ht
        have hγ2 := inIv_seg hu2 hm2_in ht; have hγd := inIv_seg hd hmd_in ht
        have hγt1 := inIv_seg ht1 hmt1_in ht; have hγt2 := inIv_seg ht2 hmt2_in ht
        let sf : ℝ → ℝ := fun ξ => (255 / 768 : ℝ) + γ0 ξ * (1 / 768)
        let uf : ℝ → ℝ := fun ξ => γ1 ξ * (1 / 24)
        let vf : ℝ → ℝ := fun ξ => γ2 ξ * (1 / 24)
        let cf : ℝ → ℝ × ℝ := fun ξ => centerW26Real (sf ξ) (uf ξ) (vf ξ)
        let e1f : ℝ → ℝ × ℝ := fun ξ => arcUnitReal 0 (γt1 ξ)
        let e2f : ℝ → ℝ × ℝ := fun ξ => arcUnitReal 2 (γt2 ξ)
        let p1f : ℝ → ℝ := fun ξ => polarPHiReal ((cf ξ).1 + γd ξ) (cf ξ).2 (e1f ξ).1 (e1f ξ).2
        let p2f : ℝ → ℝ := fun ξ => polarPHiReal ((cf ξ).1 + γd ξ) (cf ξ).2 (e2f ξ).1 (e2f ξ).2
        have hs : inIv (sf t) sI0 := inIv_add S_LO_sound (inIv_mulPos hγ0 S_W_sound (by decide))
        have hu : inIv (uf t) uI0 := inIv_mulPos hγ1 U_W_sound (by decide)
        have hv : inIv (vf t) vI0 := inIv_mulPos hγ2 V_W_sound (by decide)
        have hcg := centerW26Grad_sound hs hu hv
        have ha1 := arcUnitVal_sound 0 hγt1; have ha2 := arcUnitVal_sound 2 hγt2
        have hcxd : inIv ((cf t).1 + γd t) cxdI0 := inIv_add hcg.1 hγd
        have hp1 := polarPHiVal_sound hcxd hcg.2.1 ha1.1 ha1.2.1
        have hp2 := polarPHiVal_sound hcxd hcg.2.1 ha2.1 ha2.2.1
        have hf1_nn : 0 ≤ f1I.1 := by
          dsimp only [f1I, ivScaleNat]; rw [intMulNat_eq]; exact mul_nonneg ha1.2.2.2 (by decide)
        have hf2_nn : 0 ≤ f2I.1 := by
          dsimp only [f2I, ivScaleNat]; rw [intMulNat_eq]; exact mul_nonneg ha2.2.2.2 (by decide)
        have hf1 : inIv (2 * (1 + γt1 t ^ 2)⁻¹) f1I := by simpa [f1I] using inIv_scaleNat ha1.2.2.1 2
        have hf2 : inIv (2 * (1 + γt2 t ^ 2)⁻¹) f2I := by simpa [f2I] using inIv_scaleNat ha2.2.2.1 2
        have hkap1 : inIv _ kap1I := inIv_neg (inIv_mul (inIv_mulPos hp1.2.2.1 C1_R_sound (by decide))
          (inIv_add inIv_one (inIv_mulPos hp1.2.2.2 C1_2R2_sound (by decide))))
        have hkap2 : inIv _ kap2I := inIv_neg (inIv_mul (inIv_mulPos hp2.2.2.1 C1_R_sound (by decide))
          (inIv_add inIv_one (inIv_mulPos hp2.2.2.2 C1_2R2_sound (by decide))))
        have hdp1x : inIv _ dp1xI := inIv_add ha1.1 (inIv_mul hkap1 ha1.2.1)
        have hdp1y : inIv _ dp1yI := inIv_sub ha1.2.1 (inIv_mul hkap1 ha1.1)
        have hdp1_4 : inIv _ dp1_4I := inIv_mulPos (inIv_add (inIv_neg hp1.2.2.1) (inIv_mul hkap1 hp1.2.1)) hf1 hf1_nn
        have hdp2x : inIv _ dp2xI := inIv_add ha2.1 (inIv_mul hkap2 ha2.2.1)
        have hdp2y : inIv _ dp2yI := inIv_sub ha2.2.1 (inIv_mul hkap2 ha2.1)
        have hdp2_5 : inIv _ dp2_5I := inIv_mulPos (inIv_add (inIv_neg hp2.2.2.1) (inIv_mul hkap2 hp2.2.1)) hf2 hf2_nn
        have hip1 : inIv (p1f t)⁻¹ ip1I := inIv_inv hp1.1 hp1_pos
        have hip2 : inIv (p2f t)⁻¹ ip2I := inIv_inv hp2.1 hp2_pos
        have hp1_pos_R : 0 < p1f t := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hp1_pos) hO) hp1.1.1
        have hp2_pos_R : 0 < p2f t := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hp2_pos) hO) hp2.1.1
        have hA1 : inIv (tConst / p1f t + (qConst / tConst) * p1f t) A1I := by
          convert inIv_add (inIv_mulPos hip1 tConst_in_T_IV (by decide)) (inIv_mulPos hp1.1 qtConst_in_QT_IV (by decide)) using 1
          rw [div_eq_mul_inv]; ring
        have hA2 : inIv (tConst / p2f t + (qConst / tConst) * p2f t) A2I := by
          convert inIv_add (inIv_mulPos hip2 tConst_in_T_IV (by decide)) (inIv_mulPos hp2.1 qtConst_in_QT_IV (by decide)) using 1
          rw [div_eq_mul_inv]; ring
        have hdA1 : inIv _ dA1I := inIv_sub qtConst_in_QT_IV (inIv_mulPos (inIv_sq hip1) tConst_in_T_IV (by decide))
        have hdA2 : inIv _ dA2I := inIv_sub qtConst_in_QT_IV (inIv_mulPos (inIv_sq hip2) tConst_in_T_IV (by decide))
        have hdA1x := inIv_mul hdA1 hdp1x
        have hdA1y := inIv_mul hdA1 hdp1y
        have hdA1_4 := inIv_mul hdA1 hdp1_4
        have hdA2x := inIv_mul hdA2 hdp2x
        have hdA2y := inIv_mul hdA2 hdp2y
        have hdA2_5 := inIv_mul hdA2 hdp2_5
        have hde1x := inIv_mulPos (inIv_neg ha1.2.1) hf1 hf1_nn
        have hde1y := inIv_mulPos ha1.1 hf1 hf1_nn
        have hde2x := inIv_mulPos (inIv_neg ha2.2.1) hf2 hf2_nn
        have hde2y := inIv_mulPos ha2.1 hf2 hf2_nn
        have hd0_t : HasDerivAt sf ((u0 - m0) * (1 / 768)) t := by
          simpa [sf] using (hasDerivAt_const t (255 / 768 : ℝ)).fun_add ((hasDerivAt_seg m0 u0 t).mul_const (1 / 768 : ℝ))
        have hd1_t : HasDerivAt uf ((u1 - m1) * (1 / 24)) t := (hasDerivAt_seg m1 u1 t).mul_const (1 / 24 : ℝ)
        have hd2_t : HasDerivAt vf ((u2 - m2) * (1 / 24)) t := (hasDerivAt_seg m2 u2 t).mul_const (1 / 24 : ℝ)
        have hdd_t := hasDerivAt_seg md d t
        have hdt1_t := hasDerivAt_seg mt1 τ₁ t
        have hdt2_t := hasDerivAt_seg mt2 τ₂ t
        have hc_t := hasDerivAt_centerW26_chain hd0_t hd1_t hd2_t
        have ha1_t := hasDerivAt_arcUnitReal 0 (γt1 t)
        have ha2_t := hasDerivAt_arcUnitReal 2 (γt2 t)
        have he1x_t : HasDerivAt (fun ξ => (e1f ξ).1) (-(e1f t).2 * (2 * (1 + γt1 t ^ 2)⁻¹ * (τ₁ - mt1))) t :=
          (ha1_t.1.comp t hdt1_t).congr_deriv (by ring)
        have he1y_t : HasDerivAt (fun ξ => (e1f ξ).2) ((e1f t).1 * (2 * (1 + γt1 t ^ 2)⁻¹ * (τ₁ - mt1))) t :=
          (ha1_t.2.comp t hdt1_t).congr_deriv (by ring)
        have he2x_t : HasDerivAt (fun ξ => (e2f ξ).1) (-(e2f t).2 * (2 * (1 + γt2 t ^ 2)⁻¹ * (τ₂ - mt2))) t :=
          (ha2_t.1.comp t hdt2_t).congr_deriv (by ring)
        have he2y_t : HasDerivAt (fun ξ => (e2f ξ).2) ((e2f t).1 * (2 * (1 + γt2 t ^ 2)⁻¹ * (τ₂ - mt2))) t :=
          (ha2_t.2.comp t hdt2_t).congr_deriv (by ring)
        have hp1_t := hasDerivAt_polarPHi_chain (ex := fun ξ => (e1f ξ).1) (ey := fun ξ => (e1f ξ).2)
          (hc_t.1.fun_add hdd_t) hc_t.2 he1x_t he1y_t
        have hp2_t := hasDerivAt_polarPHi_chain (ex := fun ξ => (e2f ξ).1) (ey := fun ξ => (e2f ξ).2)
          (hc_t.1.fun_add hdd_t) hc_t.2 he2x_t he2y_t
        have hA1_t := hasDerivAt_A_of_p hp1_t hp1_pos_R.ne'
        have hA2_t := hasDerivAt_A_of_p hp2_t hp2_pos_R.ne'
        let qqt := uf t ^ 2 + vf t ^ 2
        let A0t := (2 / 5 : ℝ) - qqt * (1 / 3) - sf t ^ 2 * (1 / 5)
        let B0t := (25 / 24 : ℝ) - qqt * (3 / 2) - sf t ^ 2 * (1 / 4)
        let dcx0 := ((2 / 5 : ℝ) - qqt * (1 / 3) - sf t ^ 2 * (3 / 5)) * uf t
        let dcx1 := sf t * (A0t - uf t ^ 2 * (2 / 3))
        let dcx2 := -(sf t * (uf t * vf t) * (2 / 3))
        let dcy0 := -(((25 / 24 : ℝ) - qqt * (3 / 2) - sf t ^ 2 * (3 / 4)) * vf t)
        let dcy1 := (3 : ℤ) * (sf t * (uf t * vf t))
        let dcy2 := -(sf t * (B0t - (3 : ℤ) * vf t ^ 2))
        let Δx := dcx0 * ((u0 - m0) * (1 / 768)) + dcx1 * ((u1 - m1) * (1 / 24)) + dcx2 * ((u2 - m2) * (1 / 24)) + (d - md)
        let Δy := dcy0 * ((u0 - m0) * (1 / 768)) + dcy1 * ((u1 - m1) * (1 / 24)) + dcy2 * ((u2 - m2) * (1 / 24))
        let Δ4 : Vec4 := (Δx, Δy, τ₁ - mt1, τ₂ - mt2)
        let al1f : ℝ → ℂ := fun ξ =>
          let A1t := tConst / p1f ξ + (qConst / tConst) * p1f ξ
          (⟨A1t * (e1f ξ).1, -(A1t * (e1f ξ).2)⟩ : ℂ)
        let al2f : ℝ → ℂ := fun ξ =>
          let A2t := tConst / p2f ξ + (qConst / tConst) * p2f ξ
          (⟨A2t * (e2f ξ).1, -(A2t * (e2f ξ).2)⟩ : ℂ)
        let Df : ℝ → ℂ := fun ξ => al1f ξ - al2f ξ
        let Sf : ℝ → ℂ := fun ξ => al1f ξ + al2f ξ
        let ga1f : ℝ → ℂ := fun ξ => (⟨qConst * ((e1f ξ).1 ^ 2 - (e1f ξ).2 ^ 2), qConst * (-2 * ((e1f ξ).1 * (e1f ξ).2))⟩ : ℂ)
        let ga2f : ℝ → ℂ := fun ξ => (⟨qConst * ((e2f ξ).1 ^ 2 - (e2f ξ).2 ^ 2), qConst * (-2 * ((e2f ξ).1 * (e2f ξ).2))⟩ : ℂ)
        have ha1r0 := inIv_mul hA1 ha1.1
        have ha1r1 := inIv_mul hdA1x ha1.1
        have ha1r2 := inIv_mul hdA1y ha1.1
        have ha1r3 := inIv_add (inIv_mul hdA1_4 ha1.1) (inIv_mul hA1 hde1x)
        have ha1i0 := inIv_neg (inIv_mul hA1 ha1.2.1)
        have ha1i1 := inIv_neg (inIv_mul hdA1x ha1.2.1)
        have ha1i2 := inIv_neg (inIv_mul hdA1y ha1.2.1)
        have ha1i3 := inIv_neg (inIv_add (inIv_mul hdA1_4 ha1.2.1) (inIv_mul hA1 hde1y))
        have ha2r0 := inIv_mul hA2 ha2.1
        have ha2r1 := inIv_mul hdA2x ha2.1
        have ha2r2 := inIv_mul hdA2y ha2.1
        have ha2r4 := inIv_add (inIv_mul hdA2_5 ha2.1) (inIv_mul hA2 hde2x)
        have ha2i0 := inIv_neg (inIv_mul hA2 ha2.2.1)
        have ha2i1 := inIv_neg (inIv_mul hdA2x ha2.2.1)
        have ha2i2 := inIv_neg (inIv_mul hdA2y ha2.2.1)
        have ha2i4 := inIv_neg (inIv_add (inIv_mul hdA2_5 ha2.2.1) (inIv_mul hA2 hde2y))
        have hal1r_d := (hA1_t.fun_mul he1x_t).congr_deriv (deriv_al1_re_4 _ _ _ _ _ _ _ _ Δx Δy (τ₁ - mt1) (τ₂ - mt2))
        have hal1i_d := ((hA1_t.fun_mul he1y_t).fun_neg).congr_deriv (deriv_al1_im_4 _ _ _ _ _ _ _ _ Δx Δy (τ₁ - mt1) (τ₂ - mt2))
        have hal2r_d := (hA2_t.fun_mul he2x_t).congr_deriv (deriv_al2_re_4 _ _ _ _ _ _ _ _ Δx Δy (τ₁ - mt1) (τ₂ - mt2))
        have hal2i_d := ((hA2_t.fun_mul he2y_t).fun_neg).congr_deriv (deriv_al2_im_4 _ _ _ _ _ _ _ _ Δx Δy (τ₁ - mt1) (τ₂ - mt2))
        have hD_ok : CJet4Ok Δ4 t Df (_, _, _, _) (_, _, _, _) DJ :=
          ⟨⟨inIv_sub ha1r0 ha2r0, inIv_sub ha1r1 ha2r1, inIv_sub ha1r2 ha2r2, ha1r3, inIv_neg ha2r4,
            (hal1r_d.fun_sub hal2r_d).congr_deriv (dot4_sub_sparse _ _ _ _ _ _ Δx Δy (τ₁ - mt1) (τ₂ - mt2))⟩,
           ⟨inIv_sub ha1i0 ha2i0, inIv_sub ha1i1 ha2i1, inIv_sub ha1i2 ha2i2, ha1i3, inIv_neg ha2i4,
            (hal1i_d.fun_sub hal2i_d).congr_deriv (dot4_sub_sparse _ _ _ _ _ _ Δx Δy (τ₁ - mt1) (τ₂ - mt2))⟩⟩
        have hS_ok : CJet4Ok Δ4 t Sf (_, _, _, _) (_, _, _, _) SJ :=
          ⟨⟨inIv_add ha1r0 ha2r0, inIv_add ha1r1 ha2r1, inIv_add ha1r2 ha2r2, ha1r3, ha2r4,
            (hal1r_d.fun_add hal2r_d).congr_deriv (dot4_add_sparse _ _ _ _ _ _ Δx Δy (τ₁ - mt1) (τ₂ - mt2))⟩,
           ⟨inIv_add ha1i0 ha2i0, inIv_add ha1i1 ha2i1, inIv_add ha1i2 ha2i2, ha1i3, ha2i4,
            (hal1i_d.fun_add hal2i_d).congr_deriv (dot4_add_sparse _ _ _ _ _ _ Δx Δy (τ₁ - mt1) (τ₂ - mt2))⟩⟩
        have hga1r : inIv (ga1f t).re ga1rI := by
          convert inIv_mulPos (inIv_sub (inIv_sq ha1.1) (inIv_sq ha1.2.1)) qConst_in_Q_IV (by decide) using 1
          dsimp only [ga1f]; ring
        have hga1i : inIv (ga1f t).im ga1iI := by
          have h := inIv_mulPos (inIv_neg (inIv_scaleNat (inIv_mul ha1.1 ha1.2.1) 2)) qConst_in_Q_IV (by decide)
          push_cast at h; convert h using 1; dsimp only [ga1f]; ring
        have hga2r : inIv (ga2f t).re ga2rI := by
          convert inIv_mulPos (inIv_sub (inIv_sq ha2.1) (inIv_sq ha2.2.1)) qConst_in_Q_IV (by decide) using 1
          dsimp only [ga2f]; ring
        have hga2i : inIv (ga2f t).im ga2iI := by
          have h := inIv_mulPos (inIv_neg (inIv_scaleNat (inIv_mul ha2.1 ha2.2.1) 2)) qConst_in_Q_IV (by decide)
          push_cast at h; convert h using 1; dsimp only [ga2f]; ring
        have hg1r3 : inIv ((2 * (ga1f t).im) * (2 * (1 + γt1 t ^ 2)⁻¹)) g1r3I := by
          have h := inIv_mulPos (inIv_scaleNat hga1i 2) hf1 hf1_nn; push_cast at h; exact h
        have hg1i3 : inIv (-(2 * (ga1f t).re) * (2 * (1 + γt1 t ^ 2)⁻¹)) g1i3I := by
          have h := inIv_mulPos (inIv_neg (inIv_scaleNat hga1r 2)) hf1 hf1_nn; push_cast at h; exact h
        have hg2r4 : inIv ((2 * (ga2f t).im) * (2 * (1 + γt2 t ^ 2)⁻¹)) g2r4I := by
          have h := inIv_mulPos (inIv_scaleNat hga2i 2) hf2 hf2_nn; push_cast at h; exact h
        have hg2i4 : inIv (-(2 * (ga2f t).re) * (2 * (1 + γt2 t ^ 2)⁻¹)) g2i4I := by
          have h := inIv_mulPos (inIv_neg (inIv_scaleNat hga2r 2)) hf2 hf2_nn; push_cast at h; exact h
        have hdga1r : HasDerivAt (fun ξ => (ga1f ξ).re) (((2 * (ga1f t).im) * (2 * (1 + γt1 t ^ 2)⁻¹)) * Δ4.2.2.1) t :=
          (((he1x_t.fun_pow 2).fun_sub (he1y_t.fun_pow 2)).const_mul qConst).congr_deriv (by dsimp only [ga1f, Δ4]; ring)
        have hdga1i : HasDerivAt (fun ξ => (ga1f ξ).im) ((-(2 * (ga1f t).re) * (2 * (1 + γt1 t ^ 2)⁻¹)) * Δ4.2.2.1) t :=
          (((he1x_t.fun_mul he1y_t).const_mul (-2)).const_mul qConst).congr_deriv (by dsimp only [ga1f, Δ4]; ring)
        have hdga2r : HasDerivAt (fun ξ => (ga2f ξ).re) (((2 * (ga2f t).im) * (2 * (1 + γt2 t ^ 2)⁻¹)) * Δ4.2.2.2) t :=
          (((he2x_t.fun_pow 2).fun_sub (he2y_t.fun_pow 2)).const_mul qConst).congr_deriv (by dsimp only [ga2f, Δ4]; ring)
        have hdga2i : HasDerivAt (fun ξ => (ga2f ξ).im) ((-(2 * (ga2f t).re) * (2 * (1 + γt2 t ^ 2)⁻¹)) * Δ4.2.2.2) t :=
          (((he2x_t.fun_mul he2y_t).const_mul (-2)).const_mul qConst).congr_deriv (by dsimp only [ga2f, Δ4]; ring)
        have hcore := evalBEGammaJet4_sound hs hu hv hD_ok hS_ok hga1r hga1i hga2r hga2i
          hg1r3 hg1i3 hg2r4 hg2i4 hdga1r hdga1i hdga2r hdga2i hcore_ok
        dsimp only at hcore
        obtain ⟨⟨da, ha_v, ha_1, ha_2, ha_3, ha_4, ha_d⟩,
                ⟨db, hb_v, hb_1, hb_2, hb_3, hb_4, hb_d⟩,
                ⟨dc, hc_v, hc_1, hc_2, hc_3, hc_4, hc_d⟩,
                ⟨de, he_v, he_1, he_2, he_3, he_4, he_d⟩⟩ := hcore
        have hg11r2 := inIv_scaleNat ha_v 2; rw [Nat.cast_ofNat] at hg11r2
        have hg11i2 := inIv_scaleNat hb_v 2; rw [Nat.cast_ofNat] at hg11i2
        have hg21r4 := inIv_scaleNat hc_v 4; rw [Nat.cast_ofNat] at hg21r4
        have hg21i4 := inIv_scaleNat he_v 4; rw [Nat.cast_ofNat] at hg21i4
        have hd3_in := inIv_add (inIv_add (inIv_mul hg11r2 ha_1) (inIv_mul hg11i2 hb_1))
          (inIv_add (inIv_mul hg21r4 hc_1) (inIv_mul hg21i4 he_1))
        have hd4_in := inIv_add (inIv_add (inIv_mul hg11r2 ha_3) (inIv_mul hg11i2 hb_3))
          (inIv_add (inIv_mul hg21r4 hc_3) (inIv_mul hg21i4 he_3))
        have hd5_in := inIv_add (inIv_add (inIv_mul hg11r2 ha_4) (inIv_mul hg11i2 hb_4))
          (inIv_add (inIv_mul hg21r4 hc_4) (inIv_mul hg21i4 he_4))
        have hg11r_ds := inIv_add t2Const_in_T2_IV (inIv_add (inIv_mul ha_1 hcg.2.2.1) (inIv_mul ha_2 hcg.2.2.2.2.2.1))
        have hg11i_ds := inIv_add (inIv_mul hb_1 hcg.2.2.1) (inIv_mul hb_2 hcg.2.2.2.2.2.1)
        have hg21r_ds := inIv_add (inIv_mul hc_1 hcg.2.2.1) (inIv_mul hc_2 hcg.2.2.2.2.2.1)
        have hg21i_ds := inIv_add (inIv_mul he_1 hcg.2.2.1) (inIv_mul he_2 hcg.2.2.2.2.2.1)
        have hd0_in := inIv_mulPos (inIv_add (inIv_add (inIv_mul hg11r2 hg11r_ds) (inIv_mul hg11i2 hg11i_ds))
          (inIv_add (inIv_mul hg21r4 hg21r_ds) (inIv_mul hg21i4 hg21i_ds))) S_W_sound (by decide)
        have hg11r_du := inIv_add (inIv_mul ha_1 hcg.2.2.2.1) (inIv_mul ha_2 hcg.2.2.2.2.2.2.1)
        have hg11i_du := inIv_add (inIv_mul hb_1 hcg.2.2.2.1) (inIv_mul hb_2 hcg.2.2.2.2.2.2.1)
        have hg21r_du := inIv_add (inIv_neg t3Const_in_T3_IV) (inIv_add (inIv_mul hc_1 hcg.2.2.2.1) (inIv_mul hc_2 hcg.2.2.2.2.2.2.1))
        have hg21i_du := inIv_add (inIv_mul he_1 hcg.2.2.2.1) (inIv_mul he_2 hcg.2.2.2.2.2.2.1)
        have hd1_in := inIv_mulPos (inIv_add (inIv_add (inIv_mul hg11r2 hg11r_du) (inIv_mul hg11i2 hg11i_du))
          (inIv_add (inIv_mul hg21r4 hg21r_du) (inIv_mul hg21i4 hg21i_du))) U_W_sound (by decide)
        have hg11r_dv := inIv_add (inIv_mul ha_1 hcg.2.2.2.2.1) (inIv_mul ha_2 hcg.2.2.2.2.2.2.2)
        have hg11i_dv := inIv_add (inIv_mul hb_1 hcg.2.2.2.2.1) (inIv_mul hb_2 hcg.2.2.2.2.2.2.2)
        have hg21r_dv := inIv_add (inIv_mul hc_1 hcg.2.2.2.2.1) (inIv_mul hc_2 hcg.2.2.2.2.2.2.2)
        have hg21i_dv := inIv_add (inIv_neg t3Const_in_T3_IV) (inIv_add (inIv_mul he_1 hcg.2.2.2.2.1) (inIv_mul he_2 hcg.2.2.2.2.2.2.2))
        have hd2_in := inIv_mulPos (inIv_add (inIv_add (inIv_mul hg11r2 hg11r_dv) (inIv_mul hg11i2 hg11i_dv))
          (inIv_add (inIv_mul hg21r4 hg21r_dv) (inIv_mul hg21i4 hg21i_dv))) V_W_sound (by decide)
        have he0 := hbm0 _ hd0_in
        have he1 := hbm1 _ hd1_in
        have he2 := hbm2 _ hd2_in
        have he3 := hbmd _ hd3_in
        have he4 := hbmt1 _ hd4_in
        have he5 := hbmt2 _ hd5_in
        have hsum : -((E_nat : ℝ) / (ONE : ℝ)) = -((b0.2 : ℝ) / (ONE : ℝ)) + -((b1.2 : ℝ) / (ONE : ℝ)) +
            -((b2.2 : ℝ) / (ONE : ℝ)) + -((bd.2 : ℝ) / (ONE : ℝ)) +
            -((bt1.2 : ℝ) / (ONE : ℝ)) + -((bt2.2 : ℝ) / (ONE : ℝ)) := by
          simp only [E_nat, Nat.add_eq, Nat.cast_add]; ring
        have hφ_eq : φ = fun ξ =>
            let rhof := (ga1f ξ - ga2f ξ) / Df ξ
            let Q1f := Sf ξ / 2 - rhof
            let Ef := (ga1f ξ + ga2f ξ) / 2 - rhof * Q1f
            let D2_8f := Df ξ ^ 2 / 8
            let tdqf := D2_8f * Q1f
            let tref := rhof * Ef
            (tConst ^ 2 * sf ξ + (Ef.re - D2_8f.re)) ^ 2 +
            (Ef.im - D2_8f.im) ^ 2 +
            2 * ((-(tConst ^ 3 * uf ξ) + (tref.re - tdqf.re)) ^ 2 +
                 (-(tConst ^ 3 * vf ξ) + (tref.im - tdqf.im)) ^ 2) - 1 := by
          ext ξ
          exact evalBEReal_eq_split (sf ξ) (uf ξ) (vf ξ) (al1f ξ) (al2f ξ) (ga1f ξ) (ga2f ξ)
        have hg11r_d := (hd0_t.const_mul (tConst ^ 2)).fun_add ha_d
        have hg21r_d := ((hd1_t.const_mul (tConst ^ 3)).fun_neg).fun_add hc_d
        have hg21i_d := ((hd2_t.const_mul (tConst ^ 3)).fun_neg).fun_add he_d
        have hφ_d := (((hg11r_d.fun_pow 2).fun_add (hb_d.fun_pow 2)).fun_add
          (((hg21r_d.fun_pow 2).fun_add (hg21i_d.fun_pow 2)).const_mul 2)).fun_sub (hasDerivAt_const t (1 : ℝ))
        have hge := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add he0 he1) he2) he3) he4) he5
        rw [← hsum] at hge
        refine ⟨_, hge, ?_⟩
        rw [hφ_eq]
        refine hφ_d.congr_deriv ?_
        have h21 : (2 : ℕ) - 1 = 1 := rfl
        simp only [h21, pow_one, sub_zero, Nat.cast_ofNat, add_sub_swap_r]
        unfold dot4 Δ4 Δx Δy
        exact deriv_be6d_combine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          dcx0 dcx1 dcx2 dcy0 dcy1 dcy2 (tConst ^ 2) (tConst ^ 3)
          (u0 - m0) (u1 - m1) (u2 - m2) (d - md) (τ₁ - mt1) (τ₂ - mt2)
      choose dφ hdφ_ge hdφ_d using hex_d
      have hmvt := mvt_lower_bound (φ := φ)
        (φ' := fun t => if ht : t ∈ Icc (0 : ℝ) 1 then dφ t ht else 0)
        (E := (E_nat : ℝ) / (ONE : ℝ))
        (fun t ht => by simpa [ht] using hdφ_d t ht)
        (fun t ht => by simpa [ht] using hdφ_ge t ht)
      let cmI := centerW26Val smI umI vmI
      let a1mI := arcUnitVal 0 (bt1.1, bt1.1)
      let a2mI := arcUnitVal 2 (bt2.1, bt2.1)
      rcases hmid_eq : evalBEVal smI umI vmI a1mI.1 a1mI.2.1 p1mI a2mI.1 a2mI.2.1 p2mI with ⟨psim, okm⟩
      rw [hmid_eq] at hok; dsimp -zeta -zetaHave only at hok
      simp only [Bool.and_eq_true, intBlt_eq, Int.ofNat_eq_natCast, decide_eq_true_eq] at hok
      obtain ⟨hokm, hpos_m⟩ := hok
      have hsm : inIv ((255 / 768 : ℝ) + m0 * (1 / 768)) smI :=
        inIv_add S_LO_sound (inIv_mulPos hm0_pt S_W_sound (by decide))
      have hum : inIv (m1 * (1 / 24)) umI := inIv_mulPos hm1_pt U_W_sound (by decide)
      have hvm : inIv (m2 * (1 / 24)) vmI := inIv_mulPos hm2_pt V_W_sound (by decide)
      have hcm := centerW26Val_sound hsm hum hvm
      have ha1m := arcUnitVal_sound 0 hmt1_pt; have ha2m := arcUnitVal_sound 2 hmt2_pt
      have hcxmd : inIv ((centerW26Real ((255 / 768 : ℝ) + m0 * (1 / 768)) (m1 * (1 / 24)) (m2 * (1 / 24))).1 + md) cxm_dI :=
        inIv_add hcm.1 hmd_pt
      have hp1m := polarPHiVal_sound hcxmd hcm.2 ha1m.1 ha1m.2.1
      have hp2m := polarPHiVal_sound hcxmd hcm.2 ha2m.1 ha2m.2.1
      have hpsim := evalBEVal_sound hsm hum hvm ha1m.1 ha1m.2.1 hp1m.1 ha2m.1 ha2m.2.1 hp2m.1 (by rw [hmid_eq]; exact hokm)
      rw [hmid_eq] at hpsim
      have hφ0 : (psim.1 : ℝ) / (ONE : ℝ) ≤ φ 0 := by
        simpa [φ, γ0, γ1, γ2, γd, γt1, γt2] using hpsim.1
      have hφ1 : φ 1 = evalBEReal ((255 / 768 : ℝ) + u0 * (1 / 768)) (u1 * (1 / 24)) (u2 * (1 / 24))
          (arcUnitReal 0 τ₁).1 (arcUnitReal 0 τ₁).2
          (polarPHiReal ((centerW26Real ((255 / 768 : ℝ) + u0 * (1 / 768)) (u1 * (1 / 24)) (u2 * (1 / 24))).1 + d)
            (centerW26Real ((255 / 768 : ℝ) + u0 * (1 / 768)) (u1 * (1 / 24)) (u2 * (1 / 24))).2
            (arcUnitReal 0 τ₁).1 (arcUnitReal 0 τ₁).2)
          (arcUnitReal 2 τ₂).1 (arcUnitReal 2 τ₂).2
          (polarPHiReal ((centerW26Real ((255 / 768 : ℝ) + u0 * (1 / 768)) (u1 * (1 / 24)) (u2 * (1 / 24))).1 + d)
            (centerW26Real ((255 / 768 : ℝ) + u0 * (1 / 768)) (u1 * (1 / 24)) (u2 * (1 / 24))).2
            (arcUnitReal 2 τ₂).1 (arcUnitReal 2 τ₂).2) := by
        simp [φ, γ0, γ1, γ2, γd, γt1, γt2]
      have hdiff_pos : 0 < (psim.1 : ℝ) / (ONE : ℝ) - (E_nat : ℝ) / (ONE : ℝ) := by
        rw [← sub_div]
        have hlt : (E_nat : ℝ) < (psim.1 : ℝ) := by exact_mod_cast hpos_m
        exact div_pos (by linarith) hO
      linarith only [hφ0, hφ1, hmvt, hdiff_pos]


def inNatSpan (x : ℝ) (sp : Nat × Nat) : Prop :=
  inIv x (Int.ofNat sp.1, Int.ofNat (sp.1 + sp.2))

def inIntSpan (x : ℝ) (sp : Int × Nat) : Prop :=
  inIv x (sp.1, sp.1 + Int.ofNat sp.2)

def inBox4 (x0 x1 x2 τ : ℝ) (b : Box4) : Prop :=
  inNatSpan x0 b.1 ∧ inNatSpan x1 b.2.1 ∧ inNatSpan x2 b.2.2.1 ∧
  inIv τ (Int.ofNat b.2.2.2.1 + HALF_NEG_INT, Int.ofNat (b.2.2.2.1 + b.2.2.2.2) + HALF_NEG_INT)

def inBox5 (u0 u1 u2 d τ : ℝ) (b : Box5) : Prop :=
  inNatSpan u0 b.1 ∧ inNatSpan u1 b.2.1 ∧ inNatSpan u2 b.2.2.1 ∧
  inIntSpan d b.2.2.2.1 ∧ inIntSpan τ b.2.2.2.2

def inBox6 (u0 u1 u2 d τ₁ τ₂ : ℝ) (b : Box6) : Prop :=
  inNatSpan u0 b.1 ∧ inNatSpan u1 b.2.1 ∧ inNatSpan u2 b.2.2.1 ∧
  inIntSpan d b.2.2.2.1 ∧ inIntSpan τ₁ b.2.2.2.2.1 ∧ inIntSpan τ₂ b.2.2.2.2.2

lemma inNatSpan_split {x : ℝ} {lo w : Nat} (heven : w % 2 = 0) (hx : inNatSpan x (lo, w)) :
    inNatSpan x (lo, w / 2) ∨ inNatSpan x (lo + w / 2, w / 2) := by
  have hw : lo + w / 2 + w / 2 = lo + w := by omega
  unfold inNatSpan inIv at hx ⊢
  rw [hw]
  rcases le_total x ((Int.ofNat (lo + w / 2) : ℝ) / (ONE : ℝ)) with h | h
  · exact Or.inl ⟨hx.1, h⟩
  · exact Or.inr ⟨h, hx.2⟩

lemma inIntSpan_split {x : ℝ} {lo : Int} {w : Nat} (heven : w % 2 = 0) (hx : inIntSpan x (lo, w)) :
    inIntSpan x (lo, w / 2) ∨ inIntSpan x (lo + Int.ofNat (w / 2), w / 2) := by
  have hw : lo + Int.ofNat (w / 2) + Int.ofNat (w / 2) = lo + Int.ofNat w := by
    change lo + ↑(w / 2) + ↑(w / 2) = lo + ↑w; omega
  unfold inIntSpan inIv at hx ⊢
  rw [hw]
  rcases le_total x (((lo + Int.ofNat (w / 2) : ℤ) : ℝ) / (ONE : ℝ)) with h | h
  · exact Or.inl ⟨hx.1, h⟩
  · exact Or.inr ⟨h, hx.2⟩

lemma inTauSpan_split {τ : ℝ} {lo w : Nat} (heven : w % 2 = 0)
    (hτ : inIv τ (Int.ofNat lo + HALF_NEG_INT, Int.ofNat (lo + w) + HALF_NEG_INT)) :
    inIv τ (Int.ofNat lo + HALF_NEG_INT, Int.ofNat (lo + w / 2) + HALF_NEG_INT) ∨
    inIv τ (Int.ofNat (lo + w / 2) + HALF_NEG_INT, Int.ofNat (lo + w / 2 + w / 2) + HALF_NEG_INT) := by
  have hw : lo + w / 2 + w / 2 = lo + w := by omega
  unfold inIv at hτ ⊢
  rw [hw]
  rcases le_total τ (((Int.ofNat (lo + w / 2) + HALF_NEG_INT : ℤ) : ℝ) / (ONE : ℝ)) with h | h
  · exact Or.inl ⟨hτ.1, h⟩
  · exact Or.inr ⟨h, hτ.2⟩

private lemma acap4_alg {O a0 a1 a2 x0 x1 x2 : ℝ} (hO : 0 < O)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (hx0 : a0 / O ≤ x0) (hx01 : x0 ≤ 1) (hx1 : a1 / O ≤ x1) (hx2 : a2 / O ≤ x2)
    (hgt : (12 * O ^ 2 - a0 ^ 2) ^ 2 < 144 * O ^ 2 * (a1 ^ 2 + a2 ^ 2)) :
    (2 / 3 - (x0 * (1 / 3)) ^ 2 / 2) ^ 2 < (x1 * (2 / 3)) ^ 2 + (x2 * (2 / 3)) ^ 2 := by
  have hx0_nn : 0 ≤ x0 := le_trans (div_nonneg ha0 hO.le) hx0
  have hO4 : 0 < O ^ 4 := by positivity
  have h2 : 0 ≤ 12 * O ^ 2 - (x0 * O) ^ 2 := by
    have hxO : x0 * O ≤ O := by nlinarith
    have hxO_nn : 0 ≤ x0 * O := mul_nonneg hx0_nn hO.le
    nlinarith [sq_nonneg O]
  have h3 : a0 ≤ x0 * O := (div_le_iff₀ hO).mp hx0
  have h4 : a1 ≤ x1 * O := (div_le_iff₀ hO).mp hx1
  have h5 : a2 ≤ x2 * O := (div_le_iff₀ hO).mp hx2
  have h6 : (12 * O ^ 2 - (x0 * O) ^ 2) ^ 2 ≤ (12 * O ^ 2 - a0 ^ 2) ^ 2 := by
    have hsq : a0 ^ 2 ≤ (x0 * O) ^ 2 := by nlinarith
    nlinarith
  have h7 : 144 * O ^ 2 * (a1 ^ 2 + a2 ^ 2) ≤ 144 * O ^ 2 * ((x1 * O) ^ 2 + (x2 * O) ^ 2) := by
    have hs1 : a1 ^ 2 ≤ (x1 * O) ^ 2 := by nlinarith
    have hs2 : a2 ^ 2 ≤ (x2 * O) ^ 2 := by nlinarith
    nlinarith [sq_nonneg O]
  have h8 : (12 * O ^ 2 - (x0 * O) ^ 2) ^ 2 < 144 * O ^ 2 * ((x1 * O) ^ 2 + (x2 * O) ^ 2) :=
    lt_of_le_of_lt h6 (lt_of_lt_of_le hgt h7)
  have h9 : 324 * O ^ 4 * (2 / 3 - (x0 * (1 / 3)) ^ 2 / 2) ^ 2 = (12 * O ^ 2 - (x0 * O) ^ 2) ^ 2 := by ring
  have h10 : 324 * O ^ 4 * ((x1 * (2 / 3)) ^ 2 + (x2 * (2 / 3)) ^ 2) =
      144 * O ^ 2 * ((x1 * O) ^ 2 + (x2 * O) ^ 2) := by ring
  nlinarith

lemma checkAcap4_sound {b : Box4} (hok : checkAcap4 b = true)
    {x0 x1 x2 τ : ℝ} (hb : inBox4 x0 x1 x2 τ b) (hx0_le1 : x0 ≤ 1) :
    let s := x0 * (1 / 3); let u := x1 * (2 / 3); let v := x2 * (2 / 3)
    (2 / 3 - s ^ 2 / 2) ^ 2 < u ^ 2 + v ^ 2 := by
  have hO2 : (ONE_SQ_NAT : ℝ) = (ONE : ℝ) ^ 2 := by unfold ONE_SQ_NAT ONE; norm_num
  unfold checkAcap4 at hok
  simp only [Bool.and_eq_true] at hok
  have hbs_ge : b.1.1 * b.1.1 ≤ 12 * ONE_SQ_NAT := Nat.le_of_ble_eq_true hok.1
  have hgt_le : (12 * ONE_SQ_NAT - b.1.1 * b.1.1) * (12 * ONE_SQ_NAT - b.1.1 * b.1.1) + 1 ≤
      144 * ONE_SQ_NAT * (b.2.1.1 * b.2.1.1 + b.2.2.1.1 * b.2.2.1.1) := Nat.le_of_ble_eq_true hok.2
  have hgt : (12 * ONE_SQ_NAT - b.1.1 * b.1.1) * (12 * ONE_SQ_NAT - b.1.1 * b.1.1) <
      144 * ONE_SQ_NAT * (b.2.1.1 * b.2.1.1 + b.2.2.1.1 * b.2.2.1.1) := by omega
  have hx0_lo : (b.1.1 : ℝ) / (ONE : ℝ) ≤ x0 := by simpa [inBox4, inNatSpan, inIv] using hb.1.1
  have hx1_lo : (b.2.1.1 : ℝ) / (ONE : ℝ) ≤ x1 := by simpa [inBox4, inNatSpan, inIv] using hb.2.1.1
  have hx2_lo : (b.2.2.1.1 : ℝ) / (ONE : ℝ) ≤ x2 := by simpa [inBox4, inNatSpan, inIv] using hb.2.2.1.1
  have hgtR : (((12 * ONE_SQ_NAT - b.1.1 * b.1.1) * (12 * ONE_SQ_NAT - b.1.1 * b.1.1) : ℕ) : ℝ) <
      ((144 * ONE_SQ_NAT * (b.2.1.1 * b.2.1.1 + b.2.2.1.1 * b.2.2.1.1) : ℕ) : ℝ) :=
    Nat.cast_lt.mpr hgt
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hbs_ge, Nat.cast_ofNat, hO2] at hgtR
  simp only [← sq] at hgtR
  exact acap4_alg ONE_pos_real (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hx0_lo hx0_le1 hx1_lo hx2_lo hgtR

lemma checkCorner4_sound {b : Box4} (hok : checkCorner4 b = true)
    {x0 x1 x2 τ : ℝ} (hb : inBox4 x0 x1 x2 τ b) :
    (255 / 256 : ℝ) ≤ x0 ∧ x1 ≤ 1 / 16 ∧ x2 ≤ 1 / 16 := by
  have hO := ONE_pos_real
  have hON : (ONE_NAT : ℝ) = (ONE : ℝ) := by unfold ONE_NAT ONE; norm_num
  unfold checkCorner4 at hok
  simp only [Bool.and_eq_true] at hok
  have h0 : 255 * ONE_NAT ≤ b.1.1 * 256 := Nat.le_of_ble_eq_true hok.1.1
  have h1 : (b.2.1.1 + b.2.1.2) * 16 ≤ ONE_NAT := Nat.le_of_ble_eq_true hok.1.2
  have h2 : (b.2.2.1.1 + b.2.2.1.2) * 16 ≤ ONE_NAT := Nat.le_of_ble_eq_true hok.2
  have h0R : 255 * (ONE : ℝ) ≤ (b.1.1 : ℝ) * 256 := by rw [← hON]; exact_mod_cast h0
  have h1R : ((b.2.1.1 + b.2.1.2 : ℕ) : ℝ) * 16 ≤ (ONE : ℝ) := by rw [← hON]; exact_mod_cast h1
  have h2R : ((b.2.2.1.1 + b.2.2.1.2 : ℕ) : ℝ) * 16 ≤ (ONE : ℝ) := by rw [← hON]; exact_mod_cast h2
  have hx0 : (b.1.1 : ℝ) / (ONE : ℝ) ≤ x0 := by simpa [inBox4, inNatSpan, inIv] using hb.1.1
  have hx1 : x1 ≤ ((b.2.1.1 + b.2.1.2 : ℕ) : ℝ) / (ONE : ℝ) := by simpa [inBox4, inNatSpan, inIv] using hb.2.1.2
  have hx2 : x2 ≤ ((b.2.2.1.1 + b.2.2.1.2 : ℕ) : ℝ) / (ONE : ℝ) := by simpa [inBox4, inNatSpan, inIv] using hb.2.2.1.2
  refine ⟨?_, ?_, ?_⟩
  · have : (255 / 256 : ℝ) ≤ (b.1.1 : ℝ) / (ONE : ℝ) := by rw [div_le_div_iff₀ (by norm_num) hO]; linarith
    linarith
  · have : ((b.2.1.1 + b.2.1.2 : ℕ) : ℝ) / (ONE : ℝ) ≤ 1 / 16 := by rw [div_le_div_iff₀ hO (by norm_num)]; linarith
    linarith
  · have : ((b.2.2.1.1 + b.2.2.1.2 : ℕ) : ℝ) / (ONE : ℝ) ≤ 1 / 16 := by rw [div_le_div_iff₀ hO (by norm_num)]; linarith
    linarith

theorem checkExt4Shard_sound {arcId : Nat} {root : Box4} {chunks : List (List Cmd4)}
    (hok : checkExt4Shard arcId root chunks = true)
    {P : ℝ → ℝ → ℝ → ℝ → Prop}
    (hAcap : ∀ b, checkAcap4 b = true → ∀ x0 x1 x2 τ, inBox4 x0 x1 x2 τ b → P x0 x1 x2 τ)
    (hCorner : ∀ b, checkCorner4 b = true → ∀ x0 x1 x2 τ, inBox4 x0 x1 x2 τ b → P x0 x1 x2 τ)
    (hF2 : ∀ b az bz gz dz,
      checkExtF2 arcId (Int.ofNat b.1.1, Int.ofNat (b.1.1 + b.1.2))
        (Int.ofNat b.2.1.1, Int.ofNat (b.2.1.1 + b.2.1.2))
        (Int.ofNat b.2.2.1.1, Int.ofNat (b.2.2.1.1 + b.2.2.1.2))
        (Int.ofNat b.2.2.2.1 + HALF_NEG_INT, Int.ofNat (b.2.2.2.1 + b.2.2.2.2) + HALF_NEG_INT)
        az bz gz dz = true →
      ∀ x0 x1 x2 τ, inBox4 x0 x1 x2 τ b → P x0 x1 x2 τ) :
    ∀ x0 x1 x2 τ, inBox4 x0 x1 x2 τ root → P x0 x1 x2 τ := by
  let Q : Box4 → Prop := fun b => ∀ x0 x1 x2 τ, inBox4 x0 x1 x2 τ b → P x0 x1 x2 τ
  have hstep : ∀ cmd stk stk', stepExt4 arcId cmd stk = (stk', true) → (∀ b ∈ stk', Q b) → ∀ b ∈ stk, Q b := by
    intro cmd stk stk' hs hQ'
    cases stk with
    | nil => simp [stepExt4] at hs
    | cons b rest =>
      unfold stepExt4 at hs; dsimp only at hs
      match htag : cmd.1 with
      | 0 =>
        rw [htag] at hs
        cases hev : Nat.beq (Nat.mod b.1.2 2) 0
        · rw [hev] at hs; exact absurd (Prod.mk.inj hs).2 (by decide)
        · rw [hev] at hs; dsimp only at hs; obtain ⟨rfl, _⟩ := Prod.mk.inj hs
          have hev' : b.1.2 % 2 = 0 := Nat.eq_of_beq_eq_true hev
          intro b' hb'; rcases List.mem_cons.mp hb' with rfl | hmem
          · intro x0 x1 x2 τ hx
            rcases inNatSpan_split hev' hx.1 with hl | hr
            · exact hQ' _ List.mem_cons_self x0 x1 x2 τ ⟨hl, hx.2⟩
            · exact hQ' _ (List.mem_cons_of_mem _ List.mem_cons_self) x0 x1 x2 τ ⟨hr, hx.2⟩
          · exact hQ' b' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
      | 1 =>
        rw [htag] at hs
        cases hev : Nat.beq (Nat.mod b.2.1.2 2) 0
        · rw [hev] at hs; exact absurd (Prod.mk.inj hs).2 (by decide)
        · rw [hev] at hs; dsimp only at hs; obtain ⟨rfl, _⟩ := Prod.mk.inj hs
          have hev' : b.2.1.2 % 2 = 0 := Nat.eq_of_beq_eq_true hev
          intro b' hb'; rcases List.mem_cons.mp hb' with rfl | hmem
          · intro x0 x1 x2 τ hx
            rcases inNatSpan_split hev' hx.2.1 with hl | hr
            · exact hQ' _ List.mem_cons_self x0 x1 x2 τ ⟨hx.1, hl, hx.2.2⟩
            · exact hQ' _ (List.mem_cons_of_mem _ List.mem_cons_self) x0 x1 x2 τ ⟨hx.1, hr, hx.2.2⟩
          · exact hQ' b' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
      | 2 =>
        rw [htag] at hs
        cases hev : Nat.beq (Nat.mod b.2.2.1.2 2) 0
        · rw [hev] at hs; exact absurd (Prod.mk.inj hs).2 (by decide)
        · rw [hev] at hs; dsimp only at hs; obtain ⟨rfl, _⟩ := Prod.mk.inj hs
          have hev' : b.2.2.1.2 % 2 = 0 := Nat.eq_of_beq_eq_true hev
          intro b' hb'; rcases List.mem_cons.mp hb' with rfl | hmem
          · intro x0 x1 x2 τ hx
            rcases inNatSpan_split hev' hx.2.2.1 with hl | hr
            · exact hQ' _ List.mem_cons_self x0 x1 x2 τ ⟨hx.1, hx.2.1, hl, hx.2.2.2⟩
            · exact hQ' _ (List.mem_cons_of_mem _ List.mem_cons_self) x0 x1 x2 τ ⟨hx.1, hx.2.1, hr, hx.2.2.2⟩
          · exact hQ' b' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
      | 3 =>
        rw [htag] at hs
        cases hev : Nat.beq (Nat.mod b.2.2.2.2 2) 0
        · rw [hev] at hs; exact absurd (Prod.mk.inj hs).2 (by decide)
        · rw [hev] at hs; dsimp only at hs; obtain ⟨rfl, _⟩ := Prod.mk.inj hs
          have hev' : b.2.2.2.2 % 2 = 0 := Nat.eq_of_beq_eq_true hev
          intro b' hb'; rcases List.mem_cons.mp hb' with rfl | hmem
          · intro x0 x1 x2 τ hx
            rcases inTauSpan_split hev' hx.2.2.2 with hl | hr
            · exact hQ' _ List.mem_cons_self x0 x1 x2 τ ⟨hx.1, hx.2.1, hx.2.2.1, hl⟩
            · exact hQ' _ (List.mem_cons_of_mem _ List.mem_cons_self) x0 x1 x2 τ ⟨hx.1, hx.2.1, hx.2.2.1, hr⟩
          · exact hQ' b' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
      | 4 =>
        rw [htag] at hs; obtain ⟨rfl, hokA⟩ := Prod.mk.inj hs
        intro b' hb'; rcases List.mem_cons.mp hb' with rfl | hmem
        · exact hAcap b' hokA
        · exact hQ' b' hmem
      | 5 =>
        rw [htag] at hs; obtain ⟨rfl, hokC⟩ := Prod.mk.inj hs
        intro b' hb'; rcases List.mem_cons.mp hb' with rfl | hmem
        · exact hCorner b' hokC
        · exact hQ' b' hmem
      | 6 =>
        rw [htag] at hs; simp only [intAdd_eq] at hs
        obtain ⟨rfl, hokF⟩ := Prod.mk.inj hs
        intro b' hb'; rcases List.mem_cons.mp hb' with rfl | hmem
        · exact hF2 b' cmd.2.1 cmd.2.2.1 cmd.2.2.2.1 cmd.2.2.2.2 hokF
        · exact hQ' b' hmem
      | _ + 7 =>
        rw [htag] at hs; exact absurd (Prod.mk.inj hs).2 (by decide)
  have hchunk : ∀ cs stk stk', runExt4Chunk arcId cs stk = (stk', true) → (∀ b ∈ stk', Q b) → ∀ b ∈ stk, Q b := by
    intro cs
    induction cs with
    | nil => intro stk stk' h hQ'; obtain ⟨rfl, _⟩ := Prod.mk.inj h; exact hQ'
    | cons c cs ih =>
      intro stk stk' h hQ'
      unfold runExt4Chunk at h
      rcases hs : stepExt4 arcId c stk with ⟨stk1, ok1⟩
      rw [hs] at h; dsimp only at h
      cases ok1
      · simp at h
      · exact hstep c stk stk1 hs (ih stk1 stk' (by simpa using h) hQ')
  have hchunks : ∀ chs stk stk', runExt4Chunks arcId chs stk = (stk', true) → (∀ b ∈ stk', Q b) → ∀ b ∈ stk, Q b := by
    intro chs
    induction chs with
    | nil => intro stk stk' h hQ'; obtain ⟨rfl, _⟩ := Prod.mk.inj h; exact hQ'
    | cons ch chs ih =>
      intro stk stk' h hQ'
      unfold runExt4Chunks at h
      rcases hs : runExt4Chunk arcId ch stk with ⟨stk1, ok1⟩
      rw [hs] at h; dsimp only at h
      cases ok1
      · simp at h
      · exact hchunk ch stk stk1 hs (ih stk1 stk' (by simpa using h) hQ')
  unfold checkExt4Shard at hok
  rcases hr : runExt4Chunks arcId chunks [root] with ⟨stk', ok'⟩
  rw [hr] at hok; dsimp only at hok
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
  exact hchunks chunks [root] stk' (by rw [hr, hok.1]) (by rw [hok.2]; simp) root (by simp)

theorem check5DShard_sound {arcId : Nat} {root : Box5} {chunks : List (List Cmd5)}
    (hok : check5DShard arcId root chunks = true)
    {P : ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    (hF2 : ∀ b az bz gz dz,
      checkCornerRay5D arcId
        (Int.ofNat b.1.1, Int.ofNat (b.1.1 + b.1.2))
        (Int.ofNat b.2.1.1, Int.ofNat (b.2.1.1 + b.2.1.2))
        (Int.ofNat b.2.2.1.1, Int.ofNat (b.2.2.1.1 + b.2.2.1.2))
        (b.2.2.2.1.1, b.2.2.2.1.1 + Int.ofNat b.2.2.2.1.2)
        (b.2.2.2.2.1, b.2.2.2.2.1 + Int.ofNat b.2.2.2.2.2)
        az bz gz dz false ZERO_IV = true →
      ∀ u0 u1 u2 d τ, inBox5 u0 u1 u2 d τ b → P u0 u1 u2 d τ) :
    ∀ u0 u1 u2 d τ, inBox5 u0 u1 u2 d τ root → P u0 u1 u2 d τ := by
  let Q : Box5 → Prop := fun b => ∀ u0 u1 u2 d τ, inBox5 u0 u1 u2 d τ b → P u0 u1 u2 d τ
  have hstep : ∀ cmd stk stk', step5D arcId cmd stk = (stk', true) → (∀ b ∈ stk', Q b) → ∀ b ∈ stk, Q b := by
    intro cmd stk stk' hs hQ'
    cases stk with
    | nil => simp [step5D] at hs
    | cons b rest =>
      unfold step5D at hs; dsimp only at hs
      match htag : cmd.1 with
      | 0 =>
        rw [htag] at hs
        cases hev : Nat.beq (Nat.mod b.1.2 2) 0
        · rw [hev] at hs; exact absurd (Prod.mk.inj hs).2 (by decide)
        · rw [hev] at hs; dsimp only at hs; obtain ⟨rfl, _⟩ := Prod.mk.inj hs
          have hev' : b.1.2 % 2 = 0 := Nat.eq_of_beq_eq_true hev
          intro b' hb'; rcases List.mem_cons.mp hb' with rfl | hmem
          · intro u0 u1 u2 d τ hx; rcases inNatSpan_split hev' hx.1 with hl | hr
            · exact hQ' _ List.mem_cons_self u0 u1 u2 d τ ⟨hl, hx.2⟩
            · exact hQ' _ (List.mem_cons_of_mem _ List.mem_cons_self) u0 u1 u2 d τ ⟨hr, hx.2⟩
          · exact hQ' b' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
      | 1 =>
        rw [htag] at hs
        cases hev : Nat.beq (Nat.mod b.2.1.2 2) 0
        · rw [hev] at hs; exact absurd (Prod.mk.inj hs).2 (by decide)
        · rw [hev] at hs; dsimp only at hs; obtain ⟨rfl, _⟩ := Prod.mk.inj hs
          have hev' : b.2.1.2 % 2 = 0 := Nat.eq_of_beq_eq_true hev
          intro b' hb'; rcases List.mem_cons.mp hb' with rfl | hmem
          · intro u0 u1 u2 d τ hx; rcases inNatSpan_split hev' hx.2.1 with hl | hr
            · exact hQ' _ List.mem_cons_self u0 u1 u2 d τ ⟨hx.1, hl, hx.2.2⟩
            · exact hQ' _ (List.mem_cons_of_mem _ List.mem_cons_self) u0 u1 u2 d τ ⟨hx.1, hr, hx.2.2⟩
          · exact hQ' b' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
      | 2 =>
        rw [htag] at hs
        cases hev : Nat.beq (Nat.mod b.2.2.1.2 2) 0
        · rw [hev] at hs; exact absurd (Prod.mk.inj hs).2 (by decide)
        · rw [hev] at hs; dsimp only at hs; obtain ⟨rfl, _⟩ := Prod.mk.inj hs
          have hev' : b.2.2.1.2 % 2 = 0 := Nat.eq_of_beq_eq_true hev
          intro b' hb'; rcases List.mem_cons.mp hb' with rfl | hmem
          · intro u0 u1 u2 d τ hx; rcases inNatSpan_split hev' hx.2.2.1 with hl | hr
            · exact hQ' _ List.mem_cons_self u0 u1 u2 d τ ⟨hx.1, hx.2.1, hl, hx.2.2.2⟩
            · exact hQ' _ (List.mem_cons_of_mem _ List.mem_cons_self) u0 u1 u2 d τ ⟨hx.1, hx.2.1, hr, hx.2.2.2⟩
          · exact hQ' b' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
      | 3 =>
        rw [htag] at hs
        cases hev : Nat.beq (Nat.mod b.2.2.2.1.2 2) 0
        · rw [hev] at hs; exact absurd (Prod.mk.inj hs).2 (by decide)
        · rw [hev] at hs; dsimp only at hs; simp only [intAdd_eq] at hs; obtain ⟨rfl, _⟩ := Prod.mk.inj hs
          have hev' : b.2.2.2.1.2 % 2 = 0 := Nat.eq_of_beq_eq_true hev
          intro b' hb'; rcases List.mem_cons.mp hb' with rfl | hmem
          · intro u0 u1 u2 d τ hx; rcases inIntSpan_split hev' hx.2.2.2.1 with hl | hr
            · exact hQ' _ List.mem_cons_self u0 u1 u2 d τ ⟨hx.1, hx.2.1, hx.2.2.1, hl, hx.2.2.2.2⟩
            · exact hQ' _ (List.mem_cons_of_mem _ List.mem_cons_self) u0 u1 u2 d τ ⟨hx.1, hx.2.1, hx.2.2.1, hr, hx.2.2.2.2⟩
          · exact hQ' b' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
      | 4 =>
        rw [htag] at hs
        cases hev : Nat.beq (Nat.mod b.2.2.2.2.2 2) 0
        · rw [hev] at hs; exact absurd (Prod.mk.inj hs).2 (by decide)
        · rw [hev] at hs; dsimp only at hs; simp only [intAdd_eq] at hs; obtain ⟨rfl, _⟩ := Prod.mk.inj hs
          have hev' : b.2.2.2.2.2 % 2 = 0 := Nat.eq_of_beq_eq_true hev
          intro b' hb'; rcases List.mem_cons.mp hb' with rfl | hmem
          · intro u0 u1 u2 d τ hx; rcases inIntSpan_split hev' hx.2.2.2.2 with hl | hr
            · exact hQ' _ List.mem_cons_self u0 u1 u2 d τ ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hl⟩
            · exact hQ' _ (List.mem_cons_of_mem _ List.mem_cons_self) u0 u1 u2 d τ ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hr⟩
          · exact hQ' b' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
      | 5 =>
        rw [htag] at hs; simp only [intAdd_eq] at hs
        obtain ⟨rfl, hokF⟩ := Prod.mk.inj hs
        intro b' hb'; rcases List.mem_cons.mp hb' with rfl | hmem
        · exact hF2 b' cmd.2.1 cmd.2.2.1 cmd.2.2.2.1 cmd.2.2.2.2 hokF
        · exact hQ' b' hmem
      | _ + 6 =>
        rw [htag] at hs; exact absurd (Prod.mk.inj hs).2 (by decide)
  have hchunk : ∀ cs stk stk', run5DChunk arcId cs stk = (stk', true) → (∀ b ∈ stk', Q b) → ∀ b ∈ stk, Q b := by
    intro cs; induction cs with
    | nil => intro stk stk' h hQ'; obtain ⟨rfl, _⟩ := Prod.mk.inj h; exact hQ'
    | cons c cs ih =>
      intro stk stk' h hQ'; unfold run5DChunk at h
      rcases hs : step5D arcId c stk with ⟨stk1, ok1⟩; rw [hs] at h; dsimp only at h
      cases ok1
      · simp at h
      · exact hstep c stk stk1 hs (ih stk1 stk' (by simpa using h) hQ')
  have hchunks : ∀ chs stk stk', run5DChunks arcId chs stk = (stk', true) → (∀ b ∈ stk', Q b) → ∀ b ∈ stk, Q b := by
    intro chs; induction chs with
    | nil => intro stk stk' h hQ'; obtain ⟨rfl, _⟩ := Prod.mk.inj h; exact hQ'
    | cons ch chs ih =>
      intro stk stk' h hQ'; unfold run5DChunks at h
      rcases hs : run5DChunk arcId ch stk with ⟨stk1, ok1⟩; rw [hs] at h; dsimp only at h
      cases ok1
      · simp at h
      · exact hchunk ch stk stk1 hs (ih stk1 stk' (by simpa using h) hQ')
  unfold check5DShard at hok
  rcases hr : run5DChunks arcId chunks [root] with ⟨stk', ok'⟩
  rw [hr] at hok; dsimp only at hok
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
  exact hchunks chunks [root] stk' (by rw [hr, hok.1]) (by rw [hok.2]; simp) root (by simp)

theorem check6DShard_sound {root : Box6} {chunks : List (List Cmd6)}
    (hok : check6DShard root chunks = true)
    {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    (hW1 : ∀ b az bz gz dz,
      checkCornerRay5D 0
        (Int.ofNat b.1.1, Int.ofNat (b.1.1 + b.1.2))
        (Int.ofNat b.2.1.1, Int.ofNat (b.2.1.1 + b.2.1.2))
        (Int.ofNat b.2.2.1.1, Int.ofNat (b.2.2.1.1 + b.2.2.1.2))
        (b.2.2.2.1.1, b.2.2.2.1.1 + Int.ofNat b.2.2.2.1.2)
        (b.2.2.2.2.1.1, b.2.2.2.2.1.1 + Int.ofNat b.2.2.2.2.1.2)
        az bz gz dz false ZERO_IV = true →
      ∀ u0 u1 u2 d τ₁ τ₂, inBox6 u0 u1 u2 d τ₁ τ₂ b → P u0 u1 u2 d τ₁ τ₂)
    (hW2 : ∀ b az bz gz dz,
      checkCornerRay5D 2
        (Int.ofNat b.1.1, Int.ofNat (b.1.1 + b.1.2))
        (Int.ofNat b.2.1.1, Int.ofNat (b.2.1.1 + b.2.1.2))
        (Int.ofNat b.2.2.1.1, Int.ofNat (b.2.2.1.1 + b.2.2.1.2))
        (b.2.2.2.1.1, b.2.2.2.1.1 + Int.ofNat b.2.2.2.1.2)
        (b.2.2.2.2.2.1, b.2.2.2.2.2.1 + Int.ofNat b.2.2.2.2.2.2)
        az bz gz dz false ZERO_IV = true →
      ∀ u0 u1 u2 d τ₁ τ₂, inBox6 u0 u1 u2 d τ₁ τ₂ b → P u0 u1 u2 d τ₁ τ₂)
    (hBE : ∀ b,
      checkSlideBE6D
        (Int.ofNat b.1.1, Int.ofNat (b.1.1 + b.1.2))
        (Int.ofNat b.2.1.1, Int.ofNat (b.2.1.1 + b.2.1.2))
        (Int.ofNat b.2.2.1.1, Int.ofNat (b.2.2.1.1 + b.2.2.1.2))
        (b.2.2.2.1.1, b.2.2.2.1.1 + Int.ofNat b.2.2.2.1.2)
        (b.2.2.2.2.1.1, b.2.2.2.2.1.1 + Int.ofNat b.2.2.2.2.1.2)
        (b.2.2.2.2.2.1, b.2.2.2.2.2.1 + Int.ofNat b.2.2.2.2.2.2) = true →
      ∀ u0 u1 u2 d τ₁ τ₂, inBox6 u0 u1 u2 d τ₁ τ₂ b → P u0 u1 u2 d τ₁ τ₂) :
    ∀ u0 u1 u2 d τ₁ τ₂, inBox6 u0 u1 u2 d τ₁ τ₂ root → P u0 u1 u2 d τ₁ τ₂ := by
  let Q : Box6 → Prop := fun b => ∀ u0 u1 u2 d τ₁ τ₂, inBox6 u0 u1 u2 d τ₁ τ₂ b → P u0 u1 u2 d τ₁ τ₂
  have hstep : ∀ cmd stk stk', step6D cmd stk = (stk', true) → (∀ b ∈ stk', Q b) → ∀ b ∈ stk, Q b := by
    intro cmd stk stk' hs hQ'
    cases stk with
    | nil => simp [step6D] at hs
    | cons b rest =>
      unfold step6D at hs; dsimp only at hs
      match htag : cmd.1 with
      | 0 =>
        rw [htag] at hs
        cases hev : Nat.beq (Nat.mod b.1.2 2) 0
        · rw [hev] at hs; exact absurd (Prod.mk.inj hs).2 (by decide)
        · rw [hev] at hs; dsimp only at hs; obtain ⟨rfl, _⟩ := Prod.mk.inj hs
          have hev' : b.1.2 % 2 = 0 := Nat.eq_of_beq_eq_true hev
          intro b' hb'; rcases List.mem_cons.mp hb' with rfl | hmem
          · intro u0 u1 u2 d τ₁ τ₂ hx; rcases inNatSpan_split hev' hx.1 with hl | hr
            · exact hQ' _ List.mem_cons_self u0 u1 u2 d τ₁ τ₂ ⟨hl, hx.2⟩
            · exact hQ' _ (List.mem_cons_of_mem _ List.mem_cons_self) u0 u1 u2 d τ₁ τ₂ ⟨hr, hx.2⟩
          · exact hQ' b' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
      | 1 =>
        rw [htag] at hs
        cases hev : Nat.beq (Nat.mod b.2.1.2 2) 0
        · rw [hev] at hs; exact absurd (Prod.mk.inj hs).2 (by decide)
        · rw [hev] at hs; dsimp only at hs; obtain ⟨rfl, _⟩ := Prod.mk.inj hs
          have hev' : b.2.1.2 % 2 = 0 := Nat.eq_of_beq_eq_true hev
          intro b' hb'; rcases List.mem_cons.mp hb' with rfl | hmem
          · intro u0 u1 u2 d τ₁ τ₂ hx; rcases inNatSpan_split hev' hx.2.1 with hl | hr
            · exact hQ' _ List.mem_cons_self u0 u1 u2 d τ₁ τ₂ ⟨hx.1, hl, hx.2.2⟩
            · exact hQ' _ (List.mem_cons_of_mem _ List.mem_cons_self) u0 u1 u2 d τ₁ τ₂ ⟨hx.1, hr, hx.2.2⟩
          · exact hQ' b' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
      | 2 =>
        rw [htag] at hs
        cases hev : Nat.beq (Nat.mod b.2.2.1.2 2) 0
        · rw [hev] at hs; exact absurd (Prod.mk.inj hs).2 (by decide)
        · rw [hev] at hs; dsimp only at hs; obtain ⟨rfl, _⟩ := Prod.mk.inj hs
          have hev' : b.2.2.1.2 % 2 = 0 := Nat.eq_of_beq_eq_true hev
          intro b' hb'; rcases List.mem_cons.mp hb' with rfl | hmem
          · intro u0 u1 u2 d τ₁ τ₂ hx; rcases inNatSpan_split hev' hx.2.2.1 with hl | hr
            · exact hQ' _ List.mem_cons_self u0 u1 u2 d τ₁ τ₂ ⟨hx.1, hx.2.1, hl, hx.2.2.2⟩
            · exact hQ' _ (List.mem_cons_of_mem _ List.mem_cons_self) u0 u1 u2 d τ₁ τ₂ ⟨hx.1, hx.2.1, hr, hx.2.2.2⟩
          · exact hQ' b' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
      | 3 =>
        rw [htag] at hs
        cases hev : Nat.beq (Nat.mod b.2.2.2.1.2 2) 0
        · rw [hev] at hs; exact absurd (Prod.mk.inj hs).2 (by decide)
        · rw [hev] at hs; dsimp only at hs; simp only [intAdd_eq] at hs; obtain ⟨rfl, _⟩ := Prod.mk.inj hs
          have hev' : b.2.2.2.1.2 % 2 = 0 := Nat.eq_of_beq_eq_true hev
          intro b' hb'; rcases List.mem_cons.mp hb' with rfl | hmem
          · intro u0 u1 u2 d τ₁ τ₂ hx; rcases inIntSpan_split hev' hx.2.2.2.1 with hl | hr
            · exact hQ' _ List.mem_cons_self u0 u1 u2 d τ₁ τ₂ ⟨hx.1, hx.2.1, hx.2.2.1, hl, hx.2.2.2.2⟩
            · exact hQ' _ (List.mem_cons_of_mem _ List.mem_cons_self) u0 u1 u2 d τ₁ τ₂ ⟨hx.1, hx.2.1, hx.2.2.1, hr, hx.2.2.2.2⟩
          · exact hQ' b' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
      | 4 =>
        rw [htag] at hs
        cases hev : Nat.beq (Nat.mod b.2.2.2.2.1.2 2) 0
        · rw [hev] at hs; exact absurd (Prod.mk.inj hs).2 (by decide)
        · rw [hev] at hs; dsimp only at hs; simp only [intAdd_eq] at hs; obtain ⟨rfl, _⟩ := Prod.mk.inj hs
          have hev' : b.2.2.2.2.1.2 % 2 = 0 := Nat.eq_of_beq_eq_true hev
          intro b' hb'; rcases List.mem_cons.mp hb' with rfl | hmem
          · intro u0 u1 u2 d τ₁ τ₂ hx; rcases inIntSpan_split hev' hx.2.2.2.2.1 with hl | hr
            · exact hQ' _ List.mem_cons_self u0 u1 u2 d τ₁ τ₂ ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hl, hx.2.2.2.2.2⟩
            · exact hQ' _ (List.mem_cons_of_mem _ List.mem_cons_self) u0 u1 u2 d τ₁ τ₂ ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hr, hx.2.2.2.2.2⟩
          · exact hQ' b' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
      | 5 =>
        rw [htag] at hs
        cases hev : Nat.beq (Nat.mod b.2.2.2.2.2.2 2) 0
        · rw [hev] at hs; exact absurd (Prod.mk.inj hs).2 (by decide)
        · rw [hev] at hs; dsimp only at hs; simp only [intAdd_eq] at hs; obtain ⟨rfl, _⟩ := Prod.mk.inj hs
          have hev' : b.2.2.2.2.2.2 % 2 = 0 := Nat.eq_of_beq_eq_true hev
          intro b' hb'; rcases List.mem_cons.mp hb' with rfl | hmem
          · intro u0 u1 u2 d τ₁ τ₂ hx; rcases inIntSpan_split hev' hx.2.2.2.2.2 with hl | hr
            · exact hQ' _ List.mem_cons_self u0 u1 u2 d τ₁ τ₂ ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hl⟩
            · exact hQ' _ (List.mem_cons_of_mem _ List.mem_cons_self) u0 u1 u2 d τ₁ τ₂ ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hr⟩
          · exact hQ' b' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
      | 6 =>
        rw [htag] at hs; simp only [intAdd_eq] at hs
        obtain ⟨rfl, hok1⟩ := Prod.mk.inj hs
        intro b' hb'; rcases List.mem_cons.mp hb' with rfl | hmem
        · exact hW1 b' cmd.2.1 cmd.2.2.1 cmd.2.2.2.1 cmd.2.2.2.2 hok1
        · exact hQ' b' hmem
      | 7 =>
        rw [htag] at hs; simp only [intAdd_eq] at hs
        obtain ⟨rfl, hok2⟩ := Prod.mk.inj hs
        intro b' hb'; rcases List.mem_cons.mp hb' with rfl | hmem
        · exact hW2 b' cmd.2.1 cmd.2.2.1 cmd.2.2.2.1 cmd.2.2.2.2 hok2
        · exact hQ' b' hmem
      | 8 =>
        rw [htag] at hs; simp only [intAdd_eq] at hs
        obtain ⟨rfl, hokB⟩ := Prod.mk.inj hs
        intro b' hb'; rcases List.mem_cons.mp hb' with rfl | hmem
        · exact hBE b' hokB
        · exact hQ' b' hmem
      | _ + 9 =>
        rw [htag] at hs; exact absurd (Prod.mk.inj hs).2 (by decide)
  have hchunk : ∀ cs stk stk', run6DChunk cs stk = (stk', true) → (∀ b ∈ stk', Q b) → ∀ b ∈ stk, Q b := by
    intro cs; induction cs with
    | nil => intro stk stk' h hQ'; obtain ⟨rfl, _⟩ := Prod.mk.inj h; exact hQ'
    | cons c cs ih =>
      intro stk stk' h hQ'; unfold run6DChunk at h
      rcases hs : step6D c stk with ⟨stk1, ok1⟩; rw [hs] at h; dsimp only at h
      cases ok1
      · simp at h
      · exact hstep c stk stk1 hs (ih stk1 stk' (by simpa using h) hQ')
  have hchunks : ∀ chs stk stk', run6DChunks chs stk = (stk', true) → (∀ b ∈ stk', Q b) → ∀ b ∈ stk, Q b := by
    intro chs; induction chs with
    | nil => intro stk stk' h hQ'; obtain ⟨rfl, _⟩ := Prod.mk.inj h; exact hQ'
    | cons ch chs ih =>
      intro stk stk' h hQ'; unfold run6DChunks at h
      rcases hs : run6DChunk ch stk with ⟨stk1, ok1⟩; rw [hs] at h; dsimp only at h
      cases ok1
      · simp at h
      · exact hchunk ch stk stk1 hs (ih stk1 stk' (by simpa using h) hQ')
  unfold check6DShard at hok
  rcases hr : run6DChunks chunks [root] with ⟨stk', ok'⟩
  rw [hr] at hok; dsimp only at hok
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
  exact hchunks chunks [root] stk' (by rw [hr, hok.1]) (by rw [hok.2]; simp) root (by simp)

end C57c
