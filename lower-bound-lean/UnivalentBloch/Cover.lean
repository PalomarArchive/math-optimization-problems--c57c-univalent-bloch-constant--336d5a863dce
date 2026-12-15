module

public import UnivalentBloch.SlidingDisk
public import UnivalentBloch.Shards.Aux5D
public import UnivalentBloch.Shards.Ext01
public import UnivalentBloch.Shards.Ext02
public import UnivalentBloch.Shards.Ext03
public import UnivalentBloch.Shards.Ext04
public import UnivalentBloch.Shards.Ext05
public import UnivalentBloch.Shards.Ext06
public import UnivalentBloch.Shards.Ext07
public import UnivalentBloch.Shards.Ext08
public import UnivalentBloch.Shards.Ext09
public import UnivalentBloch.Shards.Ext10
public import UnivalentBloch.Shards.Ext11
public import UnivalentBloch.Shards.Ext12
public import UnivalentBloch.Shards.Ext13
public import UnivalentBloch.Shards.Ext14
public import UnivalentBloch.Shards.Ext15
public import UnivalentBloch.Shards.Ext16
public import UnivalentBloch.Shards.Ext17
public import UnivalentBloch.Shards.Ext18
public import UnivalentBloch.Shards.Ext19
public import UnivalentBloch.Shards.Ext20
public import UnivalentBloch.Shards.Ext21
public import UnivalentBloch.Shards.Ext22
public import UnivalentBloch.Shards.Ext23
public import UnivalentBloch.Shards.Ext24
public import UnivalentBloch.Shards.Slide01
public import UnivalentBloch.Shards.Slide02
public import UnivalentBloch.Shards.Slide03
public import UnivalentBloch.Shards.Slide04
public import UnivalentBloch.Shards.Slide05
public import UnivalentBloch.Shards.Slide06
public import UnivalentBloch.Shards.Slide07
public import UnivalentBloch.Shards.Slide08
public import UnivalentBloch.Shards.Slide09
public import UnivalentBloch.Shards.Slide10
public import UnivalentBloch.Shards.Slide11
public import UnivalentBloch.Shards.Slide12
public import UnivalentBloch.Shards.Slide13
public import UnivalentBloch.Shards.Slide14
public import UnivalentBloch.Shards.Slide15
public import UnivalentBloch.Shards.Slide16
public import UnivalentBloch.Shards.Slide17
public import UnivalentBloch.Shards.Slide18
public import UnivalentBloch.Shards.Slide19
public import UnivalentBloch.Shards.Slide20
public import UnivalentBloch.Shards.Slide21
public import UnivalentBloch.Shards.Slide22
public import UnivalentBloch.Shards.Slide23
public import UnivalentBloch.Shards.Slide24

@[expose] public section

namespace C57c

private def ExtProp (arcId : Nat) (x0 x1 x2 τ : ℝ) : Prop :=
  let s := x0 * (1 / 3); let u := x1 * (2 / 3); let v := x2 * (2 / 3)
  ((2 / 3 - s ^ 2 / 2) ^ 2 < u ^ 2 + v ^ 2) ∨
  ((255 / 256 : ℝ) ≤ x0 ∧ x1 ≤ 1 / 16 ∧ x2 ≤ 1 / 16) ∨
  (∃ az bz gz dz : ℤ,
    let c := centerW26Real s u v
    let e := arcUnitReal arcId τ
    let ρ := polarPHiReal c.1 c.2 e.1 e.2
    0 ≤ az * az - bz * bz ∧ 0 ≤ az * gz - bz * dz ∧ 0 ≤ gz * gz - dz * dz ∧
    0 < ρ ∧ ρ < MConst ∧ evalP2Real s u v e.1 e.2 ρ az bz gz dz < 0)

private def Aux5DProp (arcId : Nat) (u0 u1 u2 d τ : ℝ) : Prop :=
  ∃ az bz gz dz : ℤ,
    let s := (255 / 768 : ℝ) + u0 * (1 / 768); let u := u1 * (1 / 24); let v := u2 * (1 / 24)
    let c := centerW26Real s u v; let e := arcUnitReal arcId τ
    let ρ := polarPHiReal (c.1 + d) c.2 e.1 e.2
    0 ≤ az * az - bz * bz ∧ 0 ≤ az * gz - bz * dz ∧ 0 ≤ gz * gz - dz * dz ∧
    0 < ρ ∧ ρ < MConst ∧ evalP2Real s u v e.1 e.2 ρ az bz gz dz < 0

private def Slide6DProp (u0 u1 u2 d τ₁ τ₂ : ℝ) : Prop :=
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

private lemma extArc_of_shard {arcId : Nat} {root : Box4} {chunks : List (List Cmd4)}
    (hok : checkExt4Shard arcId root chunks = true) :
    ∀ x0 x1 x2 τ : ℝ, inBox4 x0 x1 x2 τ root → x0 ≤ 1 → ExtProp arcId x0 x1 x2 τ := by
  have h := checkExt4Shard_sound hok (P := fun x0 x1 x2 τ => x0 ≤ 1 → ExtProp arcId x0 x1 x2 τ)
    (fun b hA x0 x1 x2 τ hb hx0 => Or.inl (checkAcap4_sound hA hb hx0))
    (fun b hC x0 x1 x2 τ hb _ => Or.inr (Or.inl (checkCorner4_sound hC hb)))
    (fun b az bz gz dz hF x0 x1 x2 τ hb _ =>
      Or.inr (Or.inr ⟨az, bz, gz, dz, checkExtF2_sound hF hb.1 hb.2.1 hb.2.2.1 hb.2.2.2⟩))
  exact h

private lemma aux5D_of_shard {arcId : Nat} {root : Box5} {chunks : List (List Cmd5)}
    (hok : check5DShard arcId root chunks = true) :
    ∀ u0 u1 u2 d τ : ℝ, inBox5 u0 u1 u2 d τ root → Aux5DProp arcId u0 u1 u2 d τ :=
  check5DShard_sound hok (P := Aux5DProp arcId)
    (fun b az bz gz dz hF u0 u1 u2 d τ hb =>
      ⟨az, bz, gz, dz, by
        simpa using checkCornerRay5D_sound (rhoFixed := 0) hF hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2 (by simp)⟩)

private lemma slide6D_of_shard {root : Box6} {chunks : List (List Cmd6)}
    (hok : check6DShard root chunks = true) :
    ∀ u0 u1 u2 d τ₁ τ₂ : ℝ, inBox6 u0 u1 u2 d τ₁ τ₂ root → Slide6DProp u0 u1 u2 d τ₁ τ₂ :=
  check6DShard_sound hok (P := Slide6DProp)
    (fun b az bz gz dz hW1 u0 u1 u2 d τ₁ τ₂ hb =>
      Or.inl ⟨az, bz, gz, dz, by
        simpa using checkCornerRay5D_sound (rhoFixed := 0) hW1 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 (by simp)⟩)
    (fun b az bz gz dz hW2 u0 u1 u2 d τ₁ τ₂ hb =>
      Or.inr (Or.inl ⟨az, bz, gz, dz, by
        simpa using checkCornerRay5D_sound (rhoFixed := 0) hW2 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.2 (by simp)⟩))
    (fun b hBE u0 u1 u2 d τ₁ τ₂ hb =>
      Or.inr (Or.inr (checkSlideBE6D_sound hBE hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2)))

private lemma splitBox4_0 {P : ℝ → ℝ → ℝ → ℝ → Prop} {lo w hw lo' : Nat} {s1 s2 s3 : Nat × Nat}
    (h1 : w = hw + hw) (h2 : lo' = lo + hw)
    (hl : ∀ x0 x1 x2 τ, inBox4 x0 x1 x2 τ ((lo, hw), s1, s2, s3) → P x0 x1 x2 τ)
    (hr : ∀ x0 x1 x2 τ, inBox4 x0 x1 x2 τ ((lo', hw), s1, s2, s3) → P x0 x1 x2 τ) :
    ∀ x0 x1 x2 τ, inBox4 x0 x1 x2 τ ((lo, w), s1, s2, s3) → P x0 x1 x2 τ := by
  intro x0 x1 x2 τ hb
  have hev : w % 2 = 0 := by omega
  have hdiv : w / 2 = hw := by omega
  rcases inNatSpan_split hev hb.1 with h | h
  · rw [hdiv] at h; exact hl x0 x1 x2 τ ⟨h, hb.2⟩
  · rw [hdiv, ← h2] at h; exact hr x0 x1 x2 τ ⟨h, hb.2⟩

private lemma splitBox4_1 {P : ℝ → ℝ → ℝ → ℝ → Prop} {s0 : Nat × Nat} {lo w hw lo' : Nat} {s2 s3 : Nat × Nat}
    (h1 : w = hw + hw) (h2 : lo' = lo + hw)
    (hl : ∀ x0 x1 x2 τ, inBox4 x0 x1 x2 τ (s0, (lo, hw), s2, s3) → P x0 x1 x2 τ)
    (hr : ∀ x0 x1 x2 τ, inBox4 x0 x1 x2 τ (s0, (lo', hw), s2, s3) → P x0 x1 x2 τ) :
    ∀ x0 x1 x2 τ, inBox4 x0 x1 x2 τ (s0, (lo, w), s2, s3) → P x0 x1 x2 τ := by
  intro x0 x1 x2 τ hb
  have hev : w % 2 = 0 := by omega
  have hdiv : w / 2 = hw := by omega
  rcases inNatSpan_split hev hb.2.1 with h | h
  · rw [hdiv] at h; exact hl x0 x1 x2 τ ⟨hb.1, h, hb.2.2⟩
  · rw [hdiv, ← h2] at h; exact hr x0 x1 x2 τ ⟨hb.1, h, hb.2.2⟩

private lemma splitBox4_2 {P : ℝ → ℝ → ℝ → ℝ → Prop} {s0 s1 : Nat × Nat} {lo w hw lo' : Nat} {s3 : Nat × Nat}
    (h1 : w = hw + hw) (h2 : lo' = lo + hw)
    (hl : ∀ x0 x1 x2 τ, inBox4 x0 x1 x2 τ (s0, s1, (lo, hw), s3) → P x0 x1 x2 τ)
    (hr : ∀ x0 x1 x2 τ, inBox4 x0 x1 x2 τ (s0, s1, (lo', hw), s3) → P x0 x1 x2 τ) :
    ∀ x0 x1 x2 τ, inBox4 x0 x1 x2 τ (s0, s1, (lo, w), s3) → P x0 x1 x2 τ := by
  intro x0 x1 x2 τ hb
  have hev : w % 2 = 0 := by omega
  have hdiv : w / 2 = hw := by omega
  rcases inNatSpan_split hev hb.2.2.1 with h | h
  · rw [hdiv] at h; exact hl x0 x1 x2 τ ⟨hb.1, hb.2.1, h, hb.2.2.2⟩
  · rw [hdiv, ← h2] at h; exact hr x0 x1 x2 τ ⟨hb.1, hb.2.1, h, hb.2.2.2⟩

private lemma splitBox4_3 {P : ℝ → ℝ → ℝ → ℝ → Prop} {s0 s1 s2 : Nat × Nat} {lo w hw lo' : Nat}
    (h1 : w = hw + hw) (h2 : lo' = lo + hw)
    (hl : ∀ x0 x1 x2 τ, inBox4 x0 x1 x2 τ (s0, s1, s2, (lo, hw)) → P x0 x1 x2 τ)
    (hr : ∀ x0 x1 x2 τ, inBox4 x0 x1 x2 τ (s0, s1, s2, (lo', hw)) → P x0 x1 x2 τ) :
    ∀ x0 x1 x2 τ, inBox4 x0 x1 x2 τ (s0, s1, s2, (lo, w)) → P x0 x1 x2 τ := by
  intro x0 x1 x2 τ hb
  have hev : w % 2 = 0 := by omega
  have hdiv : w / 2 = hw := by omega
  rcases inTauSpan_split hev hb.2.2.2 with h | h
  · rw [hdiv] at h; exact hl x0 x1 x2 τ ⟨hb.1, hb.2.1, hb.2.2.1, h⟩
  · rw [hdiv, ← h2] at h; exact hr x0 x1 x2 τ ⟨hb.1, hb.2.1, hb.2.2.1, h⟩

private lemma splitBox6_0 {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} {lo w hw lo' : Nat} {s1 s2 : Nat × Nat} {s3 s4 s5 : Int × Nat}
    (h1 : w = hw + hw) (h2 : lo' = lo + hw)
    (hl : ∀ u0 u1 u2 d τ₁ τ₂, inBox6 u0 u1 u2 d τ₁ τ₂ ((lo, hw), s1, s2, s3, s4, s5) → P u0 u1 u2 d τ₁ τ₂)
    (hr : ∀ u0 u1 u2 d τ₁ τ₂, inBox6 u0 u1 u2 d τ₁ τ₂ ((lo', hw), s1, s2, s3, s4, s5) → P u0 u1 u2 d τ₁ τ₂) :
    ∀ u0 u1 u2 d τ₁ τ₂, inBox6 u0 u1 u2 d τ₁ τ₂ ((lo, w), s1, s2, s3, s4, s5) → P u0 u1 u2 d τ₁ τ₂ := by
  intro u0 u1 u2 d τ₁ τ₂ hb
  have hev : w % 2 = 0 := by omega
  have hdiv : w / 2 = hw := by omega
  rcases inNatSpan_split hev hb.1 with h | h
  · rw [hdiv] at h; exact hl u0 u1 u2 d τ₁ τ₂ ⟨h, hb.2⟩
  · rw [hdiv, ← h2] at h; exact hr u0 u1 u2 d τ₁ τ₂ ⟨h, hb.2⟩

private lemma splitBox6_1 {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} {s0 : Nat × Nat} {lo w hw lo' : Nat} {s2 : Nat × Nat} {s3 s4 s5 : Int × Nat}
    (h1 : w = hw + hw) (h2 : lo' = lo + hw)
    (hl : ∀ u0 u1 u2 d τ₁ τ₂, inBox6 u0 u1 u2 d τ₁ τ₂ (s0, (lo, hw), s2, s3, s4, s5) → P u0 u1 u2 d τ₁ τ₂)
    (hr : ∀ u0 u1 u2 d τ₁ τ₂, inBox6 u0 u1 u2 d τ₁ τ₂ (s0, (lo', hw), s2, s3, s4, s5) → P u0 u1 u2 d τ₁ τ₂) :
    ∀ u0 u1 u2 d τ₁ τ₂, inBox6 u0 u1 u2 d τ₁ τ₂ (s0, (lo, w), s2, s3, s4, s5) → P u0 u1 u2 d τ₁ τ₂ := by
  intro u0 u1 u2 d τ₁ τ₂ hb
  have hev : w % 2 = 0 := by omega
  have hdiv : w / 2 = hw := by omega
  rcases inNatSpan_split hev hb.2.1 with h | h
  · rw [hdiv] at h; exact hl u0 u1 u2 d τ₁ τ₂ ⟨hb.1, h, hb.2.2⟩
  · rw [hdiv, ← h2] at h; exact hr u0 u1 u2 d τ₁ τ₂ ⟨hb.1, h, hb.2.2⟩

private lemma splitBox6_2 {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} {s0 s1 : Nat × Nat} {lo w hw lo' : Nat} {s3 s4 s5 : Int × Nat}
    (h1 : w = hw + hw) (h2 : lo' = lo + hw)
    (hl : ∀ u0 u1 u2 d τ₁ τ₂, inBox6 u0 u1 u2 d τ₁ τ₂ (s0, s1, (lo, hw), s3, s4, s5) → P u0 u1 u2 d τ₁ τ₂)
    (hr : ∀ u0 u1 u2 d τ₁ τ₂, inBox6 u0 u1 u2 d τ₁ τ₂ (s0, s1, (lo', hw), s3, s4, s5) → P u0 u1 u2 d τ₁ τ₂) :
    ∀ u0 u1 u2 d τ₁ τ₂, inBox6 u0 u1 u2 d τ₁ τ₂ (s0, s1, (lo, w), s3, s4, s5) → P u0 u1 u2 d τ₁ τ₂ := by
  intro u0 u1 u2 d τ₁ τ₂ hb
  have hev : w % 2 = 0 := by omega
  have hdiv : w / 2 = hw := by omega
  rcases inNatSpan_split hev hb.2.2.1 with h | h
  · rw [hdiv] at h; exact hl u0 u1 u2 d τ₁ τ₂ ⟨hb.1, hb.2.1, h, hb.2.2.2⟩
  · rw [hdiv, ← h2] at h; exact hr u0 u1 u2 d τ₁ τ₂ ⟨hb.1, hb.2.1, h, hb.2.2.2⟩

private lemma splitBox6_3 {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} {s0 s1 s2 : Nat × Nat} {lo lo' : Int} {w hw : Nat} {s4 s5 : Int × Nat}
    (h1 : w = hw + hw) (h2 : lo' = lo + Int.ofNat hw)
    (hl : ∀ u0 u1 u2 d τ₁ τ₂, inBox6 u0 u1 u2 d τ₁ τ₂ (s0, s1, s2, (lo, hw), s4, s5) → P u0 u1 u2 d τ₁ τ₂)
    (hr : ∀ u0 u1 u2 d τ₁ τ₂, inBox6 u0 u1 u2 d τ₁ τ₂ (s0, s1, s2, (lo', hw), s4, s5) → P u0 u1 u2 d τ₁ τ₂) :
    ∀ u0 u1 u2 d τ₁ τ₂, inBox6 u0 u1 u2 d τ₁ τ₂ (s0, s1, s2, (lo, w), s4, s5) → P u0 u1 u2 d τ₁ τ₂ := by
  intro u0 u1 u2 d τ₁ τ₂ hb
  have hev : w % 2 = 0 := by omega
  have hdiv : w / 2 = hw := by omega
  rcases inIntSpan_split hev hb.2.2.2.1 with h | h
  · rw [hdiv] at h; exact hl u0 u1 u2 d τ₁ τ₂ ⟨hb.1, hb.2.1, hb.2.2.1, h, hb.2.2.2.2⟩
  · rw [hdiv, ← h2] at h; exact hr u0 u1 u2 d τ₁ τ₂ ⟨hb.1, hb.2.1, hb.2.2.1, h, hb.2.2.2.2⟩

private lemma splitBox6_4 {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} {s0 s1 s2 : Nat × Nat} {s3 : Int × Nat} {lo lo' : Int} {w hw : Nat} {s5 : Int × Nat}
    (h1 : w = hw + hw) (h2 : lo' = lo + Int.ofNat hw)
    (hl : ∀ u0 u1 u2 d τ₁ τ₂, inBox6 u0 u1 u2 d τ₁ τ₂ (s0, s1, s2, s3, (lo, hw), s5) → P u0 u1 u2 d τ₁ τ₂)
    (hr : ∀ u0 u1 u2 d τ₁ τ₂, inBox6 u0 u1 u2 d τ₁ τ₂ (s0, s1, s2, s3, (lo', hw), s5) → P u0 u1 u2 d τ₁ τ₂) :
    ∀ u0 u1 u2 d τ₁ τ₂, inBox6 u0 u1 u2 d τ₁ τ₂ (s0, s1, s2, s3, (lo, w), s5) → P u0 u1 u2 d τ₁ τ₂ := by
  intro u0 u1 u2 d τ₁ τ₂ hb
  have hev : w % 2 = 0 := by omega
  have hdiv : w / 2 = hw := by omega
  rcases inIntSpan_split hev hb.2.2.2.2.1 with h | h
  · rw [hdiv] at h; exact hl u0 u1 u2 d τ₁ τ₂ ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, h, hb.2.2.2.2.2⟩
  · rw [hdiv, ← h2] at h; exact hr u0 u1 u2 d τ₁ τ₂ ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, h, hb.2.2.2.2.2⟩

private lemma splitBox6_5 {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} {s0 s1 s2 : Nat × Nat} {s3 s4 : Int × Nat} {lo lo' : Int} {w hw : Nat}
    (h1 : w = hw + hw) (h2 : lo' = lo + Int.ofNat hw)
    (hl : ∀ u0 u1 u2 d τ₁ τ₂, inBox6 u0 u1 u2 d τ₁ τ₂ (s0, s1, s2, s3, s4, (lo, hw)) → P u0 u1 u2 d τ₁ τ₂)
    (hr : ∀ u0 u1 u2 d τ₁ τ₂, inBox6 u0 u1 u2 d τ₁ τ₂ (s0, s1, s2, s3, s4, (lo', hw)) → P u0 u1 u2 d τ₁ τ₂) :
    ∀ u0 u1 u2 d τ₁ τ₂, inBox6 u0 u1 u2 d τ₁ τ₂ (s0, s1, s2, s3, s4, (lo, w)) → P u0 u1 u2 d τ₁ τ₂ := by
  intro u0 u1 u2 d τ₁ τ₂ hb
  have hev : w % 2 = 0 := by omega
  have hdiv : w / 2 = hw := by omega
  rcases inIntSpan_split hev hb.2.2.2.2.2 with h | h
  · rw [hdiv] at h; exact hl u0 u1 u2 d τ₁ τ₂ ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, h⟩
  · rw [hdiv, ← h2] at h; exact hr u0 u1 u2 d τ₁ τ₂ ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, h⟩

private lemma inNatSpan_unit {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : inNatSpan x (0, 268435456) := by
  unfold inNatSpan inIv ONE; constructor <;> norm_num <;> linarith

private lemma inTauSpan_half {τ : ℝ} (h0 : -1 / 2 ≤ τ) (h1 : τ ≤ 1 / 2) :
    inIv τ (Int.ofNat 0 + HALF_NEG_INT, Int.ofNat (0 + 268435456) + HALF_NEG_INT) := by
  unfold inIv ONE HALF_NEG_INT; constructor <;> norm_num <;> linarith

private lemma inIntSpan_delta {d : ℝ} (h0 : -deltaConst ≤ d) (h1 : d ≤ deltaConst) :
    inIntSpan d (-65536, 131072) := by
  unfold inIntSpan inIv ONE; unfold deltaConst at h0 h1; constructor <;> norm_num <;> linarith

private lemma inIntSpan_delta_neg : inIntSpan (-deltaConst) (-65536, 0) := by
  unfold inIntSpan inIv ONE deltaConst; constructor <;> norm_num

private lemma inIntSpan_delta_pos : inIntSpan deltaConst (65536, 0) := by
  unfold inIntSpan inIv ONE deltaConst; constructor <;> norm_num

private lemma inIntSpan_half {τ : ℝ} (h0 : -1 / 2 ≤ τ) (h1 : τ ≤ 1 / 2) :
    inIntSpan τ (-134217728, 268435456) := by
  unfold inIntSpan inIv ONE; constructor <;> norm_num <;> linarith

private lemma inIntSpan_tail_neg {τ : ℝ} (h0 : -1 / 2 ≤ τ) (h1 : τ ≤ -tauCapConst) :
    inIntSpan τ (-134217728, 125829120) := by
  unfold inIntSpan inIv ONE; unfold tauCapConst at h1; constructor <;> norm_num <;> linarith

private lemma inIntSpan_tail_pos {τ : ℝ} (h0 : tauCapConst ≤ τ) (h1 : τ ≤ 1 / 2) :
    inIntSpan τ (8388608, 125829120) := by
  unfold inIntSpan inIv ONE; unfold tauCapConst at h0; constructor <;> norm_num <;> linarith

private lemma inIntSpan_tauCap {τ : ℝ} (h0 : -tauCapConst ≤ τ) (h1 : τ ≤ tauCapConst) :
    inIntSpan τ (-8388608, 16777216) := by
  unfold inIntSpan inIv ONE; unfold tauCapConst at h0 h1; constructor <;> norm_num <;> linarith

private theorem extArc0_ok :
    ∀ x0 x1 x2 τ : ℝ, inBox4 x0 x1 x2 τ ((0, 268435456), (0, 268435456), (0, 268435456), (0, 268435456)) →
      x0 ≤ 1 → ExtProp 0 x0 x1 x2 τ :=
  (splitBox4_3 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
    (splitBox4_3 (hw := 67108864) (lo' := 67108864) (by decide) (by decide)
      (splitBox4_3 (hw := 33554432) (lo' := 33554432) (by decide) (by decide)
        (splitBox4_2 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
          (extArc_of_shard ext04_0_ok)
          (extArc_of_shard ext19_1_ok))
        (extArc_of_shard ext23_0_ok))
      (extArc_of_shard ext17_0_ok))
    (splitBox4_3 (hw := 67108864) (lo' := 201326592) (by decide) (by decide)
      (splitBox4_2 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
        (extArc_of_shard ext03_0_ok)
        (splitBox4_3 (hw := 33554432) (lo' := 167772160) (by decide) (by decide)
          (extArc_of_shard ext16_1_ok)
          (splitBox4_1 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
            (extArc_of_shard ext13_0_ok)
            (extArc_of_shard ext24_0_ok))))
      (splitBox4_2 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
        (splitBox4_1 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
          (extArc_of_shard ext17_1_ok)
          (splitBox4_3 (hw := 33554432) (lo' := 234881024) (by decide) (by decide)
            (splitBox4_0 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
              (extArc_of_shard ext22_2_ok)
              (splitBox4_1 (hw := 67108864) (lo' := 201326592) (by decide) (by decide)
                (extArc_of_shard ext20_1_ok)
                (extArc_of_shard ext09_0_ok)))
            (extArc_of_shard ext15_0_ok)))
        (splitBox4_1 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
          (extArc_of_shard ext19_0_ok)
          (splitBox4_3 (hw := 33554432) (lo' := 234881024) (by decide) (by decide)
            (splitBox4_2 (hw := 67108864) (lo' := 201326592) (by decide) (by decide)
              (extArc_of_shard ext10_0_ok)
              (extArc_of_shard ext22_1_ok))
            (extArc_of_shard ext24_1_ok))))))

private theorem extArc1_ok :
    ∀ x0 x1 x2 τ : ℝ, inBox4 x0 x1 x2 τ ((0, 268435456), (0, 268435456), (0, 268435456), (0, 268435456)) →
      x0 ≤ 1 → ExtProp 1 x0 x1 x2 τ :=
  (splitBox4_3 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
    (splitBox4_3 (hw := 67108864) (lo' := 67108864) (by decide) (by decide)
      (splitBox4_2 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
        (splitBox4_1 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
          (extArc_of_shard ext24_2_ok)
          (splitBox4_3 (hw := 33554432) (lo' := 33554432) (by decide) (by decide)
            (splitBox4_1 (hw := 67108864) (lo' := 201326592) (by decide) (by decide)
              (extArc_of_shard ext14_1_ok)
              (extArc_of_shard ext02_0_ok))
            (extArc_of_shard ext23_1_ok)))
        (extArc_of_shard ext05_0_ok))
      (extArc_of_shard ext15_1_ok))
    (extArc_of_shard ext18_1_ok))

private theorem extArc2_ok :
    ∀ x0 x1 x2 τ : ℝ, inBox4 x0 x1 x2 τ ((0, 268435456), (0, 268435456), (0, 268435456), (0, 268435456)) →
      x0 ≤ 1 → ExtProp 2 x0 x1 x2 τ :=
  (splitBox4_3 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
    (splitBox4_3 (hw := 67108864) (lo' := 67108864) (by decide) (by decide)
      (extArc_of_shard ext21_1_ok)
      (splitBox4_2 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
        (extArc_of_shard ext08_0_ok)
        (splitBox4_1 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
          (extArc_of_shard ext06_0_ok)
          (extArc_of_shard ext11_0_ok))))
    (extArc_of_shard ext12_0_ok))

private theorem extArc3_ok :
    ∀ x0 x1 x2 τ : ℝ, inBox4 x0 x1 x2 τ ((0, 268435456), (0, 268435456), (0, 268435456), (0, 268435456)) →
      x0 ≤ 1 → ExtProp 3 x0 x1 x2 τ :=
  (splitBox4_3 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
    (extArc_of_shard ext18_0_ok)
    (splitBox4_3 (hw := 67108864) (lo' := 201326592) (by decide) (by decide)
      (splitBox4_2 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
        (extArc_of_shard ext21_0_ok)
        (splitBox4_1 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
          (splitBox4_3 (hw := 33554432) (lo' := 167772160) (by decide) (by decide)
            (extArc_of_shard ext14_0_ok)
            (extArc_of_shard ext22_0_ok))
          (extArc_of_shard ext01_0_ok)))
      (splitBox4_2 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
        (splitBox4_3 (hw := 33554432) (lo' := 234881024) (by decide) (by decide)
          (splitBox4_1 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
            (extArc_of_shard ext23_2_ok)
            (extArc_of_shard ext07_0_ok))
          (extArc_of_shard ext16_0_ok))
        (extArc_of_shard ext20_0_ok))))

theorem extCoverHolds : ExtCoverHolds := by
  intro arcId harc x0 x1 x2 τ hx00 hx01 hx10 hx11 hx20 hx21 ht0 ht1
  have hb : inBox4 x0 x1 x2 τ ((0, 268435456), (0, 268435456), (0, 268435456), (0, 268435456)) :=
    ⟨inNatSpan_unit hx00 hx01, inNatSpan_unit hx10 hx11, inNatSpan_unit hx20 hx21, inTauSpan_half ht0 ht1⟩
  have hcases : arcId = 0 ∨ arcId = 1 ∨ arcId = 2 ∨ arcId = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact extArc0_ok x0 x1 x2 τ hb hx01
  · exact extArc1_ok x0 x1 x2 τ hb hx01
  · exact extArc2_ok x0 x1 x2 τ hb hx01
  · exact extArc3_ok x0 x1 x2 τ hb hx01

theorem aux5DCoverHolds : Aux5DCoverHolds := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro arcId harc u0 u1 u2 d τ hu00 hu01 hu10 hu11 hu20 hu21 hd0 hd1 ht0 ht1
    have hb : inBox5 u0 u1 u2 d τ ((0, 268435456), (0, 268435456), (0, 268435456), (-65536, 131072), (-134217728, 268435456)) :=
      ⟨inNatSpan_unit hu00 hu01, inNatSpan_unit hu10 hu11, inNatSpan_unit hu20 hu21,
       inIntSpan_delta hd0 hd1, inIntSpan_half ht0 ht1⟩
    rcases harc with rfl | rfl
    · exact aux5D_of_shard c13_arc1_ok u0 u1 u2 d τ hb
    · exact aux5D_of_shard c13_arc3_ok u0 u1 u2 d τ hb
  · intro u0 u1 u2 τ hu00 hu01 hu10 hu11 hu20 hu21 ht0 ht1
    exact aux5D_of_shard c2_r_ok u0 u1 u2 (-deltaConst) τ
      ⟨inNatSpan_unit hu00 hu01, inNatSpan_unit hu10 hu11, inNatSpan_unit hu20 hu21,
       inIntSpan_delta_neg, inIntSpan_half ht0 ht1⟩
  · intro u0 u1 u2 τ hu00 hu01 hu10 hu11 hu20 hu21 ht0 ht1
    exact aux5D_of_shard c2_l_ok u0 u1 u2 deltaConst τ
      ⟨inNatSpan_unit hu00 hu01, inNatSpan_unit hu10 hu11, inNatSpan_unit hu20 hu21,
       inIntSpan_delta_pos, inIntSpan_half ht0 ht1⟩
  · intro arcId harc u0 u1 u2 d τ hu00 hu01 hu10 hu11 hu20 hu21 hd0 hd1 ht0 ht1 htail
    rcases harc with rfl | rfl
    · rcases htail with htn | htp
      · exact aux5D_of_shard c_tail_0n_ok u0 u1 u2 d τ
          ⟨inNatSpan_unit hu00 hu01, inNatSpan_unit hu10 hu11, inNatSpan_unit hu20 hu21,
           inIntSpan_delta hd0 hd1, inIntSpan_tail_neg ht0 htn⟩
      · exact aux5D_of_shard c_tail_0p_ok u0 u1 u2 d τ
          ⟨inNatSpan_unit hu00 hu01, inNatSpan_unit hu10 hu11, inNatSpan_unit hu20 hu21,
           inIntSpan_delta hd0 hd1, inIntSpan_tail_pos htp ht1⟩
    · rcases htail with htn | htp
      · exact aux5D_of_shard c_tail_2n_ok u0 u1 u2 d τ
          ⟨inNatSpan_unit hu00 hu01, inNatSpan_unit hu10 hu11, inNatSpan_unit hu20 hu21,
           inIntSpan_delta hd0 hd1, inIntSpan_tail_neg ht0 htn⟩
      · exact aux5D_of_shard c_tail_2p_ok u0 u1 u2 d τ
          ⟨inNatSpan_unit hu00 hu01, inNatSpan_unit hu10 hu11, inNatSpan_unit hu20 hu21,
           inIntSpan_delta hd0 hd1, inIntSpan_tail_pos htp ht1⟩

private theorem slide6D_root_ok :
    ∀ u0 u1 u2 d τ₁ τ₂ : ℝ,
      inBox6 u0 u1 u2 d τ₁ τ₂ ((0, 268435456), (0, 268435456), (0, 268435456), (-65536, 131072), (-8388608, 16777216), (-8388608, 16777216)) →
      Slide6DProp u0 u1 u2 d τ₁ τ₂ :=
  (splitBox6_5 (hw := 8388608) (lo' := 0) (by decide) (by decide)
    (splitBox6_4 (hw := 8388608) (lo' := 0) (by decide) (by decide)
      (splitBox6_4 (hw := 4194304) (lo' := (-4194304)) (by decide) (by decide)
        (splitBox6_5 (hw := 4194304) (lo' := (-4194304)) (by decide) (by decide)
          (slide6D_of_shard slide23_2_ok)
          (slide6D_of_shard slide21_0_ok))
        (splitBox6_5 (hw := 4194304) (lo' := (-4194304)) (by decide) (by decide)
          (splitBox6_5 (hw := 2097152) (lo' := (-6291456)) (by decide) (by decide)
            (slide6D_of_shard slide21_3_ok)
            (slide6D_of_shard slide03_0_ok))
          (splitBox6_4 (hw := 2097152) (lo' := (-2097152)) (by decide) (by decide)
            (splitBox6_2 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
              (splitBox6_5 (hw := 2097152) (lo' := (-2097152)) (by decide) (by decide)
                (slide6D_of_shard slide22_0_ok)
                (splitBox6_4 (hw := 1048576) (lo' := (-3145728)) (by decide) (by decide)
                  (slide6D_of_shard slide10_3_ok)
                  (slide6D_of_shard slide21_1_ok)))
              (slide6D_of_shard slide08_3_ok))
            (splitBox6_2 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
              (splitBox6_5 (hw := 2097152) (lo' := (-2097152)) (by decide) (by decide)
                (splitBox6_1 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
                  (splitBox6_5 (hw := 1048576) (lo' := (-3145728)) (by decide) (by decide)
                    (slide6D_of_shard slide06_3_ok)
                    (slide6D_of_shard slide04_0_ok))
                  (slide6D_of_shard slide16_2_ok))
                (splitBox6_1 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
                  (splitBox6_4 (hw := 1048576) (lo' := (-1048576)) (by decide) (by decide)
                    (splitBox6_2 (hw := 67108864) (lo' := 67108864) (by decide) (by decide)
                      (splitBox6_5 (hw := 1048576) (lo' := (-1048576)) (by decide) (by decide)
                        (slide6D_of_shard slide24_1_ok)
                        (splitBox6_0 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
                          (slide6D_of_shard slide04_5_ok)
                          (slide6D_of_shard slide02_0_ok)))
                      (slide6D_of_shard slide07_3_ok))
                    (splitBox6_2 (hw := 67108864) (lo' := 67108864) (by decide) (by decide)
                      (splitBox6_5 (hw := 1048576) (lo' := (-1048576)) (by decide) (by decide)
                        (splitBox6_0 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
                          (slide6D_of_shard slide05_5_ok)
                          (splitBox6_0 (hw := 67108864) (lo' := 201326592) (by decide) (by decide)
                            (slide6D_of_shard slide24_4_ok)
                            (splitBox6_1 (hw := 67108864) (lo' := 67108864) (by decide) (by decide)
                              (splitBox6_5 (hw := 524288) (lo' := (-1572864)) (by decide) (by decide)
                                (slide6D_of_shard slide11_3_ok)
                                (slide6D_of_shard slide17_1_ok))
                              (slide6D_of_shard slide17_3_ok))))
                        (splitBox6_0 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
                          (slide6D_of_shard slide08_5_ok)
                          (splitBox6_0 (hw := 67108864) (lo' := 201326592) (by decide) (by decide)
                            (slide6D_of_shard slide23_4_ok)
                            (splitBox6_1 (hw := 67108864) (lo' := 67108864) (by decide) (by decide)
                              (splitBox6_4 (hw := 524288) (lo' := (-524288)) (by decide) (by decide)
                                (splitBox6_2 (hw := 33554432) (lo' := 33554432) (by decide) (by decide)
                                  (splitBox6_5 (hw := 524288) (lo' := (-524288)) (by decide) (by decide)
                                    (slide6D_of_shard slide02_2_ok)
                                    (slide6D_of_shard slide08_1_ok))
                                  (slide6D_of_shard slide04_3_ok))
                                (splitBox6_2 (hw := 33554432) (lo' := 33554432) (by decide) (by decide)
                                  (splitBox6_5 (hw := 524288) (lo' := (-524288)) (by decide) (by decide)
                                    (slide6D_of_shard slide14_0_ok)
                                    (splitBox6_0 (hw := 33554432) (lo' := 234881024) (by decide) (by decide)
                                      (slide6D_of_shard slide17_4_ok)
                                      (splitBox6_0 (hw := 16777216) (lo' := 251658240) (by decide) (by decide)
                                        (slide6D_of_shard slide02_4_ok)
                                        (splitBox6_1 (hw := 33554432) (lo' := 33554432) (by decide) (by decide)
                                          (splitBox6_4 (hw := 262144) (lo' := (-262144)) (by decide) (by decide)
                                            (slide6D_of_shard slide19_2_ok)
                                            (slide6D_of_shard slide14_1_ok))
                                          (slide6D_of_shard slide07_2_ok)))))
                                  (slide6D_of_shard slide04_1_ok)))
                              (slide6D_of_shard slide18_0_ok)))))
                      (slide6D_of_shard slide19_0_ok)))
                  (slide6D_of_shard slide07_0_ok)))
              (slide6D_of_shard slide18_1_ok)))))
      (splitBox6_5 (hw := 4194304) (lo' := (-4194304)) (by decide) (by decide)
        (slide6D_of_shard slide09_0_ok)
        (splitBox6_4 (hw := 4194304) (lo' := 4194304) (by decide) (by decide)
          (splitBox6_5 (hw := 2097152) (lo' := (-2097152)) (by decide) (by decide)
            (splitBox6_4 (hw := 2097152) (lo' := 2097152) (by decide) (by decide)
              (splitBox6_2 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
                (splitBox6_5 (hw := 1048576) (lo' := (-3145728)) (by decide) (by decide)
                  (slide6D_of_shard slide14_3_ok)
                  (slide6D_of_shard slide12_0_ok))
                (slide6D_of_shard slide13_2_ok))
              (slide6D_of_shard slide04_2_ok))
            (splitBox6_4 (hw := 2097152) (lo' := 2097152) (by decide) (by decide)
              (splitBox6_2 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
                (splitBox6_1 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
                  (splitBox6_5 (hw := 1048576) (lo' := (-1048576)) (by decide) (by decide)
                    (splitBox6_4 (hw := 1048576) (lo' := 1048576) (by decide) (by decide)
                      (splitBox6_0 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
                        (slide6D_of_shard slide04_4_ok)
                        (splitBox6_2 (hw := 67108864) (lo' := 67108864) (by decide) (by decide)
                          (splitBox6_5 (hw := 524288) (lo' := (-1572864)) (by decide) (by decide)
                            (slide6D_of_shard slide24_3_ok)
                            (slide6D_of_shard slide15_1_ok))
                          (slide6D_of_shard slide17_2_ok)))
                      (slide6D_of_shard slide07_1_ok))
                    (splitBox6_4 (hw := 1048576) (lo' := 1048576) (by decide) (by decide)
                      (splitBox6_2 (hw := 67108864) (lo' := 67108864) (by decide) (by decide)
                        (splitBox6_0 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
                          (slide6D_of_shard slide18_5_ok)
                          (splitBox6_0 (hw := 67108864) (lo' := 201326592) (by decide) (by decide)
                            (slide6D_of_shard slide20_4_ok)
                            (splitBox6_1 (hw := 67108864) (lo' := 67108864) (by decide) (by decide)
                              (splitBox6_5 (hw := 524288) (lo' := (-524288)) (by decide) (by decide)
                                (splitBox6_4 (hw := 524288) (lo' := 524288) (by decide) (by decide)
                                  (slide6D_of_shard slide01_0_ok)
                                  (slide6D_of_shard slide22_2_ok))
                                (splitBox6_4 (hw := 524288) (lo' := 524288) (by decide) (by decide)
                                  (splitBox6_2 (hw := 33554432) (lo' := 33554432) (by decide) (by decide)
                                    (splitBox6_0 (hw := 33554432) (lo' := 234881024) (by decide) (by decide)
                                      (slide6D_of_shard slide16_4_ok)
                                      (splitBox6_0 (hw := 16777216) (lo' := 251658240) (by decide) (by decide)
                                        (slide6D_of_shard slide22_4_ok)
                                        (splitBox6_1 (hw := 33554432) (lo' := 33554432) (by decide) (by decide)
                                          (splitBox6_5 (hw := 262144) (lo' := (-262144)) (by decide) (by decide)
                                            (slide6D_of_shard slide05_2_ok)
                                            (slide6D_of_shard slide11_1_ok))
                                          (slide6D_of_shard slide21_2_ok))))
                                    (slide6D_of_shard slide09_2_ok))
                                  (splitBox6_0 (hw := 33554432) (lo' := 234881024) (by decide) (by decide)
                                    (slide6D_of_shard slide08_4_ok)
                                    (slide6D_of_shard slide06_0_ok))))
                              (slide6D_of_shard slide17_0_ok))))
                        (slide6D_of_shard slide09_1_ok))
                      (splitBox6_0 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
                        (slide6D_of_shard slide18_4_ok)
                        (splitBox6_2 (hw := 67108864) (lo' := 67108864) (by decide) (by decide)
                          (splitBox6_4 (hw := 524288) (lo' := 1572864) (by decide) (by decide)
                            (slide6D_of_shard slide16_1_ok)
                            (slide6D_of_shard slide01_3_ok))
                          (slide6D_of_shard slide03_2_ok)))))
                  (slide6D_of_shard slide05_0_ok))
                (slide6D_of_shard slide03_1_ok))
              (splitBox6_2 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
                (splitBox6_4 (hw := 1048576) (lo' := 3145728) (by decide) (by decide)
                  (slide6D_of_shard slide15_0_ok)
                  (slide6D_of_shard slide15_3_ok))
                (slide6D_of_shard slide06_2_ok))))
          (slide6D_of_shard slide23_0_ok))))
    (splitBox6_4 (hw := 8388608) (lo' := 0) (by decide) (by decide)
      (splitBox6_5 (hw := 4194304) (lo' := 4194304) (by decide) (by decide)
        (splitBox6_4 (hw := 4194304) (lo' := (-4194304)) (by decide) (by decide)
          (slide6D_of_shard slide07_4_ok)
          (splitBox6_5 (hw := 2097152) (lo' := 2097152) (by decide) (by decide)
            (splitBox6_2 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
              (splitBox6_4 (hw := 2097152) (lo' := (-2097152)) (by decide) (by decide)
                (slide6D_of_shard slide19_3_ok)
                (splitBox6_5 (hw := 1048576) (lo' := 1048576) (by decide) (by decide)
                  (splitBox6_1 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
                    (splitBox6_2 (hw := 67108864) (lo' := 67108864) (by decide) (by decide)
                      (splitBox6_4 (hw := 1048576) (lo' := (-1048576)) (by decide) (by decide)
                        (slide6D_of_shard slide13_3_ok)
                        (splitBox6_0 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
                          (slide6D_of_shard slide03_4_ok)
                          (splitBox6_2 (hw := 33554432) (lo' := 33554432) (by decide) (by decide)
                            (splitBox6_0 (hw := 67108864) (lo' := 201326592) (by decide) (by decide)
                              (slide6D_of_shard slide19_4_ok)
                              (splitBox6_1 (hw := 67108864) (lo' := 67108864) (by decide) (by decide)
                                (splitBox6_5 (hw := 524288) (lo' := 524288) (by decide) (by decide)
                                  (splitBox6_4 (hw := 524288) (lo' := (-524288)) (by decide) (by decide)
                                    (slide6D_of_shard slide02_3_ok)
                                    (splitBox6_0 (hw := 33554432) (lo' := 234881024) (by decide) (by decide)
                                      (slide6D_of_shard slide24_5_ok)
                                      (splitBox6_2 (hw := 16777216) (lo' := 16777216) (by decide) (by decide)
                                        (slide6D_of_shard slide11_0_ok)
                                        (slide6D_of_shard slide20_3_ok))))
                                  (slide6D_of_shard slide09_3_ok))
                                (slide6D_of_shard slide16_3_ok)))
                            (slide6D_of_shard slide08_2_ok))))
                      (slide6D_of_shard slide01_4_ok))
                    (slide6D_of_shard slide03_3_ok))
                  (slide6D_of_shard slide16_0_ok)))
              (slide6D_of_shard slide14_4_ok))
            (slide6D_of_shard slide24_2_ok)))
        (slide6D_of_shard slide21_4_ok))
      (splitBox6_5 (hw := 4194304) (lo' := 4194304) (by decide) (by decide)
        (splitBox6_4 (hw := 4194304) (lo' := 4194304) (by decide) (by decide)
          (splitBox6_5 (hw := 2097152) (lo' := 2097152) (by decide) (by decide)
            (splitBox6_2 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
              (splitBox6_4 (hw := 2097152) (lo' := 2097152) (by decide) (by decide)
                (splitBox6_1 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
                  (splitBox6_5 (hw := 1048576) (lo' := 1048576) (by decide) (by decide)
                    (splitBox6_2 (hw := 67108864) (lo' := 67108864) (by decide) (by decide)
                      (splitBox6_4 (hw := 1048576) (lo' := 1048576) (by decide) (by decide)
                        (splitBox6_0 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
                          (slide6D_of_shard slide23_5_ok)
                          (splitBox6_0 (hw := 67108864) (lo' := 201326592) (by decide) (by decide)
                            (slide6D_of_shard slide06_4_ok)
                            (splitBox6_1 (hw := 67108864) (lo' := 67108864) (by decide) (by decide)
                              (splitBox6_5 (hw := 524288) (lo' := 524288) (by decide) (by decide)
                                (splitBox6_2 (hw := 33554432) (lo' := 33554432) (by decide) (by decide)
                                  (splitBox6_4 (hw := 524288) (lo' := 524288) (by decide) (by decide)
                                    (splitBox6_0 (hw := 33554432) (lo' := 234881024) (by decide) (by decide)
                                      (slide6D_of_shard slide02_5_ok)
                                      (splitBox6_0 (hw := 16777216) (lo' := 251658240) (by decide) (by decide)
                                        (slide6D_of_shard slide15_4_ok)
                                        (splitBox6_1 (hw := 33554432) (lo' := 33554432) (by decide) (by decide)
                                          (splitBox6_5 (hw := 262144) (lo' := 262144) (by decide) (by decide)
                                            (slide6D_of_shard slide13_1_ok)
                                            (slide6D_of_shard slide18_2_ok))
                                          (slide6D_of_shard slide20_2_ok))))
                                    (slide6D_of_shard slide13_0_ok))
                                  (slide6D_of_shard slide01_1_ok))
                                (splitBox6_2 (hw := 33554432) (lo' := 33554432) (by decide) (by decide)
                                  (splitBox6_4 (hw := 524288) (lo' := 524288) (by decide) (by decide)
                                    (slide6D_of_shard slide05_1_ok)
                                    (slide6D_of_shard slide01_2_ok))
                                  (slide6D_of_shard slide10_4_ok)))
                              (slide6D_of_shard slide20_0_ok))))
                        (splitBox6_0 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
                          (slide6D_of_shard slide22_5_ok)
                          (splitBox6_0 (hw := 67108864) (lo' := 201326592) (by decide) (by decide)
                            (slide6D_of_shard slide05_4_ok)
                            (splitBox6_1 (hw := 67108864) (lo' := 67108864) (by decide) (by decide)
                              (splitBox6_4 (hw := 524288) (lo' := 1572864) (by decide) (by decide)
                                (slide6D_of_shard slide19_1_ok)
                                (slide6D_of_shard slide22_3_ok))
                              (slide6D_of_shard slide12_3_ok)))))
                      (slide6D_of_shard slide22_1_ok))
                    (splitBox6_2 (hw := 67108864) (lo' := 67108864) (by decide) (by decide)
                      (splitBox6_4 (hw := 1048576) (lo' := 1048576) (by decide) (by decide)
                        (slide6D_of_shard slide08_0_ok)
                        (slide6D_of_shard slide12_1_ok))
                      (slide6D_of_shard slide23_3_ok)))
                  (slide6D_of_shard slide10_0_ok))
                (splitBox6_1 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
                  (splitBox6_4 (hw := 1048576) (lo' := 3145728) (by decide) (by decide)
                    (splitBox6_5 (hw := 1048576) (lo' := 1048576) (by decide) (by decide)
                      (slide6D_of_shard slide02_1_ok)
                      (slide6D_of_shard slide12_2_ok))
                    (slide6D_of_shard slide18_3_ok))
                  (slide6D_of_shard slide15_2_ok)))
              (slide6D_of_shard slide23_1_ok))
            (splitBox6_2 (hw := 134217728) (lo' := 134217728) (by decide) (by decide)
              (splitBox6_4 (hw := 2097152) (lo' := 2097152) (by decide) (by decide)
                (splitBox6_5 (hw := 1048576) (lo' := 3145728) (by decide) (by decide)
                  (slide6D_of_shard slide20_1_ok)
                  (slide6D_of_shard slide11_4_ok))
                (slide6D_of_shard slide24_0_ok))
              (slide6D_of_shard slide05_3_ok)))
          (splitBox6_4 (hw := 2097152) (lo' := 6291456) (by decide) (by decide)
            (splitBox6_5 (hw := 2097152) (lo' := 2097152) (by decide) (by decide)
              (slide6D_of_shard slide06_1_ok)
              (slide6D_of_shard slide14_2_ok))
            (slide6D_of_shard slide10_2_ok)))
        (splitBox6_4 (hw := 4194304) (lo' := 4194304) (by decide) (by decide)
          (slide6D_of_shard slide10_1_ok)
          (slide6D_of_shard slide11_2_ok)))))

theorem slide6DCoverHolds : Slide6DCoverHolds := by
  intro u0 u1 u2 d τ₁ τ₂ hu00 hu01 hu10 hu11 hu20 hu21 hd0 hd1 ht10 ht11 ht20 ht21
  exact slide6D_root_ok u0 u1 u2 d τ₁ τ₂
    ⟨inNatSpan_unit hu00 hu01, inNatSpan_unit hu10 hu11, inNatSpan_unit hu20 hu21,
     inIntSpan_delta hd0 hd1, inIntSpan_tauCap ht10 ht11, inIntSpan_tauCap ht20 ht21⟩

end C57c
