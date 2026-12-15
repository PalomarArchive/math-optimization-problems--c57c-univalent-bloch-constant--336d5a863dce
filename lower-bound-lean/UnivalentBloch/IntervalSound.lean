module

public import UnivalentBloch.IntervalCore
public import UnivalentBloch.GrunskyBE


@[expose] public section

namespace C57c

open Complex Metric Set Real


def inIv (x : ℝ) (I : Iv) : Prop :=
  (I.1 : ℝ) / (ONE : ℝ) ≤ x ∧ x ≤ (I.2 : ℝ) / (ONE : ℝ)

def inCIv (z : ℂ) (I : CIv) : Prop :=
  inIv z.re I.1 ∧ inIv z.im I.2

lemma ONE_pos_real : (0 : ℝ) < (ONE : ℝ) := by unfold ONE; norm_num

@[simp] lemma intNeg_eq (a : Int) : intNeg a = -a := by
  cases a with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

@[simp] lemma intAdd_eq (a b : Int) : intAdd a b = a + b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => rfl
    | negSucc n =>
      unfold intAdd
      dsimp only
      split
      · rename_i h; have hle : n + 1 ≤ m := Nat.le_of_ble_eq_true h
        change ((m - (n + 1) : ℕ) : ℤ) = (m : ℤ) + Int.negSucc n; omega
      · rename_i h; have hlt : m < n + 1 := Nat.lt_of_not_le (fun hc => by simp [Nat.ble_eq_true_of_le hc] at h)
        change Int.negSucc (n - m) = (m : ℤ) + Int.negSucc n; omega
  | negSucc m =>
    cases b with
    | ofNat n =>
      unfold intAdd
      dsimp only
      split
      · rename_i h; have hle : m + 1 ≤ n := Nat.le_of_ble_eq_true h
        change ((n - (m + 1) : ℕ) : ℤ) = Int.negSucc m + (n : ℤ); omega
      · rename_i h; have hlt : n < m + 1 := Nat.lt_of_not_le (fun hc => by simp [Nat.ble_eq_true_of_le hc] at h)
        change Int.negSucc (m - n) = Int.negSucc m + (n : ℤ); omega
    | negSucc n =>
      change Int.negSucc (m + n + 1) = Int.negSucc m + Int.negSucc n; omega

@[simp] lemma intSub_eq (a b : Int) : intSub a b = a - b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      unfold intSub
      dsimp only
      split
      · rename_i h; have hle : n ≤ m := Nat.le_of_ble_eq_true h
        change ((m - n : ℕ) : ℤ) = (m : ℤ) - (n : ℤ); omega
      · rename_i h; have hlt : m < n := Nat.lt_of_not_le (fun hc => by simp [Nat.ble_eq_true_of_le hc] at h)
        change Int.negSucc (n - m - 1) = (m : ℤ) - (n : ℤ); omega
    | negSucc n =>
      change ((m + (n + 1) : ℕ) : ℤ) = (m : ℤ) - Int.negSucc n; omega
  | negSucc m =>
    cases b with
    | ofNat n =>
      change Int.negSucc (m + n) = Int.negSucc m - (n : ℤ); omega
    | negSucc n =>
      unfold intSub
      dsimp only
      split
      · rename_i h; have hle : m ≤ n := Nat.le_of_ble_eq_true h
        change ((n - m : ℕ) : ℤ) = Int.negSucc m - Int.negSucc n; omega
      · rename_i h; have hlt : n < m := Nat.lt_of_not_le (fun hc => by simp [Nat.ble_eq_true_of_le hc] at h)
        change Int.negSucc (m - n - 1) = Int.negSucc m - Int.negSucc n; omega

@[simp] lemma intMulNat_eq (a : Int) (k : Nat) : intMulNat a k = a * (k : Int) := by
  cases a with
  | ofNat n => rfl
  | negSucc n =>
    unfold intMulNat
    dsimp only
    split
    · rename_i h
      have h0 : (n + 1) * k = 0 := Nat.eq_of_beq_eq_true h
      have hk : k = 0 := by nlinarith
      subst hk; simp
    · rename_i h
      have hne : (n + 1) * k ≠ 0 := fun hc => by simp [hc] at h
      change Int.negSucc ((n + 1) * k - 1) = Int.negSucc n * (k : ℤ)
      rw [Int.negSucc_eq, Int.negSucc_eq]
      have hpos : 1 ≤ (n + 1) * k := Nat.pos_of_ne_zero hne
      have hsub : (((n + 1) * k - 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) * (k : ℤ) - 1 := by
        rw [Nat.cast_sub hpos]; push_cast; ring
      rw [hsub]; push_cast; ring

@[simp] lemma intMul_eq (a b : Int) : intMul a b = a * b := by
  cases b with
  | ofNat n => simp [intMul]
  | negSucc n =>
    simp only [intMul, intMulNat_eq, intNeg_eq]
    rw [Int.negSucc_eq]; push_cast; ring

@[simp] lemma intSqNat_eq (a : Int) : (intSqNat a : Int) = a * a := by
  cases a with
  | ofNat n => simp [intSqNat]
  | negSucc n =>
    change (((n + 1) * (n + 1) : ℕ) : ℤ) = Int.negSucc n * Int.negSucc n
    rw [Int.negSucc_eq]; push_cast; ring

@[simp] lemma intBle_eq (a b : Int) : intBle a b = decide (a ≤ b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      unfold intBle
      by_cases h : m ≤ n
      · simp [Nat.ble_eq_true_of_le h, h]
      · have h2 : Nat.ble m n = false := Bool.eq_false_iff.mpr fun hc => h (Nat.le_of_ble_eq_true hc)
        simp [h2, h]
    | negSucc n =>
      change false = decide ((m : ℤ) ≤ Int.negSucc n)
      rw [eq_comm, decide_eq_false_iff_not]; omega
  | negSucc m =>
    cases b with
    | ofNat n =>
      change true = decide (Int.negSucc m ≤ (n : ℤ))
      rw [eq_comm, decide_eq_true_eq]; omega
    | negSucc n =>
      unfold intBle
      by_cases h : n ≤ m
      · have hi : Int.negSucc m ≤ Int.negSucc n := by omega
        simp [Nat.ble_eq_true_of_le h, hi]
      · have h2 : Nat.ble n m = false := Bool.eq_false_iff.mpr fun hc => h (Nat.le_of_ble_eq_true hc)
        have hi : ¬(Int.negSucc m ≤ Int.negSucc n) := by omega
        simp [h2, hi]

@[simp] lemma intBlt_eq (a b : Int) : intBlt a b = decide (a < b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      unfold intBlt
      by_cases h : m + 1 ≤ n
      · have hi : (m : ℤ) < (n : ℤ) := by omega
        change Nat.ble (m + 1) n = decide ((m : ℤ) < (n : ℤ))
        rw [Nat.ble_eq_true_of_le h, decide_eq_true hi]
      · have h2 : Nat.ble (m + 1) n = false := Bool.eq_false_iff.mpr fun hc => h (Nat.le_of_ble_eq_true hc)
        have hi : ¬((m : ℤ) < (n : ℤ)) := by omega
        change Nat.ble (m + 1) n = decide ((m : ℤ) < (n : ℤ))
        rw [h2, decide_eq_false hi]
    | negSucc n =>
      change false = decide ((m : ℤ) < Int.negSucc n)
      rw [eq_comm, decide_eq_false_iff_not]; omega
  | negSucc m =>
    cases b with
    | ofNat n =>
      change true = decide (Int.negSucc m < (n : ℤ))
      rw [eq_comm, decide_eq_true_eq]; omega
    | negSucc n =>
      unfold intBlt
      by_cases h : n + 1 ≤ m
      · have hi : Int.negSucc m < Int.negSucc n := by omega
        simp [Nat.ble_eq_true_of_le h, hi]
      · have h2 : Nat.ble (n + 1) m = false := Bool.eq_false_iff.mpr fun hc => h (Nat.le_of_ble_eq_true hc)
        have hi : ¬(Int.negSucc m < Int.negSucc n) := by omega
        simp [h2, hi]

lemma divFloorNat_le (a : ℤ) {d : ℕ} (hd : 0 < d) :
    (divFloorNat a d : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [le_div_iff₀ hd_pos]
  cases a with
  | ofNat n =>
    simp only [divFloorNat, divFloorPow, Int.ofNat_eq_natCast, Int.cast_natCast]
    exact_mod_cast Nat.div_mul_le_self n d
  | negSucc n =>
    simp only [divFloorNat, divFloorPow, Int.cast_negSucc]
    have hlt : n < (n / d + 1) * d := by
      have := Nat.div_add_mod n d
      have hmod := Nat.mod_lt n hd
      nlinarith
    have hle : n + 1 ≤ (n / d + 1) * d := hlt
    have hleR : ((n : ℝ) + 1) ≤ (((n / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hle
    push_cast
    change -(((n / d : ℕ) : ℝ) + 1) * (d : ℝ) ≤ -((n : ℝ) + 1)
    linarith

lemma le_divCeilNat (a : ℤ) {d : ℕ} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ (divCeilNat a d : ℝ) := by
  have h := divFloorNat_le (-a) hd
  simp only [divCeilNat, Int.cast_neg] at h ⊢
  rw [neg_div] at h
  linarith

lemma divFloor_le (a : ℤ) : (divFloor a : ℝ) ≤ (a : ℝ) / (ONE : ℝ) := by
  have h := divFloorNat_le a (d := ONE_NAT) (by unfold ONE_NAT; omega)
  simpa [divFloor, ONE, ONE_NAT] using h

lemma le_divCeil (a : ℤ) : (a : ℝ) / (ONE : ℝ) ≤ (divCeil a : ℝ) := by
  have h := le_divCeilNat a (d := ONE_NAT) (by unfold ONE_NAT; omega)
  simpa [divCeil, divCeilNat, ONE, ONE_NAT] using h

lemma divFloor_div_le (a : ℤ) :
    (divFloor a : ℝ) / (ONE : ℝ) ≤ (a : ℝ) / ((ONE : ℝ) * (ONE : ℝ)) := by
  have h1 := ONE_pos_real
  have h2 := divFloor_le a
  rw [div_le_div_iff₀ h1 (mul_pos h1 h1)]
  have h3 : (divFloor a : ℝ) * (ONE : ℝ) ≤ (a : ℝ) := (le_div_iff₀ h1).mp h2
  nlinarith

lemma le_divCeil_div (a : ℤ) :
    (a : ℝ) / ((ONE : ℝ) * (ONE : ℝ)) ≤ (divCeil a : ℝ) / (ONE : ℝ) := by
  have h1 := ONE_pos_real
  have h2 := le_divCeil a
  rw [div_le_div_iff₀ (mul_pos h1 h1) h1]
  have h3 : (a : ℝ) ≤ (divCeil a : ℝ) * (ONE : ℝ) := (div_le_iff₀ h1).mp h2
  nlinarith

lemma negFloor_eq (p : Nat) : negFloor p = divFloor (-(p : Int)) := by
  unfold negFloor divFloor divFloorNat divFloorPow
  cases p with
  | zero => rfl
  | succ k =>
    have hneg : -((k + 1 : ℕ) : ℤ) = Int.negSucc k := by omega
    change Int.negSucc ((k + 1 - 1) / ONE_NAT) = divFloorPow (-((k + 1 : ℕ) : ℤ)) ONE_NAT
    rw [hneg, Nat.add_sub_cancel]; rfl

lemma negCeil_eq (p : Nat) : negCeil p = divCeil (-(p : Int)) := by
  unfold negCeil divCeil divFloorNat divFloorPow
  rw [neg_neg]
  change (match Nat.beq (p / ONE_NAT) 0 with | true => Int.ofNat 0 | false => Int.negSucc (p / ONE_NAT - 1)) =
    -(((p / ONE_NAT : ℕ) : ℤ))
  cases h : p / ONE_NAT with
  | zero => rfl
  | succ q =>
    change Int.negSucc (q + 1 - 1) = -((q + 1 : ℕ) : ℤ)
    rw [Nat.add_sub_cancel]; omega

lemma divCeil_ofNat_eq (n : Nat) :
    Int.ofNat (Nat.div (Nat.add n ONE_M1) ONE_NAT) = divCeil (Int.ofNat n) := by
  unfold divCeil divFloorNat divFloorPow ONE_M1 ONE_NAT
  cases n with
  | zero => rfl
  | succ k =>
    have hneg : -((k + 1 : ℕ) : ℤ) = Int.negSucc k := by omega
    change (((k + 1 + 268435455) / 268435456 : ℕ) : ℤ) = -(divFloorPow (-((k + 1 : ℕ) : ℤ)) 268435456)
    rw [hneg]
    change (((k + 1 + 268435455) / 268435456 : ℕ) : ℤ) = -(Int.negSucc (k / 268435456))
    have hdiv : (k + 1 + 268435455) / 268435456 = k / 268435456 + 1 := by omega
    rw [hdiv]; omega

lemma divCeilPow_eq (a : Int) {d : Nat} (hd : 0 < d) :
    divCeilPow a d (d - 1) = divCeilNat a d := by
  unfold divCeilPow divCeilNat divFloorNat divFloorPow
  cases a with
  | ofNat n =>
    cases n with
    | zero =>
      have h0 : (0 + (d - 1)) / d = 0 := Nat.div_eq_of_lt (by omega)
      change Int.ofNat ((0 + (d - 1)) / d) = -(Int.ofNat (0 / d))
      rw [h0, Nat.zero_div]; rfl
    | succ k =>
      have hneg : -((k + 1 : ℕ) : ℤ) = Int.negSucc k := by omega
      change (((k + 1 + (d - 1)) / d : ℕ) : ℤ) = -(divFloorPow (-((k + 1 : ℕ) : ℤ)) d)
      rw [hneg]
      change (((k + 1 + (d - 1)) / d : ℕ) : ℤ) = -(Int.negSucc (k / d))
      have hdiv : (k + 1 + (d - 1)) / d = k / d + 1 := by
        have h1 : k + 1 + (d - 1) = k + d := by omega
        rw [h1, Nat.add_div_right k hd]
      rw [hdiv]; omega
  | negSucc n =>
    have hneg : -(Int.negSucc n) = ((n + 1 : ℕ) : ℤ) := by omega
    change (match Nat.beq ((n + 1) / d) 0 with | true => Int.ofNat 0 | false => Int.negSucc ((n + 1) / d - 1)) =
      -(divFloorPow (-(Int.negSucc n)) d)
    rw [hneg]
    change (match Nat.beq ((n + 1) / d) 0 with | true => Int.ofNat 0 | false => Int.negSucc ((n + 1) / d - 1)) =
      -((((n + 1) / d : ℕ) : ℤ))
    cases h : (n + 1) / d with
    | zero => rfl
    | succ q =>
      change Int.negSucc (q + 1 - 1) = -((q + 1 : ℕ) : ℤ)
      rw [Nat.add_sub_cancel]; omega

lemma inIv_zero : inIv 0 ZERO_IV := by
  unfold inIv ZERO_IV; simp

lemma inIv_one : inIv 1 ONE_IV := by
  unfold inIv ONE_IV ONE; simp

lemma inIv_int (k : ℤ) : inIv (k : ℝ) (k * ONE, k * ONE) := by
  have h := ONE_pos_real.ne'
  unfold inIv; push_cast; simp [mul_div_cancel_right₀ _ h]

lemma inIv_nat_mul_one (n : ℕ) : inIv (n : ℝ) (Int.ofNat (Nat.mul n ONE_NAT), Int.ofNat (Nat.mul n ONE_NAT)) := by
  have h := ONE_pos_real.ne'
  have hON : (ONE_NAT : ℝ) = (ONE : ℝ) := by unfold ONE_NAT ONE; norm_num
  change ((n * ONE_NAT : ℕ) : ℝ) / (ONE : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ ((n * ONE_NAT : ℕ) : ℝ) / (ONE : ℝ)
  rw [Nat.cast_mul, hON, mul_div_cancel_right₀ _ h]
  exact ⟨le_rfl, le_rfl⟩

lemma inIv_add {x y : ℝ} {I J : Iv} (hx : inIv x I) (hy : inIv y J) :
    inIv (x + y) (ivAdd I J) := by
  unfold inIv ivAdd at *; simp only [intAdd_eq]; push_cast; rw [add_div, add_div]; constructor <;> linarith

lemma inIv_sub {x y : ℝ} {I J : Iv} (hx : inIv x I) (hy : inIv y J) :
    inIv (x - y) (ivSub I J) := by
  unfold inIv ivSub at *; simp only [intSub_eq]; push_cast; rw [sub_div, sub_div]; constructor <;> linarith

lemma inIv_neg {x : ℝ} {I : Iv} (hx : inIv x I) : inIv (-x) (ivNeg I) := by
  unfold inIv ivNeg at *; simp only [intNeg_eq]; push_cast; rw [neg_div, neg_div]; constructor <;> linarith

lemma inIv_div2 {x : ℝ} {I : Iv} (hx : inIv x I) : inIv (x / 2) (ivDiv2 I) := by
  have hO := ONE_pos_real
  unfold inIv ivDiv2 at *
  have hlo : (divFloorPow I.1 2 : ℝ) ≤ (I.1 : ℝ) / 2 := by
    simpa [divFloorNat] using divFloorNat_le I.1 (d := 2) (by omega)
  have hhi : (I.2 : ℝ) / 2 ≤ (divCeilPow I.2 2 1 : ℝ) := by
    have := le_divCeilNat I.2 (d := 2) (by omega)
    simpa [divCeilPow_eq I.2 (d := 2) (by omega)] using this
  constructor
  · have h1 : (divFloorPow I.1 2 : ℝ) / (ONE : ℝ) ≤ ((I.1 : ℝ) / 2) / (ONE : ℝ) :=
      div_le_div_of_nonneg_right hlo hO.le
    rw [div_right_comm] at h1; linarith [hx.1]
  · have h2 : ((I.2 : ℝ) / 2) / (ONE : ℝ) ≤ (divCeilPow I.2 2 1 : ℝ) / (ONE : ℝ) :=
      div_le_div_of_nonneg_right hhi hO.le
    rw [div_right_comm] at h2; linarith [hx.2]

lemma inIv_div8 {x : ℝ} {I : Iv} (hx : inIv x I) : inIv (x / 8) (ivDiv8 I) := by
  have hO := ONE_pos_real
  unfold inIv ivDiv8 at *
  have hlo : (divFloorPow I.1 8 : ℝ) ≤ (I.1 : ℝ) / 8 := by
    simpa [divFloorNat] using divFloorNat_le I.1 (d := 8) (by omega)
  have hhi : (I.2 : ℝ) / 8 ≤ (divCeilPow I.2 8 7 : ℝ) := by
    have := le_divCeilNat I.2 (d := 8) (by omega)
    simpa [divCeilPow_eq I.2 (d := 8) (by omega)] using this
  constructor
  · have h1 : (divFloorPow I.1 8 : ℝ) / (ONE : ℝ) ≤ ((I.1 : ℝ) / 8) / (ONE : ℝ) :=
      div_le_div_of_nonneg_right hlo hO.le
    rw [div_right_comm] at h1; linarith [hx.1]
  · have h2 : ((I.2 : ℝ) / 8) / (ONE : ℝ) ≤ (divCeilPow I.2 8 7 : ℝ) / (ONE : ℝ) :=
      div_le_div_of_nonneg_right hhi hO.le
    rw [div_right_comm] at h2; linarith [hx.2]

lemma inIv_scaleNat {x : ℝ} {I : Iv} (hx : inIv x I) (k : ℕ) :
    inIv ((k : ℝ) * x) (ivScaleNat I k) := by
  have hkR : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  unfold inIv ivScaleNat at *
  simp only [intMulNat_eq]
  push_cast; rw [mul_div_right_comm, mul_div_right_comm]
  constructor <;> nlinarith

lemma inIv_scaleInt {x : ℝ} {I : Iv} (hx : inIv x I) (k : ℤ) :
    inIv ((k : ℝ) * x) (ivScaleInt I k) := by
  unfold inIv ivScaleInt at *
  cases k with
  | ofNat kn =>
    simp only [intMulNat_eq, Int.ofNat_eq_natCast]
    have hkR : (0 : ℝ) ≤ (kn : ℝ) := Nat.cast_nonneg kn
    push_cast; rw [mul_div_right_comm, mul_div_right_comm]
    constructor <;> nlinarith
  | negSucc kn =>
    change (((intMulNat (intNeg I.2) (kn + 1) : ℤ) : ℝ) / (ONE : ℝ) ≤ (Int.negSucc kn : ℝ) * x ∧
      (Int.negSucc kn : ℝ) * x ≤ ((intMulNat (intNeg I.1) (kn + 1) : ℤ) : ℝ) / (ONE : ℝ))
    simp only [intMulNat_eq, intNeg_eq, Int.cast_negSucc]
    have hkR : (0 : ℝ) ≤ ((kn + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at hkR ⊢
    rw [mul_div_right_comm, mul_div_right_comm, neg_div, neg_div]
    constructor <;> nlinarith

lemma inIv_mul_aux {x y : ℝ} {a b c d : ℤ}
    (_hx : (a : ℝ) / (ONE : ℝ) ≤ x ∧ x ≤ (b : ℝ) / (ONE : ℝ))
    (_hy : (c : ℝ) / (ONE : ℝ) ≤ y ∧ y ≤ (d : ℝ) / (ONE : ℝ))
    {lo hi : ℤ}
    (hlo : (lo : ℝ) / ((ONE : ℝ) * (ONE : ℝ)) ≤ x * y)
    (hhi : x * y ≤ (hi : ℝ) / ((ONE : ℝ) * (ONE : ℝ))) :
    inIv (x * y) (divFloor lo, divCeil hi) :=
  ⟨le_trans (divFloor_div_le lo) hlo, le_trans hhi (le_divCeil_div hi)⟩

lemma inIv_mulPos {x y : ℝ} {I J : Iv} (hx : inIv x I) (hy : inIv y J) (hJ : 0 ≤ J.1) :
    inIv (x * y) (ivMulPos I J) := by
  have hO := ONE_pos_real
  have hO2 : (0 : ℝ) < (ONE : ℝ) * (ONE : ℝ) := mul_pos hO hO
  have hx1 : (I.1 : ℝ) ≤ x * (ONE : ℝ) := (div_le_iff₀ hO).mp hx.1
  have hx2 : x * (ONE : ℝ) ≤ (I.2 : ℝ) := (le_div_iff₀ hO).mp hx.2
  have hy1 : (J.1 : ℝ) ≤ y * (ONE : ℝ) := (div_le_iff₀ hO).mp hy.1
  have hy2 : y * (ONE : ℝ) ≤ (J.2 : ℝ) := (le_div_iff₀ hO).mp hy.2
  have hJ12 : J.1 ≤ J.2 := Int.cast_le.mp (le_trans hy1 hy2)
  have hmk : ∀ lo hi : ℤ,
      (lo : ℝ) ≤ (x * (ONE : ℝ)) * (y * (ONE : ℝ)) →
      (x * (ONE : ℝ)) * (y * (ONE : ℝ)) ≤ (hi : ℝ) →
      inIv (x * y) (divFloor lo, divCeil hi) := fun lo hi hlo hhi =>
    inIv_mul_aux hx hy
      ((div_le_iff₀ hO2).mpr (by linarith))
      ((le_div_iff₀ hO2).mpr (by linarith))
  unfold ivMulPos
  cases h1 : J.1 with
  | negSucc _ => omega
  | ofNat cl =>
    cases h2 : J.2 with
    | negSucc _ => omega
    | ofNat ch =>
      rw [h1] at hy1; rw [h2] at hy2
      have hcl : (0 : ℝ) ≤ (cl : ℝ) := Nat.cast_nonneg cl
      have hch : (0 : ℝ) ≤ (ch : ℝ) := Nat.cast_nonneg ch
      have hy0 : 0 ≤ y * (ONE : ℝ) := le_trans hcl (by simpa using hy1)
      unfold ivMulPosNat
      cases ha1 : I.1 with
      | ofNat al =>
        cases ha2 : I.2 with
        | ofNat ah =>
          rw [ha1] at hx1; rw [ha2] at hx2
          have hal : (0 : ℝ) ≤ (al : ℝ) := Nat.cast_nonneg al
          have hlo : Int.ofNat (Nat.div (Nat.mul al cl) ONE_NAT) = divFloor (Int.ofNat (al * cl)) := rfl
          have hhi : Int.ofNat (Nat.div (Nat.add (Nat.mul ah ch) ONE_M1) ONE_NAT) = divCeil (Int.ofNat (ah * ch)) :=
            divCeil_ofNat_eq (ah * ch)
          dsimp only; rw [hlo, hhi]
          exact hmk _ _ (by simp at hx1 hy1 ⊢; nlinarith) (by simp at hx2 hy2 ⊢; nlinarith)
        | negSucc ah =>
          rw [ha1] at hx1; rw [ha2] at hx2; exfalso
          have : (al : ℝ) ≤ -((ah : ℝ) + 1) := by simpa using le_trans hx1 hx2
          linarith [Nat.cast_nonneg (α := ℝ) al, Nat.cast_nonneg (α := ℝ) ah]
      | negSucc al =>
        cases ha2 : I.2 with
        | ofNat ah =>
          rw [ha1] at hx1; rw [ha2] at hx2
          dsimp only; rw [negFloor_eq, divCeil_ofNat_eq]
          exact hmk _ _ (by simp [Int.cast_negSucc] at hx1 hy2 ⊢; nlinarith)
            (by simp at hx2 hy2 ⊢; nlinarith)
        | negSucc ah =>
          rw [ha1] at hx1; rw [ha2] at hx2
          dsimp only; rw [negFloor_eq, negCeil_eq]
          exact hmk _ _ (by simp [Int.cast_negSucc] at hx1 hy2 ⊢; nlinarith)
            (by simp [Int.cast_negSucc] at hx2 hy1 ⊢; nlinarith)

lemma inIv_mul {x y : ℝ} {I J : Iv} (hx : inIv x I) (hy : inIv y J) :
    inIv (x * y) (ivMul I J) := by
  have hO := ONE_pos_real
  have hO2 : (0 : ℝ) < (ONE : ℝ) * (ONE : ℝ) := mul_pos hO hO
  have hx1 : (I.1 : ℝ) ≤ x * (ONE : ℝ) := (div_le_iff₀ hO).mp hx.1
  have hx2 : x * (ONE : ℝ) ≤ (I.2 : ℝ) := (le_div_iff₀ hO).mp hx.2
  have hy1 : (J.1 : ℝ) ≤ y * (ONE : ℝ) := (div_le_iff₀ hO).mp hy.1
  have hy2 : y * (ONE : ℝ) ≤ (J.2 : ℝ) := (le_div_iff₀ hO).mp hy.2
  have hI12 : I.1 ≤ I.2 := Int.cast_le.mp (le_trans hx1 hx2)
  have hJ12 : J.1 ≤ J.2 := Int.cast_le.mp (le_trans hy1 hy2)
  have hmk : ∀ lo hi : ℤ,
      (lo : ℝ) ≤ (x * (ONE : ℝ)) * (y * (ONE : ℝ)) →
      (x * (ONE : ℝ)) * (y * (ONE : ℝ)) ≤ (hi : ℝ) →
      inIv (x * y) (divFloor lo, divCeil hi) := fun lo hi hlo hhi =>
    inIv_mul_aux hx hy
      ((div_le_iff₀ hO2).mpr (by linarith))
      ((le_div_iff₀ hO2).mpr (by linarith))
  unfold ivMul
  cases ha1 : I.1 with
  | ofNat al =>
    cases ha2 : I.2 with
    | negSucc _ => rw [ha1, ha2] at hI12; simp only [Int.ofNat_eq_natCast] at hI12; omega
    | ofNat ah =>
      cases hb1 : J.1 with
      | ofNat bl =>
        cases hb2 : J.2 with
        | negSucc _ => rw [hb1, hb2] at hJ12; simp only [Int.ofNat_eq_natCast] at hJ12; omega
        | ofNat bh =>
          rw [ha1] at hx1; rw [ha2] at hx2; rw [hb1] at hy1; rw [hb2] at hy2
          dsimp only
          change inIv (x * y) (divFloor (Int.ofNat (al * bl)), Int.ofNat (Nat.div (Nat.add (ah * bh) ONE_M1) ONE_NAT))
          rw [divCeil_ofNat_eq]
          exact hmk _ _ (by simp at hx1 hy1 ⊢; nlinarith [Nat.cast_nonneg (α := ℝ) al, Nat.cast_nonneg (α := ℝ) bl])
            (by simp at hx1 hx2 hy1 hy2 ⊢; nlinarith [Nat.cast_nonneg (α := ℝ) al, Nat.cast_nonneg (α := ℝ) bl])
      | negSucc bl =>
        cases hb2 : J.2 with
        | ofNat bh =>
          rw [ha1] at hx1; rw [ha2] at hx2; rw [hb1] at hy1; rw [hb2] at hy2
          dsimp only; rw [negFloor_eq, divCeil_ofNat_eq]
          exact hmk _ _ (by simp [Int.cast_negSucc] at hx1 hx2 hy1 ⊢; nlinarith [Nat.cast_nonneg (α := ℝ) al])
            (by simp at hx1 hx2 hy2 ⊢; nlinarith [Nat.cast_nonneg (α := ℝ) al, Nat.cast_nonneg (α := ℝ) bh])
        | negSucc bh =>
          rw [ha1] at hx1; rw [ha2] at hx2; rw [hb1] at hy1; rw [hb2] at hy2
          dsimp only; rw [negFloor_eq, negCeil_eq]
          exact hmk _ _ (by simp [Int.cast_negSucc] at hx1 hx2 hy1 hy2 ⊢; nlinarith [Nat.cast_nonneg (α := ℝ) al])
            (by simp [Int.cast_negSucc] at hx1 hx2 hy1 hy2 ⊢; nlinarith [Nat.cast_nonneg (α := ℝ) al])
  | negSucc al =>
    cases ha2 : I.2 with
    | negSucc ah =>
      cases hb1 : J.1 with
      | ofNat bl =>
        cases hb2 : J.2 with
        | negSucc _ => rw [hb1, hb2] at hJ12; simp only [Int.ofNat_eq_natCast] at hJ12; omega
        | ofNat bh =>
          rw [ha1] at hx1; rw [ha2] at hx2; rw [hb1] at hy1; rw [hb2] at hy2
          dsimp only; rw [negFloor_eq, negCeil_eq]
          exact hmk _ _ (by simp [Int.cast_negSucc] at hx1 hx2 hy1 hy2 ⊢; nlinarith [Nat.cast_nonneg (α := ℝ) bl])
            (by simp [Int.cast_negSucc] at hx1 hx2 hy1 hy2 ⊢; nlinarith [Nat.cast_nonneg (α := ℝ) bl])
      | negSucc bl =>
        cases hb2 : J.2 with
        | ofNat bh =>
          rw [ha1] at hx1; rw [ha2] at hx2; rw [hb1] at hy1; rw [hb2] at hy2
          dsimp only; rw [negFloor_eq, divCeil_ofNat_eq]
          exact hmk _ _ (by simp [Int.cast_negSucc] at hx1 hx2 hy1 hy2 ⊢; nlinarith [Nat.cast_nonneg (α := ℝ) bh])
            (by simp [Int.cast_negSucc] at hx1 hx2 hy1 hy2 ⊢; nlinarith [Nat.cast_nonneg (α := ℝ) bh])
        | negSucc bh =>
          rw [ha1] at hx1; rw [ha2] at hx2; rw [hb1] at hy1; rw [hb2] at hy2
          dsimp only
          change inIv (x * y) (divFloor (Int.ofNat ((ah + 1) * (bh + 1))),
            Int.ofNat (Nat.div (Nat.add ((al + 1) * (bl + 1)) ONE_M1) ONE_NAT))
          rw [divCeil_ofNat_eq]
          exact hmk _ _ (by simp [Int.cast_negSucc] at hx1 hx2 hy1 hy2 ⊢; nlinarith)
            (by simp [Int.cast_negSucc] at hx1 hx2 hy1 hy2 ⊢; nlinarith)
    | ofNat ah =>
      cases hb1 : J.1 with
      | ofNat bl =>
        cases hb2 : J.2 with
        | negSucc _ => rw [hb1, hb2] at hJ12; simp only [Int.ofNat_eq_natCast] at hJ12; omega
        | ofNat bh =>
          rw [ha1] at hx1; rw [ha2] at hx2; rw [hb1] at hy1; rw [hb2] at hy2
          dsimp only; rw [negFloor_eq, divCeil_ofNat_eq]
          exact hmk _ _ (by simp [Int.cast_negSucc] at hx1 hx2 hy1 hy2 ⊢; nlinarith [Nat.cast_nonneg (α := ℝ) bl])
            (by simp [Int.cast_negSucc] at hx1 hx2 hy1 hy2 ⊢; nlinarith [Nat.cast_nonneg (α := ℝ) bl, Nat.cast_nonneg (α := ℝ) ah])
      | negSucc bl =>
        cases hb2 : J.2 with
        | negSucc bh =>
          rw [ha1] at hx1; rw [ha2] at hx2; rw [hb1] at hy1; rw [hb2] at hy2
          dsimp only; rw [negFloor_eq, divCeil_ofNat_eq]
          exact hmk _ _ (by simp [Int.cast_negSucc] at hx1 hx2 hy1 hy2 ⊢; nlinarith [Nat.cast_nonneg (α := ℝ) ah])
            (by simp [Int.cast_negSucc] at hx1 hx2 hy1 hy2 ⊢; nlinarith [Nat.cast_nonneg (α := ℝ) ah])
        | ofNat bh =>
          rw [ha1] at hx1; rw [ha2] at hx2; rw [hb1] at hy1; rw [hb2] at hy2
          dsimp only
          set p1 := Nat.mul (Nat.add al 1) bh
          set p2 := Nat.mul ah (Nat.add bl 1)
          set p3 := Nat.mul (Nat.add al 1) (Nat.add bl 1)
          set p4 := Nat.mul ah bh
          set plo := match Nat.ble p1 p2 with | true => p2 | false => p1
          set phi := match Nat.ble p3 p4 with | true => p4 | false => p3
          have hplo1 : p1 ≤ plo := by
            dsimp only [plo]; split
            · rename_i h; exact Nat.le_of_ble_eq_true h
            · exact le_rfl
          have hplo2 : p2 ≤ plo := by
            dsimp only [plo]; split
            · exact le_rfl
            · rename_i h; exact Nat.le_of_lt (Nat.lt_of_not_le (fun hc => by simp [Nat.ble_eq_true_of_le hc] at h))
          have hphi3 : p3 ≤ phi := by
            dsimp only [phi]; split
            · rename_i h; exact Nat.le_of_ble_eq_true h
            · exact le_rfl
          have hphi4 : p4 ≤ phi := by
            dsimp only [phi]; split
            · exact le_rfl
            · rename_i h; exact Nat.le_of_lt (Nat.lt_of_not_le (fun hc => by simp [Nat.ble_eq_true_of_le hc] at h))
          rw [negFloor_eq, divCeil_ofNat_eq]
          have hplo1R : ((al + 1 : ℕ) : ℝ) * (bh : ℝ) ≤ (plo : ℝ) := by exact_mod_cast hplo1
          have hplo2R : (ah : ℝ) * ((bl + 1 : ℕ) : ℝ) ≤ (plo : ℝ) := by exact_mod_cast hplo2
          have hphi3R : ((al + 1 : ℕ) : ℝ) * ((bl + 1 : ℕ) : ℝ) ≤ (phi : ℝ) := by exact_mod_cast hphi3
          have hphi4R : (ah : ℝ) * (bh : ℝ) ≤ (phi : ℝ) := by exact_mod_cast hphi4
          push_cast at hplo1R hplo2R hphi3R hphi4R
          simp [Int.cast_negSucc] at hx1 hx2 hy1 hy2
          exact hmk _ _
            (by
              dsimp only [plo] at hplo1R hplo2R
              cases hb12 : Nat.ble p1 p2 <;> simp only [hb12] at hplo1R hplo2R ⊢ <;>
              (push_cast
               by_cases hx0 : 0 ≤ x * (ONE : ℝ) <;> by_cases hy0 : 0 ≤ y * (ONE : ℝ)
               · exact le_trans (neg_nonpos.mpr (Nat.cast_nonneg _)) (mul_nonneg hx0 hy0)
               · nlinarith only [hx0, hy0, hx2, hy1, hplo2R]
               · nlinarith only [hx0, hy0, hx1, hy2, hplo1R]
               · nlinarith only [hx0, hy0, Nat.cast_nonneg (α := ℝ) p1, Nat.cast_nonneg (α := ℝ) p2]))
            (by
              dsimp only [phi] at hphi3R hphi4R
              cases hb34 : Nat.ble p3 p4 <;> simp only [hb34] at hphi3R hphi4R ⊢ <;>
              (simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
               by_cases hx0 : 0 ≤ x * (ONE : ℝ) <;> by_cases hy0 : 0 ≤ y * (ONE : ℝ)
               · nlinarith only [hx0, hy0, hx2, hy2, hphi4R]
               · nlinarith only [hx0, hy0, Nat.cast_nonneg (α := ℝ) p3, Nat.cast_nonneg (α := ℝ) p4]
               · nlinarith only [hx0, hy0, Nat.cast_nonneg (α := ℝ) p3, Nat.cast_nonneg (α := ℝ) p4]
               · nlinarith only [hx0, hy0, hx1, hy1, hphi3R]))

lemma inIv_sq {x : ℝ} {I : Iv} (hx : inIv x I) : inIv (x ^ 2) (ivSq I) := by
  have hO := ONE_pos_real
  have hO2 : (0 : ℝ) < (ONE : ℝ) * (ONE : ℝ) := mul_pos hO hO
  have hx1 : (I.1 : ℝ) ≤ x * (ONE : ℝ) := (div_le_iff₀ hO).mp hx.1
  have hx2 : x * (ONE : ℝ) ≤ (I.2 : ℝ) := (le_div_iff₀ hO).mp hx.2
  have hI12 : I.1 ≤ I.2 := Int.cast_le.mp (le_trans hx1 hx2)
  have hmk : ∀ lo hi : ℤ,
      (lo : ℝ) ≤ (x * (ONE : ℝ)) ^ 2 → (x * (ONE : ℝ)) ^ 2 ≤ (hi : ℝ) →
      inIv (x ^ 2) (divFloor lo, divCeil hi) := fun lo hi hlo hhi => by
    rw [sq]
    exact inIv_mul_aux hx hx ((div_le_iff₀ hO2).mpr (by nlinarith)) ((le_div_iff₀ hO2).mpr (by nlinarith))
  unfold ivSq
  cases ha1 : I.1 with
  | ofNat al =>
    cases ha2 : I.2 with
    | negSucc _ => rw [ha1, ha2] at hI12; simp only [Int.ofNat_eq_natCast] at hI12; omega
    | ofNat ah =>
      rw [ha1] at hx1; rw [ha2] at hx2
      dsimp only
      change inIv (x ^ 2) (divFloor (Int.ofNat (al * al)), Int.ofNat (Nat.div (Nat.add (ah * ah) ONE_M1) ONE_NAT))
      rw [divCeil_ofNat_eq]
      exact hmk _ _ (by simp at hx1 ⊢; nlinarith [Nat.cast_nonneg (α := ℝ) al])
        (by simp at hx1 hx2 ⊢; nlinarith [Nat.cast_nonneg (α := ℝ) al])
  | negSucc al =>
    cases ha2 : I.2 with
    | negSucc ah =>
      rw [ha1] at hx1; rw [ha2] at hx2
      dsimp only
      change inIv (x ^ 2) (divFloor (Int.ofNat ((ah + 1) * (ah + 1))),
        Int.ofNat (Nat.div (Nat.add ((al + 1) * (al + 1)) ONE_M1) ONE_NAT))
      rw [divCeil_ofNat_eq]
      exact hmk _ _ (by simp [Int.cast_negSucc] at hx2 ⊢; nlinarith)
        (by simp [Int.cast_negSucc] at hx1 hx2 ⊢; nlinarith)
    | ofNat ah =>
      rw [ha1] at hx1; rw [ha2] at hx2
      dsimp only
      set m := match Nat.ble (Nat.add al 1) ah with | true => ah | false => Nat.add al 1
      have hm1 : al + 1 ≤ m := by
        dsimp only [m]; split
        · rename_i h; exact Nat.le_of_ble_eq_true h
        · exact le_rfl
      have hm2 : ah ≤ m := by
        dsimp only [m]; split
        · exact le_rfl
        · rename_i h; exact Nat.le_of_lt (Nat.lt_of_not_le (fun hc => by simp [Nat.ble_eq_true_of_le hc] at h))
      have hm1R : ((al + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      push_cast at hm1R
      have hm2R : (ah : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      simp [Int.cast_negSucc] at hx1 hx2
      constructor
      · simp only [Int.ofNat_eq_natCast, Nat.cast_zero, Int.cast_zero, zero_div]; exact sq_nonneg x
      · change x ^ 2 ≤ (Int.ofNat (Nat.div (Nat.add (m * m) ONE_M1) ONE_NAT) : ℝ) / (ONE : ℝ)
        rw [divCeil_ofNat_eq (m * m)]
        refine le_trans ?_ (le_divCeil_div _)
        rw [le_div_iff₀ hO2]
        have hsq : x ^ 2 * ((ONE : ℝ) * (ONE : ℝ)) = (x * (ONE : ℝ)) ^ 2 := by ring
        have hm_sq : ((Int.ofNat (m * m) : ℤ) : ℝ) = (m : ℝ) ^ 2 := by
          rw [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul, sq]
        rw [hsq, hm_sq]
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ (m : ℝ) + x * (ONE : ℝ) by linarith)
          (show (0 : ℝ) ≤ (m : ℝ) - x * (ONE : ℝ) by linarith)]

lemma inIv_inv {x : ℝ} {I : Iv} (hx : inIv x I) (hpos : 0 < I.1) : inIv x⁻¹ (ivInv I) := by
  have hO := ONE_pos_real
  have hI1_pos : (0 : ℝ) < (I.1 : ℝ) := Int.cast_pos.mpr hpos
  have hI12 : (I.1 : ℝ) ≤ (I.2 : ℝ) := (div_le_div_iff_of_pos_right hO).mp (le_trans hx.1 hx.2)
  have hI12Z : I.1 ≤ I.2 := Int.cast_le.mp hI12
  have hI2_pos : (0 : ℝ) < (I.2 : ℝ) := lt_of_lt_of_le hI1_pos hI12
  have hx_pos : 0 < x := lt_of_lt_of_le (div_pos hI1_pos hO) hx.1
  have hsq : (ONE_SQ_NAT : ℝ) = (ONE : ℝ) * (ONE : ℝ) := by unfold ONE_SQ_NAT ONE; norm_num
  unfold ivInv
  cases ha1 : I.1 with
  | negSucc _ => omega
  | ofNat al =>
    cases ha2 : I.2 with
    | negSucc _ => rw [ha1, ha2] at hI12Z; simp only [Int.ofNat_eq_natCast] at hI12Z; omega
    | ofNat ah =>
      have hal_pos : 1 ≤ al := by rw [ha1] at hpos; simp only [Int.ofNat_eq_natCast] at hpos; omega
      have hble : Nat.ble 1 al = true := Nat.ble_eq_true_of_le hal_pos
      dsimp only; rw [hble]
      unfold inIv
      have halR : (al : ℝ) = (I.1 : ℝ) := by rw [ha1]; simp
      have hahR : (ah : ℝ) = (I.2 : ℝ) := by rw [ha2]; simp
      constructor
      · have hdiv : ((ONE_SQ_NAT / ah : ℕ) : ℝ) * (ah : ℝ) ≤ (ONE_SQ_NAT : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self ONE_SQ_NAT ah
        rw [hahR, hsq] at hdiv
        have hle1 : ((ONE_SQ_NAT / ah : ℕ) : ℝ) / (ONE : ℝ) ≤ (ONE : ℝ) / (I.2 : ℝ) := by
          rw [div_le_div_iff₀ hO hI2_pos]; exact hdiv
        have hle2 : (ONE : ℝ) / (I.2 : ℝ) ≤ x⁻¹ := by
          have hinv := inv_anti₀ hx_pos hx.2
          simpa [inv_div] using hinv
        change ((ONE_SQ_NAT / ah : ℕ) : ℝ) / (ONE : ℝ) ≤ x⁻¹
        exact le_trans hle1 hle2
      · have hdiv : (ONE_SQ_NAT : ℝ) ≤ (((ONE_SQ_NAT + al - 1) / al : ℕ) : ℝ) * (al : ℝ) := by
          have hnat : ONE_SQ_NAT ≤ ((ONE_SQ_NAT + al - 1) / al) * al := by
            have hq := Nat.div_add_mod (ONE_SQ_NAT + al - 1) al
            have hmod := Nat.mod_lt (ONE_SQ_NAT + al - 1) (by omega : 0 < al)
            rw [mul_comm] at hq; omega
          exact_mod_cast hnat
        rw [halR, hsq] at hdiv
        have hle1 : x⁻¹ ≤ (ONE : ℝ) / (I.1 : ℝ) := by
          have hinv := inv_anti₀ (div_pos hI1_pos hO) hx.1
          simpa [inv_div] using hinv
        have hle2 : (ONE : ℝ) / (I.1 : ℝ) ≤ (((ONE_SQ_NAT + al - 1) / al : ℕ) : ℝ) / (ONE : ℝ) := by
          rw [div_le_div_iff₀ hI1_pos hO]; linarith
        change x⁻¹ ≤ (((ONE_SQ_NAT + al - 1) / al : ℕ) : ℝ) / (ONE : ℝ)
        exact le_trans hle1 hle2

lemma baumannMin_sound {x : ℝ} {I G : Iv} (hx : inIv x I) :
    let res := baumannMin I G
    let c : ℝ := (res.1 : ℝ) / (ONE : ℝ)
    inIv c (res.1, res.1) ∧ inIv c I ∧
    ∀ d : ℝ, inIv d G → -((res.2 : ℝ) / (ONE : ℝ)) ≤ d * (x - c) := by
  have hO := ONE_pos_real
  have hO2 : (0 : ℝ) < (ONE : ℝ) * (ONE : ℝ) := mul_pos hO hO
  have hI12R : (I.1 : ℝ) ≤ (I.2 : ℝ) := (div_le_div_iff_of_pos_right hO).mp (le_trans hx.1 hx.2)
  have hI12 : I.1 ≤ I.2 := Int.cast_le.mp hI12R
  unfold baumannMin
  cases hg1 : G.1 with
  | ofNat n =>
    refine ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, hx.1.trans hx.2⟩, fun d hd => ?_⟩
    have hd0 : 0 ≤ d := by
      have := hd.1; rw [hg1] at this
      exact le_trans (div_nonneg (by simp) hO.le) this
    have hxc : 0 ≤ x - (I.1 : ℝ) / (ONE : ℝ) := sub_nonneg.mpr hx.1
    have hmul : 0 ≤ d * (x - (I.1 : ℝ) / (ONE : ℝ)) := mul_nonneg hd0 hxc
    simp only [Nat.cast_zero, zero_div, neg_zero]; exact hmul
  | negSucc l0 =>
    cases hg2 : G.2 with
    | negSucc u0 =>
      refine ⟨⟨le_rfl, le_rfl⟩, ⟨hx.1.trans hx.2, le_rfl⟩, fun d hd => ?_⟩
      have hd0 : d ≤ 0 := by
        have := hd.2; rw [hg2] at this
        have hneg : (Int.negSucc u0 : ℝ) / (ONE : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by simp [Int.cast_negSucc]; linarith [Nat.cast_nonneg (α := ℝ) u0]) hO.le
        exact le_trans this hneg
      have hxc : x - (I.2 : ℝ) / (ONE : ℝ) ≤ 0 := sub_nonpos.mpr hx.2
      have hmul : 0 ≤ d * (x - (I.2 : ℝ) / (ONE : ℝ)) := mul_nonneg_of_nonpos_of_nonpos hd0 hxc
      simp only [Nat.cast_zero, zero_div, neg_zero]; exact hmul
    | ofNat u1 =>
      cases u1 with
      | zero =>
        refine ⟨⟨le_rfl, le_rfl⟩, ⟨hx.1.trans hx.2, le_rfl⟩, fun d hd => ?_⟩
        have hd0 : d ≤ 0 := by
          have := hd.2; rw [hg2] at this; simpa using this
        have hxc : x - (I.2 : ℝ) / (ONE : ℝ) ≤ 0 := sub_nonpos.mpr hx.2
        have hmul : 0 ≤ d * (x - (I.2 : ℝ) / (ONE : ℝ)) := mul_nonneg_of_nonpos_of_nonpos hd0 hxc
        simp only [Nat.cast_zero, zero_div, neg_zero]; exact hmul
      | succ u0 =>
        dsimp only
        set L : ℕ := l0 + 1
        set U : ℕ := u0 + 1
        have hsub_nn : 0 ≤ I.2 - I.1 := by omega
        obtain ⟨w, hw_eq⟩ : ∃ w : ℕ, I.2 - I.1 = (w : ℤ) := ⟨(I.2 - I.1).toNat, by omega⟩
        have hsub_eq : intSub I.2 I.1 = Int.ofNat w := by rw [intSub_eq]; exact hw_eq
        set off : ℕ := Nat.div (Nat.mul w L) (Nat.add U L)
        have hoff_le : off ≤ w := by
          change (w * L) / (U + L) ≤ w
          exact Nat.div_le_of_le_mul (by nlinarith)
        set cZ : ℤ := intAdd I.1 (.ofNat off)
        have hcZ_eq : cZ = I.1 + (off : ℤ) := intAdd_eq I.1 (.ofNat off)
        have hc_lo : I.1 ≤ cZ := by omega
        have hc_hi : cZ ≤ I.2 := by omega
        set p1 : ℕ := Nat.mul L (Nat.sub w off)
        set p2 : ℕ := Nat.mul U off
        set pm : ℕ := match Nat.ble p1 p2 with | true => p2 | false => p1
        have hpm1 : p1 ≤ pm := by
          dsimp only [pm]; split
          · rename_i h; exact Nat.le_of_ble_eq_true h
          · exact le_rfl
        have hpm2 : p2 ≤ pm := by
          dsimp only [pm]; split
          · exact le_rfl
          · rename_i h; exact Nat.le_of_lt (Nat.lt_of_not_le (fun hc => by simp [Nat.ble_eq_true_of_le hc] at h))
        set err : ℕ := Nat.div (Nat.add pm ONE_M1) ONE_NAT
        have herr_ge : (pm : ℝ) / ((ONE : ℝ) * (ONE : ℝ)) ≤ (err : ℝ) / (ONE : ℝ) := by
          have h1 := le_divCeil_div (Int.ofNat pm)
          rw [← divCeil_ofNat_eq pm] at h1
          simpa only [err, Int.ofNat_eq_natCast, Int.cast_natCast] using h1
        rw [hsub_eq]; dsimp only
        change inIv ((cZ : ℝ) / (ONE : ℝ)) (cZ, cZ) ∧ inIv ((cZ : ℝ) / (ONE : ℝ)) I ∧
          ∀ d : ℝ, inIv d G → -((err : ℝ) / (ONE : ℝ)) ≤ d * (x - (cZ : ℝ) / (ONE : ℝ))
        refine ⟨⟨le_rfl, le_rfl⟩, ⟨(div_le_div_iff_of_pos_right hO).mpr (Int.cast_le.mpr hc_lo),
          (div_le_div_iff_of_pos_right hO).mpr (Int.cast_le.mpr hc_hi)⟩, fun d hd => ?_⟩
        have hd_lo : -((L : ℝ) / (ONE : ℝ)) ≤ d := by
          have := hd.1; rw [hg1, Int.cast_negSucc] at this; push_cast at this
          have hL : (L : ℝ) = (l0 : ℝ) + 1 := by dsimp only [L]; push_cast; ring
          rw [hL, ← neg_div]; linarith
        have hd_hi : d ≤ (U : ℝ) / (ONE : ℝ) := by
          have := hd.2; rw [hg2] at this
          have hU : (U : ℝ) = (u0 : ℝ) + 1 := by dsimp only [U]; push_cast; ring
          simpa [hU] using this
        have hI2_eq : (I.2 : ℝ) - (cZ : ℝ) = ((w - off : ℕ) : ℝ) := by
          have hZ : I.2 - cZ = ((w - off : ℕ) : ℤ) := by omega
          exact_mod_cast hZ
        have hI1_eq : (cZ : ℝ) - (I.1 : ℝ) = (off : ℝ) := by
          have hZ : cZ - I.1 = (off : ℤ) := by omega
          exact_mod_cast hZ
        have hxc_hi : x - (cZ : ℝ) / (ONE : ℝ) ≤ ((w - off : ℕ) : ℝ) / (ONE : ℝ) := by
          rw [← hI2_eq, sub_div]; linarith [hx.2]
        have hxc_lo : -((off : ℝ) / (ONE : ℝ)) ≤ x - (cZ : ℝ) / (ONE : ℝ) := by
          rw [← hI1_eq, sub_div]; linarith [hx.1]
        rcases le_total ((cZ : ℝ) / (ONE : ℝ)) x with hcx | hcx
        · have hxc0 : 0 ≤ x - (cZ : ℝ) / (ONE : ℝ) := sub_nonneg.mpr hcx
          have h1 : -((L : ℝ) / (ONE : ℝ)) * (((w - off : ℕ) : ℝ) / (ONE : ℝ)) ≤ d * (x - (cZ : ℝ) / (ONE : ℝ)) := by
            have ha : -((L : ℝ) / (ONE : ℝ)) * (x - (cZ : ℝ) / (ONE : ℝ)) ≤ d * (x - (cZ : ℝ) / (ONE : ℝ)) :=
              mul_le_mul_of_nonneg_right hd_lo hxc0
            have hb : -((L : ℝ) / (ONE : ℝ)) * (((w - off : ℕ) : ℝ) / (ONE : ℝ)) ≤
                -((L : ℝ) / (ONE : ℝ)) * (x - (cZ : ℝ) / (ONE : ℝ)) :=
              mul_le_mul_of_nonpos_left hxc_hi (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg L) hO.le))
            exact le_trans hb ha
          have hp1R : (L : ℝ) * ((w - off : ℕ) : ℝ) ≤ (pm : ℝ) := by exact_mod_cast hpm1
          have h2 : -((pm : ℝ) / ((ONE : ℝ) * (ONE : ℝ))) ≤ -((L : ℝ) / (ONE : ℝ)) * (((w - off : ℕ) : ℝ) / (ONE : ℝ)) := by
            rw [neg_mul, div_mul_div_comm]; exact neg_le_neg (div_le_div_of_nonneg_right hp1R hO2.le)
          linarith
        · have hxc0 : x - (cZ : ℝ) / (ONE : ℝ) ≤ 0 := sub_nonpos.mpr hcx
          have h1 : (U : ℝ) / (ONE : ℝ) * (-((off : ℝ) / (ONE : ℝ))) ≤ d * (x - (cZ : ℝ) / (ONE : ℝ)) := by
            have ha : (U : ℝ) / (ONE : ℝ) * (x - (cZ : ℝ) / (ONE : ℝ)) ≤ d * (x - (cZ : ℝ) / (ONE : ℝ)) :=
              mul_le_mul_of_nonpos_right hd_hi hxc0
            have hb : (U : ℝ) / (ONE : ℝ) * (-((off : ℝ) / (ONE : ℝ))) ≤
                (U : ℝ) / (ONE : ℝ) * (x - (cZ : ℝ) / (ONE : ℝ)) :=
              mul_le_mul_of_nonneg_left hxc_lo (div_nonneg (Nat.cast_nonneg U) hO.le)
            exact le_trans hb ha
          have hp2R : (U : ℝ) * (off : ℝ) ≤ (pm : ℝ) := by exact_mod_cast hpm2
          have h2 : -((pm : ℝ) / ((ONE : ℝ) * (ONE : ℝ))) ≤ (U : ℝ) / (ONE : ℝ) * (-((off : ℝ) / (ONE : ℝ))) := by
            rw [mul_neg, div_mul_div_comm]; exact neg_le_neg (div_le_div_of_nonneg_right hp2R hO2.le)
          linarith

lemma baumannMax_sound {x : ℝ} {I G : Iv} (hx : inIv x I) :
    let res := baumannMax I G
    let c : ℝ := (res.1 : ℝ) / (ONE : ℝ)
    inIv c (res.1, res.1) ∧ inIv c I ∧
    ∀ d : ℝ, inIv d G → d * (x - c) ≤ (res.2 : ℝ) / (ONE : ℝ) := by
  have hO := ONE_pos_real
  have hO2 : (0 : ℝ) < (ONE : ℝ) * (ONE : ℝ) := mul_pos hO hO
  have hI12R : (I.1 : ℝ) ≤ (I.2 : ℝ) := (div_le_div_iff_of_pos_right hO).mp (le_trans hx.1 hx.2)
  have hI12 : I.1 ≤ I.2 := Int.cast_le.mp hI12R
  unfold baumannMax
  cases hg1 : G.1 with
  | ofNat n =>
    refine ⟨⟨le_rfl, le_rfl⟩, ⟨hx.1.trans hx.2, le_rfl⟩, fun d hd => ?_⟩
    have hd0 : 0 ≤ d := by
      have := hd.1; rw [hg1] at this
      exact le_trans (div_nonneg (by simp) hO.le) this
    have hxc : x - (I.2 : ℝ) / (ONE : ℝ) ≤ 0 := sub_nonpos.mpr hx.2
    have hmul : d * (x - (I.2 : ℝ) / (ONE : ℝ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd0 hxc
    simp only [Nat.cast_zero, zero_div]; exact hmul
  | negSucc l0 =>
    cases hg2 : G.2 with
    | negSucc u0 =>
      refine ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, hx.1.trans hx.2⟩, fun d hd => ?_⟩
      have hd0 : d ≤ 0 := by
        have := hd.2; rw [hg2] at this
        have hneg : (Int.negSucc u0 : ℝ) / (ONE : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by simp [Int.cast_negSucc]; linarith [Nat.cast_nonneg (α := ℝ) u0]) hO.le
        exact le_trans this hneg
      have hxc : 0 ≤ x - (I.1 : ℝ) / (ONE : ℝ) := sub_nonneg.mpr hx.1
      have hmul : d * (x - (I.1 : ℝ) / (ONE : ℝ)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd0 hxc
      simp only [Nat.cast_zero, zero_div]; exact hmul
    | ofNat u1 =>
      cases u1 with
      | zero =>
        refine ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, hx.1.trans hx.2⟩, fun d hd => ?_⟩
        have hd0 : d ≤ 0 := by
          have := hd.2; rw [hg2] at this; simpa using this
        have hxc : 0 ≤ x - (I.1 : ℝ) / (ONE : ℝ) := sub_nonneg.mpr hx.1
        have hmul : d * (x - (I.1 : ℝ) / (ONE : ℝ)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd0 hxc
        simp only [Nat.cast_zero, zero_div]; exact hmul
      | succ u0 =>
        dsimp only
        set L : ℕ := l0 + 1
        set U : ℕ := u0 + 1
        have hsub_nn : 0 ≤ I.2 - I.1 := by omega
        obtain ⟨w, hw_eq⟩ : ∃ w : ℕ, I.2 - I.1 = (w : ℤ) := ⟨(I.2 - I.1).toNat, by omega⟩
        have hsub_eq : intSub I.2 I.1 = Int.ofNat w := by rw [intSub_eq]; exact hw_eq
        set off : ℕ := Nat.div (Nat.mul w U) (Nat.add U L)
        have hoff_le : off ≤ w := by
          change (w * U) / (U + L) ≤ w
          exact Nat.div_le_of_le_mul (by nlinarith)
        set cZ : ℤ := intAdd I.1 (.ofNat off)
        have hcZ_eq : cZ = I.1 + (off : ℤ) := intAdd_eq I.1 (.ofNat off)
        have hc_lo : I.1 ≤ cZ := by omega
        have hc_hi : cZ ≤ I.2 := by omega
        set p1 : ℕ := Nat.mul U (Nat.sub w off)
        set p2 : ℕ := Nat.mul L off
        set pm : ℕ := match Nat.ble p1 p2 with | true => p2 | false => p1
        have hpm1 : p1 ≤ pm := by
          dsimp only [pm]; split
          · rename_i h; exact Nat.le_of_ble_eq_true h
          · exact le_rfl
        have hpm2 : p2 ≤ pm := by
          dsimp only [pm]; split
          · exact le_rfl
          · rename_i h; exact Nat.le_of_lt (Nat.lt_of_not_le (fun hc => by simp [Nat.ble_eq_true_of_le hc] at h))
        set err : ℕ := Nat.div (Nat.add pm ONE_M1) ONE_NAT
        have herr_ge : (pm : ℝ) / ((ONE : ℝ) * (ONE : ℝ)) ≤ (err : ℝ) / (ONE : ℝ) := by
          have h1 := le_divCeil_div (Int.ofNat pm)
          rw [← divCeil_ofNat_eq pm] at h1
          simpa only [err, Int.ofNat_eq_natCast, Int.cast_natCast] using h1
        rw [hsub_eq]; dsimp only
        change inIv ((cZ : ℝ) / (ONE : ℝ)) (cZ, cZ) ∧ inIv ((cZ : ℝ) / (ONE : ℝ)) I ∧
          ∀ d : ℝ, inIv d G → d * (x - (cZ : ℝ) / (ONE : ℝ)) ≤ (err : ℝ) / (ONE : ℝ)
        refine ⟨⟨le_rfl, le_rfl⟩, ⟨(div_le_div_iff_of_pos_right hO).mpr (Int.cast_le.mpr hc_lo),
          (div_le_div_iff_of_pos_right hO).mpr (Int.cast_le.mpr hc_hi)⟩, fun d hd => ?_⟩
        have hd_lo : -((L : ℝ) / (ONE : ℝ)) ≤ d := by
          have := hd.1; rw [hg1, Int.cast_negSucc] at this; push_cast at this
          have hL : (L : ℝ) = (l0 : ℝ) + 1 := by dsimp only [L]; push_cast; ring
          rw [hL, ← neg_div]; linarith
        have hd_hi : d ≤ (U : ℝ) / (ONE : ℝ) := by
          have := hd.2; rw [hg2] at this
          have hU : (U : ℝ) = (u0 : ℝ) + 1 := by dsimp only [U]; push_cast; ring
          simpa [hU] using this
        have hI2_eq : (I.2 : ℝ) - (cZ : ℝ) = ((w - off : ℕ) : ℝ) := by
          have hZ : I.2 - cZ = ((w - off : ℕ) : ℤ) := by omega
          exact_mod_cast hZ
        have hI1_eq : (cZ : ℝ) - (I.1 : ℝ) = (off : ℝ) := by
          have hZ : cZ - I.1 = (off : ℤ) := by omega
          exact_mod_cast hZ
        have hxc_hi : x - (cZ : ℝ) / (ONE : ℝ) ≤ ((w - off : ℕ) : ℝ) / (ONE : ℝ) := by
          rw [← hI2_eq, sub_div]; linarith [hx.2]
        have hxc_lo : -((off : ℝ) / (ONE : ℝ)) ≤ x - (cZ : ℝ) / (ONE : ℝ) := by
          rw [← hI1_eq, sub_div]; linarith [hx.1]
        rcases le_total ((cZ : ℝ) / (ONE : ℝ)) x with hcx | hcx
        · have hxc0 : 0 ≤ x - (cZ : ℝ) / (ONE : ℝ) := sub_nonneg.mpr hcx
          have h1 : d * (x - (cZ : ℝ) / (ONE : ℝ)) ≤ (U : ℝ) / (ONE : ℝ) * (((w - off : ℕ) : ℝ) / (ONE : ℝ)) := by
            have ha : d * (x - (cZ : ℝ) / (ONE : ℝ)) ≤ (U : ℝ) / (ONE : ℝ) * (x - (cZ : ℝ) / (ONE : ℝ)) :=
              mul_le_mul_of_nonneg_right hd_hi hxc0
            have hb : (U : ℝ) / (ONE : ℝ) * (x - (cZ : ℝ) / (ONE : ℝ)) ≤
                (U : ℝ) / (ONE : ℝ) * (((w - off : ℕ) : ℝ) / (ONE : ℝ)) :=
              mul_le_mul_of_nonneg_left hxc_hi (div_nonneg (Nat.cast_nonneg U) hO.le)
            exact le_trans ha hb
          have hp1R : (U : ℝ) * ((w - off : ℕ) : ℝ) ≤ (pm : ℝ) := by exact_mod_cast hpm1
          have h2 : (U : ℝ) / (ONE : ℝ) * (((w - off : ℕ) : ℝ) / (ONE : ℝ)) ≤ (pm : ℝ) / ((ONE : ℝ) * (ONE : ℝ)) := by
            rw [div_mul_div_comm]; exact div_le_div_of_nonneg_right hp1R hO2.le
          linarith
        · have hxc0 : x - (cZ : ℝ) / (ONE : ℝ) ≤ 0 := sub_nonpos.mpr hcx
          have h1 : d * (x - (cZ : ℝ) / (ONE : ℝ)) ≤ -((L : ℝ) / (ONE : ℝ)) * (-((off : ℝ) / (ONE : ℝ))) := by
            have ha : d * (x - (cZ : ℝ) / (ONE : ℝ)) ≤ -((L : ℝ) / (ONE : ℝ)) * (x - (cZ : ℝ) / (ONE : ℝ)) :=
              mul_le_mul_of_nonpos_right hd_lo hxc0
            have hb : -((L : ℝ) / (ONE : ℝ)) * (x - (cZ : ℝ) / (ONE : ℝ)) ≤
                -((L : ℝ) / (ONE : ℝ)) * (-((off : ℝ) / (ONE : ℝ))) :=
              mul_le_mul_of_nonpos_left hxc_lo (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg L) hO.le))
            exact le_trans ha hb
          have hp2R : (L : ℝ) * (off : ℝ) ≤ (pm : ℝ) := by exact_mod_cast hpm2
          have h2 : -((L : ℝ) / (ONE : ℝ)) * (-((off : ℝ) / (ONE : ℝ))) ≤ (pm : ℝ) / ((ONE : ℝ) * (ONE : ℝ)) := by
            rw [neg_mul_neg, div_mul_div_comm]; exact div_le_div_of_nonneg_right hp2R hO2.le
          linarith

lemma inCIv_add {z w : ℂ} {I J : CIv} (hz : inCIv z I) (hw : inCIv w J) :
    inCIv (z + w) (cAdd I J) := by
  unfold inCIv cAdd
  exact ⟨by simpa using inIv_add hz.1 hw.1, by simpa using inIv_add hz.2 hw.2⟩

lemma inCIv_sub {z w : ℂ} {I J : CIv} (hz : inCIv z I) (hw : inCIv w J) :
    inCIv (z - w) (cSub I J) := by
  unfold inCIv cSub
  exact ⟨by simpa using inIv_sub hz.1 hw.1, by simpa using inIv_sub hz.2 hw.2⟩

lemma inCIv_neg {z : ℂ} {I : CIv} (hz : inCIv z I) :
    inCIv (-z) (cNeg I) := by
  unfold inCIv cNeg
  exact ⟨by simpa using inIv_neg hz.1, by simpa using inIv_neg hz.2⟩

lemma inCIv_div2 {z : ℂ} {I : CIv} (hz : inCIv z I) :
    inCIv (z / 2) (cDiv2 I) := by
  unfold inCIv cDiv2
  exact ⟨by simpa using inIv_div2 hz.1, by simpa using inIv_div2 hz.2⟩

lemma inCIv_div8 {z : ℂ} {I : CIv} (hz : inCIv z I) :
    inCIv (z / 8) (cDiv8 I) := by
  unfold inCIv cDiv8
  exact ⟨by simpa using inIv_div8 hz.1, by simpa using inIv_div8 hz.2⟩

lemma inCIv_mul {z w : ℂ} {I J : CIv} (hz : inCIv z I) (hw : inCIv w J) :
    inCIv (z * w) (cMul I J) := by
  unfold inCIv cMul
  exact ⟨by simpa [Complex.mul_re] using inIv_sub (inIv_mul hz.1 hw.1) (inIv_mul hz.2 hw.2),
         by simpa [Complex.mul_im] using inIv_add (inIv_mul hz.1 hw.2) (inIv_mul hz.2 hw.1)⟩

lemma inCIv_mulConj {z w : ℂ} {I J : CIv} (hz : inCIv z I) (hw : inCIv w J) :
    inCIv (z * starRingEnd ℂ w) (cMulConj I J) := by
  unfold inCIv cMulConj
  have hre : (z * starRingEnd ℂ w).re = z.re * w.re + z.im * w.im := by
    simp [Complex.mul_re]
  have him : (z * starRingEnd ℂ w).im = z.im * w.re - z.re * w.im := by
    simp [Complex.mul_im]; ring
  exact ⟨hre ▸ inIv_add (inIv_mul hz.1 hw.1) (inIv_mul hz.2 hw.2),
         him ▸ inIv_sub (inIv_mul hz.2 hw.1) (inIv_mul hz.1 hw.2)⟩

lemma inCIv_sq {z : ℂ} {I : CIv} (hz : inCIv z I) :
    inCIv (z ^ 2) (cSq I) := by
  have h1 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by simp [sq, Complex.mul_re]
  have h2 : (z ^ 2).im = ((2 : ℕ) : ℝ) * (z.re * z.im) := by simp [sq, Complex.mul_im]; ring
  exact ⟨h1 ▸ inIv_sub (inIv_sq hz.1) (inIv_sq hz.2), h2 ▸ inIv_scaleNat (inIv_mul hz.1 hz.2) 2⟩

lemma inCIv_scalePos {z : ℂ} {c : ℝ} {I : CIv} {K : Iv}
    (hz : inCIv z I) (hc : inIv c K) (hK : 0 ≤ K.1) :
    inCIv ((c : ℂ) * z) (cScalePos I K) := by
  have h1 : ((c : ℂ) * z).re = z.re * c := by simp [mul_comm]
  have h2 : ((c : ℂ) * z).im = z.im * c := by simp [mul_comm]
  exact ⟨h1 ▸ inIv_mulPos hz.1 hc hK, h2 ▸ inIv_mulPos hz.2 hc hK⟩


noncomputable def RConst : ℝ := 1531 / 2500
noncomputable def deltaConst : ℝ := 1 / 4096
noncomputable def tauCapConst : ℝ := 1 / 32
noncomputable def rhoLoConst : ℝ := 3 / 5
noncomputable def rhoHiConst : ℝ := 5 / 8

private lemma MConst_tight :
    (92794078148 : ℝ) / 17179869184 ≤ MConst ∧ MConst ≤ (92794078149 : ℝ) / 17179869184 := by
  have h2 := log_ratio_bounds (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 12
  have h32 := log_ratio_bounds (x := (1 / 5 : ℝ)) (by norm_num) (by norm_num) 8
  have hn := neg_log_one_sub_bounds (x := (1 / 49152 : ℝ)) (by norm_num) (by norm_num) 3
  have hd := MConst_decomp
  norm_num [Finset.sum_range_succ] at h2 h32 hn
  constructor <;> linarith

theorem MConst_in_M_IV : inIv MConst M_IV := by
  have hM := MConst_tight
  unfold inIv M_IV ONE
  constructor <;> linarith

private lemma qConst_tight :
    (588821542 : ℝ) / 17179869184 ≤ qConst ∧ qConst ≤ (588821543 : ℝ) / 17179869184 := by
  have hM := MConst_tight
  have hM_pos : 0 < MConst := by linarith
  have hsq_lo : ((92794078148 : ℝ) / 17179869184) ^ 2 ≤ MConst ^ 2 := by nlinarith
  have hsq_hi : MConst ^ 2 ≤ ((92794078149 : ℝ) / 17179869184) ^ 2 := by nlinarith
  unfold qConst tConst
  rw [div_pow]
  constructor
  · rw [le_div_iff₀ (sq_pos_of_pos hM_pos)]; nlinarith
  · rw [div_le_iff₀ (sq_pos_of_pos hM_pos)]; nlinarith

theorem qConst_in_Q_IV : inIv qConst Q_IV := by
  have hq := qConst_tight
  unfold inIv Q_IV ONE
  constructor <;> linarith

theorem qtConst_in_QT_IV : inIv (qConst / tConst) QT_IV := by
  have hq := qConst_tight
  unfold inIv QT_IV ONE tConst
  constructor <;> linarith

lemma RConst_in_R_IV : inIv RConst R_IV := by unfold inIv RConst R_IV ONE; norm_num
lemma tConst_in_T_IV : inIv tConst T_IV := by unfold inIv tConst T_IV ONE; norm_num
lemma t2Const_in_T2_IV : inIv (tConst ^ 2) T2_IV := by unfold inIv tConst T2_IV ONE; norm_num
lemma t3Const_in_T3_IV : inIv (tConst ^ 3) T3_IV := by unfold inIv tConst T3_IV ONE; norm_num
lemma deltaConst_in_DELTA_IV : inIv deltaConst DELTA_IV := by unfold inIv deltaConst DELTA_IV ONE; norm_num
lemma tauCapConst_in_TAUCAP_IV : inIv tauCapConst TAUCAP_IV := by unfold inIv tauCapConst TAUCAP_IV ONE; norm_num
lemma rhoLoConst_in_RLO_IV : inIv rhoLoConst RLO_IV := by unfold inIv rhoLoConst RLO_IV ONE; norm_num
lemma rhoHiConst_in_RHI_IV : inIv rhoHiConst RHI_IV := by unfold inIv rhoHiConst RHI_IV ONE; norm_num
lemma C16_25_sound : inIv (16 / 25 : ℝ) C16_25 := by unfold inIv C16_25 ONE; norm_num
lemma ONE_3_sound : inIv (1 / 3 : ℝ) ONE_3 := by unfold inIv ONE_3 ONE; norm_num
lemma TWO_3_sound : inIv (2 / 3 : ℝ) TWO_3 := by unfold inIv TWO_3 ONE; norm_num
lemma TWO_5_sound : inIv (2 / 5 : ℝ) TWO_5 := by unfold inIv TWO_5 ONE; norm_num
lemma ONE_5_sound : inIv (1 / 5 : ℝ) ONE_5 := by unfold inIv ONE_5 ONE; norm_num
lemma C25_24_sound : inIv (25 / 24 : ℝ) C25_24 := by unfold inIv C25_24 ONE; norm_num
lemma C3_2_sound : inIv (3 / 2 : ℝ) C3_2 := by unfold inIv C3_2 ONE; norm_num
lemma C1_4_sound : inIv (1 / 4 : ℝ) C1_4 := by unfold inIv C1_4 ONE; norm_num
lemma C1_2_sound : inIv (1 / 2 : ℝ) C1_2 := by unfold inIv C1_2 ONE; norm_num
lemma C1_8_sound : inIv (1 / 8 : ℝ) C1_8 := by unfold inIv C1_8 ONE; norm_num
lemma C9_2_sound : inIv (9 / 2 : ℝ) C9_2 := by unfold inIv C9_2 ONE; norm_num
lemma C3_5_sound : inIv (3 / 5 : ℝ) C3_5 := by unfold inIv C3_5 ONE; norm_num
lemma C3_4_sound : inIv (3 / 4 : ℝ) C3_4 := by unfold inIv C3_4 ONE; norm_num
lemma INV_2R_sound : inIv (1 / (2 * RConst)) INV_2R := by unfold inIv RConst INV_2R ONE; norm_num
lemma INV_8R3_sound : inIv (1 / (8 * RConst ^ 3)) INV_8R3 := by unfold inIv RConst INV_8R3 ONE; norm_num
lemma C1_R_sound : inIv (1 / RConst) C1_R := by unfold inIv RConst C1_R ONE; norm_num
lemma C1_2R2_sound : inIv (1 / (2 * RConst ^ 2)) C1_2R2 := by unfold inIv RConst C1_2R2 ONE; norm_num
lemma C3T2_sound : inIv (3 * tConst ^ 2) C3T2 := by unfold inIv tConst C3T2 ONE; norm_num
lemma C9_2T3_sound : inIv ((9 / 2) * tConst ^ 3) C9_2T3 := by unfold inIv tConst C9_2T3 ONE; norm_num
lemma C2QT_sound : inIv (2 * (qConst / tConst)) C2QT := by
  have h := qConst_tight; unfold inIv C2QT ONE tConst; constructor <;> linarith
lemma R2_IV_sound : inIv (RConst ^ 2) R2_IV := by unfold inIv RConst R2_IV ONE; norm_num
lemma S_LO_sound : inIv (255 / 768 : ℝ) S_LO := by unfold inIv S_LO ONE; norm_num
lemma S_W_sound : inIv (1 / 768 : ℝ) S_W := by unfold inIv S_W ONE; norm_num
lemma U_W_sound : inIv (1 / 24 : ℝ) U_W := by unfold inIv U_W ONE; norm_num
lemma V_W_sound : inIv (1 / 24 : ℝ) V_W := by unfold inIv V_W ONE; norm_num


noncomputable def centerW26Real (s u v : ℝ) : ℝ × ℝ :=
  let qq := u ^ 2 + v ^ 2
  let s2 := s ^ 2
  let A0 := (2 / 5 : ℝ) - qq * (1 / 3) - s2 * (1 / 5)
  let B0 := (25 / 24 : ℝ) - qq * (3 / 2) - s2 * (1 / 4)
  (s * A0 * u, -(s * B0 * v))

noncomputable def arcUnitReal (arcId : Nat) (τ : ℝ) : ℝ × ℝ :=
  let inv_d := (1 + τ ^ 2)⁻¹
  let c0 := (1 - τ ^ 2) * inv_d
  let s0 := (2 * τ) * inv_d
  if arcId == 0 then (c0, s0)
  else if arcId == 1 then (-s0, c0)
  else if arcId == 2 then (-c0, -s0)
  else (s0, -c0)

noncomputable def polarPHiReal (cx cy ex ey : ℝ) : ℝ :=
  let h := cx * ex + cy * ey
  let tp := cx * ey - cy * ex
  RConst + h - tp ^ 2 * (1 / (2 * RConst)) - (tp ^ 2) ^ 2 * (1 / (8 * RConst ^ 3))

lemma arcUnitReal_norm_sq (arcId : Nat) (τ : ℝ) :
    (arcUnitReal arcId τ).1 ^ 2 + (arcUnitReal arcId τ).2 ^ 2 = 1 := by
  have hd : 1 + τ ^ 2 ≠ 0 := by positivity
  unfold arcUnitReal
  split_ifs <;> dsimp only <;> field_simp [hd] <;> ring

lemma arcUnitReal_complex_norm (arcId : Nat) (τ : ℝ) :
    ‖(⟨(arcUnitReal arcId τ).1, (arcUnitReal arcId τ).2⟩ : ℂ)‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  have h := arcUnitReal_norm_sq arcId τ
  have : (arcUnitReal arcId τ).1 * (arcUnitReal arcId τ).1 +
      (arcUnitReal arcId τ).2 * (arcUnitReal arcId τ).2 = 1 := by nlinarith
  rw [this, Real.sqrt_one]

theorem circle_covered_by_four_arcs {e : ℂ} (he : ‖e‖ = 1) :
    ∃ arcId : Nat, arcId < 4 ∧ ∃ τ : ℝ, -1 / 2 ≤ τ ∧ τ ≤ 1 / 2 ∧
      e = ⟨(arcUnitReal arcId τ).1, (arcUnitReal arcId τ).2⟩ := by
  have hsq : e.re ^ 2 + e.im ^ 2 = 1 := by
    have h1 := Complex.normSq_eq_norm_sq e
    rw [he, one_pow, Complex.normSq_apply] at h1
    nlinarith
  have hre_bnd : -1 ≤ e.re ∧ e.re ≤ 1 := ⟨by nlinarith [sq_nonneg e.im], by nlinarith [sq_nonneg e.im]⟩
  have him_bnd : -1 ≤ e.im ∧ e.im ≤ 1 := ⟨by nlinarith [sq_nonneg e.re], by nlinarith [sq_nonneg e.re]⟩
  by_cases hre : |e.im| ≤ |e.re|
  · have hre_ge : 1 / 2 ≤ e.re ^ 2 := by
      have : e.im ^ 2 ≤ e.re ^ 2 := sq_le_sq.mpr hre
      linarith
    by_cases hpos : 0 ≤ e.re
    · have hge : 1 / 2 ≤ e.re := by nlinarith
      refine ⟨0, by omega, e.im / (1 + e.re), ?_, ?_, ?_⟩
      · rw [le_div_iff₀ (by linarith)]; have := (abs_le.mp hre).1; linarith [abs_of_nonneg hpos]
      · rw [div_le_iff₀ (by linarith)]; have := (abs_le.mp hre).2; linarith [abs_of_nonneg hpos]
      · apply Complex.ext <;> simp only [arcUnitReal, beq_self_eq_true, ↓reduceIte] <;>
          field_simp [show 1 + e.re ≠ 0 by linarith, show (1 + e.re) ^ 2 + e.im ^ 2 ≠ 0 by nlinarith] <;>
          nlinarith [hsq]
    · push Not at hpos
      have hle : e.re ≤ -1 / 2 := by nlinarith
      refine ⟨2, by omega, -e.im / (1 - e.re), ?_, ?_, ?_⟩
      · rw [le_div_iff₀ (by linarith)]; have := (abs_le.mp hre).2; rw [abs_of_neg hpos] at this; linarith
      · rw [div_le_iff₀ (by linarith)]; have := (abs_le.mp hre).1; rw [abs_of_neg hpos] at this; linarith
      · apply Complex.ext <;> simp only [arcUnitReal, show (2 == 0) = false by decide,
          show (2 == 1) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] <;>
          field_simp [show 1 - e.re ≠ 0 by linarith, show (1 - e.re) ^ 2 + e.im ^ 2 ≠ 0 by nlinarith] <;>
          nlinarith [hsq]
  · push Not at hre
    have him_ge : 1 / 2 ≤ e.im ^ 2 := by
      have : e.re ^ 2 ≤ e.im ^ 2 := sq_le_sq.mpr hre.le
      linarith
    by_cases hpos : 0 ≤ e.im
    · have hge : 1 / 2 ≤ e.im := by nlinarith
      refine ⟨1, by omega, -e.re / (1 + e.im), ?_, ?_, ?_⟩
      · rw [le_div_iff₀ (by linarith)]; have := (abs_le.mp hre.le).2; rw [abs_of_nonneg hpos] at this; linarith
      · rw [div_le_iff₀ (by linarith)]; have := (abs_le.mp hre.le).1; rw [abs_of_nonneg hpos] at this; linarith
      · apply Complex.ext <;> simp only [arcUnitReal, show (1 == 0) = false by decide,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] <;>
          field_simp [show 1 + e.im ≠ 0 by linarith, show (1 + e.im) ^ 2 + e.re ^ 2 ≠ 0 by nlinarith] <;>
          nlinarith [hsq]
    · push Not at hpos
      have hle : e.im ≤ -1 / 2 := by nlinarith
      refine ⟨3, by omega, e.re / (1 - e.im), ?_, ?_, ?_⟩
      · rw [le_div_iff₀ (by linarith)]; have := (abs_le.mp hre.le).1; rw [abs_of_neg hpos] at this; linarith
      · rw [div_le_iff₀ (by linarith)]; have := (abs_le.mp hre.le).2; rw [abs_of_neg hpos] at this; linarith
      · apply Complex.ext <;> simp only [arcUnitReal, show (3 == 0) = false by decide,
          show (3 == 1) = false by decide, show (3 == 2) = false by decide, Bool.false_eq_true, ↓reduceIte] <;>
          field_simp [show 1 - e.im ≠ 0 by linarith, show (1 - e.im) ^ 2 + e.re ^ 2 ≠ 0 by nlinarith] <;>
          nlinarith [hsq]

theorem polar_p_hi_ge_norm {c e : ℂ} {ρ : ℝ} (he : ‖e‖ = 1)
    (hball : ‖(ρ : ℂ) * e - c‖ ≤ RConst) :
    let tp := c.re * e.im - c.im * e.re
    tp ^ 2 ≤ RConst ^ 2 ∧ ρ ≤ polarPHiReal c.re c.im e.re e.im := by
  have hR : 0 < RConst := by unfold RConst; norm_num
  have he2 : e.re ^ 2 + e.im ^ 2 = 1 := by
    have h1 := Complex.normSq_eq_norm_sq e
    rw [he, one_pow, Complex.normSq_apply] at h1; nlinarith
  have hdist2 : (ρ * e.re - c.re) ^ 2 + (ρ * e.im - c.im) ^ 2 ≤ RConst ^ 2 := by
    have h1 : ‖(ρ : ℂ) * e - c‖ ^ 2 ≤ RConst ^ 2 := by nlinarith [norm_nonneg ((ρ : ℂ) * e - c)]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h1
    nlinarith
  set h := c.re * e.re + c.im * e.im
  set tp := c.re * e.im - c.im * e.re
  have hrot : (ρ - h) ^ 2 + tp ^ 2 = (ρ * e.re - c.re) ^ 2 + (ρ * e.im - c.im) ^ 2 := by
    have : (ρ - h) ^ 2 + tp ^ 2 - ((ρ * e.re - c.re) ^ 2 + (ρ * e.im - c.im) ^ 2) =
        (c.re ^ 2 + c.im ^ 2 - ρ ^ 2) * (e.re ^ 2 + e.im ^ 2 - 1) := by
      simp only [h, tp]; ring
    rw [he2] at this; linarith
  have hrot_le : (ρ - h) ^ 2 + tp ^ 2 ≤ RConst ^ 2 := hrot ▸ hdist2
  have htp2 : tp ^ 2 ≤ RConst ^ 2 := by nlinarith [sq_nonneg (ρ - h)]
  refine ⟨htp2, ?_⟩
  unfold polarPHiReal
  dsimp only
  set u := tp ^ 2 / RConst ^ 2
  have hu0 : 0 ≤ u := div_nonneg (sq_nonneg tp) (sq_nonneg RConst)
  have hu1 : u ≤ 1 := (div_le_one (sq_pos_of_pos hR)).mpr htp2
  have hpos_rhs : 0 ≤ RConst * (1 - u / 2 - u ^ 2 / 8) := by
    have : 0 ≤ 1 - u / 2 - u ^ 2 / 8 := by nlinarith
    exact mul_nonneg hR.le this
  have hsq_rhs : RConst ^ 2 - tp ^ 2 ≤ (RConst * (1 - u / 2 - u ^ 2 / 8)) ^ 2 := by
    have htp_eq : tp ^ 2 = RConst ^ 2 * u := by simp only [u]; field_simp [hR.ne']
    rw [htp_eq]
    have : (RConst * (1 - u / 2 - u ^ 2 / 8)) ^ 2 - (RConst ^ 2 - RConst ^ 2 * u) =
        RConst ^ 2 * (u ^ 3 / 8 + u ^ 4 / 64) := by ring
    nlinarith [sq_nonneg RConst, sq_nonneg u, mul_nonneg (sq_nonneg RConst) (by nlinarith : 0 ≤ u ^ 3 / 8 + u ^ 4 / 64)]
  have hdiff : ρ - h ≤ RConst * (1 - u / 2 - u ^ 2 / 8) := by
    nlinarith [sq_nonneg ((ρ - h) - RConst * (1 - u / 2 - u ^ 2 / 8))]
  have hrhs_eq : RConst * (1 - u / 2 - u ^ 2 / 8) =
      RConst - tp ^ 2 * (1 / (2 * RConst)) - (tp ^ 2) ^ 2 * (1 / (8 * RConst ^ 3)) := by
    simp only [u]; field_simp [hR.ne']
  linarith

theorem evalP2Real_neg_of_le_rho {s u v ex ey ρ₁ ρ₂ : ℝ} {az bz gz dz : ℤ}
    (hAz : 0 ≤ az * az - bz * bz) (hBz : 0 ≤ az * gz - bz * dz) (hCz : 0 ≤ gz * gz - dz * dz)
    (hρ1 : 0 < ρ₁) (hle : ρ₁ ≤ ρ₂) (hρ2M : ρ₂ < MConst)
    (hneg : evalP2Real s u v ex ey ρ₂ az bz gz dz < 0) :
    evalP2Real s u v ex ey ρ₁ az bz gz dz < 0 := by
  have ht_pos : 0 < tConst := by unfold tConst; norm_num
  have hρ2 : 0 < ρ₂ := lt_of_lt_of_le hρ1 hle
  have hM_pos : 0 < MConst := lt_trans hρ2 hρ2M
  set A1 := tConst / ρ₁ + (qConst / tConst) * ρ₁
  set A2 := tConst / ρ₂ + (qConst / tConst) * ρ₂
  have hA2_pos : 0 < A2 := by
    have hq0 : 0 ≤ qConst := by unfold qConst; positivity
    have : 0 < tConst / ρ₂ := div_pos ht_pos hρ2
    have : 0 ≤ (qConst / tConst) * ρ₂ := mul_nonneg (div_nonneg hq0 ht_pos.le) hρ2.le
    linarith
  have hA_ge : A2 ≤ A1 := by
    have hdiff : A1 - A2 = (ρ₂ - ρ₁) * (tConst / (ρ₁ * ρ₂) - qConst / tConst) := by
      simp only [A1, A2]; field_simp [hρ1.ne', hρ2.ne', ht_pos.ne']; ring
    have hq_lt : qConst / tConst < tConst / (ρ₁ * ρ₂) := by
      have hqt : qConst / tConst = tConst / MConst ^ 2 := by
        unfold qConst; field_simp [ht_pos.ne', hM_pos.ne']
      rw [hqt]
      exact div_lt_div_of_pos_left ht_pos (mul_pos hρ1 hρ2) (by nlinarith)
    have : 0 ≤ (ρ₂ - ρ₁) * (tConst / (ρ₁ * ρ₂) - qConst / tConst) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hdiv_eq : ∀ ρ : ℝ, 0 < ρ →
      evalP2Real s u v ex ey ρ az bz gz dz / (8 * ρ ^ 3) =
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
        let A : ℝ := tConst / ρ + (qConst / tConst) * ρ
        V - (1 / 2 : ℝ) * A * Az - (3 / 4 : ℝ) * A ^ 2 * Bz - (3 / 8 : ℝ) * A ^ 3 * Cz := by
    intro ρ hρ
    unfold evalP2Real
    field_simp [hρ.ne', ht_pos.ne']
    ring
  have hAzR : (0 : ℝ) ≤ ((az * az - bz * bz : ℤ) : ℝ) := by exact_mod_cast hAz
  have hBzR : (0 : ℝ) ≤ ((az * gz - bz * dz : ℤ) : ℝ) := by exact_mod_cast hBz
  have hCzR : (0 : ℝ) ≤ ((gz * gz - dz * dz : ℤ) : ℝ) := by exact_mod_cast hCz
  have hA2_sq : A2 ^ 2 ≤ A1 ^ 2 := by nlinarith
  have hA2_cu : A2 ^ 3 ≤ A1 ^ 3 := by nlinarith
  have hq1 : evalP2Real s u v ex ey ρ₁ az bz gz dz / (8 * ρ₁ ^ 3) ≤
      evalP2Real s u v ex ey ρ₂ az bz gz dz / (8 * ρ₂ ^ 3) := by
    rw [hdiv_eq ρ₁ hρ1, hdiv_eq ρ₂ hρ2]
    dsimp only
    nlinarith
  have hq2 : evalP2Real s u v ex ey ρ₂ az bz gz dz / (8 * ρ₂ ^ 3) < 0 :=
    div_neg_of_neg_of_pos hneg (by positivity)
  have hq3 : evalP2Real s u v ex ey ρ₁ az bz gz dz / (8 * ρ₁ ^ 3) < 0 := lt_of_le_of_lt hq1 hq2
  exact (div_neg_iff.mp hq3).resolve_left (by intro h; linarith [show (0 : ℝ) < 8 * ρ₁ ^ 3 by positivity]) |>.2 |> fun _ => by
    nlinarith [div_mul_cancel₀ (evalP2Real s u v ex ey ρ₁ az bz gz dz) (show (8 * ρ₁ ^ 3 : ℝ) ≠ 0 by positivity),
      show (0 : ℝ) < 8 * ρ₁ ^ 3 by positivity]

theorem univalentBloch_omit_norm_gt_quarter {F : ℂ → ℂ} (hF : InUnivalentBlochClass F)
    {s : ℝ} (ha3 : taylorCoeff F 3 = -(s : ℂ))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρM : ρ < MConst)
    {e : ℂ} (he : ‖e‖ = 1) (homit : ((ρ : ℂ) * e) ∉ F '' ball 0 1) :
    (1 / 4 : ℝ) < ρ := by
  have hP := univalentBloch_P2_nonneg hF ha3 hρ0 hρM he homit 1 0 0 0
  unfold evalP2Real at hP
  simp only [mul_one, mul_zero, sub_zero, add_zero, zero_mul, Int.cast_one, Int.cast_zero] at hP
  have ht_val : (1 / 2 : ℝ) < tConst := by unfold tConst; norm_num
  have hqt_nn : 0 ≤ (qConst / tConst) * ρ ^ 2 := by
    unfold qConst tConst; positivity
  nlinarith [sq_pos_of_pos hρ0]


lemma mvt_upper_bound {φ φ' : ℝ → ℝ} {E : ℝ}
    (hderiv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' τ) τ)
    (hbnd : ∀ τ ∈ Icc (0 : ℝ) 1, φ' τ ≤ E) :
    φ 1 ≤ φ 0 + E := by
  have hcont : ContinuousOn φ (Icc 0 1) := fun τ hτ => (hderiv τ hτ).continuousAt.continuousWithinAt
  have hdiff : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (φ' τ) τ := fun τ hτ => hderiv τ (Ioo_subset_Icc_self hτ)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one hcont hdiff
  have hle := hbnd ξ (Ioo_subset_Icc_self hξ)
  rw [sub_zero, div_one] at hslope
  linarith

lemma mvt_lower_bound {φ φ' : ℝ → ℝ} {E : ℝ}
    (hderiv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' τ) τ)
    (hbnd : ∀ τ ∈ Icc (0 : ℝ) 1, -E ≤ φ' τ) :
    φ 0 - E ≤ φ 1 := by
  have h := mvt_upper_bound (φ := fun t => -φ t) (φ' := fun t => -φ' t) (E := E)
    (fun t ht => (hderiv t ht).neg) (fun t ht => neg_le.mpr (hbnd t ht))
  linarith

lemma inIv_seg {x m : ℝ} {I : Iv} (hx : inIv x I) (hm : inIv m I) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    inIv (m + τ * (x - m)) I := by
  unfold inIv at hx hm ⊢
  constructor <;> nlinarith [hτ.1, hτ.2]

lemma hasDerivAt_seg (m x τ : ℝ) : HasDerivAt (fun t : ℝ => m + t * (x - m)) (x - m) τ := by
  simpa using (hasDerivAt_const τ m).fun_add ((hasDerivAt_id τ).mul_const (x - m))

lemma centerW26Val_sound {s u v : ℝ} {sI uI vI : Iv}
    (hs : inIv s sI) (hu : inIv u uI) (hv : inIv v vI) :
    inIv (centerW26Real s u v).1 (centerW26Val sI uI vI).1 ∧
    inIv (centerW26Real s u v).2 (centerW26Val sI uI vI).2 := by
  unfold centerW26Real centerW26Val
  have hqq := inIv_add (inIv_sq hu) (inIv_sq hv)
  have hs2 := inIv_sq hs
  have hA0 := inIv_sub (inIv_sub TWO_5_sound (inIv_mulPos hqq ONE_3_sound (by decide)))
    (inIv_mulPos hs2 ONE_5_sound (by decide))
  have hB0 := inIv_sub (inIv_sub C25_24_sound (inIv_mulPos hqq C3_2_sound (by decide)))
    (inIv_mulPos hs2 C1_4_sound (by decide))
  exact ⟨inIv_mul (inIv_mul hs hA0) hu, inIv_neg (inIv_mul (inIv_mul hs hB0) hv)⟩

lemma centerW26Grad_sound {s u v : ℝ} {sI uI vI : Iv}
    (hs : inIv s sI) (hu : inIv u uI) (hv : inIv v vI) :
    let res := centerW26Grad sI uI vI
    let qq := u ^ 2 + v ^ 2
    let A0 := (2 / 5 : ℝ) - qq * (1 / 3) - s ^ 2 * (1 / 5)
    let B0 := (25 / 24 : ℝ) - qq * (3 / 2) - s ^ 2 * (1 / 4)
    inIv (centerW26Real s u v).1 res.1 ∧
    inIv (centerW26Real s u v).2 res.2.1 ∧
    inIv (((2 / 5 : ℝ) - qq * (1 / 3) - s ^ 2 * (3 / 5)) * u) res.2.2.1.1 ∧
    inIv (s * (A0 - u ^ 2 * (2 / 3))) res.2.2.1.2.1 ∧
    inIv (-(s * (u * v) * (2 / 3))) res.2.2.1.2.2 ∧
    inIv (-(((25 / 24 : ℝ) - qq * (3 / 2) - s ^ 2 * (3 / 4)) * v)) res.2.2.2.1 ∧
    inIv ((3 : ℤ) * (s * (u * v))) res.2.2.2.2.1 ∧
    inIv (-(s * (B0 - (3 : ℤ) * v ^ 2))) res.2.2.2.2.2 := by
  unfold centerW26Real centerW26Grad
  have hu2 := inIv_sq hu; have hv2 := inIv_sq hv
  have hqq := inIv_add hu2 hv2; have hs2 := inIv_sq hs; have huv := inIv_mul hu hv
  have hA0 := inIv_sub (inIv_sub TWO_5_sound (inIv_mulPos hqq ONE_3_sound (by decide)))
    (inIv_mulPos hs2 ONE_5_sound (by decide))
  have hB0 := inIv_sub (inIv_sub C25_24_sound (inIv_mulPos hqq C3_2_sound (by decide)))
    (inIv_mulPos hs2 C1_4_sound (by decide))
  refine ⟨inIv_mul (inIv_mul hs hA0) hu, inIv_neg (inIv_mul (inIv_mul hs hB0) hv), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact inIv_mul (inIv_sub (inIv_sub TWO_5_sound (inIv_mulPos hqq ONE_3_sound (by decide)))
      (inIv_mulPos hs2 C3_5_sound (by decide))) hu
  · exact inIv_mul hs (inIv_sub hA0 (inIv_mulPos hu2 TWO_3_sound (by decide)))
  · exact inIv_neg (inIv_mulPos (inIv_mul hs huv) TWO_3_sound (by decide))
  · exact inIv_neg (inIv_mul (inIv_sub (inIv_sub C25_24_sound (inIv_mulPos hqq C3_2_sound (by decide)))
      (inIv_mulPos hs2 C3_4_sound (by decide))) hv)
  · simpa using inIv_scaleNat (inIv_mul hs huv) 3
  · exact inIv_neg (inIv_mul hs (inIv_sub hB0 (by simpa using inIv_scaleNat hv2 3)))

lemma arcUnitVal_sound (arcId : Nat) {τ : ℝ} {τI : Iv} (hτ : inIv τ τI) :
    let res := arcUnitVal arcId τI
    inIv (arcUnitReal arcId τ).1 res.1 ∧
    inIv (arcUnitReal arcId τ).2 res.2.1 ∧
    inIv (1 + τ ^ 2)⁻¹ res.2.2 ∧
    0 ≤ res.2.2.1 := by
  unfold arcUnitReal arcUnitVal
  have ht2 := inIv_sq hτ
  have hden := inIv_add inIv_one ht2
  have hden_pos : 0 < (ivAdd ONE_IV (ivSq τI)).1 := by
    have hsq0 : 0 ≤ (ivSq τI).1 := by
      unfold ivSq
      cases τI.1 <;> cases τI.2 <;> dsimp only <;> exact Int.natCast_nonneg _
    unfold ivAdd ONE_IV; simp only [intAdd_eq]; omega
  have hinv := inIv_inv hden hden_pos
  have hinv_nn : 0 ≤ (ivInv (ivAdd ONE_IV (ivSq τI))).1 := by
    unfold ivInv
    cases h1 : (ivAdd ONE_IV (ivSq τI)).1 with
    | negSucc _ => omega
    | ofNat al =>
      cases h2 : (ivAdd ONE_IV (ivSq τI)).2 with
      | negSucc _ => dsimp only; omega
      | ofNat ah =>
        dsimp only
        have hble : Nat.ble 1 al = true := Nat.ble_eq_true_of_le (by rw [h1] at hden_pos; simp only [Int.ofNat_eq_natCast] at hden_pos; omega)
        rw [hble]; exact Int.natCast_nonneg _
  have hc0 := inIv_mulPos (inIv_sub inIv_one ht2) hinv hinv_nn
  have hs0 : inIv ((2 * τ) * (1 + τ ^ 2)⁻¹) (ivMulPos (ivScaleNat τI 2) (ivInv (ivAdd ONE_IV (ivSq τI)))) := by
    have h2τ : inIv ((2 : ℝ) * τ) (ivScaleNat τI 2) := by simpa using inIv_scaleNat hτ 2
    exact inIv_mulPos h2τ hinv hinv_nn
  match arcId with
  | 0 => exact ⟨hc0, hs0, hinv, hinv_nn⟩
  | 1 => exact ⟨inIv_neg hs0, hc0, hinv, hinv_nn⟩
  | 2 => exact ⟨inIv_neg hc0, inIv_neg hs0, hinv, hinv_nn⟩
  | n + 3 =>
    have hne0 : (n + 3 == 0) = false := by simp
    have hne1 : (n + 3 == 1) = false := by simp
    have hne2 : (n + 3 == 2) = false := by simp
    simp only [hne0, hne1, hne2, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hs0, inIv_neg hc0, hinv, hinv_nn⟩

lemma polarPHiVal_sound {cx cy ex ey : ℝ} {cxI cyI exI eyI : Iv}
    (hcx : inIv cx cxI) (hcy : inIv cy cyI) (hex : inIv ex exI) (hey : inIv ey eyI) :
    let res := polarPHiVal cxI cyI exI eyI
    let h := cx * ex + cy * ey
    let tp := cx * ey - cy * ex
    inIv (polarPHiReal cx cy ex ey) res.1 ∧
    inIv h res.2.1 ∧
    inIv tp res.2.2.1 ∧
    inIv (tp ^ 2) res.2.2.2 := by
  unfold polarPHiReal polarPHiVal
  have hh := inIv_add (inIv_mul hcx hex) (inIv_mul hcy hey)
  have htp := inIv_sub (inIv_mul hcx hey) (inIv_mul hcy hex)
  have htp2 := inIv_sq htp
  have htp4 := inIv_sq htp2
  have hp := inIv_sub (inIv_sub (inIv_add RConst_in_R_IV hh) (inIv_mulPos htp2 INV_2R_sound (by decide)))
    (inIv_mulPos htp4 INV_8R3_sound (by decide))
  exact ⟨hp, hh, htp, htp2⟩

lemma evalP2ValPre_sound {s u v ex ey ρ : ℝ} {sI uI vI exI eyI ρI : Iv}
    (hs : inIv s sI) (hu : inIv u uI) (hv : inIv v vI)
    (hex : inIv ex exI) (hey : inIv ey eyI) (hρ : inIv ρ ρI)
    {az bz gz dz : ℤ} {Az Bz Cz : ℕ} {Ez Fz : ℤ} {NzNat : ℕ}
    (hAz : (Az : ℤ) = az * az - bz * bz) (hBz : (Bz : ℤ) = az * gz - bz * dz)
    (hCz : (Cz : ℤ) = gz * gz - dz * dz) (hEz : Ez = az * dz + bz * gz)
    (hFz : Fz = 2 * gz * dz) (hNz : (NzNat : ℤ) = az * az + bz * bz + 3 * (gz * gz + dz * dz)) :
    inIv (evalP2Real s u v ex ey ρ az bz gz dz)
      (evalP2ValPre sI uI vI exI eyI ρI Az Bz Cz Ez Fz
        (Int.ofNat (Nat.mul NzNat ONE_NAT), Int.ofNat (Nat.mul NzNat ONE_NAT))) := by
  unfold evalP2Real evalP2ValPre
  have hAzR : (Az : ℝ) = ((az * az - bz * bz : ℤ) : ℝ) := by exact_mod_cast hAz
  have hBzR : (Bz : ℝ) = ((az * gz - bz * dz : ℤ) : ℝ) := by exact_mod_cast hBz
  have hCzR : (Cz : ℝ) = ((gz * gz - dz * dz : ℤ) : ℝ) := by exact_mod_cast hCz
  have hEzR : (Ez : ℝ) = ((az * dz + bz * gz : ℤ) : ℝ) := by exact_mod_cast hEz
  have hFzR : (Fz : ℝ) = ((2 * gz * dz : ℤ) : ℝ) := by exact_mod_cast hFz
  have hNzR : (NzNat : ℝ) = ((az * az + bz * bz + 3 * (gz * gz + dz * dz) : ℤ) : ℝ) := by exact_mod_cast hNz
  have hc2 := inIv_sub (inIv_sq hex) (inIv_sq hey)
  have hs2 : inIv (2 * ex * ey) (ivScaleNat (ivMul exI eyI) 2) := by
    have := inIv_scaleNat (inIv_mul hex hey) 2; push_cast at this; simpa [mul_assoc] using this
  have hc3 := inIv_sub (inIv_mul hc2 hex) (inIv_mul hs2 hey)
  have hs3 := inIv_add (inIv_mul hc2 hey) (inIv_mul hs2 hex)
  have hdr := inIv_sub (inIv_mul hu hc3) (inIv_mul hv hs3)
  have hdi := inIv_add (inIv_mul hu hs3) (inIv_mul hv hc3)
  have hV0 := inIv_add (inIv_nat_mul_one NzNat) (inIv_scaleNat qConst_in_Q_IV (Nat.mul 3 Bz))
  have hsc := inIv_sub (inIv_scaleNat hc2 Bz) (inIv_scaleInt hs2 Ez)
  have hV1 := inIv_add hV0 (inIv_mulPos (inIv_mul hs hsc) C3T2_sound (by decide))
  have hV2 := inIv_mulPos (inIv_sub (inIv_scaleNat hdr Cz) (inIv_scaleInt hdi Fz)) C9_2T3_sound (by decide)
  have hV := inIv_sub hV1 hV2
  have hr2 := inIv_sq hρ
  have hr3 : inIv (ρ ^ 3) (ivMul (ivSq ρI) ρI) := by
    have := inIv_mul hr2 hρ; convert this using 1; ring
  have hH : inIv (tConst + (qConst / tConst) * ρ ^ 2) (ivAdd T_IV (ivMulPos (ivSq ρI) QT_IV)) := by
    have := inIv_add tConst_in_T_IV (inIv_mulPos hr2 qtConst_in_QT_IV (by decide))
    convert this using 1; ring
  have hH2 := inIv_sq hH
  have hH3 := inIv_mul hH2 hH
  have hp1 := inIv_scaleNat (inIv_mul hr3 hV) 8
  have hp2 := inIv_sub hp1 (inIv_scaleNat (inIv_mul hr2 hH) (Nat.mul 4 Az))
  have hp3 := inIv_sub hp2 (inIv_scaleNat (inIv_mul hρ hH2) (Nat.mul 6 Bz))
  have hp4 := inIv_sub hp3 (inIv_scaleNat hH3 (Nat.mul 3 Cz))
  convert hp4 using 1
  simp only [Nat.mul_def, Nat.cast_mul, Nat.cast_ofNat, hAzR, hBzR, hCzR, hEzR, hFzR, hNzR]
  push_cast; ring

lemma hasDerivAt_arcUnitReal (arcId : Nat) (τ : ℝ) :
    HasDerivAt (fun t => (arcUnitReal arcId t).1) (-(arcUnitReal arcId τ).2 * (2 * (1 + τ ^ 2)⁻¹)) τ ∧
    HasDerivAt (fun t => (arcUnitReal arcId t).2) ((arcUnitReal arcId τ).1 * (2 * (1 + τ ^ 2)⁻¹)) τ := by
  have hd : 1 + τ ^ 2 ≠ 0 := by positivity
  have hden : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * τ) τ := by
    simpa using (hasDerivAt_const τ (1 : ℝ)).fun_add (hasDerivAt_pow 2 τ)
  have hc0 : HasDerivAt (fun t : ℝ => (1 - t ^ 2) * (1 + t ^ 2)⁻¹)
      (-((2 * τ) * (1 + τ ^ 2)⁻¹) * (2 * (1 + τ ^ 2)⁻¹)) τ := by
    have hnum : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * τ)) τ := by
      simpa using (hasDerivAt_const τ (1 : ℝ)).fun_sub (hasDerivAt_pow 2 τ)
    have h := hnum.fun_mul (hden.fun_inv hd)
    convert h using 1; field_simp [hd]; ring
  have hs0 : HasDerivAt (fun t : ℝ => (2 * t) * (1 + t ^ 2)⁻¹)
      (((1 - τ ^ 2) * (1 + τ ^ 2)⁻¹) * (2 * (1 + τ ^ 2)⁻¹)) τ := by
    have hnum : HasDerivAt (fun t : ℝ => 2 * t) 2 τ := by
      simpa using (hasDerivAt_id τ).const_mul (2 : ℝ)
    have h := hnum.fun_mul (hden.fun_inv hd)
    convert h using 1; field_simp [hd]; ring
  unfold arcUnitReal
  split_ifs
  · exact ⟨hc0, hs0⟩
  · exact ⟨by simpa using hs0.fun_neg, by simpa using hc0⟩
  · exact ⟨by simpa using hc0.fun_neg, by simpa using hs0.fun_neg⟩
  · exact ⟨by simpa using hs0, by simpa using hc0.fun_neg⟩

lemma hasDerivAt_evalP2_chain
    {s u v ex ey ρ : ℝ → ℝ} {ds du dv f dρ t : ℝ}
    (hs : HasDerivAt s ds t) (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t)
    (hex : HasDerivAt ex (-ey t * f) t) (hey : HasDerivAt ey (ex t * f) t)
    (hρ : HasDerivAt ρ dρ t) (az bz gz dz : ℤ) :
    let Az : ℝ := (az * az - bz * bz : ℤ)
    let Bz : ℝ := (az * gz - bz * dz : ℤ)
    let Cz : ℝ := (gz * gz - dz * dz : ℤ)
    let Ez : ℝ := (az * dz + bz * gz : ℤ)
    let Fz : ℝ := (2 * gz * dz : ℤ)
    let Nz : ℝ := (az * az + bz * bz + 3 * (gz * gz + dz * dz) : ℤ)
    let c2 : ℝ := ex t ^ 2 - ey t ^ 2
    let s2 : ℝ := 2 * ex t * ey t
    let c3 : ℝ := c2 * ex t - s2 * ey t
    let s3 : ℝ := c2 * ey t + s2 * ex t
    let dr : ℝ := u t * c3 - v t * s3
    let di : ℝ := u t * s3 + v t * c3
    let scTerm : ℝ := Bz * c2 - Ez * s2
    let V : ℝ := Nz + 3 * qConst * Bz + 3 * tConst ^ 2 * s t * scTerm -
      (9 / 2 : ℝ) * tConst ^ 3 * (Cz * dr - Fz * di)
    let H : ℝ := tConst + (qConst / tConst) * ρ t ^ 2
    let Hp : ℝ := 2 * (qConst / tConst) * ρ t
    let dP_drho : ℝ := 24 * ρ t ^ 2 * V - Az * (8 * (ρ t * H) + 4 * (ρ t ^ 2 * Hp)) -
      Bz * (6 * H ^ 2 + 12 * (ρ t * H * Hp)) - 9 * Cz * (H ^ 2 * Hp)
    let dP_ds : ℝ := 8 * ρ t ^ 3 * (scTerm * (3 * tConst ^ 2))
    let dP_du : ℝ := 8 * ρ t ^ 3 * (-((Cz * c3 - Fz * s3) * ((9 / 2) * tConst ^ 3)))
    let dP_dv : ℝ := 8 * ρ t ^ 3 * ((Cz * s3 + Fz * c3) * ((9 / 2) * tConst ^ 3))
    let dV_dth : ℝ := (-(s t * (2 * Bz * s2 + 2 * Ez * c2)) * (3 * tConst ^ 2) +
      (3 * Cz * di + 3 * Fz * dr) * ((9 / 2) * tConst ^ 3))
    HasDerivAt (fun τ => evalP2Real (s τ) (u τ) (v τ) (ex τ) (ey τ) (ρ τ) az bz gz dz)
      (dP_ds * ds + dP_du * du + dP_dv * dv + (8 * ρ t ^ 3 * (dV_dth * f)) + dP_drho * dρ) t := by
  unfold evalP2Real
  have hc2 : HasDerivAt (fun τ => ex τ ^ 2 - ey τ ^ 2) (-(2 * ex t * ey t) * (2 * f)) t := by
    have h := (hex.fun_pow 2).fun_sub (hey.fun_pow 2); convert h using 1; ring
  have hs2 : HasDerivAt (fun τ => 2 * ex τ * ey τ) ((ex t ^ 2 - ey t ^ 2) * (2 * f)) t := by
    have h := (hex.const_mul 2).fun_mul hey; convert h using 1; ring
  have hc3 : HasDerivAt (fun τ => (ex τ ^ 2 - ey τ ^ 2) * ex τ - 2 * ex τ * ey τ * ey τ)
      (-((ex t ^ 2 - ey t ^ 2) * ey t + 2 * ex t * ey t * ex t) * (3 * f)) t := by
    have h := (hc2.fun_mul hex).fun_sub (hs2.fun_mul hey); convert h using 1; ring
  have hs3 : HasDerivAt (fun τ => (ex τ ^ 2 - ey τ ^ 2) * ey τ + 2 * ex τ * ey τ * ex τ)
      (((ex t ^ 2 - ey t ^ 2) * ex t - 2 * ex t * ey t * ey t) * (3 * f)) t := by
    have h := (hc2.fun_mul hey).fun_add (hs2.fun_mul hex); convert h using 1; ring
  have hdr := (hu.fun_mul hc3).fun_sub (hv.fun_mul hs3)
  have hdi := (hu.fun_mul hs3).fun_add (hv.fun_mul hc3)
  set Az : ℝ := ((az * az - bz * bz : ℤ) : ℝ)
  set Bz : ℝ := ((az * gz - bz * dz : ℤ) : ℝ)
  set Cz : ℝ := ((gz * gz - dz * dz : ℤ) : ℝ)
  set Ez : ℝ := ((az * dz + bz * gz : ℤ) : ℝ)
  set Fz : ℝ := ((2 * gz * dz : ℤ) : ℝ)
  set Nz : ℝ := ((az * az + bz * bz + 3 * (gz * gz + dz * dz) : ℤ) : ℝ)
  have hV : HasDerivAt (fun τ => Nz + 3 * qConst * Bz +
      3 * tConst ^ 2 * s τ * (Bz * (ex τ ^ 2 - ey τ ^ 2) - Ez * (2 * ex τ * ey τ)) -
      9 / 2 * tConst ^ 3 * (Cz * (u τ * ((ex τ ^ 2 - ey τ ^ 2) * ex τ - 2 * ex τ * ey τ * ey τ) -
        v τ * ((ex τ ^ 2 - ey τ ^ 2) * ey τ + 2 * ex τ * ey τ * ex τ)) -
        Fz * (u τ * ((ex τ ^ 2 - ey τ ^ 2) * ey τ + 2 * ex τ * ey τ * ex τ) +
        v τ * ((ex τ ^ 2 - ey τ ^ 2) * ex τ - 2 * ex τ * ey τ * ey τ))))
      _ t :=
    ((hasDerivAt_const t (Nz + 3 * qConst * Bz)).fun_add
      ((hs.const_mul (3 * tConst ^ 2)).fun_mul ((hc2.const_mul Bz).fun_sub (hs2.const_mul Ez)))).fun_sub
      (((hdr.const_mul Cz).fun_sub (hdi.const_mul Fz)).const_mul (9 / 2 * tConst ^ 3))
  have hH : HasDerivAt (fun τ => tConst + qConst / tConst * ρ τ ^ 2) (2 * (qConst / tConst) * ρ t * dρ) t := by
    have h := (hasDerivAt_const t tConst).fun_add ((hρ.fun_pow 2).const_mul (qConst / tConst))
    convert h using 1; ring
  have hP := (((((hρ.fun_pow 3).const_mul 8).fun_mul hV).fun_sub
    ((((hρ.fun_pow 2).const_mul 4).fun_mul hH).mul_const Az)).fun_sub
    ((((hρ.const_mul 6).fun_mul (hH.fun_pow 2)).mul_const Bz))).fun_sub
    (((hH.fun_pow 3).const_mul 3).mul_const Cz)
  convert hP using 1
  ring

lemma hasDerivAt_centerW26_chain {s u v : ℝ → ℝ} {ds du dv t : ℝ}
    (hs : HasDerivAt s ds t) (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t) :
    let qq := u t ^ 2 + v t ^ 2
    let A0 := (2 / 5 : ℝ) - qq * (1 / 3) - s t ^ 2 * (1 / 5)
    let B0 := (25 / 24 : ℝ) - qq * (3 / 2) - s t ^ 2 * (1 / 4)
    HasDerivAt (fun τ => (centerW26Real (s τ) (u τ) (v τ)).1)
      ((((2 / 5 : ℝ) - qq * (1 / 3) - s t ^ 2 * (3 / 5)) * u t) * ds +
       (s t * (A0 - u t ^ 2 * (2 / 3))) * du +
       (-(s t * (u t * v t) * (2 / 3))) * dv) t ∧
    HasDerivAt (fun τ => (centerW26Real (s τ) (u τ) (v τ)).2)
      ((-(((25 / 24 : ℝ) - qq * (3 / 2) - s t ^ 2 * (3 / 4)) * v t)) * ds +
       ((3 : ℤ) * (s t * (u t * v t))) * du +
       (-(s t * (B0 - (3 : ℤ) * v t ^ 2))) * dv) t := by
  unfold centerW26Real
  have hqq := (hu.fun_pow 2).fun_add (hv.fun_pow 2)
  have hs2 := hs.fun_pow 2
  have hA0 := ((hasDerivAt_const t (2 / 5 : ℝ)).fun_sub (hqq.mul_const (1 / 3))).fun_sub (hs2.mul_const (1 / 5))
  have hB0 := ((hasDerivAt_const t (25 / 24 : ℝ)).fun_sub (hqq.mul_const (3 / 2))).fun_sub (hs2.mul_const (1 / 4))
  constructor
  · have h := (hs.fun_mul hA0).fun_mul hu; convert h using 1; ring
  · have h := ((hs.fun_mul hB0).fun_mul hv).fun_neg; convert h using 1; push_cast; ring

lemma hasDerivAt_polarPHi_chain {cx cy ex ey : ℝ → ℝ} {dcx dcy f t : ℝ}
    (hcx : HasDerivAt cx dcx t) (hcy : HasDerivAt cy dcy t)
    (hex : HasDerivAt ex (-ey t * f) t) (hey : HasDerivAt ey (ex t * f) t) :
    let h := cx t * ex t + cy t * ey t
    let tp := cx t * ey t - cy t * ex t
    let kap := -(tp * (1 / RConst) * (1 + tp ^ 2 * (1 / (2 * RConst ^ 2))))
    HasDerivAt (fun τ => polarPHiReal (cx τ) (cy τ) (ex τ) (ey τ))
      ((ex t + kap * ey t) * dcx + (ey t - kap * ex t) * dcy + ((-tp + kap * h) * f)) t := by
  have hR : RConst ≠ 0 := by unfold RConst; norm_num
  unfold polarPHiReal
  have hh := (hcx.fun_mul hex).fun_add (hcy.fun_mul hey)
  have htp := (hcx.fun_mul hey).fun_sub (hcy.fun_mul hex)
  have htp2 := htp.fun_pow 2
  have htp4 := htp2.fun_pow 2
  have hp := (((hasDerivAt_const t RConst).fun_add hh).fun_sub (htp2.mul_const (1 / (2 * RConst)))).fun_sub
    (htp4.mul_const (1 / (8 * RConst ^ 3)))
  convert hp using 1
  field_simp [hR]; ring

private lemma deriv_chain_combine_4
    (r8 s0 u0 v0 dV dPrho dpx dpy cx0 cx1 cx2 cy0 cy1 cy2 dpt f_t d0 d1 d2 d3 : ℝ) :
    ((r8 * s0 + dPrho * (dpx * cx0 + dpy * cy0)) * (1 / 3)) * d0 +
    ((r8 * u0 + dPrho * (dpx * cx1 + dpy * cy1)) * (2 / 3)) * d1 +
    ((r8 * v0 + dPrho * (dpx * cx2 + dpy * cy2)) * (2 / 3)) * d2 +
    (r8 * (dV * f_t) + dPrho * (dpt * f_t)) * d3 =
    (r8 * s0) * (d0 * (1 / 3)) + (r8 * u0) * (d1 * (2 / 3)) + (r8 * v0) * (d2 * (2 / 3)) +
    r8 * (dV * (f_t * d3)) +
    dPrho * (dpx * (cx0 * (d0 * (1 / 3)) + cx1 * (d1 * (2 / 3)) + cx2 * (d2 * (2 / 3))) +
      dpy * (cy0 * (d0 * (1 / 3)) + cy1 * (d1 * (2 / 3)) + cy2 * (d2 * (2 / 3))) + dpt * (f_t * d3)) := by
  ring

private lemma deriv_chain_combine_5
    (r8 s0 u0 v0 dV dPrho dpx dpy cx0 cx1 cx2 cy0 cy1 cy2 dpt f_t d0 d1 d2 dd d3 : ℝ) :
    ((r8 * s0 + dPrho * (dpx * cx0 + dpy * cy0)) * (1 / 768)) * d0 +
    ((r8 * u0 + dPrho * (dpx * cx1 + dpy * cy1)) * (1 / 24)) * d1 +
    ((r8 * v0 + dPrho * (dpx * cx2 + dpy * cy2)) * (1 / 24)) * d2 +
    (dPrho * dpx) * dd +
    (r8 * (dV * f_t) + dPrho * (dpt * f_t)) * d3 =
    (r8 * s0) * (d0 * (1 / 768)) + (r8 * u0) * (d1 * (1 / 24)) + (r8 * v0) * (d2 * (1 / 24)) +
    r8 * (dV * (f_t * d3)) +
    dPrho * (dpx * (cx0 * (d0 * (1 / 768)) + cx1 * (d1 * (1 / 24)) + cx2 * (d2 * (1 / 24)) + dd) +
      dpy * (cy0 * (d0 * (1 / 768)) + cy1 * (d1 * (1 / 24)) + cy2 * (d2 * (1 / 24))) + dpt * (f_t * d3)) := by
  ring

private lemma deriv_chain_combine_5_fixed
    (r8 s0 u0 v0 dV dPrho f_t d0 d1 d2 d3 : ℝ) :
    ((r8 * s0) * (1 / 768)) * d0 + ((r8 * u0) * (1 / 24)) * d1 +
    ((r8 * v0) * (1 / 24)) * d2 + (r8 * (dV * f_t)) * d3 =
    (r8 * s0) * (d0 * (1 / 768)) + (r8 * u0) * (d1 * (1 / 24)) + (r8 * v0) * (d2 * (1 / 24)) +
    r8 * (dV * (f_t * d3)) + dPrho * 0 := by
  ring

theorem checkExtF2_sound {arcId : Nat} {x0I x1I x2I τI : Iv} {az bz gz dz : ℤ}
    (hok : checkExtF2 arcId x0I x1I x2I τI az bz gz dz = true)
    {x0 x1 x2 τ : ℝ} (hx0 : inIv x0 x0I) (hx1 : inIv x1 x1I) (hx2 : inIv x2 x2I) (hτ : inIv τ τI) :
    let s := x0 * (1 / 3)
    let u := x1 * (2 / 3)
    let v := x2 * (2 / 3)
    let c := centerW26Real s u v
    let e := arcUnitReal arcId τ
    let ρ := polarPHiReal c.1 c.2 e.1 e.2
    0 ≤ az * az - bz * bz ∧ 0 ≤ az * gz - bz * dz ∧ 0 ≤ gz * gz - dz * dz ∧
    0 < ρ ∧ ρ < MConst ∧ evalP2Real s u v e.1 e.2 ρ az bz gz dz < 0 := by
  have hO := ONE_pos_real
  unfold checkExtF2 at hok
  dsimp -zeta -zetaHave only at hok
  rcases hAz_eq : intSub (intMul az az) (intMul bz bz) with Az | Az
  · rcases hBz_eq : intSub (intMul az gz) (intMul bz dz) with Bz | Bz
    · rcases hCz_eq : intSub (intMul gz gz) (intMul dz dz) with Cz | Cz
      · rw [hAz_eq, hBz_eq, hCz_eq] at hok
        dsimp only at hok
        have hAz_val : (Az : ℤ) = az * az - bz * bz := by simpa [intSub_eq, intMul_eq] using hAz_eq.symm
        have hBz_val : (Bz : ℤ) = az * gz - bz * dz := by simpa [intSub_eq, intMul_eq] using hBz_eq.symm
        have hCz_val : (Cz : ℤ) = gz * gz - dz * dz := by simpa [intSub_eq, intMul_eq] using hCz_eq.symm
        have hAz : 0 ≤ az * az - bz * bz := hAz_val ▸ Int.natCast_nonneg Az
        have hBz : 0 ≤ az * gz - bz * dz := hBz_val ▸ Int.natCast_nonneg Bz
        have hCz : 0 ≤ gz * gz - dz * dz := hCz_val ▸ Int.natCast_nonneg Cz
        set Ez : ℤ := intAdd (intMul az dz) (intMul bz gz)
        set Fz : ℤ := intMulNat (intMul gz dz) 2
        set NzNat : ℕ := Nat.add (Nat.add (intSqNat az) (intSqNat bz))
          (Nat.mul 3 (Nat.add (intSqNat gz) (intSqNat dz)))
        have hEz_val : Ez = az * dz + bz * gz := by simp [Ez]
        have hFz_val : Fz = 2 * gz * dz := by simp [Fz]; ring
        have hNz_val : (NzNat : ℤ) = az * az + bz * bz + 3 * (gz * gz + dz * dz) := by
          simp only [NzNat, Nat.add_eq, Nat.mul_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, intSqNat_eq]
        set sI := ivMulPos x0I ONE_3; set uI := ivMulPos x1I TWO_3; set vI := ivMulPos x2I TWO_3
        set cgI := centerW26Grad sI uI vI
        set aI := arcUnitVal arcId τI
        set pI := polarPHiVal cgI.1 cgI.2.1 aI.1 aI.2.1
        cases hguard : (intBlt R2_IV.1 pI.2.2.2.2 || intBle pI.1.1 0 || intBle M_IV.1 pI.1.2)
        · rw [hguard] at hok
          dsimp only at hok
          simp only [intBlt_eq, intBle_eq, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, not_le] at hguard
          have hs := inIv_mulPos hx0 ONE_3_sound (by decide)
          have hu := inIv_mulPos hx1 TWO_3_sound (by decide)
          have hv := inIv_mulPos hx2 TWO_3_sound (by decide)
          have hcg := centerW26Grad_sound hs hu hv
          have ha := arcUnitVal_sound arcId hτ
          have hp := polarPHiVal_sound hcg.1 hcg.2.1 ha.1 ha.2.1
          have hρ0 : 0 < polarPHiReal (centerW26Real (x0 * (1 / 3)) (x1 * (2 / 3)) (x2 * (2 / 3))).1
              (centerW26Real (x0 * (1 / 3)) (x1 * (2 / 3)) (x2 * (2 / 3))).2
              (arcUnitReal arcId τ).1 (arcUnitReal arcId τ).2 := by
            have hpos : (0 : ℝ) < (pI.1.1 : ℝ) / (ONE : ℝ) := div_pos (Int.cast_pos.mpr hguard.1.2) hO
            exact lt_of_lt_of_le hpos hp.1.1
          have hρM : polarPHiReal (centerW26Real (x0 * (1 / 3)) (x1 * (2 / 3)) (x2 * (2 / 3))).1
              (centerW26Real (x0 * (1 / 3)) (x1 * (2 / 3)) (x2 * (2 / 3))).2
              (arcUnitReal arcId τ).1 (arcUnitReal arcId τ).2 < MConst := by
            have hlt : (pI.1.2 : ℝ) / (ONE : ℝ) < (M_IV.1 : ℝ) / (ONE : ℝ) :=
              (div_lt_div_iff_of_pos_right hO).mpr (Int.cast_lt.mpr hguard.2)
            exact lt_of_le_of_lt hp.1.2 (lt_of_lt_of_le hlt MConst_in_M_IV.1)
          refine ⟨hAz, hBz, hCz, hρ0, hρM, ?_⟩
          set c2I := ivSub (ivSq aI.1) (ivSq aI.2.1)
          set s2I := ivScaleNat (ivMul aI.1 aI.2.1) 2
          set c3I := ivSub (ivMul c2I aI.1) (ivMul s2I aI.2.1)
          set s3I := ivAdd (ivMul c2I aI.2.1) (ivMul s2I aI.1)
          set drI := ivSub (ivMul uI c3I) (ivMul vI s3I)
          set diI := ivAdd (ivMul uI s3I) (ivMul vI c3I)
          set NzIv : Iv := (Int.ofNat (Nat.mul NzNat ONE_NAT), Int.ofNat (Nat.mul NzNat ONE_NAT))
          set V0I := ivAdd NzIv (ivScaleNat Q_IV (Nat.mul 3 Bz))
          set scTermI := ivSub (ivScaleNat c2I Bz) (ivScaleInt s2I Ez)
          set VI := ivSub (ivAdd V0I (ivMulPos (ivMul sI scTermI) C3T2))
            (ivMulPos (ivSub (ivScaleNat drI Cz) (ivScaleInt diI Fz)) C9_2T3)
          set r2I := ivSq pI.1; set r3I := ivMul r2I pI.1
          set HI := ivAdd T_IV (ivMulPos r2I QT_IV); set H2I := ivSq HI
          set kapI := ivNeg (ivMul (ivMulPos pI.2.2.1 C1_R) (ivAdd ONE_IV (ivMulPos pI.2.2.2 C1_2R2)))
          set dp_dcxI := ivAdd aI.1 (ivMul kapI aI.2.1)
          set dp_dcyI := ivSub aI.2.1 (ivMul kapI aI.1)
          set dp_dsI := ivAdd (ivMul dp_dcxI cgI.2.2.1.1) (ivMul dp_dcyI cgI.2.2.2.1)
          set dp_duI := ivAdd (ivMul dp_dcxI cgI.2.2.1.2.1) (ivMul dp_dcyI cgI.2.2.2.2.1)
          set dp_dvI := ivAdd (ivMul dp_dcxI cgI.2.2.1.2.2) (ivMul dp_dcyI cgI.2.2.2.2.2)
          set f2I := ivScaleNat aI.2.2 2
          set dp_dtI := ivMulPos (ivAdd (ivNeg pI.2.2.1) (ivMul kapI pI.2.1)) f2I
          set HpI := ivMulPos pI.1 C2QT; set r8I := ivScaleNat r3I 8; set rHI := ivMul pI.1 HI
          set dP_drhoI := ivSub (ivSub (ivSub (ivScaleNat (ivMul r2I VI) 24)
            (ivScaleNat (ivAdd (ivScaleNat rHI 8) (ivScaleNat (ivMul r2I HpI) 4)) Az))
            (ivScaleNat (ivAdd (ivScaleNat H2I 6) (ivScaleNat (ivMul rHI HpI) 12)) Bz))
            (ivScaleNat (ivMul H2I HpI) (Nat.mul 9 Cz))
          set dP_dsI := ivAdd (ivMul r8I (ivMulPos scTermI C3T2)) (ivMul dP_drhoI dp_dsI)
          set dP_duI := ivAdd (ivMul r8I (ivNeg (ivMulPos (ivSub (ivScaleNat c3I Cz) (ivScaleInt s3I Fz)) C9_2T3)))
            (ivMul dP_drhoI dp_duI)
          set dP_dvI := ivAdd (ivMul r8I (ivMulPos (ivAdd (ivScaleNat s3I Cz) (ivScaleInt c3I Fz)) C9_2T3))
            (ivMul dP_drhoI dp_dvI)
          set dV_dtI := ivMulPos
            (ivAdd
              (ivMulPos (ivMul sI (ivNeg (ivAdd (ivScaleNat s2I (Nat.mul 2 Bz)) (ivScaleInt c2I (intMulNat Ez 2))))) C3T2)
              (ivMulPos (ivAdd (ivScaleNat diI (Nat.mul 3 Cz)) (ivScaleInt drI (intMulNat Fz 3))) C9_2T3))
            f2I
          set dP_dtI := ivAdd (ivMul r8I dV_dtI) (ivMul dP_drhoI dp_dtI)
          set g0I := ivMulPos dP_dsI ONE_3; set g1I := ivMulPos dP_duI TWO_3; set g2I := ivMulPos dP_dvI TWO_3
          obtain ⟨hm0_pt, hm0_in, hbm0⟩ := baumannMax_sound (G := g0I) hx0
          obtain ⟨hm1_pt, hm1_in, hbm1⟩ := baumannMax_sound (G := g1I) hx1
          obtain ⟨hm2_pt, hm2_in, hbm2⟩ := baumannMax_sound (G := g2I) hx2
          obtain ⟨hm3_pt, hm3_in, hbm3⟩ := baumannMax_sound (G := dP_dtI) hτ
          set b0 := baumannMax x0I g0I
          set b1 := baumannMax x1I g1I
          set b2 := baumannMax x2I g2I
          set b3 := baumannMax τI dP_dtI
          set m0 : ℝ := (b0.1 : ℝ) / (ONE : ℝ)
          set m1 : ℝ := (b1.1 : ℝ) / (ONE : ℝ)
          set m2 : ℝ := (b2.1 : ℝ) / (ONE : ℝ)
          set m3 : ℝ := (b3.1 : ℝ) / (ONE : ℝ)
          set E_nat : ℕ := Nat.add (Nat.add b0.2 b1.2) (Nat.add b2.2 b3.2)
          let γ0 : ℝ → ℝ := fun t => m0 + t * (x0 - m0)
          let γ1 : ℝ → ℝ := fun t => m1 + t * (x1 - m1)
          let γ2 : ℝ → ℝ := fun t => m2 + t * (x2 - m2)
          let γ3 : ℝ → ℝ := fun t => m3 + t * (τ - m3)
          let φ : ℝ → ℝ := fun t =>
            let s := γ0 t * (1 / 3); let u := γ1 t * (2 / 3); let v := γ2 t * (2 / 3)
            let c := centerW26Real s u v; let e := arcUnitReal arcId (γ3 t)
            evalP2Real s u v e.1 e.2 (polarPHiReal c.1 c.2 e.1 e.2) az bz gz dz
          set smI := ivMulPos (b0.1, b0.1) ONE_3
          set umI := ivMulPos (b1.1, b1.1) TWO_3
          set vmI := ivMulPos (b2.1, b2.1) TWO_3
          set cmI := centerW26Val smI umI vmI
          set amI := arcUnitVal arcId (b3.1, b3.1)
          set rhomI := (polarPHiVal cmI.1 cmI.2 amI.1 amI.2.1).1
          set PmI := evalP2ValPre smI umI vmI amI.1 amI.2.1 rhomI Az Bz Cz Ez Fz NzIv
          have hsm := inIv_mulPos hm0_pt ONE_3_sound (by decide)
          have hum := inIv_mulPos hm1_pt TWO_3_sound (by decide)
          have hvm := inIv_mulPos hm2_pt TWO_3_sound (by decide)
          have hcm := centerW26Val_sound hsm hum hvm
          have ham := arcUnitVal_sound arcId hm3_pt
          have hpm := polarPHiVal_sound hcm.1 hcm.2 ham.1 ham.2.1
          have hPm := evalP2ValPre_sound hsm hum hvm ham.1 ham.2.1 hpm.1 hAz_val hBz_val hCz_val hEz_val hFz_val hNz_val
          have hφ0 : φ 0 ≤ (PmI.2 : ℝ) / (ONE : ℝ) := by
            simpa [φ, γ0, γ1, γ2, γ3, PmI, NzIv, smI, umI, vmI, cmI, amI, rhomI] using hPm.2
          have hAzR : (Az : ℝ) = ((az * az - bz * bz : ℤ) : ℝ) := by exact_mod_cast hAz_val
          have hBzR : (Bz : ℝ) = ((az * gz - bz * dz : ℤ) : ℝ) := by exact_mod_cast hBz_val
          have hCzR : (Cz : ℝ) = ((gz * gz - dz * dz : ℤ) : ℝ) := by exact_mod_cast hCz_val
          have hNzR : (NzNat : ℝ) = ((az * az + bz * bz + 3 * (gz * gz + dz * dz) : ℤ) : ℝ) := by exact_mod_cast hNz_val
          let φ' : ℝ → ℝ := fun t =>
            let st := γ0 t * (1 / 3); let ut := γ1 t * (2 / 3); let vt := γ2 t * (2 / 3)
            let ct := centerW26Real st ut vt; let et := arcUnitReal arcId (γ3 t)
            let ρt := polarPHiReal ct.1 ct.2 et.1 et.2
            let qqt := ut ^ 2 + vt ^ 2
            let A0t := (2 / 5 : ℝ) - qqt * (1 / 3) - st ^ 2 * (1 / 5)
            let B0t := (25 / 24 : ℝ) - qqt * (3 / 2) - st ^ 2 * (1 / 4)
            let dcx_ds := ((2 / 5 : ℝ) - qqt * (1 / 3) - st ^ 2 * (3 / 5)) * ut
            let dcx_du := st * (A0t - ut ^ 2 * (2 / 3))
            let dcx_dv := -(st * (ut * vt) * (2 / 3))
            let dcy_ds := -(((25 / 24 : ℝ) - qqt * (3 / 2) - st ^ 2 * (3 / 4)) * vt)
            let dcy_du := (3 : ℤ) * (st * (ut * vt))
            let dcy_dv := -(st * (B0t - (3 : ℤ) * vt ^ 2))
            let ht := ct.1 * et.1 + ct.2 * et.2; let tpt := ct.1 * et.2 - ct.2 * et.1
            let kapt := -(tpt * (1 / RConst) * (1 + tpt ^ 2 * (1 / (2 * RConst ^ 2))))
            let dp_dcx := et.1 + kapt * et.2; let dp_dcy := et.2 - kapt * et.1
            let dp_ds := dp_dcx * dcx_ds + dp_dcy * dcy_ds
            let dp_du := dp_dcx * dcx_du + dp_dcy * dcy_du
            let dp_dv := dp_dcx * dcx_dv + dp_dcy * dcy_dv
            let f_t := 2 * (1 + γ3 t ^ 2)⁻¹
            let dp_dt := (-tpt + kapt * ht) * f_t
            let c2 := et.1 ^ 2 - et.2 ^ 2; let s2 := 2 * et.1 * et.2
            let c3 := c2 * et.1 - s2 * et.2; let s3 := c2 * et.2 + s2 * et.1
            let dr := ut * c3 - vt * s3; let di := ut * s3 + vt * c3
            let scTerm := (Bz : ℝ) * c2 - (Ez : ℝ) * s2
            let V := (NzNat : ℝ) + 3 * qConst * (Bz : ℝ) + 3 * tConst ^ 2 * st * scTerm -
              (9 / 2 : ℝ) * tConst ^ 3 * ((Cz : ℝ) * dr - (Fz : ℝ) * di)
            let H := tConst + (qConst / tConst) * ρt ^ 2; let Hp := 2 * (qConst / tConst) * ρt
            let dP_drho := 24 * ρt ^ 2 * V - (Az : ℝ) * (8 * (ρt * H) + 4 * (ρt ^ 2 * Hp)) -
              (Bz : ℝ) * (6 * H ^ 2 + 12 * (ρt * H * Hp)) - 9 * (Cz : ℝ) * (H ^ 2 * Hp)
            let dP_ds := 8 * ρt ^ 3 * (scTerm * (3 * tConst ^ 2)) + dP_drho * dp_ds
            let dP_du := 8 * ρt ^ 3 * (-(((Cz : ℝ) * c3 - (Fz : ℝ) * s3) * ((9 / 2) * tConst ^ 3))) + dP_drho * dp_du
            let dP_dv := 8 * ρt ^ 3 * ((((Cz : ℝ) * s3 + (Fz : ℝ) * c3) * ((9 / 2) * tConst ^ 3))) + dP_drho * dp_dv
            let dV_dt := (-(st * (2 * (Bz : ℝ) * s2 + 2 * (Ez : ℝ) * c2)) * (3 * tConst ^ 2) +
              (3 * (Cz : ℝ) * di + 3 * (Fz : ℝ) * dr) * ((9 / 2) * tConst ^ 3)) * f_t
            let dP_dt := 8 * ρt ^ 3 * dV_dt + dP_drho * dp_dt
            (dP_ds * (1 / 3)) * (x0 - m0) + (dP_du * (2 / 3)) * (x1 - m1) +
              (dP_dv * (2 / 3)) * (x2 - m2) + dP_dt * (τ - m3)
          have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
            intro t _
            have hd0_t := (hasDerivAt_seg m0 x0 t).mul_const (1 / 3 : ℝ)
            have hd1_t := (hasDerivAt_seg m1 x1 t).mul_const (2 / 3 : ℝ)
            have hd2_t := (hasDerivAt_seg m2 x2 t).mul_const (2 / 3 : ℝ)
            have hd3_t := hasDerivAt_seg m3 τ t
            have hc_t := hasDerivAt_centerW26_chain hd0_t hd1_t hd2_t
            have ha_t := hasDerivAt_arcUnitReal arcId (γ3 t)
            have hex_t : HasDerivAt (fun ξ => (arcUnitReal arcId (γ3 ξ)).1)
                (-(arcUnitReal arcId (γ3 t)).2 * (2 * (1 + γ3 t ^ 2)⁻¹ * (τ - m3))) t := by
              have h : HasDerivAt (fun ξ => (arcUnitReal arcId (γ3 ξ)).1)
                  ((-(arcUnitReal arcId (γ3 t)).2 * (2 * (1 + γ3 t ^ 2)⁻¹)) * (τ - m3)) t := ha_t.1.comp t hd3_t
              convert h using 1; ring
            have hey_t : HasDerivAt (fun ξ => (arcUnitReal arcId (γ3 ξ)).2)
                ((arcUnitReal arcId (γ3 t)).1 * (2 * (1 + γ3 t ^ 2)⁻¹ * (τ - m3))) t := by
              have h : HasDerivAt (fun ξ => (arcUnitReal arcId (γ3 ξ)).2)
                  (((arcUnitReal arcId (γ3 t)).1 * (2 * (1 + γ3 t ^ 2)⁻¹)) * (τ - m3)) t := ha_t.2.comp t hd3_t
              convert h using 1; ring
            have hp_t := hasDerivAt_polarPHi_chain (ex := fun ξ => (arcUnitReal arcId (γ3 ξ)).1)
                (ey := fun ξ => (arcUnitReal arcId (γ3 ξ)).2) hc_t.1 hc_t.2 hex_t hey_t
            have hP_t := hasDerivAt_evalP2_chain (ex := fun ξ => (arcUnitReal arcId (γ3 ξ)).1)
                (ey := fun ξ => (arcUnitReal arcId (γ3 ξ)).2) hd0_t hd1_t hd2_t hex_t hey_t hp_t az bz gz dz
            convert hP_t using 1
            dsimp only [φ']
            rw [hAzR, hBzR, hCzR, hNzR, hEz_val, hFz_val]
            exact deriv_chain_combine_4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          have hbnd : ∀ t ∈ Icc (0 : ℝ) 1, φ' t ≤ (E_nat : ℝ) / (ONE : ℝ) := by
            intro t ht
            have hγ0 := inIv_seg hx0 hm0_in ht; have hγ1 := inIv_seg hx1 hm1_in ht
            have hγ2 := inIv_seg hx2 hm2_in ht; have hγ3 := inIv_seg hτ hm3_in ht
            let st := γ0 t * (1 / 3); let ut := γ1 t * (2 / 3); let vt := γ2 t * (2 / 3)
            let ct := centerW26Real st ut vt; let et := arcUnitReal arcId (γ3 t)
            let ρt := polarPHiReal ct.1 ct.2 et.1 et.2
            let c2 := et.1 ^ 2 - et.2 ^ 2; let s2 := 2 * et.1 * et.2
            let c3 := c2 * et.1 - s2 * et.2; let s3 := c2 * et.2 + s2 * et.1
            let dr := ut * c3 - vt * s3; let di := ut * s3 + vt * c3
            let scTerm := (Bz : ℝ) * c2 - (Ez : ℝ) * s2
            let V := (NzNat : ℝ) + 3 * qConst * (Bz : ℝ) + 3 * tConst ^ 2 * st * scTerm -
              (9 / 2 : ℝ) * tConst ^ 3 * ((Cz : ℝ) * dr - (Fz : ℝ) * di)
            let H := tConst + (qConst / tConst) * ρt ^ 2; let Hp := 2 * (qConst / tConst) * ρt
            let dP_drho := 24 * ρt ^ 2 * V - (Az : ℝ) * (8 * (ρt * H) + 4 * (ρt ^ 2 * Hp)) -
              (Bz : ℝ) * (6 * H ^ 2 + 12 * (ρt * H * Hp)) - 9 * (Cz : ℝ) * (H ^ 2 * Hp)
            let dV_dt := (-(st * (2 * (Bz : ℝ) * s2 + 2 * (Ez : ℝ) * c2)) * (3 * tConst ^ 2) +
              (3 * (Cz : ℝ) * di + 3 * (Fz : ℝ) * dr) * ((9 / 2) * tConst ^ 3)) * (2 * (1 + γ3 t ^ 2)⁻¹)
            have hs_t : inIv st sI := inIv_mulPos hγ0 ONE_3_sound (by decide)
            have hu_t : inIv ut uI := inIv_mulPos hγ1 TWO_3_sound (by decide)
            have hv_t : inIv vt vI := inIv_mulPos hγ2 TWO_3_sound (by decide)
            have hcg_t := centerW26Grad_sound hs_t hu_t hv_t
            have ha_t := arcUnitVal_sound arcId hγ3
            have hp_t := polarPHiVal_sound hcg_t.1 hcg_t.2.1 ha_t.1 ha_t.2.1
            have hp1_t : inIv ρt pI.1 := hp_t.1
            have hf2_nn : 0 ≤ f2I.1 := by
              dsimp only [f2I, ivScaleNat]; rw [intMulNat_eq]; exact mul_nonneg ha_t.2.2.2 (by decide)
            have hf2_t : inIv (2 * (1 + γ3 t ^ 2)⁻¹) f2I := by simpa [f2I] using inIv_scaleNat ha_t.2.2.1 2
            have hkap_t : inIv _ kapI :=
              inIv_neg (inIv_mul (inIv_mulPos hp_t.2.2.1 C1_R_sound (by decide))
                (inIv_add inIv_one (inIv_mulPos hp_t.2.2.2 C1_2R2_sound (by decide))))
            have hdp_dcx := inIv_add ha_t.1 (inIv_mul hkap_t ha_t.2.1)
            have hdp_dcy := inIv_sub ha_t.2.1 (inIv_mul hkap_t ha_t.1)
            have hdp_ds := inIv_add (inIv_mul hdp_dcx hcg_t.2.2.1) (inIv_mul hdp_dcy hcg_t.2.2.2.2.2.1)
            have hdp_du := inIv_add (inIv_mul hdp_dcx hcg_t.2.2.2.1) (inIv_mul hdp_dcy hcg_t.2.2.2.2.2.2.1)
            have hdp_dv := inIv_add (inIv_mul hdp_dcx hcg_t.2.2.2.2.1) (inIv_mul hdp_dcy hcg_t.2.2.2.2.2.2.2)
            have hdp_dt := inIv_mulPos (inIv_add (inIv_neg hp_t.2.2.1) (inIv_mul hkap_t hp_t.2.1)) hf2_t hf2_nn
            have hc2_t : inIv c2 c2I := inIv_sub (inIv_sq ha_t.1) (inIv_sq ha_t.2.1)
            have hs2_t : inIv s2 s2I := by
              have := inIv_scaleNat (inIv_mul ha_t.1 ha_t.2.1) 2; push_cast at this; simpa [s2, et, mul_assoc] using this
            have hc3_t : inIv c3 c3I := inIv_sub (inIv_mul hc2_t ha_t.1) (inIv_mul hs2_t ha_t.2.1)
            have hs3_t : inIv s3 s3I := inIv_add (inIv_mul hc2_t ha_t.2.1) (inIv_mul hs2_t ha_t.1)
            have hdr_t : inIv dr drI := inIv_sub (inIv_mul hu_t hc3_t) (inIv_mul hv_t hs3_t)
            have hdi_t : inIv di diI := inIv_add (inIv_mul hu_t hs3_t) (inIv_mul hv_t hc3_t)
            have hsc_t : inIv scTerm scTermI := inIv_sub (inIv_scaleNat hc2_t Bz) (inIv_scaleInt hs2_t Ez)
            have hV0_t : inIv ((NzNat : ℝ) + 3 * qConst * (Bz : ℝ)) V0I := by
              have h := inIv_add (inIv_nat_mul_one NzNat) (inIv_scaleNat qConst_in_Q_IV (Nat.mul 3 Bz))
              simp only [Nat.mul_def, Nat.cast_mul, Nat.cast_ofNat] at h; convert h using 1; ring
            have hV_t : inIv V VI := by
              have h := inIv_sub (inIv_add hV0_t (inIv_mulPos (inIv_mul hs_t hsc_t) C3T2_sound (by decide)))
                (inIv_mulPos (inIv_sub (inIv_scaleNat hdr_t Cz) (inIv_scaleInt hdi_t Fz)) C9_2T3_sound (by decide))
              convert h using 1; dsimp only [V]; ring
            have hr2_t : inIv (ρt ^ 2) r2I := inIv_sq hp1_t
            have hr3_t : inIv (ρt ^ 3) r3I := by have := inIv_mul hr2_t hp1_t; convert this using 1; ring
            have hH_t : inIv H HI := by
              have := inIv_add tConst_in_T_IV (inIv_mulPos hr2_t qtConst_in_QT_IV (by decide))
              convert this using 1; dsimp only [H]; ring
            have hH2_t : inIv (H ^ 2) H2I := inIv_sq hH_t
            have hHp_t : inIv Hp HpI := by
              have := inIv_mulPos hp1_t C2QT_sound (by decide); convert this using 1; dsimp only [Hp]; ring
            have hr8_t : inIv (8 * ρt ^ 3) r8I := by simpa using inIv_scaleNat hr3_t 8
            have hrH_t : inIv (ρt * H) rHI := inIv_mul hp1_t hH_t
            have hdP_drho : inIv dP_drho dP_drhoI := by
              have h1 := inIv_scaleNat (inIv_mul hr2_t hV_t) 24
              have h2 := inIv_scaleNat (inIv_add (inIv_scaleNat hrH_t 8) (inIv_scaleNat (inIv_mul hr2_t hHp_t) 4)) Az
              have h3 := inIv_scaleNat (inIv_add (inIv_scaleNat hH2_t 6) (inIv_scaleNat (inIv_mul hrH_t hHp_t) 12)) Bz
              have h4 := inIv_scaleNat (inIv_mul hH2_t hHp_t) (Nat.mul 9 Cz)
              have h := inIv_sub (inIv_sub (inIv_sub h1 h2) h3) h4
              simp only [Nat.mul_def, Nat.cast_mul, Nat.cast_ofNat] at h
              convert h using 1; dsimp only [dP_drho]; ring
            have hdP_ds := inIv_add (inIv_mul hr8_t (inIv_mulPos hsc_t C3T2_sound (by decide))) (inIv_mul hdP_drho hdp_ds)
            have hdP_du := inIv_add (inIv_mul hr8_t (inIv_neg (inIv_mulPos (inIv_sub (inIv_scaleNat hc3_t Cz)
              (inIv_scaleInt hs3_t Fz)) C9_2T3_sound (by decide)))) (inIv_mul hdP_drho hdp_du)
            have hdP_dv := inIv_add (inIv_mul hr8_t (inIv_mulPos (inIv_add (inIv_scaleNat hs3_t Cz)
              (inIv_scaleInt hc3_t Fz)) C9_2T3_sound (by decide))) (inIv_mul hdP_drho hdp_dv)
            have hdV_dt : inIv dV_dt dV_dtI := by
              have h1 := inIv_mulPos (inIv_mul hs_t (inIv_neg (inIv_add (inIv_scaleNat hs2_t (Nat.mul 2 Bz))
                (inIv_scaleInt hc2_t (intMulNat Ez 2))))) C3T2_sound (by decide)
              have h2 := inIv_mulPos (inIv_add (inIv_scaleNat hdi_t (Nat.mul 3 Cz)) (inIv_scaleInt hdr_t (intMulNat Fz 3)))
                C9_2T3_sound (by decide)
              have h := inIv_mulPos (inIv_add h1 h2) hf2_t hf2_nn
              convert h using 1
              simp only [intMulNat_eq, Nat.mul_def, Nat.cast_mul, Nat.cast_ofNat, Int.cast_mul, Int.cast_ofNat]
              dsimp only [dV_dt]; ring
            have hdP_dt := inIv_add (inIv_mul hr8_t hdV_dt) (inIv_mul hdP_drho hdp_dt)
            have hg0 := inIv_mulPos hdP_ds ONE_3_sound (by decide)
            have hg1 := inIv_mulPos hdP_du TWO_3_sound (by decide)
            have hg2 := inIv_mulPos hdP_dv TWO_3_sound (by decide)
            have he0 := hbm0 _ hg0
            have he1 := hbm1 _ hg1
            have he2 := hbm2 _ hg2
            have he3 := hbm3 _ hdP_dt
            have hsum : (E_nat : ℝ) / (ONE : ℝ) = (b0.2 : ℝ) / (ONE : ℝ) +
                (b1.2 : ℝ) / (ONE : ℝ) + (b2.2 : ℝ) / (ONE : ℝ) + (b3.2 : ℝ) / (ONE : ℝ) := by
              simp only [E_nat, Nat.add_eq, Nat.cast_add]; ring
            rw [hsum]
            exact add_le_add (add_le_add (add_le_add he0 he1) he2) he3
          have hmvt := mvt_upper_bound hderiv hbnd
          have hφ1 : φ 1 = evalP2Real (x0 * (1 / 3)) (x1 * (2 / 3)) (x2 * (2 / 3))
              (arcUnitReal arcId τ).1 (arcUnitReal arcId τ).2
              (polarPHiReal (centerW26Real (x0 * (1 / 3)) (x1 * (2 / 3)) (x2 * (2 / 3))).1
                (centerW26Real (x0 * (1 / 3)) (x1 * (2 / 3)) (x2 * (2 / 3))).2
                (arcUnitReal arcId τ).1 (arcUnitReal arcId τ).2) az bz gz dz := by
            simp [φ, γ0, γ1, γ2, γ3]
          have hok_lt : PmI.2 + (E_nat : ℤ) < 0 := by
            simpa only [intBlt_eq, intAdd_eq, Int.ofNat_eq_natCast, decide_eq_true_eq] using hok
          have hsum_neg : (PmI.2 : ℝ) / (ONE : ℝ) + (E_nat : ℝ) / (ONE : ℝ) < 0 := by
            rw [← add_div]
            exact div_neg_of_neg_of_pos (by exact_mod_cast hok_lt) hO
          exact lt_of_le_of_lt (hφ1 ▸ hmvt.trans (add_le_add hφ0 le_rfl)) hsum_neg
        · rw [hguard] at hok; dsimp only at hok; exact absurd hok (by decide)
      · rw [hAz_eq, hBz_eq, hCz_eq] at hok; dsimp only at hok; exact absurd hok (by decide)
    · rw [hAz_eq, hBz_eq] at hok; dsimp only at hok; exact absurd hok (by decide)
  · rw [hAz_eq] at hok; dsimp only at hok; exact absurd hok (by decide)

private theorem checkCornerRay5D_slide_sound {arcId : Nat} {u0I u1I u2I dI τI : Iv} {az bz gz dz : ℤ}
    {fixedRhoI : Iv}
    (hok : checkCornerRay5D arcId u0I u1I u2I dI τI az bz gz dz false fixedRhoI = true)
    {u0 u1 u2 d τ : ℝ}
    (hu0 : inIv u0 u0I) (hu1 : inIv u1 u1I) (hu2 : inIv u2 u2I) (hd : inIv d dI) (hτ : inIv τ τI) :
    let s := (255 / 768 : ℝ) + u0 * (1 / 768)
    let u := u1 * (1 / 24)
    let v := u2 * (1 / 24)
    let c := centerW26Real s u v
    let e := arcUnitReal arcId τ
    let ρ := polarPHiReal (c.1 + d) c.2 e.1 e.2
    0 ≤ az * az - bz * bz ∧ 0 ≤ az * gz - bz * dz ∧ 0 ≤ gz * gz - dz * dz ∧
    0 < ρ ∧ ρ < MConst ∧ evalP2Real s u v e.1 e.2 ρ az bz gz dz < 0 := by
  have hO := ONE_pos_real
  unfold checkCornerRay5D at hok
  dsimp -zeta -zetaHave only at hok
  rcases hAz_eq : intSub (intMul az az) (intMul bz bz) with Az | Az
  · rcases hBz_eq : intSub (intMul az gz) (intMul bz dz) with Bz | Bz
    · rcases hCz_eq : intSub (intMul gz gz) (intMul dz dz) with Cz | Cz
      · rw [hAz_eq, hBz_eq, hCz_eq] at hok
        dsimp only at hok
        have hAz_val : (Az : ℤ) = az * az - bz * bz := by simpa [intSub_eq, intMul_eq] using hAz_eq.symm
        have hBz_val : (Bz : ℤ) = az * gz - bz * dz := by simpa [intSub_eq, intMul_eq] using hBz_eq.symm
        have hCz_val : (Cz : ℤ) = gz * gz - dz * dz := by simpa [intSub_eq, intMul_eq] using hCz_eq.symm
        have hAz : 0 ≤ az * az - bz * bz := hAz_val ▸ Int.natCast_nonneg Az
        have hBz : 0 ≤ az * gz - bz * dz := hBz_val ▸ Int.natCast_nonneg Bz
        have hCz : 0 ≤ gz * gz - dz * dz := hCz_val ▸ Int.natCast_nonneg Cz
        set Ez : ℤ := intAdd (intMul az dz) (intMul bz gz)
        set Fz : ℤ := intMulNat (intMul gz dz) 2
        set NzNat : ℕ := Nat.add (Nat.add (intSqNat az) (intSqNat bz))
          (Nat.mul 3 (Nat.add (intSqNat gz) (intSqNat dz)))
        have hEz_val : Ez = az * dz + bz * gz := by simp [Ez]
        have hFz_val : Fz = 2 * gz * dz := by simp [Fz]; ring
        have hNz_val : (NzNat : ℤ) = az * az + bz * bz + 3 * (gz * gz + dz * dz) := by
          simp only [NzNat, Nat.add_eq, Nat.mul_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, intSqNat_eq]
        set sI := ivAdd S_LO (ivMulPos u0I S_W); set uI := ivMulPos u1I U_W; set vI := ivMulPos u2I V_W
        set cgI := centerW26Grad sI uI vI; set cxdI := ivAdd cgI.1 dI
        set aI := arcUnitVal arcId τI
        set pTup := polarPHiVal cxdI cgI.2.1 aI.1 aI.2.1
        simp only [Bool.not_false, Bool.true_and] at hok
        cases hguard : (intBlt R2_IV.1 pTup.2.2.2.2 || intBle pTup.1.1 0 || intBle M_IV.1 pTup.1.2)
        · rw [hguard] at hok
          dsimp only at hok
          simp only [intBlt_eq, intBle_eq, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, not_le] at hguard
          have hs := inIv_add S_LO_sound (inIv_mulPos hu0 S_W_sound (by decide))
          have hu := inIv_mulPos hu1 U_W_sound (by decide)
          have hv := inIv_mulPos hu2 V_W_sound (by decide)
          have hcg := centerW26Grad_sound hs hu hv
          have ha := arcUnitVal_sound arcId hτ
          have hp := polarPHiVal_sound (inIv_add hcg.1 hd) hcg.2.1 ha.1 ha.2.1
          set sR : ℝ := (255 / 768 : ℝ) + u0 * (1 / 768)
          set uR : ℝ := u1 * (1 / 24); set vR : ℝ := u2 * (1 / 24)
          set cR := centerW26Real sR uR vR; set eR := arcUnitReal arcId τ
          set ρR : ℝ := polarPHiReal (cR.1 + d) cR.2 eR.1 eR.2
          have hρ0 : 0 < ρR := by
            have hpos : (0 : ℝ) < (pTup.1.1 : ℝ) / (ONE : ℝ) := div_pos (Int.cast_pos.mpr hguard.1.2) hO
            exact lt_of_lt_of_le hpos hp.1.1
          have hρM : ρR < MConst := by
            have hlt : (pTup.1.2 : ℝ) / (ONE : ℝ) < (M_IV.1 : ℝ) / (ONE : ℝ) :=
              (div_lt_div_iff_of_pos_right hO).mpr (Int.cast_lt.mpr hguard.2)
            exact lt_of_le_of_lt hp.1.2 (lt_of_lt_of_le hlt MConst_in_M_IV.1)
          refine ⟨hAz, hBz, hCz, hρ0, hρM, ?_⟩
          set c2I := ivSub (ivSq aI.1) (ivSq aI.2.1); set s2I := ivScaleNat (ivMul aI.1 aI.2.1) 2
          set c3I := ivSub (ivMul c2I aI.1) (ivMul s2I aI.2.1); set s3I := ivAdd (ivMul c2I aI.2.1) (ivMul s2I aI.1)
          set drI := ivSub (ivMul uI c3I) (ivMul vI s3I); set diI := ivAdd (ivMul uI s3I) (ivMul vI c3I)
          set NzIv : Iv := (Int.ofNat (Nat.mul NzNat ONE_NAT), Int.ofNat (Nat.mul NzNat ONE_NAT))
          set V0I := ivAdd NzIv (ivScaleNat Q_IV (Nat.mul 3 Bz))
          set scTermI := ivSub (ivScaleNat c2I Bz) (ivScaleInt s2I Ez)
          set VI := ivSub (ivAdd V0I (ivMulPos (ivMul sI scTermI) C3T2))
            (ivMulPos (ivSub (ivScaleNat drI Cz) (ivScaleInt diI Fz)) C9_2T3)
          set r2I := ivSq pTup.1; set r3I := ivMul r2I pTup.1
          set HI := ivAdd T_IV (ivMulPos r2I QT_IV); set H2I := ivSq HI
          set r8I := ivScaleNat r3I 8; set f2I := ivScaleNat aI.2.2 2
          set kapI := ivNeg (ivMul (ivMulPos pTup.2.2.1 C1_R) (ivAdd ONE_IV (ivMulPos pTup.2.2.2 C1_2R2)))
          set dp_dcxI := ivAdd aI.1 (ivMul kapI aI.2.1); set dp_dcyI := ivSub aI.2.1 (ivMul kapI aI.1)
          set dp_dsI := ivAdd (ivMul dp_dcxI cgI.2.2.1.1) (ivMul dp_dcyI cgI.2.2.2.1)
          set dp_duI := ivAdd (ivMul dp_dcxI cgI.2.2.1.2.1) (ivMul dp_dcyI cgI.2.2.2.2.1)
          set dp_dvI := ivAdd (ivMul dp_dcxI cgI.2.2.1.2.2) (ivMul dp_dcyI cgI.2.2.2.2.2)
          set dp_dtI := ivMulPos (ivAdd (ivNeg pTup.2.2.1) (ivMul kapI pTup.2.1)) f2I
          set HpI := ivMulPos pTup.1 C2QT; set rHI := ivMul pTup.1 HI
          set dP_drhoI := ivSub (ivSub (ivSub (ivScaleNat (ivMul r2I VI) 24)
            (ivScaleNat (ivAdd (ivScaleNat rHI 8) (ivScaleNat (ivMul r2I HpI) 4)) Az))
            (ivScaleNat (ivAdd (ivScaleNat H2I 6) (ivScaleNat (ivMul rHI HpI) 12)) Bz))
            (ivScaleNat (ivMul H2I HpI) (Nat.mul 9 Cz))
          set dPsI := ivAdd (ivMul r8I (ivMulPos scTermI C3T2)) (ivMul dP_drhoI dp_dsI)
          set dPuI := ivAdd (ivMul r8I (ivNeg (ivMulPos (ivSub (ivScaleNat c3I Cz) (ivScaleInt s3I Fz)) C9_2T3)))
            (ivMul dP_drhoI dp_duI)
          set dPvI := ivAdd (ivMul r8I (ivMulPos (ivAdd (ivScaleNat s3I Cz) (ivScaleInt c3I Fz)) C9_2T3))
            (ivMul dP_drhoI dp_dvI)
          set dPdI := ivMul dP_drhoI dp_dcxI
          set dVtI := ivMulPos
            (ivAdd
              (ivMulPos (ivMul sI (ivNeg (ivAdd (ivScaleNat s2I (Nat.mul 2 Bz)) (ivScaleInt c2I (intMulNat Ez 2))))) C3T2)
              (ivMulPos (ivAdd (ivScaleNat diI (Nat.mul 3 Cz)) (ivScaleInt drI (intMulNat Fz 3))) C9_2T3))
            f2I
          set dPtI := ivAdd (ivMul r8I dVtI) (ivMul dP_drhoI dp_dtI)
          set g0I := ivMulPos dPsI S_W; set g1I := ivMulPos dPuI U_W; set g2I := ivMulPos dPvI V_W
          obtain ⟨hm0_pt, hm0_in, hbm0⟩ := baumannMax_sound (G := g0I) hu0
          obtain ⟨hm1_pt, hm1_in, hbm1⟩ := baumannMax_sound (G := g1I) hu1
          obtain ⟨hm2_pt, hm2_in, hbm2⟩ := baumannMax_sound (G := g2I) hu2
          obtain ⟨hmd_pt, hmd_in, hbmd⟩ := baumannMax_sound (G := dPdI) hd
          obtain ⟨hmt_pt, hmt_in, hbmt⟩ := baumannMax_sound (G := dPtI) hτ
          set b0 := baumannMax u0I g0I
          set b1 := baumannMax u1I g1I
          set b2 := baumannMax u2I g2I
          set bd := baumannMax dI dPdI
          set bt := baumannMax τI dPtI
          set m0 : ℝ := (b0.1 : ℝ) / (ONE : ℝ)
          set m1 : ℝ := (b1.1 : ℝ) / (ONE : ℝ)
          set m2 : ℝ := (b2.1 : ℝ) / (ONE : ℝ)
          set md : ℝ := (bd.1 : ℝ) / (ONE : ℝ)
          set mt : ℝ := (bt.1 : ℝ) / (ONE : ℝ)
          set E_nat : ℕ := Nat.add (Nat.add (Nat.add b0.2 b1.2) (Nat.add b2.2 bd.2)) bt.2
          let γ0 : ℝ → ℝ := fun t => m0 + t * (u0 - m0)
          let γ1 : ℝ → ℝ := fun t => m1 + t * (u1 - m1)
          let γ2 : ℝ → ℝ := fun t => m2 + t * (u2 - m2)
          let γd : ℝ → ℝ := fun t => md + t * (d - md)
          let γt : ℝ → ℝ := fun t => mt + t * (τ - mt)
          let φ : ℝ → ℝ := fun t =>
            let s := (255 / 768 : ℝ) + γ0 t * (1 / 768); let u := γ1 t * (1 / 24); let v := γ2 t * (1 / 24)
            let c := centerW26Real s u v; let e := arcUnitReal arcId (γt t)
            evalP2Real s u v e.1 e.2 (polarPHiReal (c.1 + γd t) c.2 e.1 e.2) az bz gz dz
          set smI := ivAdd S_LO (ivMulPos (b0.1, b0.1) S_W)
          set umI := ivMulPos (b1.1, b1.1) U_W
          set vmI := ivMulPos (b2.1, b2.1) V_W
          set cmI := centerW26Val smI umI vmI
          set amI := arcUnitVal arcId (bt.1, bt.1)
          set rhomI := (polarPHiVal (ivAdd cmI.1 (bd.1, bd.1)) cmI.2 amI.1 amI.2.1).1
          set PmI := evalP2ValPre smI umI vmI amI.1 amI.2.1 rhomI Az Bz Cz Ez Fz NzIv
          have hsm := inIv_add S_LO_sound (inIv_mulPos hm0_pt S_W_sound (by decide))
          have hum := inIv_mulPos hm1_pt U_W_sound (by decide)
          have hvm := inIv_mulPos hm2_pt V_W_sound (by decide)
          have hcm := centerW26Val_sound hsm hum hvm
          have ham := arcUnitVal_sound arcId hmt_pt
          have hpm := polarPHiVal_sound (inIv_add hcm.1 hmd_pt) hcm.2 ham.1 ham.2.1
          have hPm := evalP2ValPre_sound hsm hum hvm ham.1 ham.2.1 hpm.1 hAz_val hBz_val hCz_val hEz_val hFz_val hNz_val
          have hφ0 : φ 0 ≤ (PmI.2 : ℝ) / (ONE : ℝ) := by
            simpa [φ, γ0, γ1, γ2, γd, γt, PmI, NzIv, smI, umI, vmI, cmI, amI, rhomI] using hPm.2
          have hAzR : (Az : ℝ) = ((az * az - bz * bz : ℤ) : ℝ) := by exact_mod_cast hAz_val
          have hBzR : (Bz : ℝ) = ((az * gz - bz * dz : ℤ) : ℝ) := by exact_mod_cast hBz_val
          have hCzR : (Cz : ℝ) = ((gz * gz - dz * dz : ℤ) : ℝ) := by exact_mod_cast hCz_val
          have hNzR : (NzNat : ℝ) = ((az * az + bz * bz + 3 * (gz * gz + dz * dz) : ℤ) : ℝ) := by exact_mod_cast hNz_val
          let φ' : ℝ → ℝ := fun t =>
            let st := (255 / 768 : ℝ) + γ0 t * (1 / 768); let ut := γ1 t * (1 / 24); let vt := γ2 t * (1 / 24)
            let ct := centerW26Real st ut vt; let cxdt := ct.1 + γd t; let et := arcUnitReal arcId (γt t)
            let ρt := polarPHiReal cxdt ct.2 et.1 et.2
            let qqt := ut ^ 2 + vt ^ 2
            let A0t := (2 / 5 : ℝ) - qqt * (1 / 3) - st ^ 2 * (1 / 5)
            let B0t := (25 / 24 : ℝ) - qqt * (3 / 2) - st ^ 2 * (1 / 4)
            let dcx_ds := ((2 / 5 : ℝ) - qqt * (1 / 3) - st ^ 2 * (3 / 5)) * ut
            let dcx_du := st * (A0t - ut ^ 2 * (2 / 3))
            let dcx_dv := -(st * (ut * vt) * (2 / 3))
            let dcy_ds := -(((25 / 24 : ℝ) - qqt * (3 / 2) - st ^ 2 * (3 / 4)) * vt)
            let dcy_du := (3 : ℤ) * (st * (ut * vt))
            let dcy_dv := -(st * (B0t - (3 : ℤ) * vt ^ 2))
            let ht := cxdt * et.1 + ct.2 * et.2; let tpt := cxdt * et.2 - ct.2 * et.1
            let kapt := -(tpt * (1 / RConst) * (1 + tpt ^ 2 * (1 / (2 * RConst ^ 2))))
            let dp_dcx := et.1 + kapt * et.2; let dp_dcy := et.2 - kapt * et.1
            let dp_ds := dp_dcx * dcx_ds + dp_dcy * dcy_ds
            let dp_du := dp_dcx * dcx_du + dp_dcy * dcy_du
            let dp_dv := dp_dcx * dcx_dv + dp_dcy * dcy_dv
            let f_t := 2 * (1 + γt t ^ 2)⁻¹
            let dp_dt := (-tpt + kapt * ht) * f_t
            let c2 := et.1 ^ 2 - et.2 ^ 2; let s2 := 2 * et.1 * et.2
            let c3 := c2 * et.1 - s2 * et.2; let s3 := c2 * et.2 + s2 * et.1
            let dr := ut * c3 - vt * s3; let di := ut * s3 + vt * c3
            let scTerm := (Bz : ℝ) * c2 - (Ez : ℝ) * s2
            let V := (NzNat : ℝ) + 3 * qConst * (Bz : ℝ) + 3 * tConst ^ 2 * st * scTerm -
              (9 / 2 : ℝ) * tConst ^ 3 * ((Cz : ℝ) * dr - (Fz : ℝ) * di)
            let H := tConst + (qConst / tConst) * ρt ^ 2; let Hp := 2 * (qConst / tConst) * ρt
            let dP_drho := 24 * ρt ^ 2 * V - (Az : ℝ) * (8 * (ρt * H) + 4 * (ρt ^ 2 * Hp)) -
              (Bz : ℝ) * (6 * H ^ 2 + 12 * (ρt * H * Hp)) - 9 * (Cz : ℝ) * (H ^ 2 * Hp)
            let dP_ds := 8 * ρt ^ 3 * (scTerm * (3 * tConst ^ 2)) + dP_drho * dp_ds
            let dP_du := 8 * ρt ^ 3 * (-(((Cz : ℝ) * c3 - (Fz : ℝ) * s3) * ((9 / 2) * tConst ^ 3))) + dP_drho * dp_du
            let dP_dv := 8 * ρt ^ 3 * ((((Cz : ℝ) * s3 + (Fz : ℝ) * c3) * ((9 / 2) * tConst ^ 3))) + dP_drho * dp_dv
            let dP_dd := dP_drho * dp_dcx
            let dV_dt := (-(st * (2 * (Bz : ℝ) * s2 + 2 * (Ez : ℝ) * c2)) * (3 * tConst ^ 2) +
              (3 * (Cz : ℝ) * di + 3 * (Fz : ℝ) * dr) * ((9 / 2) * tConst ^ 3)) * f_t
            let dP_dt := 8 * ρt ^ 3 * dV_dt + dP_drho * dp_dt
            (dP_ds * (1 / 768)) * (u0 - m0) + (dP_du * (1 / 24)) * (u1 - m1) +
              (dP_dv * (1 / 24)) * (u2 - m2) + dP_dd * (d - md) + dP_dt * (τ - mt)
          have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
            intro t _
            have hd0_t : HasDerivAt (fun ξ => (255 / 768 : ℝ) + γ0 ξ * (1 / 768)) ((u0 - m0) * (1 / 768)) t := by
              simpa using (hasDerivAt_const t (255 / 768 : ℝ)).fun_add ((hasDerivAt_seg m0 u0 t).mul_const (1 / 768 : ℝ))
            have hd1_t := (hasDerivAt_seg m1 u1 t).mul_const (1 / 24 : ℝ)
            have hd2_t := (hasDerivAt_seg m2 u2 t).mul_const (1 / 24 : ℝ)
            have hdd_t := hasDerivAt_seg md d t
            have hdt_t := hasDerivAt_seg mt τ t
            have hc_t := hasDerivAt_centerW26_chain hd0_t hd1_t hd2_t
            have ha_t := hasDerivAt_arcUnitReal arcId (γt t)
            have hex_t : HasDerivAt (fun ξ => (arcUnitReal arcId (γt ξ)).1)
                (-(arcUnitReal arcId (γt t)).2 * (2 * (1 + γt t ^ 2)⁻¹ * (τ - mt))) t := by
              have h : HasDerivAt (fun ξ => (arcUnitReal arcId (γt ξ)).1)
                  ((-(arcUnitReal arcId (γt t)).2 * (2 * (1 + γt t ^ 2)⁻¹)) * (τ - mt)) t := ha_t.1.comp t hdt_t
              convert h using 1; ring
            have hey_t : HasDerivAt (fun ξ => (arcUnitReal arcId (γt ξ)).2)
                ((arcUnitReal arcId (γt t)).1 * (2 * (1 + γt t ^ 2)⁻¹ * (τ - mt))) t := by
              have h : HasDerivAt (fun ξ => (arcUnitReal arcId (γt ξ)).2)
                  (((arcUnitReal arcId (γt t)).1 * (2 * (1 + γt t ^ 2)⁻¹)) * (τ - mt)) t := ha_t.2.comp t hdt_t
              convert h using 1; ring
            have hp_t := hasDerivAt_polarPHi_chain (ex := fun ξ => (arcUnitReal arcId (γt ξ)).1)
                (ey := fun ξ => (arcUnitReal arcId (γt ξ)).2) (hc_t.1.fun_add hdd_t) hc_t.2 hex_t hey_t
            have hP_t := hasDerivAt_evalP2_chain (ex := fun ξ => (arcUnitReal arcId (γt ξ)).1)
                (ey := fun ξ => (arcUnitReal arcId (γt ξ)).2) hd0_t hd1_t hd2_t hex_t hey_t hp_t az bz gz dz
            convert hP_t using 1
            dsimp only [φ']
            rw [hAzR, hBzR, hCzR, hNzR, hEz_val, hFz_val]
            exact deriv_chain_combine_5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          have hbnd : ∀ t ∈ Icc (0 : ℝ) 1, φ' t ≤ (E_nat : ℝ) / (ONE : ℝ) := by
            intro t ht
            have hγ0 := inIv_seg hu0 hm0_in ht; have hγ1 := inIv_seg hu1 hm1_in ht
            have hγ2 := inIv_seg hu2 hm2_in ht; have hγd := inIv_seg hd hmd_in ht; have hγt := inIv_seg hτ hmt_in ht
            let st := (255 / 768 : ℝ) + γ0 t * (1 / 768); let ut := γ1 t * (1 / 24); let vt := γ2 t * (1 / 24)
            let ct := centerW26Real st ut vt; let cxdt := ct.1 + γd t; let et := arcUnitReal arcId (γt t)
            let ρt := polarPHiReal cxdt ct.2 et.1 et.2
            let tpt := cxdt * et.2 - ct.2 * et.1
            let kapt := -(tpt * (1 / RConst) * (1 + tpt ^ 2 * (1 / (2 * RConst ^ 2))))
            let c2 := et.1 ^ 2 - et.2 ^ 2; let s2 := 2 * et.1 * et.2
            let c3 := c2 * et.1 - s2 * et.2; let s3 := c2 * et.2 + s2 * et.1
            let dr := ut * c3 - vt * s3; let di := ut * s3 + vt * c3
            let scTerm := (Bz : ℝ) * c2 - (Ez : ℝ) * s2
            let V := (NzNat : ℝ) + 3 * qConst * (Bz : ℝ) + 3 * tConst ^ 2 * st * scTerm -
              (9 / 2 : ℝ) * tConst ^ 3 * ((Cz : ℝ) * dr - (Fz : ℝ) * di)
            let H := tConst + (qConst / tConst) * ρt ^ 2; let Hp := 2 * (qConst / tConst) * ρt
            let dP_drho := 24 * ρt ^ 2 * V - (Az : ℝ) * (8 * (ρt * H) + 4 * (ρt ^ 2 * Hp)) -
              (Bz : ℝ) * (6 * H ^ 2 + 12 * (ρt * H * Hp)) - 9 * (Cz : ℝ) * (H ^ 2 * Hp)
            let dV_dt := (-(st * (2 * (Bz : ℝ) * s2 + 2 * (Ez : ℝ) * c2)) * (3 * tConst ^ 2) +
              (3 * (Cz : ℝ) * di + 3 * (Fz : ℝ) * dr) * ((9 / 2) * tConst ^ 3)) * (2 * (1 + γt t ^ 2)⁻¹)
            have hs_t : inIv st sI := inIv_add S_LO_sound (inIv_mulPos hγ0 S_W_sound (by decide))
            have hu_t : inIv ut uI := inIv_mulPos hγ1 U_W_sound (by decide)
            have hv_t : inIv vt vI := inIv_mulPos hγ2 V_W_sound (by decide)
            have hcg_t := centerW26Grad_sound hs_t hu_t hv_t
            have ha_t := arcUnitVal_sound arcId hγt
            have hp_t := polarPHiVal_sound (inIv_add hcg_t.1 hγd) hcg_t.2.1 ha_t.1 ha_t.2.1
            have hp1_t : inIv ρt pTup.1 := hp_t.1
            have hf2_nn : 0 ≤ f2I.1 := by
              dsimp only [f2I, ivScaleNat]; rw [intMulNat_eq]; exact mul_nonneg ha_t.2.2.2 (by decide)
            have hf2_t : inIv (2 * (1 + γt t ^ 2)⁻¹) f2I := by simpa [f2I] using inIv_scaleNat ha_t.2.2.1 2
            have hkap_t : inIv kapt kapI := inIv_neg (inIv_mul (inIv_mulPos hp_t.2.2.1 C1_R_sound (by decide))
              (inIv_add inIv_one (inIv_mulPos hp_t.2.2.2 C1_2R2_sound (by decide))))
            have hdp_dcx := inIv_add ha_t.1 (inIv_mul hkap_t ha_t.2.1)
            have hdp_dcy := inIv_sub ha_t.2.1 (inIv_mul hkap_t ha_t.1)
            have hdp_ds := inIv_add (inIv_mul hdp_dcx hcg_t.2.2.1) (inIv_mul hdp_dcy hcg_t.2.2.2.2.2.1)
            have hdp_du := inIv_add (inIv_mul hdp_dcx hcg_t.2.2.2.1) (inIv_mul hdp_dcy hcg_t.2.2.2.2.2.2.1)
            have hdp_dv := inIv_add (inIv_mul hdp_dcx hcg_t.2.2.2.2.1) (inIv_mul hdp_dcy hcg_t.2.2.2.2.2.2.2)
            have hdp_dt := inIv_mulPos (inIv_add (inIv_neg hp_t.2.2.1) (inIv_mul hkap_t hp_t.2.1)) hf2_t hf2_nn
            have hc2_t : inIv c2 c2I := inIv_sub (inIv_sq ha_t.1) (inIv_sq ha_t.2.1)
            have hs2_t : inIv s2 s2I := by
              have := inIv_scaleNat (inIv_mul ha_t.1 ha_t.2.1) 2; push_cast at this; simpa [s2, et, mul_assoc] using this
            have hc3_t : inIv c3 c3I := inIv_sub (inIv_mul hc2_t ha_t.1) (inIv_mul hs2_t ha_t.2.1)
            have hs3_t : inIv s3 s3I := inIv_add (inIv_mul hc2_t ha_t.2.1) (inIv_mul hs2_t ha_t.1)
            have hdr_t : inIv dr drI := inIv_sub (inIv_mul hu_t hc3_t) (inIv_mul hv_t hs3_t)
            have hdi_t : inIv di diI := inIv_add (inIv_mul hu_t hs3_t) (inIv_mul hv_t hc3_t)
            have hsc_t : inIv scTerm scTermI := inIv_sub (inIv_scaleNat hc2_t Bz) (inIv_scaleInt hs2_t Ez)
            have hV0_t : inIv ((NzNat : ℝ) + 3 * qConst * (Bz : ℝ)) V0I := by
              have h := inIv_add (inIv_nat_mul_one NzNat) (inIv_scaleNat qConst_in_Q_IV (Nat.mul 3 Bz))
              simp only [Nat.mul_def, Nat.cast_mul, Nat.cast_ofNat] at h; convert h using 1; ring
            have hV_t : inIv V VI := by
              have h := inIv_sub (inIv_add hV0_t (inIv_mulPos (inIv_mul hs_t hsc_t) C3T2_sound (by decide)))
                (inIv_mulPos (inIv_sub (inIv_scaleNat hdr_t Cz) (inIv_scaleInt hdi_t Fz)) C9_2T3_sound (by decide))
              convert h using 1; dsimp only [V]; ring
            have hr2_t : inIv (ρt ^ 2) r2I := inIv_sq hp1_t
            have hr3_t : inIv (ρt ^ 3) r3I := by have := inIv_mul hr2_t hp1_t; convert this using 1; ring
            have hH_t : inIv H HI := by
              have := inIv_add tConst_in_T_IV (inIv_mulPos hr2_t qtConst_in_QT_IV (by decide))
              convert this using 1; dsimp only [H]; ring
            have hH2_t : inIv (H ^ 2) H2I := inIv_sq hH_t
            have hHp_t : inIv Hp HpI := by have := inIv_mulPos hp1_t C2QT_sound (by decide); convert this using 1; dsimp only [Hp]; ring
            have hr8_t : inIv (8 * ρt ^ 3) r8I := by simpa using inIv_scaleNat hr3_t 8
            have hrH_t : inIv (ρt * H) rHI := inIv_mul hp1_t hH_t
            have hdP_drho : inIv dP_drho dP_drhoI := by
              have h1 := inIv_scaleNat (inIv_mul hr2_t hV_t) 24
              have h2 := inIv_scaleNat (inIv_add (inIv_scaleNat hrH_t 8) (inIv_scaleNat (inIv_mul hr2_t hHp_t) 4)) Az
              have h3 := inIv_scaleNat (inIv_add (inIv_scaleNat hH2_t 6) (inIv_scaleNat (inIv_mul hrH_t hHp_t) 12)) Bz
              have h4 := inIv_scaleNat (inIv_mul hH2_t hHp_t) (Nat.mul 9 Cz)
              have h := inIv_sub (inIv_sub (inIv_sub h1 h2) h3) h4
              simp only [Nat.mul_def, Nat.cast_mul, Nat.cast_ofNat] at h
              convert h using 1; dsimp only [dP_drho]; ring
            have hdPs := inIv_add (inIv_mul hr8_t (inIv_mulPos hsc_t C3T2_sound (by decide))) (inIv_mul hdP_drho hdp_ds)
            have hdPu := inIv_add (inIv_mul hr8_t (inIv_neg (inIv_mulPos (inIv_sub (inIv_scaleNat hc3_t Cz)
              (inIv_scaleInt hs3_t Fz)) C9_2T3_sound (by decide)))) (inIv_mul hdP_drho hdp_du)
            have hdPv := inIv_add (inIv_mul hr8_t (inIv_mulPos (inIv_add (inIv_scaleNat hs3_t Cz)
              (inIv_scaleInt hc3_t Fz)) C9_2T3_sound (by decide))) (inIv_mul hdP_drho hdp_dv)
            have hdPd := inIv_mul hdP_drho hdp_dcx
            have hdVt : inIv dV_dt dVtI := by
              have h1 := inIv_mulPos (inIv_mul hs_t (inIv_neg (inIv_add (inIv_scaleNat hs2_t (Nat.mul 2 Bz))
                (inIv_scaleInt hc2_t (intMulNat Ez 2))))) C3T2_sound (by decide)
              have h2 := inIv_mulPos (inIv_add (inIv_scaleNat hdi_t (Nat.mul 3 Cz)) (inIv_scaleInt hdr_t (intMulNat Fz 3)))
                C9_2T3_sound (by decide)
              have h := inIv_mulPos (inIv_add h1 h2) hf2_t hf2_nn
              convert h using 1
              simp only [intMulNat_eq, Nat.mul_def, Nat.cast_mul, Nat.cast_ofNat, Int.cast_mul, Int.cast_ofNat]
              dsimp only [dV_dt]; ring
            have hdPt := inIv_add (inIv_mul hr8_t hdVt) (inIv_mul hdP_drho hdp_dt)
            have hg0 := inIv_mulPos hdPs S_W_sound (by decide)
            have hg1 := inIv_mulPos hdPu U_W_sound (by decide)
            have hg2 := inIv_mulPos hdPv V_W_sound (by decide)
            have he0 := hbm0 _ hg0
            have he1 := hbm1 _ hg1
            have he2 := hbm2 _ hg2
            have hed := hbmd _ hdPd
            have het := hbmt _ hdPt
            have hsum : (E_nat : ℝ) / (ONE : ℝ) = (b0.2 : ℝ) / (ONE : ℝ) +
                (b1.2 : ℝ) / (ONE : ℝ) + (b2.2 : ℝ) / (ONE : ℝ) +
                (bd.2 : ℝ) / (ONE : ℝ) + (bt.2 : ℝ) / (ONE : ℝ) := by
              simp only [E_nat, Nat.add_eq, Nat.cast_add]; ring
            rw [hsum]
            exact add_le_add (add_le_add (add_le_add (add_le_add he0 he1) he2) hed) het
          have hmvt := mvt_upper_bound hderiv hbnd
          have hφ1 : φ 1 = evalP2Real sR uR vR eR.1 eR.2 ρR az bz gz dz := by
            simp [φ, γ0, γ1, γ2, γd, γt, sR, uR, vR, cR, eR, ρR]
          have hok_lt : PmI.2 + (E_nat : ℤ) < 0 := by
            simpa only [intBlt_eq, intAdd_eq, Int.ofNat_eq_natCast, decide_eq_true_eq] using hok
          have hsum_neg : (PmI.2 : ℝ) / (ONE : ℝ) + (E_nat : ℝ) / (ONE : ℝ) < 0 := by
            rw [← add_div]; exact div_neg_of_neg_of_pos (by exact_mod_cast hok_lt) hO
          exact lt_of_le_of_lt (hφ1 ▸ hmvt.trans (add_le_add hφ0 le_rfl)) hsum_neg
        · rw [hguard] at hok; dsimp only at hok; exact absurd hok (by decide)
      · rw [hAz_eq, hBz_eq, hCz_eq] at hok; dsimp only at hok; exact absurd hok (by decide)
    · rw [hAz_eq, hBz_eq] at hok; dsimp only at hok; exact absurd hok (by decide)
  · rw [hAz_eq] at hok; dsimp only at hok; exact absurd hok (by decide)

private theorem checkCornerRay5D_fixed_sound {arcId : Nat} {u0I u1I u2I dI τI : Iv} {az bz gz dz : ℤ}
    {fixedRhoI : Iv}
    (hok : checkCornerRay5D arcId u0I u1I u2I dI τI az bz gz dz true fixedRhoI = true)
    {u0 u1 u2 d τ rhoFixed : ℝ}
    (hu0 : inIv u0 u0I) (hu1 : inIv u1 u1I) (hu2 : inIv u2 u2I) (_hd : inIv d dI) (hτ : inIv τ τI)
    (hrf : inIv rhoFixed fixedRhoI) :
    let s := (255 / 768 : ℝ) + u0 * (1 / 768)
    let u := u1 * (1 / 24)
    let v := u2 * (1 / 24)
    let e := arcUnitReal arcId τ
    0 ≤ az * az - bz * bz ∧ 0 ≤ az * gz - bz * dz ∧ 0 ≤ gz * gz - dz * dz ∧
    0 < rhoFixed ∧ rhoFixed < MConst ∧ evalP2Real s u v e.1 e.2 rhoFixed az bz gz dz < 0 := by
  have hO := ONE_pos_real
  unfold checkCornerRay5D at hok
  dsimp -zeta -zetaHave only at hok
  rcases hAz_eq : intSub (intMul az az) (intMul bz bz) with Az | Az
  · rcases hBz_eq : intSub (intMul az gz) (intMul bz dz) with Bz | Bz
    · rcases hCz_eq : intSub (intMul gz gz) (intMul dz dz) with Cz | Cz
      · rw [hAz_eq, hBz_eq, hCz_eq] at hok
        dsimp only at hok
        have hAz_val : (Az : ℤ) = az * az - bz * bz := by simpa [intSub_eq, intMul_eq] using hAz_eq.symm
        have hBz_val : (Bz : ℤ) = az * gz - bz * dz := by simpa [intSub_eq, intMul_eq] using hBz_eq.symm
        have hCz_val : (Cz : ℤ) = gz * gz - dz * dz := by simpa [intSub_eq, intMul_eq] using hCz_eq.symm
        have hAz : 0 ≤ az * az - bz * bz := hAz_val ▸ Int.natCast_nonneg Az
        have hBz : 0 ≤ az * gz - bz * dz := hBz_val ▸ Int.natCast_nonneg Bz
        have hCz : 0 ≤ gz * gz - dz * dz := hCz_val ▸ Int.natCast_nonneg Cz
        set Ez : ℤ := intAdd (intMul az dz) (intMul bz gz)
        set Fz : ℤ := intMulNat (intMul gz dz) 2
        set NzNat : ℕ := Nat.add (Nat.add (intSqNat az) (intSqNat bz))
          (Nat.mul 3 (Nat.add (intSqNat gz) (intSqNat dz)))
        have hEz_val : Ez = az * dz + bz * gz := by simp [Ez]
        have hFz_val : Fz = 2 * gz * dz := by simp [Fz]; ring
        have hNz_val : (NzNat : ℤ) = az * az + bz * bz + 3 * (gz * gz + dz * dz) := by
          simp only [NzNat, Nat.add_eq, Nat.mul_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, intSqNat_eq]
        simp only [Bool.not_true, Bool.false_and, Bool.false_or] at hok
        cases hguard : (intBle fixedRhoI.1 0 || intBle M_IV.1 fixedRhoI.2)
        · rw [hguard] at hok
          dsimp only at hok
          simp only [intBle_eq, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at hguard
          have hρ0 : 0 < rhoFixed := by
            have hpos : (0 : ℝ) < (fixedRhoI.1 : ℝ) / (ONE : ℝ) := div_pos (Int.cast_pos.mpr hguard.1) hO
            exact lt_of_lt_of_le hpos hrf.1
          have hρM : rhoFixed < MConst := by
            have hlt : (fixedRhoI.2 : ℝ) / (ONE : ℝ) < (M_IV.1 : ℝ) / (ONE : ℝ) :=
              (div_lt_div_iff_of_pos_right hO).mpr (Int.cast_lt.mpr hguard.2)
            exact lt_of_le_of_lt hrf.2 (lt_of_lt_of_le hlt MConst_in_M_IV.1)
          refine ⟨hAz, hBz, hCz, hρ0, hρM, ?_⟩
          set sI := ivAdd S_LO (ivMulPos u0I S_W); set uI := ivMulPos u1I U_W; set vI := ivMulPos u2I V_W
          set aI := arcUnitVal arcId τI
          set c2I := ivSub (ivSq aI.1) (ivSq aI.2.1); set s2I := ivScaleNat (ivMul aI.1 aI.2.1) 2
          set c3I := ivSub (ivMul c2I aI.1) (ivMul s2I aI.2.1); set s3I := ivAdd (ivMul c2I aI.2.1) (ivMul s2I aI.1)
          set drI := ivSub (ivMul uI c3I) (ivMul vI s3I); set diI := ivAdd (ivMul uI s3I) (ivMul vI c3I)
          set NzIv : Iv := (Int.ofNat (Nat.mul NzNat ONE_NAT), Int.ofNat (Nat.mul NzNat ONE_NAT))
          set scTermI := ivSub (ivScaleNat c2I Bz) (ivScaleInt s2I Ez)
          set r2I := ivSq fixedRhoI; set r3I := ivMul r2I fixedRhoI
          set r8I := ivScaleNat r3I 8; set f2I := ivScaleNat aI.2.2 2
          set dPsI := ivMul r8I (ivMulPos scTermI C3T2)
          set dPuI := ivMul r8I (ivNeg (ivMulPos (ivSub (ivScaleNat c3I Cz) (ivScaleInt s3I Fz)) C9_2T3))
          set dPvI := ivMul r8I (ivMulPos (ivAdd (ivScaleNat s3I Cz) (ivScaleInt c3I Fz)) C9_2T3)
          set dVtI := ivMulPos
            (ivAdd
              (ivMulPos (ivMul sI (ivNeg (ivAdd (ivScaleNat s2I (Nat.mul 2 Bz)) (ivScaleInt c2I (intMulNat Ez 2))))) C3T2)
              (ivMulPos (ivAdd (ivScaleNat diI (Nat.mul 3 Cz)) (ivScaleInt drI (intMulNat Fz 3))) C9_2T3))
            f2I
          set dPtI := ivMul r8I dVtI
          set g0I := ivMulPos dPsI S_W; set g1I := ivMulPos dPuI U_W; set g2I := ivMulPos dPvI V_W
          obtain ⟨hm0_pt, hm0_in, hbm0⟩ := baumannMax_sound (G := g0I) hu0
          obtain ⟨hm1_pt, hm1_in, hbm1⟩ := baumannMax_sound (G := g1I) hu1
          obtain ⟨hm2_pt, hm2_in, hbm2⟩ := baumannMax_sound (G := g2I) hu2
          obtain ⟨hmt_pt, hmt_in, hbmt⟩ := baumannMax_sound (G := dPtI) hτ
          set b0 := baumannMax u0I g0I
          set b1 := baumannMax u1I g1I
          set b2 := baumannMax u2I g2I
          set bd := baumannMax dI ZERO_IV
          set bt := baumannMax τI dPtI
          have hbd_zero : bd.2 = 0 := rfl
          set m0 : ℝ := (b0.1 : ℝ) / (ONE : ℝ)
          set m1 : ℝ := (b1.1 : ℝ) / (ONE : ℝ)
          set m2 : ℝ := (b2.1 : ℝ) / (ONE : ℝ)
          set mt : ℝ := (bt.1 : ℝ) / (ONE : ℝ)
          set E_nat : ℕ := Nat.add (Nat.add (Nat.add b0.2 b1.2) (Nat.add b2.2 bd.2)) bt.2
          let γ0 : ℝ → ℝ := fun t => m0 + t * (u0 - m0)
          let γ1 : ℝ → ℝ := fun t => m1 + t * (u1 - m1)
          let γ2 : ℝ → ℝ := fun t => m2 + t * (u2 - m2)
          let γt : ℝ → ℝ := fun t => mt + t * (τ - mt)
          let φ : ℝ → ℝ := fun t =>
            let s := (255 / 768 : ℝ) + γ0 t * (1 / 768); let u := γ1 t * (1 / 24); let v := γ2 t * (1 / 24)
            let e := arcUnitReal arcId (γt t)
            evalP2Real s u v e.1 e.2 rhoFixed az bz gz dz
          set smI := ivAdd S_LO (ivMulPos (b0.1, b0.1) S_W)
          set umI := ivMulPos (b1.1, b1.1) U_W; set vmI := ivMulPos (b2.1, b2.1) V_W
          set amI := arcUnitVal arcId (bt.1, bt.1)
          set PmI := evalP2ValPre smI umI vmI amI.1 amI.2.1 fixedRhoI Az Bz Cz Ez Fz NzIv
          have hsm := inIv_add S_LO_sound (inIv_mulPos hm0_pt S_W_sound (by decide))
          have hum := inIv_mulPos hm1_pt U_W_sound (by decide)
          have hvm := inIv_mulPos hm2_pt V_W_sound (by decide)
          have ham := arcUnitVal_sound arcId hmt_pt
          have hPm := evalP2ValPre_sound hsm hum hvm ham.1 ham.2.1 hrf hAz_val hBz_val hCz_val hEz_val hFz_val hNz_val
          have hφ0 : φ 0 ≤ (PmI.2 : ℝ) / (ONE : ℝ) := by
            simpa [φ, γ0, γ1, γ2, γt, PmI, NzIv, smI, umI, vmI, amI] using hPm.2
          have hBzR : (Bz : ℝ) = ((az * gz - bz * dz : ℤ) : ℝ) := by exact_mod_cast hBz_val
          have hCzR : (Cz : ℝ) = ((gz * gz - dz * dz : ℤ) : ℝ) := by exact_mod_cast hCz_val
          let φ' : ℝ → ℝ := fun t =>
            let st := (255 / 768 : ℝ) + γ0 t * (1 / 768); let ut := γ1 t * (1 / 24); let vt := γ2 t * (1 / 24)
            let et := arcUnitReal arcId (γt t)
            let f_t := 2 * (1 + γt t ^ 2)⁻¹
            let c2 := et.1 ^ 2 - et.2 ^ 2; let s2 := 2 * et.1 * et.2
            let c3 := c2 * et.1 - s2 * et.2; let s3 := c2 * et.2 + s2 * et.1
            let dr := ut * c3 - vt * s3; let di := ut * s3 + vt * c3
            let scTerm := (Bz : ℝ) * c2 - (Ez : ℝ) * s2
            let dP_ds := 8 * rhoFixed ^ 3 * (scTerm * (3 * tConst ^ 2))
            let dP_du := 8 * rhoFixed ^ 3 * (-(((Cz : ℝ) * c3 - (Fz : ℝ) * s3) * ((9 / 2) * tConst ^ 3)))
            let dP_dv := 8 * rhoFixed ^ 3 * ((((Cz : ℝ) * s3 + (Fz : ℝ) * c3) * ((9 / 2) * tConst ^ 3)))
            let dV_dt := (-(st * (2 * (Bz : ℝ) * s2 + 2 * (Ez : ℝ) * c2)) * (3 * tConst ^ 2) +
              (3 * (Cz : ℝ) * di + 3 * (Fz : ℝ) * dr) * ((9 / 2) * tConst ^ 3)) * f_t
            let dP_dt := 8 * rhoFixed ^ 3 * dV_dt
            (dP_ds * (1 / 768)) * (u0 - m0) + (dP_du * (1 / 24)) * (u1 - m1) +
              (dP_dv * (1 / 24)) * (u2 - m2) + dP_dt * (τ - mt)
          have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
            intro t _
            have hd0_t : HasDerivAt (fun ξ => (255 / 768 : ℝ) + γ0 ξ * (1 / 768)) ((u0 - m0) * (1 / 768)) t := by
              simpa using (hasDerivAt_const t (255 / 768 : ℝ)).fun_add ((hasDerivAt_seg m0 u0 t).mul_const (1 / 768 : ℝ))
            have hd1_t := (hasDerivAt_seg m1 u1 t).mul_const (1 / 24 : ℝ)
            have hd2_t := (hasDerivAt_seg m2 u2 t).mul_const (1 / 24 : ℝ)
            have hdt_t := hasDerivAt_seg mt τ t
            have ha_t := hasDerivAt_arcUnitReal arcId (γt t)
            have hex_t : HasDerivAt (fun ξ => (arcUnitReal arcId (γt ξ)).1)
                (-(arcUnitReal arcId (γt t)).2 * (2 * (1 + γt t ^ 2)⁻¹ * (τ - mt))) t := by
              have h : HasDerivAt (fun ξ => (arcUnitReal arcId (γt ξ)).1)
                  ((-(arcUnitReal arcId (γt t)).2 * (2 * (1 + γt t ^ 2)⁻¹)) * (τ - mt)) t := ha_t.1.comp t hdt_t
              convert h using 1; ring
            have hey_t : HasDerivAt (fun ξ => (arcUnitReal arcId (γt ξ)).2)
                ((arcUnitReal arcId (γt t)).1 * (2 * (1 + γt t ^ 2)⁻¹ * (τ - mt))) t := by
              have h : HasDerivAt (fun ξ => (arcUnitReal arcId (γt ξ)).2)
                  (((arcUnitReal arcId (γt t)).1 * (2 * (1 + γt t ^ 2)⁻¹)) * (τ - mt)) t := ha_t.2.comp t hdt_t
              convert h using 1; ring
            have hP_t := hasDerivAt_evalP2_chain (ex := fun ξ => (arcUnitReal arcId (γt ξ)).1)
                (ey := fun ξ => (arcUnitReal arcId (γt ξ)).2) hd0_t hd1_t hd2_t hex_t hey_t (hasDerivAt_const t rhoFixed) az bz gz dz
            convert hP_t using 1
            dsimp only [φ']
            rw [hBzR, hCzR, hEz_val, hFz_val]
            exact deriv_chain_combine_5_fixed _ _ _ _ _ _ _ _ _ _ _
          have hbnd : ∀ t ∈ Icc (0 : ℝ) 1, φ' t ≤ (E_nat : ℝ) / (ONE : ℝ) := by
            intro t ht
            have hγ0 := inIv_seg hu0 hm0_in ht; have hγ1 := inIv_seg hu1 hm1_in ht
            have hγ2 := inIv_seg hu2 hm2_in ht; have hγt := inIv_seg hτ hmt_in ht
            let st := (255 / 768 : ℝ) + γ0 t * (1 / 768); let ut := γ1 t * (1 / 24); let vt := γ2 t * (1 / 24)
            let et := arcUnitReal arcId (γt t)
            let c2 := et.1 ^ 2 - et.2 ^ 2; let s2 := 2 * et.1 * et.2
            let c3 := c2 * et.1 - s2 * et.2; let s3 := c2 * et.2 + s2 * et.1
            let dr := ut * c3 - vt * s3; let di := ut * s3 + vt * c3
            let scTerm := (Bz : ℝ) * c2 - (Ez : ℝ) * s2
            let dV_dt := (-(st * (2 * (Bz : ℝ) * s2 + 2 * (Ez : ℝ) * c2)) * (3 * tConst ^ 2) +
              (3 * (Cz : ℝ) * di + 3 * (Fz : ℝ) * dr) * ((9 / 2) * tConst ^ 3)) * (2 * (1 + γt t ^ 2)⁻¹)
            have hs_t : inIv st sI := inIv_add S_LO_sound (inIv_mulPos hγ0 S_W_sound (by decide))
            have hu_t : inIv ut uI := inIv_mulPos hγ1 U_W_sound (by decide)
            have hv_t : inIv vt vI := inIv_mulPos hγ2 V_W_sound (by decide)
            have ha_t := arcUnitVal_sound arcId hγt
            have hf2_nn : 0 ≤ f2I.1 := by
              dsimp only [f2I, ivScaleNat]; rw [intMulNat_eq]; exact mul_nonneg ha_t.2.2.2 (by decide)
            have hf2_t : inIv (2 * (1 + γt t ^ 2)⁻¹) f2I := by simpa [f2I] using inIv_scaleNat ha_t.2.2.1 2
            have hc2_t : inIv c2 c2I := inIv_sub (inIv_sq ha_t.1) (inIv_sq ha_t.2.1)
            have hs2_t : inIv s2 s2I := by
              have := inIv_scaleNat (inIv_mul ha_t.1 ha_t.2.1) 2; push_cast at this; simpa [s2, et, mul_assoc] using this
            have hc3_t : inIv c3 c3I := inIv_sub (inIv_mul hc2_t ha_t.1) (inIv_mul hs2_t ha_t.2.1)
            have hs3_t : inIv s3 s3I := inIv_add (inIv_mul hc2_t ha_t.2.1) (inIv_mul hs2_t ha_t.1)
            have hdr_t : inIv dr drI := inIv_sub (inIv_mul hu_t hc3_t) (inIv_mul hv_t hs3_t)
            have hdi_t : inIv di diI := inIv_add (inIv_mul hu_t hs3_t) (inIv_mul hv_t hc3_t)
            have hsc_t : inIv scTerm scTermI := inIv_sub (inIv_scaleNat hc2_t Bz) (inIv_scaleInt hs2_t Ez)
            have hr2_t : inIv (rhoFixed ^ 2) r2I := inIv_sq hrf
            have hr3_t : inIv (rhoFixed ^ 3) r3I := by have := inIv_mul hr2_t hrf; convert this using 1; ring
            have hr8_t : inIv (8 * rhoFixed ^ 3) r8I := by simpa using inIv_scaleNat hr3_t 8
            have hdPs := inIv_mul hr8_t (inIv_mulPos hsc_t C3T2_sound (by decide))
            have hdPu := inIv_mul hr8_t (inIv_neg (inIv_mulPos (inIv_sub (inIv_scaleNat hc3_t Cz)
              (inIv_scaleInt hs3_t Fz)) C9_2T3_sound (by decide)))
            have hdPv := inIv_mul hr8_t (inIv_mulPos (inIv_add (inIv_scaleNat hs3_t Cz)
              (inIv_scaleInt hc3_t Fz)) C9_2T3_sound (by decide))
            have hdVt : inIv dV_dt dVtI := by
              have h1 := inIv_mulPos (inIv_mul hs_t (inIv_neg (inIv_add (inIv_scaleNat hs2_t (Nat.mul 2 Bz))
                (inIv_scaleInt hc2_t (intMulNat Ez 2))))) C3T2_sound (by decide)
              have h2 := inIv_mulPos (inIv_add (inIv_scaleNat hdi_t (Nat.mul 3 Cz)) (inIv_scaleInt hdr_t (intMulNat Fz 3)))
                C9_2T3_sound (by decide)
              have h := inIv_mulPos (inIv_add h1 h2) hf2_t hf2_nn
              convert h using 1
              simp only [intMulNat_eq, Nat.mul_def, Nat.cast_mul, Nat.cast_ofNat, Int.cast_mul, Int.cast_ofNat]
              dsimp only [dV_dt]; ring
            have hdPt := inIv_mul hr8_t hdVt
            have hg0 := inIv_mulPos hdPs S_W_sound (by decide)
            have hg1 := inIv_mulPos hdPu U_W_sound (by decide)
            have hg2 := inIv_mulPos hdPv V_W_sound (by decide)
            have he0 := hbm0 _ hg0
            have he1 := hbm1 _ hg1
            have he2 := hbm2 _ hg2
            have het := hbmt _ hdPt
            have hsum : (E_nat : ℝ) / (ONE : ℝ) = (b0.2 : ℝ) / (ONE : ℝ) +
                (b1.2 : ℝ) / (ONE : ℝ) + (b2.2 : ℝ) / (ONE : ℝ) + (bt.2 : ℝ) / (ONE : ℝ) := by
              simp only [E_nat, hbd_zero, Nat.add_eq, Nat.cast_add, Nat.cast_zero]; ring
            rw [hsum]
            exact add_le_add (add_le_add (add_le_add he0 he1) he2) het
          have hmvt := mvt_upper_bound hderiv hbnd
          have hφ1 : φ 1 = evalP2Real ((255 / 768 : ℝ) + u0 * (1 / 768)) (u1 * (1 / 24)) (u2 * (1 / 24))
              (arcUnitReal arcId τ).1 (arcUnitReal arcId τ).2 rhoFixed az bz gz dz := by
            simp [φ, γ0, γ1, γ2, γt]
          have hok_lt : PmI.2 + (E_nat : ℤ) < 0 := by
            simpa only [intBlt_eq, intAdd_eq, Int.ofNat_eq_natCast, decide_eq_true_eq] using hok
          have hsum_neg : (PmI.2 : ℝ) / (ONE : ℝ) + (E_nat : ℝ) / (ONE : ℝ) < 0 := by
            rw [← add_div]; exact div_neg_of_neg_of_pos (by exact_mod_cast hok_lt) hO
          exact lt_of_le_of_lt (hφ1 ▸ hmvt.trans (add_le_add hφ0 le_rfl)) hsum_neg
        · rw [hguard] at hok; dsimp only at hok; exact absurd hok (by decide)
      · rw [hAz_eq, hBz_eq, hCz_eq] at hok; dsimp only at hok; exact absurd hok (by decide)
    · rw [hAz_eq, hBz_eq] at hok; dsimp only at hok; exact absurd hok (by decide)
  · rw [hAz_eq] at hok; dsimp only at hok; exact absurd hok (by decide)

theorem checkCornerRay5D_sound {arcId : Nat} {u0I u1I u2I dI τI : Iv} {az bz gz dz : ℤ}
    {useFixedRho : Bool} {fixedRhoI : Iv}
    (hok : checkCornerRay5D arcId u0I u1I u2I dI τI az bz gz dz useFixedRho fixedRhoI = true)
    {u0 u1 u2 d τ rhoFixed : ℝ}
    (hu0 : inIv u0 u0I) (hu1 : inIv u1 u1I) (hu2 : inIv u2 u2I) (hd : inIv d dI) (hτ : inIv τ τI)
    (hrf : useFixedRho = true → inIv rhoFixed fixedRhoI) :
    let s := (255 / 768 : ℝ) + u0 * (1 / 768)
    let u := u1 * (1 / 24)
    let v := u2 * (1 / 24)
    let c := centerW26Real s u v
    let e := arcUnitReal arcId τ
    let ρ := if useFixedRho then rhoFixed else polarPHiReal (c.1 + d) c.2 e.1 e.2
    0 ≤ az * az - bz * bz ∧ 0 ≤ az * gz - bz * dz ∧ 0 ≤ gz * gz - dz * dz ∧
    0 < ρ ∧ ρ < MConst ∧ evalP2Real s u v e.1 e.2 ρ az bz gz dz < 0 := by
  cases useFixedRho
  · exact checkCornerRay5D_slide_sound hok hu0 hu1 hu2 hd hτ
  · exact checkCornerRay5D_fixed_sound hok hu0 hu1 hu2 hd hτ (hrf rfl)

end C57c
