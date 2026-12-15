module

@[expose] public section

namespace C57c


def FBITS : Nat := 28
def ONE_NAT : Nat := 268435456
def ONE_M1 : Nat := 268435455
def ONE : Int := 268435456
def ONE_SQ_NAT : Nat := 72057594037927936

abbrev Iv := Int × Int
abbrev CIv := Iv × Iv

abbrev ZERO_IV : Iv := (0, 0)
abbrev ONE_IV : Iv := (268435456, 268435456)

def intNeg (a : Int) : Int :=
  match a with
  | .ofNat 0 => .ofNat 0
  | .ofNat (n + 1) => .negSucc n
  | .negSucc n => .ofNat (Nat.add n 1)

def intAdd (a b : Int) : Int :=
  match a, b with
  | .ofNat m, .ofNat n => .ofNat (Nat.add m n)
  | .negSucc m, .negSucc n => .negSucc (Nat.add (Nat.add m n) 1)
  | .ofNat m, .negSucc n =>
    let n1 := Nat.add n 1
    match Nat.ble n1 m with
    | true => .ofNat (Nat.sub m n1)
    | false => .negSucc (Nat.sub n m)
  | .negSucc m, .ofNat n =>
    let m1 := Nat.add m 1
    match Nat.ble m1 n with
    | true => .ofNat (Nat.sub n m1)
    | false => .negSucc (Nat.sub m n)

def intSub (a b : Int) : Int :=
  match a, b with
  | .ofNat m, .ofNat n =>
    match Nat.ble n m with
    | true => .ofNat (Nat.sub m n)
    | false => .negSucc (Nat.sub (Nat.sub n m) 1)
  | .ofNat m, .negSucc n => .ofNat (Nat.add m (Nat.add n 1))
  | .negSucc m, .ofNat n => .negSucc (Nat.add m n)
  | .negSucc m, .negSucc n =>
    match Nat.ble m n with
    | true => .ofNat (Nat.sub n m)
    | false => .negSucc (Nat.sub (Nat.sub m n) 1)

def intMulNat (a : Int) (k : Nat) : Int :=
  match a with
  | .ofNat n => .ofNat (Nat.mul n k)
  | .negSucc n =>
    let p := Nat.mul (Nat.add n 1) k
    match Nat.beq p 0 with
    | true => .ofNat 0
    | false => .negSucc (Nat.sub p 1)

def intMul (a b : Int) : Int :=
  match b with
  | .ofNat n => intMulNat a n
  | .negSucc n => intMulNat (intNeg a) (Nat.add n 1)

def intSqNat (a : Int) : Nat :=
  let n := match a with | .ofNat m => m | .negSucc m => Nat.add m 1
  Nat.mul n n

def intBle (a b : Int) : Bool :=
  match a, b with
  | .ofNat m, .ofNat n => Nat.ble m n
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false
  | .negSucc m, .negSucc n => Nat.ble n m

def intBlt (a b : Int) : Bool :=
  match a, b with
  | .ofNat m, .ofNat n => Nat.ble (Nat.add m 1) n
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false
  | .negSucc m, .negSucc n => Nat.ble (Nat.add n 1) m

def negFloor (p : Nat) : Int :=
  match Nat.beq p 0 with
  | true => .ofNat 0
  | false => .negSucc (Nat.div (Nat.sub p 1) ONE_NAT)

def negCeil (p : Nat) : Int :=
  let q := Nat.div p ONE_NAT
  match Nat.beq q 0 with
  | true => .ofNat 0
  | false => .negSucc (Nat.sub q 1)

def divFloorPow (a : Int) (d : Nat) : Int :=
  match a with
  | .ofNat n => .ofNat (Nat.div n d)
  | .negSucc n => .negSucc (Nat.div n d)

def divCeilPow (a : Int) (d dm1 : Nat) : Int :=
  match a with
  | .ofNat n => .ofNat (Nat.div (Nat.add n dm1) d)
  | .negSucc n =>
    let q := Nat.div (Nat.add n 1) d
    match Nat.beq q 0 with
    | true => .ofNat 0
    | false => .negSucc (Nat.sub q 1)

@[inline] def divFloorNat (a : Int) (d : Nat) : Int := divFloorPow a d
@[inline] def divCeilNat (a : Int) (d : Nat) : Int := -divFloorNat (-a) d
@[inline] def divFloor (a : Int) : Int := divFloorNat a ONE_NAT
@[inline] def divCeil (a : Int) : Int := -divFloorNat (-a) ONE_NAT

def ivAdd (a b : Iv) : Iv := (intAdd a.1 b.1, intAdd a.2 b.2)
def ivSub (a b : Iv) : Iv := (intSub a.1 b.2, intSub a.2 b.1)
def ivNeg (a : Iv) : Iv := (intNeg a.2, intNeg a.1)
def ivDiv2 (a : Iv) : Iv := (divFloorPow a.1 2, divCeilPow a.2 2 1)
def ivDiv8 (a : Iv) : Iv := (divFloorPow a.1 8, divCeilPow a.2 8 7)

def ivScaleNat (a : Iv) (k : Nat) : Iv := (intMulNat a.1 k, intMulNat a.2 k)

def ivScaleInt (a : Iv) (k : Int) : Iv :=
  match k with
  | .ofNat kn => (intMulNat a.1 kn, intMulNat a.2 kn)
  | .negSucc kn =>
    let k1 := Nat.add kn 1
    (intMulNat (intNeg a.2) k1, intMulNat (intNeg a.1) k1)

def ivMulPosNat (a : Iv) (cl ch : Nat) : Iv :=
  let lo := match a.1 with
    | .ofNat al => .ofNat (Nat.div (Nat.mul al cl) ONE_NAT)
    | .negSucc al => negFloor (Nat.mul (Nat.add al 1) ch)
  let hi := match a.2 with
    | .ofNat ah => .ofNat (Nat.div (Nat.add (Nat.mul ah ch) ONE_M1) ONE_NAT)
    | .negSucc ah => negCeil (Nat.mul (Nat.add ah 1) cl)
  (lo, hi)

def ivMulPos (a c : Iv) : Iv :=
  match c.1, c.2 with
  | .ofNat cl, .ofNat ch => ivMulPosNat a cl ch
  | _, _ => (0, 0)

def ivMul (a b : Iv) : Iv :=
  match a.1 with
  | .ofNat al =>
    match a.2 with
    | .ofNat ah =>
      match b.1 with
      | .ofNat bl =>
        match b.2 with
        | .ofNat bh =>
          (.ofNat (Nat.div (Nat.mul al bl) ONE_NAT),
           .ofNat (Nat.div (Nat.add (Nat.mul ah bh) ONE_M1) ONE_NAT))
        | .negSucc _ => (0, 0)
      | .negSucc bl =>
        match b.2 with
        | .ofNat bh =>
          (negFloor (Nat.mul ah (Nat.add bl 1)),
           .ofNat (Nat.div (Nat.add (Nat.mul ah bh) ONE_M1) ONE_NAT))
        | .negSucc bh =>
          (negFloor (Nat.mul ah (Nat.add bl 1)),
           negCeil (Nat.mul al (Nat.add bh 1)))
    | .negSucc _ => (0, 0)
  | .negSucc al =>
    let al1 := Nat.add al 1
    match a.2 with
    | .negSucc ah =>
      let ah1 := Nat.add ah 1
      match b.1 with
      | .ofNat bl =>
        match b.2 with
        | .ofNat bh => (negFloor (Nat.mul al1 bh), negCeil (Nat.mul ah1 bl))
        | .negSucc _ => (0, 0)
      | .negSucc bl =>
        match b.2 with
        | .ofNat bh =>
          (negFloor (Nat.mul al1 bh),
           .ofNat (Nat.div (Nat.add (Nat.mul al1 (Nat.add bl 1)) ONE_M1) ONE_NAT))
        | .negSucc bh =>
          (.ofNat (Nat.div (Nat.mul ah1 (Nat.add bh 1)) ONE_NAT),
           .ofNat (Nat.div (Nat.add (Nat.mul al1 (Nat.add bl 1)) ONE_M1) ONE_NAT))
    | .ofNat ah =>
      match b.1 with
      | .ofNat _ =>
        match b.2 with
        | .ofNat bh =>
          (negFloor (Nat.mul al1 bh),
           .ofNat (Nat.div (Nat.add (Nat.mul ah bh) ONE_M1) ONE_NAT))
        | .negSucc _ => (0, 0)
      | .negSucc bl =>
        let bl1 := Nat.add bl 1
        match b.2 with
        | .negSucc _ =>
          (negFloor (Nat.mul ah bl1),
           .ofNat (Nat.div (Nat.add (Nat.mul al1 bl1) ONE_M1) ONE_NAT))
        | .ofNat bh =>
          let p1 := Nat.mul al1 bh
          let p2 := Nat.mul ah bl1
          let p3 := Nat.mul al1 bl1
          let p4 := Nat.mul ah bh
          let plo := match Nat.ble p1 p2 with | true => p2 | false => p1
          let phi := match Nat.ble p3 p4 with | true => p4 | false => p3
          (negFloor plo, .ofNat (Nat.div (Nat.add phi ONE_M1) ONE_NAT))

def ivSq (a : Iv) : Iv :=
  match a.1 with
  | .ofNat al =>
    match a.2 with
    | .ofNat ah =>
      (.ofNat (Nat.div (Nat.mul al al) ONE_NAT),
       .ofNat (Nat.div (Nat.add (Nat.mul ah ah) ONE_M1) ONE_NAT))
    | .negSucc _ => (0, 0)
  | .negSucc al =>
    let al1 := Nat.add al 1
    match a.2 with
    | .negSucc ah =>
      let ah1 := Nat.add ah 1
      (.ofNat (Nat.div (Nat.mul ah1 ah1) ONE_NAT),
       .ofNat (Nat.div (Nat.add (Nat.mul al1 al1) ONE_M1) ONE_NAT))
    | .ofNat ah =>
      let m := match Nat.ble al1 ah with | true => ah | false => al1
      (.ofNat 0, .ofNat (Nat.div (Nat.add (Nat.mul m m) ONE_M1) ONE_NAT))

def ivInv (a : Iv) : Iv :=
  match a.1, a.2 with
  | .ofNat al, .ofNat ah =>
    match Nat.ble 1 al with
    | true =>
      (.ofNat (Nat.div ONE_SQ_NAT ah),
       .ofNat (Nat.div (Nat.sub (Nat.add ONE_SQ_NAT al) 1) al))
    | false => (0, 0)
  | _, _ => (0, 0)

def baumannMin (a g : Iv) : Int × Nat :=
  match g.1 with
  | .ofNat _ => (a.1, 0)
  | .negSucc l0 =>
    match g.2 with
    | .negSucc _ => (a.2, 0)
    | .ofNat 0 => (a.2, 0)
    | .ofNat (u0 + 1) =>
      let L := Nat.add l0 1
      let U := Nat.add u0 1
      let w := match intSub a.2 a.1 with | .ofNat n => n | .negSucc _ => 0
      let off := Nat.div (Nat.mul w L) (Nat.add U L)
      let c := intAdd a.1 (.ofNat off)
      let p1 := Nat.mul L (Nat.sub w off)
      let p2 := Nat.mul U off
      let pm := match Nat.ble p1 p2 with | true => p2 | false => p1
      (c, Nat.div (Nat.add pm ONE_M1) ONE_NAT)

def baumannMax (a g : Iv) : Int × Nat :=
  match g.1 with
  | .ofNat _ => (a.2, 0)
  | .negSucc l0 =>
    match g.2 with
    | .negSucc _ => (a.1, 0)
    | .ofNat 0 => (a.1, 0)
    | .ofNat (u0 + 1) =>
      let L := Nat.add l0 1
      let U := Nat.add u0 1
      let w := match intSub a.2 a.1 with | .ofNat n => n | .negSucc _ => 0
      let off := Nat.div (Nat.mul w U) (Nat.add U L)
      let c := intAdd a.1 (.ofNat off)
      let p1 := Nat.mul U (Nat.sub w off)
      let p2 := Nat.mul L off
      let pm := match Nat.ble p1 p2 with | true => p2 | false => p1
      (c, Nat.div (Nat.add pm ONE_M1) ONE_NAT)

def cAdd (a b : CIv) : CIv := (ivAdd a.1 b.1, ivAdd a.2 b.2)
def cSub (a b : CIv) : CIv := (ivSub a.1 b.1, ivSub a.2 b.2)
def cNeg (a : CIv) : CIv := (ivNeg a.1, ivNeg a.2)
def cDiv2 (a : CIv) : CIv := (ivDiv2 a.1, ivDiv2 a.2)
def cDiv8 (a : CIv) : CIv := (ivDiv8 a.1, ivDiv8 a.2)
def cMul (a b : CIv) : CIv :=
  (ivSub (ivMul a.1 b.1) (ivMul a.2 b.2), ivAdd (ivMul a.1 b.2) (ivMul a.2 b.1))
def cMulConj (a b : CIv) : CIv :=
  (ivAdd (ivMul a.1 b.1) (ivMul a.2 b.2), ivSub (ivMul a.2 b.1) (ivMul a.1 b.2))
def cSq (a : CIv) : CIv :=
  (ivSub (ivSq a.1) (ivSq a.2), ivScaleNat (ivMul a.1 a.2) 2)
def cScalePos (a : CIv) (k : Iv) : CIv := (ivMulPos a.1 k, ivMulPos a.2 k)


def M_IV : Iv := (1449907471, 1449907472)
def Q_IV : Iv := (9200336, 9200337)
def QT_IV : Iv := (9200710, 9200711)
def R_IV : Iv := (164389873, 164389874)
def T_IV : Iv := (268424533, 268424534)
def T2_IV : Iv := (268413611, 268413612)
def T3_IV : Iv := (268402689, 268402690)
def DELTA_IV : Iv := (65536, 65536)
def TAUCAP_IV : Iv := (8388608, 8388608)
def RLO_IV : Iv := (161061273, 161061274)
def RHI_IV : Iv := (167772160, 167772160)
def C16_25 : Iv := (171798691, 171798692)
def ONE_3 : Iv := (89478485, 89478486)
def TWO_3 : Iv := (178956970, 178956971)
def TWO_5 : Iv := (107374182, 107374183)
def ONE_5 : Iv := (53687091, 53687092)
def C25_24 : Iv := (279620266, 279620267)
def C3_2 : Iv := (402653184, 402653184)
def C1_4 : Iv := (67108864, 67108864)
def C1_2 : Iv := (134217728, 134217728)
def C1_8 : Iv := (33554432, 33554432)
def C9_2 : Iv := (1207959552, 1207959552)
def C3_5 : Iv := (161061273, 161061274)
def C3_4 : Iv := (201326592, 201326592)
def INV_2R : Iv := (219166766, 219166767)
def INV_8R3 : Iv := (146098025, 146098026)
def C1_R : Iv := (438333533, 438333534)
def C1_2R2 : Iv := (357881722, 357881723)
def C3T2 : Iv := (805240833, 805240834)
def C9_2T3 : Iv := (1207812101, 1207812103)
def C2QT : Iv := (18401421, 18401422)
def R2_IV : Iv := (100672358, 100672359)
def S_LO : Iv := (89128960, 89128960)
def S_W : Iv := (349525, 349526)
def U_W : Iv := (11184810, 11184811)
def V_W : Iv := (11184810, 11184811)


def centerW26Val (s u v : Iv) : Iv × Iv :=
  let qq := ivAdd (ivSq u) (ivSq v)
  let s2 := ivSq s
  let A0 := ivSub (ivSub TWO_5 (ivMulPos qq ONE_3)) (ivMulPos s2 ONE_5)
  let B0 := ivSub (ivSub C25_24 (ivMulPos qq C3_2)) (ivMulPos s2 C1_4)
  (ivMul (ivMul s A0) u, ivNeg (ivMul (ivMul s B0) v))

def centerW26Grad (s u v : Iv) :
    Iv × Iv × (Iv × Iv × Iv) × (Iv × Iv × Iv) :=
  let u2 := ivSq u
  let v2 := ivSq v
  let qq := ivAdd u2 v2
  let s2 := ivSq s
  let uv := ivMul u v
  let A0 := ivSub (ivSub TWO_5 (ivMulPos qq ONE_3)) (ivMulPos s2 ONE_5)
  let B0 := ivSub (ivSub C25_24 (ivMulPos qq C3_2)) (ivMulPos s2 C1_4)
  let cx := ivMul (ivMul s A0) u
  let cy := ivNeg (ivMul (ivMul s B0) v)
  let suv := ivMul s uv
  let dcx_ds := ivMul (ivSub (ivSub TWO_5 (ivMulPos qq ONE_3)) (ivMulPos s2 C3_5)) u
  let dcx_du := ivMul s (ivSub A0 (ivMulPos u2 TWO_3))
  let dcx_dv := ivNeg (ivMulPos suv TWO_3)
  let dcy_ds := ivNeg (ivMul (ivSub (ivSub C25_24 (ivMulPos qq C3_2)) (ivMulPos s2 C3_4)) v)
  let dcy_du := ivScaleNat suv 3
  let dcy_dv := ivNeg (ivMul s (ivSub B0 (ivScaleNat v2 3)))
  (cx, cy, (dcx_ds, dcx_du, dcx_dv), (dcy_ds, dcy_du, dcy_dv))

def arcUnitVal (arcId : Nat) (tau : Iv) : Iv × Iv × Iv :=
  let t2 := ivSq tau
  let inv_d := ivInv (ivAdd ONE_IV t2)
  let c0 := ivMulPos (ivSub ONE_IV t2) inv_d
  let s0 := ivMulPos (ivScaleNat tau 2) inv_d
  match arcId with
  | 0 => (c0, s0, inv_d)
  | 1 => (ivNeg s0, c0, inv_d)
  | 2 => (ivNeg c0, ivNeg s0, inv_d)
  | _ => (s0, ivNeg c0, inv_d)

def polarPHiVal (cx cy ex ey : Iv) : Iv × Iv × Iv × Iv :=
  let h := ivAdd (ivMul cx ex) (ivMul cy ey)
  let tp := ivSub (ivMul cx ey) (ivMul cy ex)
  let tp2 := ivSq tp
  let tp4 := ivSq tp2
  let p := ivSub (ivSub (ivAdd R_IV h) (ivMulPos tp2 INV_2R)) (ivMulPos tp4 INV_8R3)
  (p, h, tp, tp2)


def evalP2ValPre (s u v ex ey rho : Iv) (Az Bz Cz : Nat) (Ez Fz : Int) (NzIv : Iv) : Iv :=
  let c2 := ivSub (ivSq ex) (ivSq ey)
  let s2 := ivScaleNat (ivMul ex ey) 2
  let c3 := ivSub (ivMul c2 ex) (ivMul s2 ey)
  let s3 := ivAdd (ivMul c2 ey) (ivMul s2 ex)
  let dr := ivSub (ivMul u c3) (ivMul v s3)
  let di := ivAdd (ivMul u s3) (ivMul v c3)
  let V0 := ivAdd NzIv (ivScaleNat Q_IV (Nat.mul 3 Bz))
  let scTerm := ivSub (ivScaleNat c2 Bz) (ivScaleInt s2 Ez)
  let V := ivSub (ivAdd V0 (ivMulPos (ivMul s scTerm) C3T2))
    (ivMulPos (ivSub (ivScaleNat dr Cz) (ivScaleInt di Fz)) C9_2T3)
  let r2 := ivSq rho
  let r3 := ivMul r2 rho
  let H := ivAdd T_IV (ivMulPos r2 QT_IV)
  let H2 := ivSq H
  let H3 := ivMul H2 H
  let p := ivScaleNat (ivMul r3 V) 8
  let p := ivSub p (ivScaleNat (ivMul r2 H) (Nat.mul 4 Az))
  let p := ivSub p (ivScaleNat (ivMul rho H2) (Nat.mul 6 Bz))
  ivSub p (ivScaleNat H3 (Nat.mul 3 Cz))

def checkExtF2 (arcId : Nat) (x0 x1 x2 tau : Iv) (az bz gz dz : Int) : Bool :=
  let AzI := intSub (intMul az az) (intMul bz bz)
  let BzI := intSub (intMul az gz) (intMul bz dz)
  let CzI := intSub (intMul gz gz) (intMul dz dz)
  match AzI, BzI, CzI with
  | .ofNat Az, .ofNat Bz, .ofNat Cz =>
    let Ez := intAdd (intMul az dz) (intMul bz gz)
    let Fz := intMulNat (intMul gz dz) 2
    let NzNat := Nat.add (Nat.add (intSqNat az) (intSqNat bz))
      (Nat.mul 3 (Nat.add (intSqNat gz) (intSqNat dz)))
    let s := ivMulPos x0 ONE_3
    let u := ivMulPos x1 TWO_3
    let v := ivMulPos x2 TWO_3
    let (cx, cy, (dcx_ds, dcx_du, dcx_dv), (dcy_ds, dcy_du, dcy_dv)) := centerW26Grad s u v
    let (ex, ey, inv_d) := arcUnitVal arcId tau
    let (rho, h, tp, tp2) := polarPHiVal cx cy ex ey
    match intBlt R2_IV.1 tp2.2 || intBle rho.1 0 || intBle M_IV.1 rho.2 with
    | true => false
    | false =>
      let c2 := ivSub (ivSq ex) (ivSq ey)
      let s2 := ivScaleNat (ivMul ex ey) 2
      let c3 := ivSub (ivMul c2 ex) (ivMul s2 ey)
      let s3 := ivAdd (ivMul c2 ey) (ivMul s2 ex)
      let dr := ivSub (ivMul u c3) (ivMul v s3)
      let di := ivAdd (ivMul u s3) (ivMul v c3)
      let NzS := Int.ofNat (Nat.mul NzNat ONE_NAT)
      let NzIv : Iv := (NzS, NzS)
      let V0 := ivAdd NzIv (ivScaleNat Q_IV (Nat.mul 3 Bz))
      let scTerm := ivSub (ivScaleNat c2 Bz) (ivScaleInt s2 Ez)
      let V := ivSub (ivAdd V0 (ivMulPos (ivMul s scTerm) C3T2))
        (ivMulPos (ivSub (ivScaleNat dr Cz) (ivScaleInt di Fz)) C9_2T3)
      let r2 := ivSq rho
      let r3 := ivMul r2 rho
      let H := ivAdd T_IV (ivMulPos r2 QT_IV)
      let H2 := ivSq H
      let kap := ivNeg (ivMul (ivMulPos tp C1_R) (ivAdd ONE_IV (ivMulPos tp2 C1_2R2)))
      let dp_dcx := ivAdd ex (ivMul kap ey)
      let dp_dcy := ivSub ey (ivMul kap ex)
      let dp_ds := ivAdd (ivMul dp_dcx dcx_ds) (ivMul dp_dcy dcy_ds)
      let dp_du := ivAdd (ivMul dp_dcx dcx_du) (ivMul dp_dcy dcy_du)
      let dp_dv := ivAdd (ivMul dp_dcx dcx_dv) (ivMul dp_dcy dcy_dv)
      let f2 := ivScaleNat inv_d 2
      let dp_dt := ivMulPos (ivAdd (ivNeg tp) (ivMul kap h)) f2
      let Hp := ivMulPos rho C2QT
      let r8 := ivScaleNat r3 8
      let rH := ivMul rho H
      let dP_drho := ivScaleNat (ivMul r2 V) 24
      let dP_drho := ivSub dP_drho
        (ivScaleNat (ivAdd (ivScaleNat rH 8) (ivScaleNat (ivMul r2 Hp) 4)) Az)
      let dP_drho := ivSub dP_drho
        (ivScaleNat (ivAdd (ivScaleNat H2 6) (ivScaleNat (ivMul rH Hp) 12)) Bz)
      let dP_drho := ivSub dP_drho (ivScaleNat (ivMul H2 Hp) (Nat.mul 9 Cz))
      let dP_ds := ivAdd (ivMul r8 (ivMulPos scTerm C3T2)) (ivMul dP_drho dp_ds)
      let dP_du := ivAdd (ivMul r8 (ivNeg (ivMulPos (ivSub (ivScaleNat c3 Cz) (ivScaleInt s3 Fz)) C9_2T3)))
        (ivMul dP_drho dp_du)
      let dP_dv := ivAdd (ivMul r8 (ivMulPos (ivAdd (ivScaleNat s3 Cz) (ivScaleInt c3 Fz)) C9_2T3))
        (ivMul dP_drho dp_dv)
      let dV_dt := ivMulPos
        (ivAdd
          (ivMulPos (ivMul s (ivNeg (ivAdd (ivScaleNat s2 (Nat.mul 2 Bz)) (ivScaleInt c2 (intMulNat Ez 2))))) C3T2)
          (ivMulPos (ivAdd (ivScaleNat di (Nat.mul 3 Cz)) (ivScaleInt dr (intMulNat Fz 3))) C9_2T3))
        f2
      let dP_dt := ivAdd (ivMul r8 dV_dt) (ivMul dP_drho dp_dt)
      let g0 := ivMulPos dP_ds ONE_3
      let g1 := ivMulPos dP_du TWO_3
      let g2 := ivMulPos dP_dv TWO_3
      let (c0, e0) := baumannMax x0 g0
      let (c1, e1) := baumannMax x1 g1
      let (c2p, e2) := baumannMax x2 g2
      let (c3p, e3) := baumannMax tau dP_dt
      let sm := ivMulPos (c0, c0) ONE_3
      let um := ivMulPos (c1, c1) TWO_3
      let vm := ivMulPos (c2p, c2p) TWO_3
      let (cxm, cym) := centerW26Val sm um vm
      let (exm, eym, _) := arcUnitVal arcId (c3p, c3p)
      let (rhom, _, _, _) := polarPHiVal cxm cym exm eym
      let Pm := evalP2ValPre sm um vm exm eym rhom Az Bz Cz Ez Fz NzIv
      let err := Nat.add (Nat.add e0 e1) (Nat.add e2 e3)
      intBlt (intAdd Pm.2 (.ofNat err)) 0
  | _, _, _ => false

def checkCornerRay5D (arcId : Nat) (u0 u1 u2 dIv tau : Iv) (az bz gz dz : Int)
    (useFixedRho : Bool) (fixedRho : Iv) : Bool :=
  let AzI := intSub (intMul az az) (intMul bz bz)
  let BzI := intSub (intMul az gz) (intMul bz dz)
  let CzI := intSub (intMul gz gz) (intMul dz dz)
  match AzI, BzI, CzI with
  | .ofNat Az, .ofNat Bz, .ofNat Cz =>
    let Ez := intAdd (intMul az dz) (intMul bz gz)
    let Fz := intMulNat (intMul gz dz) 2
    let NzNat := Nat.add (Nat.add (intSqNat az) (intSqNat bz))
      (Nat.mul 3 (Nat.add (intSqNat gz) (intSqNat dz)))
    let s := ivAdd S_LO (ivMulPos u0 S_W)
    let u := ivMulPos u1 U_W
    let v := ivMulPos u2 V_W
    let (cx, cy, (dcx_ds, dcx_du, dcx_dv), (dcy_ds, dcy_du, dcy_dv)) := centerW26Grad s u v
    let cx_d := ivAdd cx dIv
    let (ex, ey, inv_d) := arcUnitVal arcId tau
    let (rho, h, tp, tp2) :=
      match useFixedRho with
      | true => (fixedRho, ZERO_IV, ZERO_IV, ZERO_IV)
      | false => polarPHiVal cx_d cy ex ey
    match (!useFixedRho && intBlt R2_IV.1 tp2.2) || intBle rho.1 0 || intBle M_IV.1 rho.2 with
    | true => false
    | false =>
      let c2 := ivSub (ivSq ex) (ivSq ey)
      let s2 := ivScaleNat (ivMul ex ey) 2
      let c3 := ivSub (ivMul c2 ex) (ivMul s2 ey)
      let s3 := ivAdd (ivMul c2 ey) (ivMul s2 ex)
      let dr := ivSub (ivMul u c3) (ivMul v s3)
      let di := ivAdd (ivMul u s3) (ivMul v c3)
      let NzS := Int.ofNat (Nat.mul NzNat ONE_NAT)
      let NzIv : Iv := (NzS, NzS)
      let V0 := ivAdd NzIv (ivScaleNat Q_IV (Nat.mul 3 Bz))
      let scTerm := ivSub (ivScaleNat c2 Bz) (ivScaleInt s2 Ez)
      let V := ivSub (ivAdd V0 (ivMulPos (ivMul s scTerm) C3T2))
        (ivMulPos (ivSub (ivScaleNat dr Cz) (ivScaleInt di Fz)) C9_2T3)
      let r2 := ivSq rho
      let r3 := ivMul r2 rho
      let H := ivAdd T_IV (ivMulPos r2 QT_IV)
      let H2 := ivSq H
      let r8 := ivScaleNat r3 8
      let f2 := ivScaleNat inv_d 2
      let (dP_ds, dP_du, dP_dv, dP_dd, dP_dt) :=
        match useFixedRho with
        | true =>
          let dPs := ivMul r8 (ivMulPos scTerm C3T2)
          let dPu := ivMul r8 (ivNeg (ivMulPos (ivSub (ivScaleNat c3 Cz) (ivScaleInt s3 Fz)) C9_2T3))
          let dPv := ivMul r8 (ivMulPos (ivAdd (ivScaleNat s3 Cz) (ivScaleInt c3 Fz)) C9_2T3)
          let dVt := ivMulPos
            (ivAdd
              (ivMulPos (ivMul s (ivNeg (ivAdd (ivScaleNat s2 (Nat.mul 2 Bz)) (ivScaleInt c2 (intMulNat Ez 2))))) C3T2)
              (ivMulPos (ivAdd (ivScaleNat di (Nat.mul 3 Cz)) (ivScaleInt dr (intMulNat Fz 3))) C9_2T3))
            f2
          (dPs, dPu, dPv, ZERO_IV, ivMul r8 dVt)
        | false =>
          let kap := ivNeg (ivMul (ivMulPos tp C1_R) (ivAdd ONE_IV (ivMulPos tp2 C1_2R2)))
          let dp_dcx := ivAdd ex (ivMul kap ey)
          let dp_dcy := ivSub ey (ivMul kap ex)
          let dp_ds := ivAdd (ivMul dp_dcx dcx_ds) (ivMul dp_dcy dcy_ds)
          let dp_du := ivAdd (ivMul dp_dcx dcx_du) (ivMul dp_dcy dcy_du)
          let dp_dv := ivAdd (ivMul dp_dcx dcx_dv) (ivMul dp_dcy dcy_dv)
          let dp_dt := ivMulPos (ivAdd (ivNeg tp) (ivMul kap h)) f2
          let Hp := ivMulPos rho C2QT
          let rH := ivMul rho H
          let dP_drho := ivScaleNat (ivMul r2 V) 24
          let dP_drho := ivSub dP_drho
            (ivScaleNat (ivAdd (ivScaleNat rH 8) (ivScaleNat (ivMul r2 Hp) 4)) Az)
          let dP_drho := ivSub dP_drho
            (ivScaleNat (ivAdd (ivScaleNat H2 6) (ivScaleNat (ivMul rH Hp) 12)) Bz)
          let dP_drho := ivSub dP_drho (ivScaleNat (ivMul H2 Hp) (Nat.mul 9 Cz))
          let dPs := ivAdd (ivMul r8 (ivMulPos scTerm C3T2)) (ivMul dP_drho dp_ds)
          let dPu := ivAdd (ivMul r8 (ivNeg (ivMulPos (ivSub (ivScaleNat c3 Cz) (ivScaleInt s3 Fz)) C9_2T3)))
            (ivMul dP_drho dp_du)
          let dPv := ivAdd (ivMul r8 (ivMulPos (ivAdd (ivScaleNat s3 Cz) (ivScaleInt c3 Fz)) C9_2T3))
            (ivMul dP_drho dp_dv)
          let dPd := ivMul dP_drho dp_dcx
          let dVt := ivMulPos
            (ivAdd
              (ivMulPos (ivMul s (ivNeg (ivAdd (ivScaleNat s2 (Nat.mul 2 Bz)) (ivScaleInt c2 (intMulNat Ez 2))))) C3T2)
              (ivMulPos (ivAdd (ivScaleNat di (Nat.mul 3 Cz)) (ivScaleInt dr (intMulNat Fz 3))) C9_2T3))
            f2
          let dPt := ivAdd (ivMul r8 dVt) (ivMul dP_drho dp_dt)
          (dPs, dPu, dPv, dPd, dPt)
      let g0 := ivMulPos dP_ds S_W
      let g1 := ivMulPos dP_du U_W
      let g2 := ivMulPos dP_dv V_W
      let (c0, e0) := baumannMax u0 g0
      let (c1, e1) := baumannMax u1 g1
      let (c2p, e2) := baumannMax u2 g2
      let (cd, ed) := baumannMax dIv dP_dd
      let (ct, et) := baumannMax tau dP_dt
      let sm := ivAdd S_LO (ivMulPos (c0, c0) S_W)
      let um := ivMulPos (c1, c1) U_W
      let vm := ivMulPos (c2p, c2p) V_W
      let (exm, eym, _) := arcUnitVal arcId (ct, ct)
      let rhom :=
        match useFixedRho with
        | true => fixedRho
        | false =>
          let (cxm, cym) := centerW26Val sm um vm
          (polarPHiVal (ivAdd cxm (cd, cd)) cym exm eym).1
      let Pm := evalP2ValPre sm um vm exm eym rhom Az Bz Cz Ez Fz NzIv
      let err := Nat.add (Nat.add (Nat.add e0 e1) (Nat.add e2 ed)) et
      intBlt (intAdd Pm.2 (.ofNat err)) 0
  | _, _, _ => false


abbrev Jet6 := Iv × Iv × Iv × Iv × Iv × Iv × Iv
abbrev CJet6 := Jet6 × Jet6

def j6Const (v : Iv) : Jet6 :=
  (v, ZERO_IV, ZERO_IV, ZERO_IV, ZERO_IV, ZERO_IV, ZERO_IV)

def j6Var0 (v : Iv) : Jet6 :=
  (v, ONE_IV, ZERO_IV, ZERO_IV, ZERO_IV, ZERO_IV, ZERO_IV)

def j6Var1 (v : Iv) : Jet6 :=
  (v, ZERO_IV, ONE_IV, ZERO_IV, ZERO_IV, ZERO_IV, ZERO_IV)

def j6Add (a b : Jet6) : Jet6 :=
  (ivAdd a.1 b.1, ivAdd a.2.1 b.2.1, ivAdd a.2.2.1 b.2.2.1, ivAdd a.2.2.2.1 b.2.2.2.1,
   ivAdd a.2.2.2.2.1 b.2.2.2.2.1, ivAdd a.2.2.2.2.2.1 b.2.2.2.2.2.1, ivAdd a.2.2.2.2.2.2 b.2.2.2.2.2.2)

def j6Sub (a b : Jet6) : Jet6 :=
  (ivSub a.1 b.1, ivSub a.2.1 b.2.1, ivSub a.2.2.1 b.2.2.1, ivSub a.2.2.2.1 b.2.2.2.1,
   ivSub a.2.2.2.2.1 b.2.2.2.2.1, ivSub a.2.2.2.2.2.1 b.2.2.2.2.2.1, ivSub a.2.2.2.2.2.2 b.2.2.2.2.2.2)

def j6Neg (a : Jet6) : Jet6 :=
  (ivNeg a.1, ivNeg a.2.1, ivNeg a.2.2.1, ivNeg a.2.2.2.1,
   ivNeg a.2.2.2.2.1, ivNeg a.2.2.2.2.2.1, ivNeg a.2.2.2.2.2.2)

def j6ScaleInt (a : Jet6) (k : Int) : Jet6 :=
  (ivScaleInt a.1 k, ivScaleInt a.2.1 k, ivScaleInt a.2.2.1 k, ivScaleInt a.2.2.2.1 k,
   ivScaleInt a.2.2.2.2.1 k, ivScaleInt a.2.2.2.2.2.1 k, ivScaleInt a.2.2.2.2.2.2 k)

def j6ScalePos (a : Jet6) (c : Iv) : Jet6 :=
  (ivMulPos a.1 c, ivMulPos a.2.1 c, ivMulPos a.2.2.1 c, ivMulPos a.2.2.2.1 c,
   ivMulPos a.2.2.2.2.1 c, ivMulPos a.2.2.2.2.2.1 c, ivMulPos a.2.2.2.2.2.2 c)

def j6Mul (a b : Jet6) : Jet6 :=
  (ivMul a.1 b.1,
   ivAdd (ivMul a.1 b.2.1) (ivMul b.1 a.2.1),
   ivAdd (ivMul a.1 b.2.2.1) (ivMul b.1 a.2.2.1),
   ivAdd (ivMul a.1 b.2.2.2.1) (ivMul b.1 a.2.2.2.1),
   ivAdd (ivMul a.1 b.2.2.2.2.1) (ivMul b.1 a.2.2.2.2.1),
   ivAdd (ivMul a.1 b.2.2.2.2.2.1) (ivMul b.1 a.2.2.2.2.2.1),
   ivAdd (ivMul a.1 b.2.2.2.2.2.2) (ivMul b.1 a.2.2.2.2.2.2))

def j6Sq (a : Jet6) : Jet6 :=
  let a2 := ivScaleInt a.1 2
  (ivSq a.1,
   ivMul a2 a.2.1, ivMul a2 a.2.2.1, ivMul a2 a.2.2.2.1,
   ivMul a2 a.2.2.2.2.1, ivMul a2 a.2.2.2.2.2.1, ivMul a2 a.2.2.2.2.2.2)

def j6Inv (a : Jet6) : Jet6 :=
  let iv := ivInv a.1
  let f := ivNeg (ivSq iv)
  (iv,
   ivMul f a.2.1, ivMul f a.2.2.1, ivMul f a.2.2.2.1,
   ivMul f a.2.2.2.2.1, ivMul f a.2.2.2.2.2.1, ivMul f a.2.2.2.2.2.2)

def cj6Add (a b : CJet6) : CJet6 := (j6Add a.1 b.1, j6Add a.2 b.2)
def cj6Sub (a b : CJet6) : CJet6 := (j6Sub a.1 b.1, j6Sub a.2 b.2)
def cj6Mul (a b : CJet6) : CJet6 :=
  (j6Sub (j6Mul a.1 b.1) (j6Mul a.2 b.2), j6Add (j6Mul a.1 b.2) (j6Mul a.2 b.1))
def cj6MulConj (a b : CJet6) : CJet6 :=
  (j6Add (j6Mul a.1 b.1) (j6Mul a.2 b.2), j6Sub (j6Mul a.2 b.1) (j6Mul a.1 b.2))
def cj6Sq (a : CJet6) : CJet6 :=
  (j6Sub (j6Sq a.1) (j6Sq a.2), j6ScaleInt (j6Mul a.1 a.2) 2)
def cj6ScalePos (a : CJet6) (c : Iv) : CJet6 := (j6ScalePos a.1 c, j6ScalePos a.2 c)


abbrev Jet4 := Iv × Iv × Iv × Iv × Iv
abbrev CJet4 := Jet4 × Jet4

def j4Add (a b : Jet4) : Jet4 :=
  (ivAdd a.1 b.1, ivAdd a.2.1 b.2.1, ivAdd a.2.2.1 b.2.2.1, ivAdd a.2.2.2.1 b.2.2.2.1, ivAdd a.2.2.2.2 b.2.2.2.2)

def j4Sub (a b : Jet4) : Jet4 :=
  (ivSub a.1 b.1, ivSub a.2.1 b.2.1, ivSub a.2.2.1 b.2.2.1, ivSub a.2.2.2.1 b.2.2.2.1, ivSub a.2.2.2.2 b.2.2.2.2)

def j4ScaleNat (a : Jet4) (k : Nat) : Jet4 :=
  (ivScaleNat a.1 k, ivScaleNat a.2.1 k, ivScaleNat a.2.2.1 k, ivScaleNat a.2.2.2.1 k, ivScaleNat a.2.2.2.2 k)

def j4Div2 (a : Jet4) : Jet4 :=
  (ivDiv2 a.1, ivDiv2 a.2.1, ivDiv2 a.2.2.1, ivDiv2 a.2.2.2.1, ivDiv2 a.2.2.2.2)

def j4Div8 (a : Jet4) : Jet4 :=
  (ivDiv8 a.1, ivDiv8 a.2.1, ivDiv8 a.2.2.1, ivDiv8 a.2.2.2.1, ivDiv8 a.2.2.2.2)

def j4Mul (a b : Jet4) : Jet4 :=
  (ivMul a.1 b.1,
   ivAdd (ivMul a.1 b.2.1) (ivMul b.1 a.2.1),
   ivAdd (ivMul a.1 b.2.2.1) (ivMul b.1 a.2.2.1),
   ivAdd (ivMul a.1 b.2.2.2.1) (ivMul b.1 a.2.2.2.1),
   ivAdd (ivMul a.1 b.2.2.2.2) (ivMul b.1 a.2.2.2.2))

def j4MulSparse (a0 a3 a4 : Iv) (b : Jet4) : Jet4 :=
  (ivMul a0 b.1,
   ivMul a0 b.2.1,
   ivMul a0 b.2.2.1,
   ivAdd (ivMul a0 b.2.2.2.1) (ivMul b.1 a3),
   ivAdd (ivMul a0 b.2.2.2.2) (ivMul b.1 a4))

def j4Sq (a : Jet4) : Jet4 :=
  let a2 := ivScaleNat a.1 2
  (ivSq a.1, ivMul a2 a.2.1, ivMul a2 a.2.2.1, ivMul a2 a.2.2.2.1, ivMul a2 a.2.2.2.2)

def j4Inv (a : Jet4) : Jet4 :=
  let iv := ivInv a.1
  let f := ivNeg (ivSq iv)
  (iv, ivMul f a.2.1, ivMul f a.2.2.1, ivMul f a.2.2.2.1, ivMul f a.2.2.2.2)

def cj4Sub (a b : CJet4) : CJet4 := (j4Sub a.1 b.1, j4Sub a.2 b.2)
def cj4Mul (a b : CJet4) : CJet4 :=
  (j4Sub (j4Mul a.1 b.1) (j4Mul a.2 b.2), j4Add (j4Mul a.1 b.2) (j4Mul a.2 b.1))
def cj4Sq (a : CJet4) : CJet4 :=
  (j4Sub (j4Sq a.1) (j4Sq a.2), j4ScaleNat (j4Mul a.1 a.2) 2)
def cj4Div2 (a : CJet4) : CJet4 := (j4Div2 a.1, j4Div2 a.2)
def cj4Div8 (a : CJet4) : CJet4 := (j4Div8 a.1, j4Div8 a.2)

def evalBEVal (s u v e1x e1y p1 e2x e2y p2 : Iv) : Iv × Bool :=
  match intBle p1.1 0 || intBle p2.1 0 with
  | true => (ZERO_IV, false)
  | false =>
    let A1 := ivAdd (ivMulPos (ivInv p1) T_IV) (ivMulPos p1 QT_IV)
    let A2 := ivAdd (ivMulPos (ivInv p2) T_IV) (ivMulPos p2 QT_IV)
    let al1 : CIv := (ivMul A1 e1x, ivNeg (ivMul A1 e1y))
    let al2 : CIv := (ivMul A2 e2x, ivNeg (ivMul A2 e2y))
    let ga1 : CIv := (ivMulPos (ivSub (ivSq e1x) (ivSq e1y)) Q_IV,
      ivMulPos (ivNeg (ivScaleNat (ivMul e1x e1y) 2)) Q_IV)
    let ga2 : CIv := (ivMulPos (ivSub (ivSq e2x) (ivSq e2y)) Q_IV,
      ivMulPos (ivNeg (ivScaleNat (ivMul e2x e2y) 2)) Q_IV)
    let D := cSub al1 al2
    let S := cAdd al1 al2
    let gp := cAdd ga1 ga2
    let gm := cSub ga1 ga2
    let den := ivAdd (ivSq D.1) (ivSq D.2)
    match intBle den.1 0 with
    | true => (ZERO_IV, false)
    | false =>
      let rho := cScalePos (cMulConj gm D) (ivInv den)
      let Q1 := cSub (cDiv2 S) rho
      let E := cSub (cDiv2 gp) (cMul rho Q1)
      let D2_8 := cDiv8 (cSq D)
      let gm11 : CIv := (ivAdd (ivSub (ivMulPos s T2_IV) D2_8.1) E.1, ivAdd (ivNeg D2_8.2) E.2)
      let tdq := cMul D2_8 Q1
      let tre := cMul rho E
      let gm21 : CIv := (ivAdd (ivSub (ivNeg (ivMulPos u T3_IV)) tdq.1) tre.1,
        ivAdd (ivSub (ivNeg (ivMulPos v T3_IV)) tdq.2) tre.2)
      let n1 := ivAdd (ivSq gm11.1) (ivSq gm11.2)
      let n2 := ivAdd (ivSq gm21.1) (ivSq gm21.2)
      (ivSub (ivAdd n1 (ivScaleNat n2 2)) ONE_IV, true)

def evalBECoreJet6 (sJ uJ vJ : Jet6) (al1 al2 ga1 ga2 : CJet6) : Jet6 × Bool :=
  let D := cj6Sub al1 al2
  let S := cj6Add al1 al2
  let gp := cj6Add ga1 ga2
  let gm := cj6Sub ga1 ga2
  let den := j6Add (j6Sq D.1) (j6Sq D.2)
  if den.1.1 ≤ 0 then (j6Const ZERO_IV, false)
  else
    let invDen := j6Inv den
    let gmD := cj6MulConj gm D
    let rho : CJet6 := (j6Mul gmD.1 invDen, j6Mul gmD.2 invDen)
    let Q1 := cj6Sub (cj6ScalePos S C1_2) rho
    let E := cj6Sub (cj6ScalePos gp C1_2) (cj6Mul rho Q1)
    let D2_8 := cj6ScalePos (cj6Sq D) C1_8
    let gm11 : CJet6 := (j6Add (j6Sub (j6ScalePos sJ T2_IV) D2_8.1) E.1,
      j6Add (j6Neg D2_8.2) E.2)
    let tdq := cj6Mul D2_8 Q1
    let tre := cj6Mul rho E
    let gm21 : CJet6 := (j6Add (j6Sub (j6Neg (j6ScalePos uJ T3_IV)) tdq.1) tre.1,
      j6Add (j6Sub (j6Neg (j6ScalePos vJ T3_IV)) tdq.2) tre.2)
    let n1 := j6Add (j6Sq gm11.1) (j6Sq gm11.2)
    let n2 := j6Add (j6Sq gm21.1) (j6Sq gm21.2)
    (j6Sub (j6Add n1 (j6ScaleInt n2 2)) (j6Const ONE_IV), true)

def evalBEGammaJet4 (s u v : Iv) (D S : CJet4)
    (ga1r ga1i ga2r ga2i g1r3 g1i3 g2r4 g2i4 : Iv) :
    (Jet4 × Jet4 × Jet4 × Jet4) × Bool :=
  let den := j4Add (j4Sq D.1) (j4Sq D.2)
  match intBle den.1.1 0 with
  | true =>
    let z : Jet4 := (ZERO_IV, ZERO_IV, ZERO_IV, ZERO_IV, ZERO_IV)
    ((z, z, z, z), false)
  | false =>
    let invDen := j4Inv den
    let gmr0 := ivSub ga1r ga2r
    let gmi0 := ivSub ga1i ga2i
    let gmD1 := j4Add (j4MulSparse gmr0 g1r3 (ivNeg g2r4) D.1) (j4MulSparse gmi0 g1i3 (ivNeg g2i4) D.2)
    let gmD2 := j4Sub (j4MulSparse gmi0 g1i3 (ivNeg g2i4) D.1) (j4MulSparse gmr0 g1r3 (ivNeg g2r4) D.2)
    let rho : CJet4 := (j4Mul gmD1 invDen, j4Mul gmD2 invDen)
    let Q1 := cj4Sub (cj4Div2 S) rho
    let rQ := cj4Mul rho Q1
    let E : CJet4 :=
      ((ivSub (ivDiv2 (ivAdd ga1r ga2r)) rQ.1.1, ivNeg rQ.1.2.1, ivNeg rQ.1.2.2.1,
        ivSub (ivDiv2 g1r3) rQ.1.2.2.2.1, ivSub (ivDiv2 g2r4) rQ.1.2.2.2.2),
       (ivSub (ivDiv2 (ivAdd ga1i ga2i)) rQ.2.1, ivNeg rQ.2.2.1, ivNeg rQ.2.2.2.1,
        ivSub (ivDiv2 g1i3) rQ.2.2.2.2.1, ivSub (ivDiv2 g2i4) rQ.2.2.2.2.2))
    let D2_8 := cj4Div8 (cj4Sq D)
    let sT2 := ivMulPos s T2_IV
    let g11r : Jet4 :=
      (ivAdd (ivSub sT2 D2_8.1.1) E.1.1, ivSub E.1.2.1 D2_8.1.2.1, ivSub E.1.2.2.1 D2_8.1.2.2.1,
       ivSub E.1.2.2.2.1 D2_8.1.2.2.2.1, ivSub E.1.2.2.2.2 D2_8.1.2.2.2.2)
    let g11i : Jet4 := j4Sub E.2 D2_8.2
    let tdq := cj4Mul D2_8 Q1
    let tre := cj4Mul rho E
    let uT3 := ivNeg (ivMulPos u T3_IV)
    let vT3 := ivNeg (ivMulPos v T3_IV)
    let g21r : Jet4 :=
      (ivAdd (ivSub uT3 tdq.1.1) tre.1.1, ivSub tre.1.2.1 tdq.1.2.1, ivSub tre.1.2.2.1 tdq.1.2.2.1,
       ivSub tre.1.2.2.2.1 tdq.1.2.2.2.1, ivSub tre.1.2.2.2.2 tdq.1.2.2.2.2)
    let g21i : Jet4 :=
      (ivAdd (ivSub vT3 tdq.2.1) tre.2.1, ivSub tre.2.2.1 tdq.2.2.1, ivSub tre.2.2.2.1 tdq.2.2.2.1,
       ivSub tre.2.2.2.2.1 tdq.2.2.2.2.1, ivSub tre.2.2.2.2.2 tdq.2.2.2.2.2)
    ((g11r, g11i, g21r, g21i), true)

def checkSlideBE6D (u0 u1 u2 dIv t1Iv t2Iv : Iv) : Bool :=
  let s := ivAdd S_LO (ivMulPos u0 S_W)
  let u := ivMulPos u1 U_W
  let v := ivMulPos u2 V_W
  let (cx, cy, (dcx_ds, dcx_du, dcx_dv), (dcy_ds, dcy_du, dcy_dv)) := centerW26Grad s u v
  let cx_d := ivAdd cx dIv
  let (e1x, e1y, inv_d1) := arcUnitVal 0 t1Iv
  let (e2x, e2y, inv_d2) := arcUnitVal 2 t2Iv
  let (p1, h1, tp1, tp1_2) := polarPHiVal cx_d cy e1x e1y
  let (p2, h2, tp2, tp2_2) := polarPHiVal cx_d cy e2x e2y
  match intBlt R2_IV.1 tp1_2.2 || intBlt R2_IV.1 tp2_2.2 ||
        intBle p1.1 0 || intBle M_IV.1 p1.2 || intBle p2.1 0 || intBle M_IV.1 p2.2 with
  | true => false
  | false =>
    let kap1 := ivNeg (ivMul (ivMulPos tp1 C1_R) (ivAdd ONE_IV (ivMulPos tp1_2 C1_2R2)))
    let dp1x := ivAdd e1x (ivMul kap1 e1y)
    let dp1y := ivSub e1y (ivMul kap1 e1x)
    let f1 := ivScaleNat inv_d1 2
    let dp1_4 := ivMulPos (ivAdd (ivNeg tp1) (ivMul kap1 h1)) f1
    let kap2 := ivNeg (ivMul (ivMulPos tp2 C1_R) (ivAdd ONE_IV (ivMulPos tp2_2 C1_2R2)))
    let dp2x := ivAdd e2x (ivMul kap2 e2y)
    let dp2y := ivSub e2y (ivMul kap2 e2x)
    let f2 := ivScaleNat inv_d2 2
    let dp2_5 := ivMulPos (ivAdd (ivNeg tp2) (ivMul kap2 h2)) f2
    let ip1 := ivInv p1
    let ip2 := ivInv p2
    let A1 := ivAdd (ivMulPos ip1 T_IV) (ivMulPos p1 QT_IV)
    let A2 := ivAdd (ivMulPos ip2 T_IV) (ivMulPos p2 QT_IV)
    let dA1 := ivSub QT_IV (ivMulPos (ivSq ip1) T_IV)
    let dA2 := ivSub QT_IV (ivMulPos (ivSq ip2) T_IV)
    let dA1x := ivMul dA1 dp1x
    let dA1y := ivMul dA1 dp1y
    let dA1_4 := ivMul dA1 dp1_4
    let dA2x := ivMul dA2 dp2x
    let dA2y := ivMul dA2 dp2y
    let dA2_5 := ivMul dA2 dp2_5
    let de1x_4 := ivMulPos (ivNeg e1y) f1
    let de1y_4 := ivMulPos e1x f1
    let de2x_5 := ivMulPos (ivNeg e2y) f2
    let de2y_5 := ivMulPos e2x f2
    let a1r0 := ivMul A1 e1x
    let a1r1 := ivMul dA1x e1x
    let a1r2 := ivMul dA1y e1x
    let a1r3 := ivAdd (ivMul dA1_4 e1x) (ivMul A1 de1x_4)
    let a1i0 := ivNeg (ivMul A1 e1y)
    let a1i1 := ivNeg (ivMul dA1x e1y)
    let a1i2 := ivNeg (ivMul dA1y e1y)
    let a1i3 := ivNeg (ivAdd (ivMul dA1_4 e1y) (ivMul A1 de1y_4))
    let a2r0 := ivMul A2 e2x
    let a2r1 := ivMul dA2x e2x
    let a2r2 := ivMul dA2y e2x
    let a2r4 := ivAdd (ivMul dA2_5 e2x) (ivMul A2 de2x_5)
    let a2i0 := ivNeg (ivMul A2 e2y)
    let a2i1 := ivNeg (ivMul dA2x e2y)
    let a2i2 := ivNeg (ivMul dA2y e2y)
    let a2i4 := ivNeg (ivAdd (ivMul dA2_5 e2y) (ivMul A2 de2y_5))
    let D : CJet4 :=
      ((ivSub a1r0 a2r0, ivSub a1r1 a2r1, ivSub a1r2 a2r2, a1r3, ivNeg a2r4),
       (ivSub a1i0 a2i0, ivSub a1i1 a2i1, ivSub a1i2 a2i2, a1i3, ivNeg a2i4))
    let S : CJet4 :=
      ((ivAdd a1r0 a2r0, ivAdd a1r1 a2r1, ivAdd a1r2 a2r2, a1r3, a2r4),
       (ivAdd a1i0 a2i0, ivAdd a1i1 a2i1, ivAdd a1i2 a2i2, a1i3, a2i4))
    let ga1r := ivMulPos (ivSub (ivSq e1x) (ivSq e1y)) Q_IV
    let ga1i := ivMulPos (ivNeg (ivScaleNat (ivMul e1x e1y) 2)) Q_IV
    let ga2r := ivMulPos (ivSub (ivSq e2x) (ivSq e2y)) Q_IV
    let ga2i := ivMulPos (ivNeg (ivScaleNat (ivMul e2x e2y) 2)) Q_IV
    let g1r3 := ivMulPos (ivScaleNat ga1i 2) f1
    let g1i3 := ivMulPos (ivNeg (ivScaleNat ga1r 2)) f1
    let g2r4 := ivMulPos (ivScaleNat ga2i 2) f2
    let g2i4 := ivMulPos (ivNeg (ivScaleNat ga2r 2)) f2
    let ((g11r, g11i, g21r, g21i), ok) :=
      evalBEGammaJet4 s u v D S ga1r ga1i ga2r ga2i g1r3 g1i3 g2r4 g2i4
    match ok with
    | false => false
    | true =>
      let g11r2 := ivScaleNat g11r.1 2
      let g11i2 := ivScaleNat g11i.1 2
      let g21r4 := ivScaleNat g21r.1 4
      let g21i4 := ivScaleNat g21i.1 4
      let g3 := ivAdd (ivAdd (ivMul g11r2 g11r.2.1) (ivMul g11i2 g11i.2.1))
        (ivAdd (ivMul g21r4 g21r.2.1) (ivMul g21i4 g21i.2.1))
      let g4 := ivAdd (ivAdd (ivMul g11r2 g11r.2.2.2.1) (ivMul g11i2 g11i.2.2.2.1))
        (ivAdd (ivMul g21r4 g21r.2.2.2.1) (ivMul g21i4 g21i.2.2.2.1))
      let g5 := ivAdd (ivAdd (ivMul g11r2 g11r.2.2.2.2) (ivMul g11i2 g11i.2.2.2.2))
        (ivAdd (ivMul g21r4 g21r.2.2.2.2) (ivMul g21i4 g21i.2.2.2.2))
      let g11r_ds := ivAdd T2_IV (ivAdd (ivMul g11r.2.1 dcx_ds) (ivMul g11r.2.2.1 dcy_ds))
      let g11i_ds := ivAdd (ivMul g11i.2.1 dcx_ds) (ivMul g11i.2.2.1 dcy_ds)
      let g21r_ds := ivAdd (ivMul g21r.2.1 dcx_ds) (ivMul g21r.2.2.1 dcy_ds)
      let g21i_ds := ivAdd (ivMul g21i.2.1 dcx_ds) (ivMul g21i.2.2.1 dcy_ds)
      let g0 := ivMulPos (ivAdd (ivAdd (ivMul g11r2 g11r_ds) (ivMul g11i2 g11i_ds))
        (ivAdd (ivMul g21r4 g21r_ds) (ivMul g21i4 g21i_ds))) S_W
      let g11r_du := ivAdd (ivMul g11r.2.1 dcx_du) (ivMul g11r.2.2.1 dcy_du)
      let g11i_du := ivAdd (ivMul g11i.2.1 dcx_du) (ivMul g11i.2.2.1 dcy_du)
      let g21r_du := ivAdd (ivNeg T3_IV) (ivAdd (ivMul g21r.2.1 dcx_du) (ivMul g21r.2.2.1 dcy_du))
      let g21i_du := ivAdd (ivMul g21i.2.1 dcx_du) (ivMul g21i.2.2.1 dcy_du)
      let g1 := ivMulPos (ivAdd (ivAdd (ivMul g11r2 g11r_du) (ivMul g11i2 g11i_du))
        (ivAdd (ivMul g21r4 g21r_du) (ivMul g21i4 g21i_du))) U_W
      let g11r_dv := ivAdd (ivMul g11r.2.1 dcx_dv) (ivMul g11r.2.2.1 dcy_dv)
      let g11i_dv := ivAdd (ivMul g11i.2.1 dcx_dv) (ivMul g11i.2.2.1 dcy_dv)
      let g21r_dv := ivAdd (ivMul g21r.2.1 dcx_dv) (ivMul g21r.2.2.1 dcy_dv)
      let g21i_dv := ivAdd (ivNeg T3_IV) (ivAdd (ivMul g21i.2.1 dcx_dv) (ivMul g21i.2.2.1 dcy_dv))
      let g2 := ivMulPos (ivAdd (ivAdd (ivMul g11r2 g11r_dv) (ivMul g11i2 g11i_dv))
        (ivAdd (ivMul g21r4 g21r_dv) (ivMul g21i4 g21i_dv))) V_W
      let (c0, e0) := baumannMin u0 g0
      let (c1, e1) := baumannMin u1 g1
      let (c2p, e2) := baumannMin u2 g2
      let (cd, ed) := baumannMin dIv g3
      let (ct1, et1) := baumannMin t1Iv g4
      let (ct2, et2) := baumannMin t2Iv g5
      let sm := ivAdd S_LO (ivMulPos (c0, c0) S_W)
      let um := ivMulPos (c1, c1) U_W
      let vm := ivMulPos (c2p, c2p) V_W
      let (cxm, cym) := centerW26Val sm um vm
      let cxm_d := ivAdd cxm (cd, cd)
      let (e1xm, e1ym, _) := arcUnitVal 0 (ct1, ct1)
      let (e2xm, e2ym, _) := arcUnitVal 2 (ct2, ct2)
      let p1m := (polarPHiVal cxm_d cym e1xm e1ym).1
      let p2m := (polarPHiVal cxm_d cym e2xm e2ym).1
      let (psim, okm) := evalBEVal sm um vm e1xm e1ym p1m e2xm e2ym p2m
      let err := Nat.add (Nat.add e0 e1) (Nat.add (Nat.add e2 ed) (Nat.add et1 et2))
      okm && intBlt (.ofNat err) psim.1

def checkM2Global : Bool :=
  let sQ : Iv := (S_LO.1, ivAdd S_LO S_W |>.2)
  let uQ : Iv := (0, U_W.2)
  let vQ : Iv := (0, V_W.2)
  let tauSym : Iv := (-TAUCAP_IV.2, TAUCAP_IV.2)
  let (e1x, e1y, _) := arcUnitVal 0 tauSym
  let (e2x, e2y, _) := arcUnitVal 2 tauSym
  let rRange : Iv := (RLO_IV.1, RHI_IV.2)
  let ip := ivInv rRange
  let A := ivAdd (ivMulPos ip T_IV) (ivMulPos rRange QT_IV)
  let dA := ivSub QT_IV (ivMulPos (ivSq ip) T_IV)
  let al1 : CJet6 :=
    ((ivMul A e1x, ivMul dA e1x, ZERO_IV, ZERO_IV, ZERO_IV, ZERO_IV, ZERO_IV),
     (ivNeg (ivMul A e1y), ivNeg (ivMul dA e1y), ZERO_IV, ZERO_IV, ZERO_IV, ZERO_IV, ZERO_IV))
  let al2 : CJet6 :=
    ((ivMul A e2x, ZERO_IV, ivMul dA e2x, ZERO_IV, ZERO_IV, ZERO_IV, ZERO_IV),
     (ivNeg (ivMul A e2y), ZERO_IV, ivNeg (ivMul dA e2y), ZERO_IV, ZERO_IV, ZERO_IV, ZERO_IV))
  let ga1 : CJet6 :=
    (j6Const (ivMulPos (ivSub (ivSq e1x) (ivSq e1y)) Q_IV),
     j6Const (ivMulPos (ivScaleInt (ivMul e1x e1y) (-2)) Q_IV))
  let ga2 : CJet6 :=
    (j6Const (ivMulPos (ivSub (ivSq e2x) (ivSq e2y)) Q_IV),
     j6Const (ivMulPos (ivScaleInt (ivMul e2x e2y) (-2)) Q_IV))
  let (psiJ, ok) := evalBECoreJet6 (j6Const sQ) (j6Const uQ) (j6Const vQ) al1 al2 ga1 ga2
  ok && psiJ.2.1.2 < 0 && psiJ.2.2.1.2 < 0


abbrev Box4 := (Nat × Nat) × (Nat × Nat) × (Nat × Nat) × (Nat × Nat)
abbrev Cmd4 := Nat × Int × Int × Int × Int

@[inline] def HALF_NEG_INT : Int := -134217728

def checkAcap4 (b : Box4) : Bool :=
  let lo0 := b.1.1
  let lo1 := b.2.1.1
  let lo2 := b.2.2.1.1
  let o2 := ONE_SQ_NAT
  let bs := Nat.sub (Nat.mul 12 o2) (Nat.mul lo0 lo0)
  Nat.ble (Nat.mul lo0 lo0) (Nat.mul 12 o2) &&
  Nat.ble (Nat.add (Nat.mul bs bs) 1)
    (Nat.mul (Nat.mul 144 o2) (Nat.add (Nat.mul lo1 lo1) (Nat.mul lo2 lo2)))

def checkCorner4 (b : Box4) : Bool :=
  Nat.ble (Nat.mul 255 ONE_NAT) (Nat.mul b.1.1 256) &&
  Nat.ble (Nat.mul (Nat.add b.2.1.1 b.2.1.2) 16) ONE_NAT &&
  Nat.ble (Nat.mul (Nat.add b.2.2.1.1 b.2.2.1.2) 16) ONE_NAT

def stepExt4 (arcId : Nat) (cmd : Cmd4) (stk : List Box4) : List Box4 × Bool :=
  match stk with
  | [] => ([], false)
  | b :: rest =>
    match cmd.1 with
    | 0 =>
      match Nat.beq (Nat.mod b.1.2 2) 0 with
      | false => ([], false)
      | true =>
        let hw := Nat.div b.1.2 2
        (((b.1.1, hw), b.2.1, b.2.2.1, b.2.2.2) ::
         ((Nat.add b.1.1 hw, hw), b.2.1, b.2.2.1, b.2.2.2) :: rest, true)
    | 1 =>
      match Nat.beq (Nat.mod b.2.1.2 2) 0 with
      | false => ([], false)
      | true =>
        let hw := Nat.div b.2.1.2 2
        ((b.1, (b.2.1.1, hw), b.2.2.1, b.2.2.2) ::
         (b.1, (Nat.add b.2.1.1 hw, hw), b.2.2.1, b.2.2.2) :: rest, true)
    | 2 =>
      match Nat.beq (Nat.mod b.2.2.1.2 2) 0 with
      | false => ([], false)
      | true =>
        let hw := Nat.div b.2.2.1.2 2
        ((b.1, b.2.1, (b.2.2.1.1, hw), b.2.2.2) ::
         (b.1, b.2.1, (Nat.add b.2.2.1.1 hw, hw), b.2.2.2) :: rest, true)
    | 3 =>
      match Nat.beq (Nat.mod b.2.2.2.2 2) 0 with
      | false => ([], false)
      | true =>
        let hw := Nat.div b.2.2.2.2 2
        ((b.1, b.2.1, b.2.2.1, (b.2.2.2.1, hw)) ::
         (b.1, b.2.1, b.2.2.1, (Nat.add b.2.2.2.1 hw, hw)) :: rest, true)
    | 4 => (rest, checkAcap4 b)
    | 5 => (rest, checkCorner4 b)
    | 6 =>
      let x0 : Iv := (.ofNat b.1.1, .ofNat (Nat.add b.1.1 b.1.2))
      let x1 : Iv := (.ofNat b.2.1.1, .ofNat (Nat.add b.2.1.1 b.2.1.2))
      let x2 : Iv := (.ofNat b.2.2.1.1, .ofNat (Nat.add b.2.2.1.1 b.2.2.1.2))
      let tau : Iv := (intAdd (.ofNat b.2.2.2.1) HALF_NEG_INT,
        intAdd (.ofNat (Nat.add b.2.2.2.1 b.2.2.2.2)) HALF_NEG_INT)
      (rest, checkExtF2 arcId x0 x1 x2 tau cmd.2.1 cmd.2.2.1 cmd.2.2.2.1 cmd.2.2.2.2)
    | _ => ([], false)

def runExt4Chunk (arcId : Nat) : List Cmd4 → List Box4 → List Box4 × Bool
  | [], stk => (stk, true)
  | c :: cs, stk =>
    let (stk', ok) := stepExt4 arcId c stk
    match ok with
    | true => runExt4Chunk arcId cs stk'
    | false => ([], false)

def runExt4Chunks (arcId : Nat) : List (List Cmd4) → List Box4 → List Box4 × Bool
  | [], stk => (stk, true)
  | ch :: chs, stk =>
    let (stk', ok) := runExt4Chunk arcId ch stk
    match ok with
    | true => runExt4Chunks arcId chs stk'
    | false => ([], false)

def checkExt4Shard (arcId : Nat) (root : Box4) (chunks : List (List Cmd4)) : Bool :=
  let (stk', ok) := runExt4Chunks arcId chunks [root]
  ok && stk'.isEmpty


abbrev Box5 := (Nat × Nat) × (Nat × Nat) × (Nat × Nat) × (Int × Nat) × (Int × Nat)
abbrev Cmd5 := Nat × Int × Int × Int × Int

def step5D (arcId : Nat) (cmd : Cmd5) (stk : List Box5) : List Box5 × Bool :=
  match stk with
  | [] => ([], false)
  | b :: rest =>
    match cmd.1 with
    | 0 =>
      match Nat.beq (Nat.mod b.1.2 2) 0 with
      | false => ([], false)
      | true =>
        let hw := Nat.div b.1.2 2
        (((b.1.1, hw), b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2) ::
         ((Nat.add b.1.1 hw, hw), b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2) :: rest, true)
    | 1 =>
      match Nat.beq (Nat.mod b.2.1.2 2) 0 with
      | false => ([], false)
      | true =>
        let hw := Nat.div b.2.1.2 2
        ((b.1, (b.2.1.1, hw), b.2.2.1, b.2.2.2.1, b.2.2.2.2) ::
         (b.1, (Nat.add b.2.1.1 hw, hw), b.2.2.1, b.2.2.2.1, b.2.2.2.2) :: rest, true)
    | 2 =>
      match Nat.beq (Nat.mod b.2.2.1.2 2) 0 with
      | false => ([], false)
      | true =>
        let hw := Nat.div b.2.2.1.2 2
        ((b.1, b.2.1, (b.2.2.1.1, hw), b.2.2.2.1, b.2.2.2.2) ::
         (b.1, b.2.1, (Nat.add b.2.2.1.1 hw, hw), b.2.2.2.1, b.2.2.2.2) :: rest, true)
    | 3 =>
      match Nat.beq (Nat.mod b.2.2.2.1.2 2) 0 with
      | false => ([], false)
      | true =>
        let hw := Nat.div b.2.2.2.1.2 2
        ((b.1, b.2.1, b.2.2.1, (b.2.2.2.1.1, hw), b.2.2.2.2) ::
         (b.1, b.2.1, b.2.2.1, (intAdd b.2.2.2.1.1 (.ofNat hw), hw), b.2.2.2.2) :: rest, true)
    | 4 =>
      match Nat.beq (Nat.mod b.2.2.2.2.2 2) 0 with
      | false => ([], false)
      | true =>
        let hw := Nat.div b.2.2.2.2.2 2
        ((b.1, b.2.1, b.2.2.1, b.2.2.2.1, (b.2.2.2.2.1, hw)) ::
         (b.1, b.2.1, b.2.2.1, b.2.2.2.1, (intAdd b.2.2.2.2.1 (.ofNat hw), hw)) :: rest, true)
    | 5 =>
      let u0 : Iv := (.ofNat b.1.1, .ofNat (Nat.add b.1.1 b.1.2))
      let u1 : Iv := (.ofNat b.2.1.1, .ofNat (Nat.add b.2.1.1 b.2.1.2))
      let u2 : Iv := (.ofNat b.2.2.1.1, .ofNat (Nat.add b.2.2.1.1 b.2.2.1.2))
      let dIv : Iv := (b.2.2.2.1.1, intAdd b.2.2.2.1.1 (.ofNat b.2.2.2.1.2))
      let tIv : Iv := (b.2.2.2.2.1, intAdd b.2.2.2.2.1 (.ofNat b.2.2.2.2.2))
      (rest, checkCornerRay5D arcId u0 u1 u2 dIv tIv cmd.2.1 cmd.2.2.1 cmd.2.2.2.1 cmd.2.2.2.2 false ZERO_IV)
    | _ => ([], false)

def run5DChunk (arcId : Nat) : List Cmd5 → List Box5 → List Box5 × Bool
  | [], stk => (stk, true)
  | c :: cs, stk =>
    let (stk', ok) := step5D arcId c stk
    match ok with
    | true => run5DChunk arcId cs stk'
    | false => ([], false)

def run5DChunks (arcId : Nat) : List (List Cmd5) → List Box5 → List Box5 × Bool
  | [], stk => (stk, true)
  | ch :: chs, stk =>
    let (stk', ok) := run5DChunk arcId ch stk
    match ok with
    | true => run5DChunks arcId chs stk'
    | false => ([], false)

def check5DShard (arcId : Nat) (root : Box5) (chunks : List (List Cmd5)) : Bool :=
  let (stk', ok) := run5DChunks arcId chunks [root]
  ok && stk'.isEmpty


abbrev Box6 := (Nat × Nat) × (Nat × Nat) × (Nat × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat)
abbrev Cmd6 := Nat × Int × Int × Int × Int

def step6D (cmd : Cmd6) (stk : List Box6) : List Box6 × Bool :=
  match stk with
  | [] => ([], false)
  | b :: rest =>
    match cmd.1 with
    | 0 =>
      match Nat.beq (Nat.mod b.1.2 2) 0 with
      | false => ([], false)
      | true =>
        let hw := Nat.div b.1.2 2
        (((b.1.1, hw), b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2) ::
         ((Nat.add b.1.1 hw, hw), b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2) :: rest, true)
    | 1 =>
      match Nat.beq (Nat.mod b.2.1.2 2) 0 with
      | false => ([], false)
      | true =>
        let hw := Nat.div b.2.1.2 2
        ((b.1, (b.2.1.1, hw), b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2) ::
         (b.1, (Nat.add b.2.1.1 hw, hw), b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2) :: rest, true)
    | 2 =>
      match Nat.beq (Nat.mod b.2.2.1.2 2) 0 with
      | false => ([], false)
      | true =>
        let hw := Nat.div b.2.2.1.2 2
        ((b.1, b.2.1, (b.2.2.1.1, hw), b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2) ::
         (b.1, b.2.1, (Nat.add b.2.2.1.1 hw, hw), b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2) :: rest, true)
    | 3 =>
      match Nat.beq (Nat.mod b.2.2.2.1.2 2) 0 with
      | false => ([], false)
      | true =>
        let hw := Nat.div b.2.2.2.1.2 2
        ((b.1, b.2.1, b.2.2.1, (b.2.2.2.1.1, hw), b.2.2.2.2.1, b.2.2.2.2.2) ::
         (b.1, b.2.1, b.2.2.1, (intAdd b.2.2.2.1.1 (.ofNat hw), hw), b.2.2.2.2.1, b.2.2.2.2.2) :: rest, true)
    | 4 =>
      match Nat.beq (Nat.mod b.2.2.2.2.1.2 2) 0 with
      | false => ([], false)
      | true =>
        let hw := Nat.div b.2.2.2.2.1.2 2
        ((b.1, b.2.1, b.2.2.1, b.2.2.2.1, (b.2.2.2.2.1.1, hw), b.2.2.2.2.2) ::
         (b.1, b.2.1, b.2.2.1, b.2.2.2.1, (intAdd b.2.2.2.2.1.1 (.ofNat hw), hw), b.2.2.2.2.2) :: rest, true)
    | 5 =>
      match Nat.beq (Nat.mod b.2.2.2.2.2.2 2) 0 with
      | false => ([], false)
      | true =>
        let hw := Nat.div b.2.2.2.2.2.2 2
        ((b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, (b.2.2.2.2.2.1, hw)) ::
         (b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, (intAdd b.2.2.2.2.2.1 (.ofNat hw), hw)) :: rest, true)
    | 6 =>
      let u0 : Iv := (.ofNat b.1.1, .ofNat (Nat.add b.1.1 b.1.2))
      let u1 : Iv := (.ofNat b.2.1.1, .ofNat (Nat.add b.2.1.1 b.2.1.2))
      let u2 : Iv := (.ofNat b.2.2.1.1, .ofNat (Nat.add b.2.2.1.1 b.2.2.1.2))
      let dIv : Iv := (b.2.2.2.1.1, intAdd b.2.2.2.1.1 (.ofNat b.2.2.2.1.2))
      let t1Iv : Iv := (b.2.2.2.2.1.1, intAdd b.2.2.2.2.1.1 (.ofNat b.2.2.2.2.1.2))
      (rest, checkCornerRay5D 0 u0 u1 u2 dIv t1Iv cmd.2.1 cmd.2.2.1 cmd.2.2.2.1 cmd.2.2.2.2 false ZERO_IV)
    | 7 =>
      let u0 : Iv := (.ofNat b.1.1, .ofNat (Nat.add b.1.1 b.1.2))
      let u1 : Iv := (.ofNat b.2.1.1, .ofNat (Nat.add b.2.1.1 b.2.1.2))
      let u2 : Iv := (.ofNat b.2.2.1.1, .ofNat (Nat.add b.2.2.1.1 b.2.2.1.2))
      let dIv : Iv := (b.2.2.2.1.1, intAdd b.2.2.2.1.1 (.ofNat b.2.2.2.1.2))
      let t2Iv : Iv := (b.2.2.2.2.2.1, intAdd b.2.2.2.2.2.1 (.ofNat b.2.2.2.2.2.2))
      (rest, checkCornerRay5D 2 u0 u1 u2 dIv t2Iv cmd.2.1 cmd.2.2.1 cmd.2.2.2.1 cmd.2.2.2.2 false ZERO_IV)
    | 8 =>
      let u0 : Iv := (.ofNat b.1.1, .ofNat (Nat.add b.1.1 b.1.2))
      let u1 : Iv := (.ofNat b.2.1.1, .ofNat (Nat.add b.2.1.1 b.2.1.2))
      let u2 : Iv := (.ofNat b.2.2.1.1, .ofNat (Nat.add b.2.2.1.1 b.2.2.1.2))
      let dIv : Iv := (b.2.2.2.1.1, intAdd b.2.2.2.1.1 (.ofNat b.2.2.2.1.2))
      let t1Iv : Iv := (b.2.2.2.2.1.1, intAdd b.2.2.2.2.1.1 (.ofNat b.2.2.2.2.1.2))
      let t2Iv : Iv := (b.2.2.2.2.2.1, intAdd b.2.2.2.2.2.1 (.ofNat b.2.2.2.2.2.2))
      (rest, checkSlideBE6D u0 u1 u2 dIv t1Iv t2Iv)
    | _ => ([], false)

def run6DChunk : List Cmd6 → List Box6 → List Box6 × Bool
  | [], stk => (stk, true)
  | c :: cs, stk =>
    let (stk', ok) := step6D c stk
    match ok with
    | true => run6DChunk cs stk'
    | false => ([], false)

def run6DChunks : List (List Cmd6) → List Box6 → List Box6 × Bool
  | [], stk => (stk, true)
  | ch :: chs, stk =>
    let (stk', ok) := run6DChunk ch stk
    match ok with
    | true => run6DChunks chs stk'
    | false => ([], false)

def check6DShard (root : Box6) (chunks : List (List Cmd6)) : Bool :=
  let (stk', ok) := run6DChunks chunks [root]
  ok && stk'.isEmpty

theorem checkM2Global_true : checkM2Global = true := by decide

theorem checkC1_true :
    checkCornerRay5D 1 (0, ONE) (0, ONE) (0, ONE) ZERO_IV (-TAUCAP_IV.2, TAUCAP_IV.2) 256 (-1) 126 2 true C16_25 = true ∧
    checkCornerRay5D 3 (0, ONE) (0, ONE) (0, ONE) ZERO_IV (-TAUCAP_IV.2, TAUCAP_IV.2) 256 1 121 (-2) true C16_25 = true := by
  decide

theorem checkM1_true :
    checkCornerRay5D 0 (0, ONE) (0, ONE) (0, ONE) ZERO_IV (-TAUCAP_IV.2, TAUCAP_IV.2) 256 1 104 (-2) true RLO_IV = true ∧
    checkCornerRay5D 2 (0, ONE) (0, ONE) (0, ONE) ZERO_IV (-TAUCAP_IV.2, TAUCAP_IV.2) 256 (-1) 95 2 true RLO_IV = true := by
  decide

end C57c
