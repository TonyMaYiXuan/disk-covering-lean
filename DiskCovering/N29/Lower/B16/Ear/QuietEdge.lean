module

public import DiskCovering.N29.Lower.B16.Ear.QuietSkewBound
public import DiskCovering.N29.Lower.B16.SingleEarMatrix

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet.Grid
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (η)
open Exact.Interval Geometry.Circle.HarmonicCapTree DiskCovering.N29.Lower.Classification.TenInnerRadial Exact.Interval.ScalarTrigInterval DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.Classification.AnnularPrice B15.Classification.AnnularPrice DiskCovering.N29.Lower.B16.Classification.AnnularPrice DiskCovering.N29.Lower.Classification.AnnularPrice.Band
noncomputable section
def h : ℚ:=31/100
def totalRate : ℚ:=337/25
def rebate : ℚ:= -53/500
def bval (b : Bool) : ℚ:=if b then 1 else 0
def rate (l r : Bool) := η-h*(bval l+bval r)/2
def rule (l r : Bool) : Price := ⟨rate l r,totalRate-rate l r,0⟩

def levy (l r : Bool) (V W T : Bounds) := Id.run do
  if l=r then return 0
  let low:=zl V W T
  let B:=propose low (zu V W T)
  let L:=lowerRoot (max 0 low)
  let s:=if l then sinFloor V W T L B.cu else sinFloor W V T L B.cu
  return h*angleFloor s-loss low h

def sinLo (x : ℚ) : ℚ :=
  let x2 := x * x
  x * (1 - x2 * (1/6 - x2 * (1/120 - x2 / 5040)))

def sinHi (x : ℚ) : ℚ :=
  let x2 := x * x
  x * (1 - x2 * (1/6 - x2 / 120))

def cosLo (x : ℚ) : ℚ :=
  let x2 := x * x
  1 - x2 * (1/2 - x2 * (1/24 - x2 * (1/720 - x2 * (1/40320 - x2 / 3628800))))

def cosHi (x : ℚ) : ℚ :=
  let x2 := x * x
  1 - x2 * (1/2 - x2 * (1/24 - x2 * (1/720 - x2 * (1/40320 - x2 * (1/3628800 - x2 / 479001600)))))

def cosHi4 (x : ℚ) : ℚ :=
  let x2 := x * x
  1 - x2 / 2 + x2 * x2 / 24

def sqrtScaleFast : Nat := 1000000

def lowerRootFast (x : ℚ) : ℚ :=
  if x ≤ 0 then 0 else
  let whole := (x.num * ((sqrtScaleFast * sqrtScaleFast : Nat) : Int) / (x.den : Int)).toNat
  (Nat.sqrt whole : ℚ) / sqrtScaleFast

def upperRootFast (x : ℚ) : ℚ :=
  if x ≤ 0 then 0 else
  let whole := (x.num * ((sqrtScaleFast * sqrtScaleFast : Nat) : Int) / (x.den : Int)).toNat
  ((Nat.sqrt whole + 1 : Nat) : ℚ) / sqrtScaleFast

def qSqMinus1 : ℚ := q * q - 1
def inv2q : ℚ := 1 / (2 * q)
def minCosQ : ℚ := lowerRootFast (1 - 1 / (q * q))

def angleUpperFast (V : Bounds) : ℚ × ℚ :=
  let ratio (t : ℚ) := (t * t + qSqMinus1) * inv2q / t
  let c := if V.lo * V.lo ≤ qSqMinus1 ∧ qSqMinus1 ≤ V.hi * V.hi then minCosQ
           else min (ratio V.lo) (ratio V.hi)
  if 1 ≤ c then (c, 0) else
  let d := 1 - c
  let u2 := 2 * d + d * d / 3 + d * d * d / 10
  let u := upperRootFast u2 + 1 / 1000000
  (c, u)

def checkAngleFast (V : Bounds) (cu : ℚ × ℚ) : Bool :=
  let c := cu.1
  let u := cu.2
  let p := vertex V q c
  decide (0 < V.lo ∧ 0 ≤ tangent q c p V.lo ∧ 0 ≤ tangent q c p V.hi ∧
    0 ≤ u ∧ u ≤ 3 ∧ cosHi4 u ≤ c)

inductive CosTree where
  | leaf (lo cLo hi cHi : ℚ)
  | node (cMidLo cMidHi : ℚ) (left right : Thunk CosTree)

def mkCosTree : Nat → ℚ → ℚ → CosTree
  | 0, lo, hi => .leaf lo (cosLo lo) hi (cosHi hi)
  | k+1, lo, hi =>
    let mid := (lo + hi) / 2
    .node (cosLo mid) (cosHi mid) ⟨fun _ => mkCosTree k lo mid⟩ ⟨fun _ => mkCosTree k mid hi⟩

@[noinline] def cosTree17 : CosTree := mkCosTree 17 0 (1571/1000)

def findCosGe (c : ℚ) : Nat → CosTree → ℚ × ℚ
  | _, .leaf lo cLo _ _ => (lo, cLo)
  | 0, .node _ _ _ _ => (0, 1)
  | k+1, .node cMidLo _ left right =>
    if c ≤ cMidLo then findCosGe c k right.get else findCosGe c k left.get

def findCosLe (c : ℚ) : Nat → CosTree → ℚ × ℚ
  | _, .leaf _ _ hi cHi => (hi, cHi)
  | 0, .node _ _ _ _ => (1571/1000, cosHi (1571/1000))
  | k+1, .node _ cMidHi left right =>
    if cMidHi ≤ c then findCosLe c k left.get else findCosLe c k right.get

def sinHiSigned (x : ℚ) : ℚ := if 0 ≤ x then sinHi x else -(sinLo (-x))

inductive SinTree where
  | leaf (lo sinHiVal : ℚ)
  | node (sinMidHi : ℚ) (left right : Thunk SinTree)

def mkSinTreeSigned : Nat → ℚ → ℚ → SinTree
  | 0, lo, _ => .leaf lo (sinHiSigned lo)
  | k+1, lo, hi =>
    let mid := (lo + hi) / 2
    .node (sinHiSigned mid) ⟨fun _ => mkSinTreeSigned k lo mid⟩ ⟨fun _ => mkSinTreeSigned k mid hi⟩

@[noinline] def sinTree16 : SinTree := mkSinTreeSigned 16 (-157/100) (157/100)

def findSinTree (s : ℚ) : Nat → SinTree → ℚ
  | _, .leaf lo hiVal => if hiVal ≤ s then lo else -top
  | 0, .node _ _ _ => -top
  | k+1, .node midHi left right =>
    if midHi ≤ s then findSinTree s k right.get else findSinTree s k left.get

def angleFloorFast (s : ℚ) : ℚ := findSinTree s 16 sinTree16

def zlFast (V W T : Bounds) : ℚ :=
  let d := dl V W
  let s := max 0 (sinLo (T.lo / 2))
  d * d + 4 * (V.lo * W.lo) * (s * s)

def zuFast (V W T : Bounds) : ℚ :=
  let d := du V W
  let s := sinHi (T.hi / 2)
  d * d + 4 * (V.hi * W.hi) * (s * s)

def baseFast (slope : ℚ) (V W T : Bounds) : ℚ :=
  let p2 := V.lo * W.lo / 2
  let k := p2 - slope
  let lin := if 0 ≤ k then k * T.lo else k * T.hi
  lin + p2 * (sinLo T.hi - T.hi)

def numFast (V W T : Bounds) : ℚ :=
  let g := W.lo - V.hi
  if g ≤ 0 then g * cosHi4 (T.lo / 2) else g * (1 - T.hi * T.hi / 8)

def sinFloorFast (V W T : Bounds) (dl du : ℚ) : ℚ :=
  let x := numFast V W T
  let a := if x ≤ 0 then dl else du
  if 0 < a then x / a else -1

def cellTestCore (extra : ℚ) (l r : Bool) (rt slope rebTerm : ℚ)
    (fee : Thunk ℚ) (rowV : ℚ × ℚ) (okV : Thunk Bool)
    (rowW : ℚ × ℚ) (okW : Thunk Bool) (V W T : Bounds) : Bool :=
  decide (0 ≤ V.lo ∧ 0 ≤ W.lo ∧ 0 ≤ T.lo ∧ T.hi ≤ 1) &&
    let u := rowV.2 + rowW.2 + extra
    if decide (u < T.lo) && (okV.get && okW.get) then true
    else
      let T' : Bounds :=
        if decide (u < T.hi) && (okV.get && okW.get) then ⟨T.lo, u⟩ else T
      let low := zlFast V W T'
      if decide (4 < low) then true
      else
        let lsq := max 0 low
        let hsq := min 4 (zuFast V W T')
        let cu := upperRootFast hsq
        let cLo := lowerRootFast (1 - hsq / 4)
        let cHi := upperRootFast (1 - lsq / 4)
        let (aLo, cosALo) := if 1 ≤ cHi then (0, 1) else findCosGe cHi 17 cosTree17
        let (aHi, cosAHi) := if 1 ≤ cLo then (0, 1) else findCosLe cLo 17 cosTree17
        let lower := lowerRootFast lsq
        let skew := if l = r then 0 else
          let bound := if l then sinFloorFast V W T' lower cu else sinFloorFast W V T' lower cu
          h * angleFloorFast bound - loss low h
        let costVal := max (cu * (1 + cHi) / 2 + rt * aHi)
                           (cu * (1 - cLo) / 2 + rt * (piBounds.hi - aLo))
        decide (fee.get ≤ baseFast slope V W T' - costVal + skew + rebTerm) &&
          decide (0 ≤ cu ∧ hsq ≤ cu * cu ∧ 0 ≤ cLo ∧ cLo ≤ 1 ∧ 0 ≤ cHi ∧
            cLo * cLo ≤ 1 - hsq / 4 ∧ 1 - lsq / 4 ≤ cHi * cHi ∧
            0 ≤ aLo ∧ aLo ≤ 3 ∧ 0 ≤ aHi ∧ aHi ≤ 3 ∧
            (aLo = 0 ∨ cHi ≤ cosALo) ∧ cosAHi ≤ cLo ∧
            0 ≤ lower ∧ lower * lower ≤ lsq)

theorem cellTestCore_congr {extra : ℚ} {l r : Bool} {rt slope rebTerm : ℚ}
    {fee1 fee2 : Thunk ℚ} {rowV rowW : ℚ × ℚ}
    {okV1 okV2 okW1 okW2 : Thunk Bool} {V W T : Bounds}
    (hf : fee1.get = fee2.get) (hv : okV1.get = okV2.get) (hw : okW1.get = okW2.get) :
    cellTestCore extra l r rt slope rebTerm fee1 rowV okV1 rowW okW1 V W T =
      cellTestCore extra l r rt slope rebTerm fee2 rowV okV2 rowW okW2 V W T := by
  unfold cellTestCore
  simp only [hf, hv, hw]

def cellTest (extra : ℚ) (l r : Bool) (fee : ℚ) (V W T : Bounds) : Bool :=
  let rowV := angleUpperFast V
  let rowW := angleUpperFast W
  cellTestCore extra l r (rate l r) (totalRate - rate l r) (rebate * (bval l + bval r) / 2)
    (Thunk.pure fee) rowV ⟨fun _ => checkAngleFast V rowV⟩
    rowW ⟨fun _ => checkAngleFast W rowW⟩ V W T

def actual (l r : Bool) (v w δ D t : ℝ) :=
  v*w*Real.sin δ/2-apexCap D (rate l r)-(totalRate-(rate l r):ℚ)*δ+
    (if l=r then 0 else (h:ℝ)*(if l then t else -t)-skewAllowance (D^2) h)+
    ((rebate*(bval l+bval r)/2:ℚ):ℝ)

theorem cap_bound {s : ℚ} (sp:0≤s) {B : Band} (ok : valid B=true) {D : ℝ} (dp:0<D)
    (half : D/2≤1) (bin : (B.loSq:ℝ)≤D^2 ∧ D^2≤(B.hiSq:ℝ)) : apexCap D s≤(cost s B:ℝ) := by
  let φ:=Real.arcsin (D/2)
  obtain ⟨ub,cl,ch,below,above⟩:=band_enclosure ok dp.le half bin
  have cp : 0≤Real.cos φ:=Real.cos_arcsin_nonneg _
  have dc:=(of_decide_eq_true ok).1
  have rp:0≤(s:ℝ):=by exact_mod_cast sp
  have acute : (cu B:ℝ)*(1+(Cᵤ B:ℝ))/2+(s:ℝ)*(Aᵤ B:ℝ)≤(cost s B:ℝ):=by exact_mod_cast (le_max_left _ _ : _≤cost s B)
  have obtuse : (cu B:ℝ)*(1-(Cℓ B:ℝ))/2+(s:ℝ)*(piBounds.hi-(Aℓ B:ℝ))≤(cost s B:ℝ):=by exact_mod_cast (le_max_right _ _ : _≤cost s B)
  have A:=mul_le_mul ub (add_le_add_left ch 1) (by linarith only [cp]) (by exact_mod_cast dc)
  have C:=mul_le_mul ub (sub_le_sub_left cl 1) (sub_nonneg.mpr (Real.cos_le_one φ)) (by exact_mod_cast dc)
  apply max_le
  · linarith only [A,acute,mul_le_mul_of_nonneg_left above rp]
  · linarith only [C,obtuse,mul_le_mul_of_nonneg_left (sub_le_sub pi_contains.2 below) rp]

private theorem nonneg_of_deriv (f f' : ℝ → ℝ) (h0 : f 0 = 0)
    (hd : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t) (hp : ∀ t, 0 ≤ t → 0 ≤ f' t)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hp t (interior_subset ht))
  simpa only [h0] using hm (le_refl (0 : ℝ)) hx hx

private theorem taylor_sin_1 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x - Real.sin x :=
  nonneg_of_deriv (fun t => t - Real.sin t) (fun t => 1 - Real.cos t) (by simp)
    (fun t _ => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
    (fun t _ => sub_nonneg.mpr (Real.cos_le_one t)) hx

private theorem taylor_cos_2 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x^2 / 2 - 1 + Real.cos x :=
  nonneg_of_deriv (fun t => t^2 / 2 - 1 + Real.cos t) (fun t => t - Real.sin t) (by norm_num)
    (fun t _ => by
      have h := (((hasDerivAt_pow 2 t).div_const 2).sub_const 1).add (Real.hasDerivAt_cos t)
      convert h using 1; ring)
    (fun t ht => taylor_sin_1 ht) hx

private theorem taylor_sin_3 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x^3 / 6 - x + Real.sin x :=
  nonneg_of_deriv (fun t => t^3 / 6 - t + Real.sin t) (fun t => t^2 / 2 - 1 + Real.cos t) (by norm_num)
    (fun t _ => by
      have h := (((hasDerivAt_pow 3 t).div_const 6).sub (hasDerivAt_id t)).add (Real.hasDerivAt_sin t)
      convert h using 1
      · ext z; simp
      · norm_num; ring)
    (fun t ht => taylor_cos_2 ht) hx

private theorem taylor_cos_4 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 1 - x^2 / 2 + x^4 / 24 - Real.cos x :=
  nonneg_of_deriv (fun t => 1 - t^2 / 2 + t^4 / 24 - Real.cos t) (fun t => t^3 / 6 - t + Real.sin t) (by norm_num)
    (fun t _ => by
      have h := (((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
      convert h using 1; norm_num; ring)
    (fun t ht => taylor_sin_3 ht) hx

private theorem taylor_sin_5 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x - x^3 / 6 + x^5 / 120 - Real.sin x :=
  nonneg_of_deriv (fun t => t - t^3 / 6 + t^5 / 120 - Real.sin t)
    (fun t => 1 - t^2 / 2 + t^4 / 24 - Real.cos t) (by norm_num)
    (fun t _ => by
      have h := (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)
      convert h using 1
      · ext z; simp
      · norm_num; ring)
    (fun t ht => taylor_cos_4 ht) hx

private theorem taylor_cos_6 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.cos x - (1 - x^2 / 2 + x^4 / 24 - x^6 / 720) :=
  nonneg_of_deriv (fun t => Real.cos t - (1 - t^2 / 2 + t^4 / 24 - t^6 / 720))
    (fun t => t - t^3 / 6 + t^5 / 120 - Real.sin t) (by norm_num)
    (fun t _ => by
      have h := (Real.hasDerivAt_cos t).sub ((((hasDerivAt_const t (1:ℝ)).sub
        ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
        ((hasDerivAt_pow 6 t).div_const 720))
      convert h using 1; norm_num; ring)
    (fun t ht => taylor_sin_5 ht) hx

private theorem taylor_sin_7 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.sin x - (x - x^3 / 6 + x^5 / 120 - x^7 / 5040) :=
  nonneg_of_deriv (fun t => Real.sin t - (t - t^3 / 6 + t^5 / 120 - t^7 / 5040))
    (fun t => Real.cos t - (1 - t^2 / 2 + t^4 / 24 - t^6 / 720)) (by norm_num)
    (fun t _ => by
      have h := (Real.hasDerivAt_sin t).sub ((((hasDerivAt_id t).sub
        ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub
        ((hasDerivAt_pow 7 t).div_const 5040))
      convert h using 1
      · ext z; simp
      · norm_num; ring)
    (fun t ht => taylor_cos_6 ht) hx

private theorem taylor_cos_8 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 1 - x^2 / 2 + x^4 / 24 - x^6 / 720 + x^8 / 40320 - Real.cos x :=
  nonneg_of_deriv (fun t => 1 - t^2 / 2 + t^4 / 24 - t^6 / 720 + t^8 / 40320 - Real.cos t)
    (fun t => Real.sin t - (t - t^3 / 6 + t^5 / 120 - t^7 / 5040)) (by norm_num)
    (fun t _ => by
      have h := (((((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
        ((hasDerivAt_pow 8 t).div_const 40320)).sub (Real.hasDerivAt_cos t)
      convert h using 1; norm_num; ring)
    (fun t ht => taylor_sin_7 ht) hx

private theorem taylor_sin_9 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x - x^3 / 6 + x^5 / 120 - x^7 / 5040 + x^9 / 362880 - Real.sin x :=
  nonneg_of_deriv (fun t => t - t^3 / 6 + t^5 / 120 - t^7 / 5040 + t^9 / 362880 - Real.sin t)
    (fun t => 1 - t^2 / 2 + t^4 / 24 - t^6 / 720 + t^8 / 40320 - Real.cos t) (by norm_num)
    (fun t _ => by
      have h := (((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
        ((hasDerivAt_pow 9 t).div_const 362880)).sub (Real.hasDerivAt_sin t)
      convert h using 1
      · ext z; simp
      · norm_num; ring)
    (fun t ht => taylor_cos_8 ht) hx

private theorem taylor_cos_10 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.cos x - (1 - x^2 / 2 + x^4 / 24 - x^6 / 720 + x^8 / 40320 - x^10 / 3628800) :=
  nonneg_of_deriv (fun t => Real.cos t - (1 - t^2 / 2 + t^4 / 24 - t^6 / 720 + t^8 / 40320 - t^10 / 3628800))
    (fun t => t - t^3 / 6 + t^5 / 120 - t^7 / 5040 + t^9 / 362880 - Real.sin t) (by norm_num)
    (fun t _ => by
      have h := (Real.hasDerivAt_cos t).sub ((((((hasDerivAt_const t (1:ℝ)).sub
        ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
        ((hasDerivAt_pow 6 t).div_const 720)).add ((hasDerivAt_pow 8 t).div_const 40320)).sub
        ((hasDerivAt_pow 10 t).div_const 3628800))
      convert h using 1; norm_num; ring)
    (fun t ht => taylor_sin_9 ht) hx

private theorem taylor_sin_11 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.sin x - (x - x^3 / 6 + x^5 / 120 - x^7 / 5040 + x^9 / 362880 - x^11 / 39916800) :=
  nonneg_of_deriv (fun t => Real.sin t - (t - t^3 / 6 + t^5 / 120 - t^7 / 5040 + t^9 / 362880 - t^11 / 39916800))
    (fun t => Real.cos t - (1 - t^2 / 2 + t^4 / 24 - t^6 / 720 + t^8 / 40320 - t^10 / 3628800)) (by norm_num)
    (fun t _ => by
      have h := (Real.hasDerivAt_sin t).sub ((((((hasDerivAt_id t).sub
        ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub
        ((hasDerivAt_pow 7 t).div_const 5040)).add ((hasDerivAt_pow 9 t).div_const 362880)).sub
        ((hasDerivAt_pow 11 t).div_const 39916800))
      convert h using 1
      · ext z; simp
      · norm_num; ring)
    (fun t ht => taylor_cos_10 ht) hx

private theorem taylor_cos_12 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 1 - x^2 / 2 + x^4 / 24 - x^6 / 720 + x^8 / 40320 - x^10 / 3628800 + x^12 / 479001600 - Real.cos x :=
  nonneg_of_deriv (fun t => 1 - t^2 / 2 + t^4 / 24 - t^6 / 720 + t^8 / 40320 - t^10 / 3628800 + t^12 / 479001600 - Real.cos t)
    (fun t => Real.sin t - (t - t^3 / 6 + t^5 / 120 - t^7 / 5040 + t^9 / 362880 - t^11 / 39916800)) (by norm_num)
    (fun t _ => by
      have h := (((((((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
        ((hasDerivAt_pow 8 t).div_const 40320)).sub ((hasDerivAt_pow 10 t).div_const 3628800)).add
        ((hasDerivAt_pow 12 t).div_const 479001600)).sub (Real.hasDerivAt_cos t)
      convert h using 1; norm_num; ring)
    (fun t ht => taylor_sin_11 ht) hx

private theorem sinLo_le {x : ℚ} (hx : 0 ≤ x) : (sinLo x : ℝ) ≤ Real.sin (x : ℝ) := by
  have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have h := taylor_sin_7 hx'
  unfold sinLo; push_cast; linarith only [h]

private theorem sinHi_ge {x : ℚ} (hx : 0 ≤ x) : Real.sin (x : ℝ) ≤ (sinHi x : ℝ) := by
  have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have h := taylor_sin_5 hx'
  unfold sinHi; push_cast; linarith only [h]

private theorem sinHiSigned_ge (x : ℚ) : Real.sin (x : ℝ) ≤ (sinHiSigned x : ℝ) := by
  unfold sinHiSigned
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx]; exact sinHi_ge hx
  · rw [ite_eq_right hx, Rat.cast_neg]
    have hneg : 0 ≤ -x := by linarith
    have h := sinLo_le hneg
    rw [Rat.cast_neg, Real.sin_neg] at h
    linarith only [h]

private theorem cosHi4_ge (x : ℚ) : Real.cos (x : ℝ) ≤ (cosHi4 x : ℝ) := by
  by_cases hx : 0 ≤ (x : ℝ)
  · have h := taylor_cos_4 hx; unfold cosHi4; push_cast; linarith only [h]
  · have h := taylor_cos_4 (x := -(x : ℝ)) (by linarith)
    rw [Real.cos_neg] at h; unfold cosHi4; push_cast; linarith only [h]

private theorem cosLo_le (x : ℚ) : (cosLo x : ℝ) ≤ Real.cos (x : ℝ) := by
  by_cases hx : 0 ≤ (x : ℝ)
  · have h := taylor_cos_10 hx; unfold cosLo; push_cast; linarith only [h]
  · have h := taylor_cos_10 (x := -(x : ℝ)) (by linarith)
    rw [Real.cos_neg] at h; unfold cosLo; push_cast; linarith only [h]

private theorem cosHi_ge (x : ℚ) : Real.cos (x : ℝ) ≤ (cosHi x : ℝ) := by
  by_cases hx : 0 ≤ (x : ℝ)
  · have h := taylor_cos_12 hx; unfold cosHi; push_cast; linarith only [h]
  · have h := taylor_cos_12 (x := -(x : ℝ)) (by linarith)
    rw [Real.cos_neg] at h; unfold cosHi; push_cast; linarith only [h]

private theorem checkAngleFast_sound {V : Bounds} {cu : ℚ × ℚ} {v : ℝ}
    (ok : checkAngleFast V cu = true) (hv : Contains V v) :
    beta q v ≤ (cu.2 : ℝ) := by
  obtain ⟨hv0, hlo, hhi, hu0, hu3, hcos⟩ := of_decide_eq_true ok
  let p : ℝ := vertex V q cu.1
  have hq : (0 : ℝ) < q := by norm_num [q]
  have hV : (0 : ℝ) < V.lo := by exact_mod_cast hv0
  have hvpos : 0 < v := hV.trans_le hv.1
  have hlo' : 0 ≤ (2 * p - 2 * (q : ℝ) * cu.1) * V.lo + (q : ℝ)^2 - 1 - p^2 := by
    unfold tangent at hlo; dsimp [p]; exact_mod_cast hlo
  have hhi' : 0 ≤ (2 * p - 2 * (q : ℝ) * cu.1) * V.hi + (q : ℝ)^2 - 1 - p^2 := by
    unfold tangent at hhi; dsimp [p]; exact_mod_cast hhi
  have htan : 0 ≤ (2 * p - 2 * (q : ℝ) * cu.1) * v + (q : ℝ)^2 - 1 - p^2 := by
    by_cases hs : 0 ≤ 2 * p - 2 * (q : ℝ) * cu.1
    · linarith only [hlo', mul_le_mul_of_nonneg_left hv.1 hs]
    · linarith only [hhi', mul_le_mul_of_nonpos_left hv.2 (le_of_not_ge hs)]
  have hratio : (cu.1 : ℝ) ≤ (v^2 + (q : ℝ)^2 - 1) / (2 * v * q) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [htan, sq_nonneg (v - p)]
  have hcu : Real.cos (cu.2 : ℝ) ≤ (cu.1 : ℝ) :=
    (cosHi4_ge cu.2).trans (by exact_mod_cast hcos)
  have hu0' : (0 : ℝ) ≤ cu.2 := by exact_mod_cast hu0
  have huπ : (cu.2 : ℝ) ≤ Real.pi :=
    (show (cu.2 : ℝ) ≤ 3 by exact_mod_cast hu3).trans Real.pi_gt_three.le
  unfold beta Geometry.Circle.CircleDiskCapacity.width
  rw [div_mul_cancel₀ _ Real.pi_ne_zero]
  have hrat' : (cu.1 : ℝ) ≤ (v^2 + (q : ℝ)^2 - 1^2) / (2 * v * (q : ℝ)) := by
    simpa only [one_pow] using hratio
  have ha := Real.arccos_le_arccos (hcu.trans hrat')
  rwa [Real.arccos_cos hu0' huπ] at ha

private inductive validCosTree : CosTree → Prop
  | leaf {lo cLo hi cHi : ℚ} (h1 : cLo = cosLo lo) (h2 : cHi = cosHi hi) :
      validCosTree (.leaf lo cLo hi cHi)
  | node {cMidLo cMidHi : ℚ} {l r : Thunk CosTree} (hl : validCosTree l.get) (hr : validCosTree r.get) :
      validCosTree (.node cMidLo cMidHi l r)

private theorem mkCosTree_valid (k : Nat) (lo hi : ℚ) :
    validCosTree (mkCosTree k lo hi) := by
  induction k generalizing lo hi with
  | zero => exact validCosTree.leaf rfl rfl
  | succ k ih => exact validCosTree.node (ih _ _) (ih _ _)

private theorem findCosGe_eq (c : ℚ) (k : Nat) (t : CosTree) (ht : validCosTree t) :
    (findCosGe c k t).2 = cosLo (findCosGe c k t).1 := by
  induction k generalizing t with
  | zero =>
    cases ht with
    | leaf h1 _ => exact h1
    | node _ _ => simp [findCosGe, cosLo]
  | succ k ih =>
    cases ht with
    | leaf h1 _ => exact h1
    | node hl hr =>
      dsimp only [findCosGe]
      split
      · exact ih _ hr
      · exact ih _ hl

private theorem findCosLe_eq (c : ℚ) (k : Nat) (t : CosTree) (ht : validCosTree t) :
    (findCosLe c k t).2 = cosHi (findCosLe c k t).1 := by
  induction k generalizing t with
  | zero =>
    cases ht with
    | leaf _ h2 => exact h2
    | node _ _ => rfl
  | succ k ih =>
    cases ht with
    | leaf _ h2 => exact h2
    | node hl hr =>
      dsimp only [findCosLe]
      split
      · exact ih _ hl
      · exact ih _ hr

private inductive validSinTree : SinTree → Prop
  | leaf {lo hiVal : ℚ} (h1 : -157/100 ≤ lo) (h2 : lo ≤ 157/100) (h3 : hiVal = sinHiSigned lo) :
      validSinTree (.leaf lo hiVal)
  | node {midHi : ℚ} {l r : Thunk SinTree} (hl : validSinTree l.get) (hr : validSinTree r.get) :
      validSinTree (.node midHi l r)

private theorem mkSinTree_valid (k : Nat) {lo hi : ℚ}
    (hlo : -157/100 ≤ lo) (hhi : hi ≤ 157/100) (hle : lo ≤ hi) :
    validSinTree (mkSinTreeSigned k lo hi) := by
  induction k generalizing lo hi with
  | zero => exact validSinTree.leaf hlo (hle.trans hhi) rfl
  | succ k ih =>
    exact validSinTree.node (ih hlo (by linarith) (by linarith)) (ih (by linarith) hhi (by linarith))

private theorem findSinTree_sound {s : ℚ} {t : ℝ} (mem : t ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2))
    (lower : (s : ℝ) ≤ Real.sin t) (k : Nat) (tr : SinTree) (ht : validSinTree tr) :
    (findSinTree s k tr : ℝ) ≤ t := by
  induction k generalizing tr with
  | zero =>
    cases ht with
    | leaf h1 h2 h3 =>
      rename_i lo hiVal
      dsimp only [findSinTree]
      split
      · rename_i hle
        have lo' : (-157/100 : ℝ) ≤ (lo : ℝ) := by
          simpa only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 h1
        have hi' : (lo : ℝ) ≤ 157/100 := by
          simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 h2
        have gt : -(Real.pi / 2) ≤ (lo : ℝ) := by linarith only [Real.pi_gt_d6, lo']
        have lt : (lo : ℝ) ≤ Real.pi / 2 := by linarith only [Real.pi_gt_d6, hi']
        have hs : Real.sin (lo : ℝ) ≤ (s : ℝ) :=
          (sinHiSigned_ge lo).trans (by rw [← h3]; exact_mod_cast hle)
        have comp := Real.arcsin_le_arcsin (hs.trans lower)
        rwa [Real.arcsin_sin gt lt, Real.arcsin_sin mem.1 mem.2] at comp
      · have := Real.pi_lt_d6; norm_num [top]; linarith only [mem.1, this]
    | node _ _ => have := Real.pi_lt_d6; dsimp only [findSinTree]; norm_num [top]; linarith only [mem.1, this]
  | succ k ih =>
    cases ht with
    | leaf h1 h2 h3 =>
      rename_i lo hiVal
      dsimp only [findSinTree]
      split
      · rename_i hle
        have lo' : (-157/100 : ℝ) ≤ (lo : ℝ) := by
          simpa only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 h1
        have hi' : (lo : ℝ) ≤ 157/100 := by
          simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 h2
        have gt : -(Real.pi / 2) ≤ (lo : ℝ) := by linarith only [Real.pi_gt_d6, lo']
        have lt : (lo : ℝ) ≤ Real.pi / 2 := by linarith only [Real.pi_gt_d6, hi']
        have hs : Real.sin (lo : ℝ) ≤ (s : ℝ) :=
          (sinHiSigned_ge lo).trans (by rw [← h3]; exact_mod_cast hle)
        have comp := Real.arcsin_le_arcsin (hs.trans lower)
        rwa [Real.arcsin_sin gt lt, Real.arcsin_sin mem.1 mem.2] at comp
      · have := Real.pi_lt_d6; norm_num [top]; linarith only [mem.1, this]
    | node hl hr =>
      dsimp only [findSinTree]
      split
      · exact ih _ hr
      · exact ih _ hl

private theorem angleFloorFast_sound {s : ℚ} {t : ℝ}
    (mem : t ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2)) (lower : (s : ℝ) ≤ Real.sin t) :
    (angleFloorFast s : ℝ) ≤ t :=
  findSinTree_sound mem lower 16 sinTree16 (mkSinTree_valid 16 (by norm_num) (by norm_num) (by norm_num))

private theorem chord_range_fast {V W T : Bounds} {v w t d : ℝ}
    (t0 : 0 ≤ t) (tπ : t ≤ Real.pi)
    (law : d^2 = (v - w)^2 + 4 * v * w * (Real.sin (t / 2))^2)
    (sv : Contains V v) (sw : Contains W w) (st : Contains T t)
    (hv : 0 ≤ V.lo) (hw : 0 ≤ W.lo) (hl : 0 ≤ T.lo) (hh : T.hi ≤ 1) :
    (zlFast V W T : ℝ) ≤ d^2 ∧ d^2 ≤ (zuFast V W T : ℝ) := by
  have low : (dl V W : ℝ) ≤ |v - w| := by
    simp only [dl, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, max_le_iff]
    exact ⟨abs_nonneg _, (by linarith only [sv.1, sw.2, le_abs_self (v - w)]),
      (by linarith only [sv.2, sw.1, neg_le_abs (v - w)])⟩
  have high : |v - w| ≤ (du V W : ℝ) := by
    simp only [du, Rat.cast_max, Rat.cast_sub, _root_.abs_le]
    constructor
    · linarith only [sv.1, sw.2, le_max_right ((V.hi : ℝ) - W.lo) ((W.hi : ℝ) - V.lo)]
    · linarith only [sv.2, sw.1, le_max_left ((V.hi : ℝ) - W.lo) ((W.hi : ℝ) - V.lo)]
  have D0 : (0 : ℝ) ≤ dl V W := by exact_mod_cast (le_max_left 0 _)
  have ds := pow_le_pow_left₀ D0 low 2
  have dS := pow_le_pow_left₀ (abs_nonneg _) high 2
  rw [sq_abs] at ds dS
  have vlo : (0 : ℝ) ≤ V.lo := by exact_mod_cast hv
  have wlo : (0 : ℝ) ≤ W.lo := by exact_mod_cast hw
  have pv := mul_le_mul sv.1 sw.1 wlo (vlo.trans sv.1)
  have pV := mul_le_mul sv.2 sw.2 (wlo.trans sw.1) (vlo.trans (sv.1.trans sv.2))
  have order : T.lo ≤ T.hi := by exact_mod_cast st.1.trans st.2
  have s1 := sinLo_le (x := T.lo / 2) (by linarith)
  have s2 := sinHi_ge (x := T.hi / 2) (by linarith)
  push_cast at s1 s2
  have th1 : (T.hi : ℝ) ≤ 1 := by exact_mod_cast hh
  have mono₁ := Real.sin_le_sin_of_le_of_le_pi_div_two (x := (T.lo : ℝ) / 2) (y := t / 2)
    (by linarith [Real.pi_pos, show (0:ℝ) ≤ T.lo by exact_mod_cast hl])
    (by linarith [Real.pi_gt_three, st.2, th1]) (by linarith [st.1])
  have mono₂ := Real.sin_le_sin_of_le_of_le_pi_div_two (x := t / 2) (y := (T.hi : ℝ) / 2)
    (by linarith [Real.pi_pos, t0]) (by linarith [Real.pi_gt_three, th1]) (by linarith [st.2])
  have s0 := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ t / 2 by linarith [t0])
    (show t / 2 ≤ Real.pi by linarith [tπ, Real.pi_pos])
  have a : (max 0 (sinLo (T.lo / 2)) : ℝ) ≤ Real.sin (t / 2) :=
    max_le s0 (s1.trans mono₁)
  have b : Real.sin (t / 2) ≤ (sinHi (T.hi / 2) : ℝ) := mono₂.trans s2
  have la := pow_le_pow_left₀ (le_max_left 0 _) a 2
  have ua := pow_le_pow_left₀ s0 b 2
  have lcost := mul_le_mul pv la (sq_nonneg _) (mul_nonneg (vlo.trans sv.1) (wlo.trans sw.1))
  have ucost := mul_le_mul pV ua (sq_nonneg _) (mul_nonneg (vlo.trans (sv.1.trans sv.2)) (wlo.trans (sw.1.trans sw.2)))
  unfold zlFast zuFast
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_max, Rat.cast_zero, Rat.cast_ofNat]
  constructor <;> nlinarith only [law, lcost, ucost, ds, dS]

private theorem sector_bound_fast {slope : ℚ} {V W T : Bounds} {v w t : ℝ}
    (sv : Contains V v) (sw : Contains W w) (st : Contains T t)
    (hv : 0 ≤ V.lo) (hw : 0 ≤ W.lo) (h0 : 0 ≤ t) (ht : t ≤ Real.pi) :
    (baseFast slope V W T : ℝ) ≤ v * w * Real.sin t / 2 - (slope : ℝ) * t := by
  have vv : (0 : ℝ) ≤ V.lo := by exact_mod_cast hv
  have ww : (0 : ℝ) ≤ W.lo := by exact_mod_cast hw
  have p : (V.lo : ℝ) * W.lo ≤ v * w := mul_le_mul sv.1 sw.1 ww (vv.trans sv.1)
  have pp : (0 : ℝ) ≤ (V.lo : ℝ) * W.lo := mul_nonneg vv ww
  have hi0 : 0 ≤ T.hi := by exact_mod_cast h0.trans st.2
  have sin := sinLo_le hi0
  have lip := (le_abs_self _).trans (Real.abs_sin_sub_sin_le (T.hi : ℝ) t)
  rw [abs_of_nonneg (sub_nonneg.mpr st.2)] at lip
  have tax := mul_le_mul_of_nonneg_left
    (show (sinLo T.hi : ℝ) - T.hi ≤ Real.sin t - t by linarith) (show (0 : ℝ) ≤ (V.lo : ℝ) * W.lo / 2 by linarith)
  have ps := mul_le_mul_of_nonneg_right p (Real.sin_nonneg_of_nonneg_of_le_pi h0 ht)
  unfold baseFast
  dsimp only
  by_cases hk : 0 ≤ V.lo * W.lo / 2 - slope
  · rw [ite_eq_left hk]; push_cast
    have hk' : (0 : ℝ) ≤ (V.lo : ℝ) * W.lo / 2 - slope := by exact_mod_cast hk
    have hlin := mul_le_mul_of_nonneg_left st.1 hk'
    nlinarith only [hlin, tax, ps]
  · rw [ite_eq_right hk]; push_cast
    have hk' : (V.lo : ℝ) * W.lo / 2 - slope ≤ 0 := by exact_mod_cast (le_of_not_ge hk)
    have hlin := mul_le_mul_of_nonpos_left st.2 hk'
    nlinarith only [hlin, tax, ps]

private theorem sine_floor_fast {V W T : Bounds} {dl du : ℚ} {v w δ d t : ℝ}
    (sv : Contains V v) (sw : Contains W w) (st : Contains T δ)
    (dom : 0 ≤ T.lo ∧ T.hi ≤ 1) (dp : 0 < d) (lo : (dl : ℝ) ≤ d) (hi : d ≤ (du : ℝ))
    (eq : d * Real.sin t = (w - v) * Real.cos (δ / 2)) :
    (sinFloorFast V W T dl du : ℝ) ≤ Real.sin t := by
  have Tlo0 : (0 : ℝ) ≤ T.lo := by exact_mod_cast dom.1
  have d0 : 0 ≤ δ := Tlo0.trans st.1
  have Th : (T.hi : ℝ) ≤ 1 := by exact_mod_cast dom.2
  have csLo : 1 - (T.hi : ℝ)^2 / 8 ≤ Real.cos (δ / 2) := by
    nlinarith only [Real.one_sub_sq_div_two_le_cos (x := δ / 2), pow_le_pow_left₀ d0 st.2 2]
  have csHi : Real.cos (δ / 2) ≤ (cosHi4 (T.lo / 2) : ℝ) := by
    have hmono := Real.cos_le_cos_of_nonneg_of_le_pi (x := (T.lo : ℝ) / 2) (y := δ / 2)
      (by linarith) (by linarith [st.2, Th, Real.pi_gt_three]) (by linarith [st.1])
    have h4 := cosHi4_ge (T.lo / 2)
    have h4' : Real.cos ((T.lo : ℝ) / 2) ≤ (cosHi4 (T.lo / 2) : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using h4
    exact hmono.trans h4'
  have positive : 0 ≤ Real.cos (δ / 2) := by
    have hth0 : (0 : ℝ) ≤ T.hi := by linarith [Tlo0, st.1, st.2]
    have := pow_le_pow_left₀ hth0 Th 2
    nlinarith only [csLo, this]
  have gap : (W.lo : ℝ) - V.hi ≤ w - v := by linarith only [sw.1, sv.2]
  have mn : (numFast V W T : ℝ) ≤ (w - v) * Real.cos (δ / 2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right gap positive)
    unfold numFast; dsimp only
    by_cases sig : W.lo - V.hi ≤ 0
    · rw [ite_eq_left sig]; push_cast
      have sig' : (W.lo : ℝ) - V.hi ≤ 0 := by exact_mod_cast sig
      exact mul_le_mul_of_nonpos_left csHi sig'
    · rw [ite_eq_right sig]; push_cast
      have sig' : 0 ≤ (W.lo : ℝ) - V.hi := by exact_mod_cast (le_of_not_ge sig)
      exact mul_le_mul_of_nonneg_left (by nlinarith only [csLo]) sig'
  let x := numFast V W T
  let a := if x ≤ 0 then dl else du
  change ((if 0 < a then x / a else -1 : ℚ) : ℝ) ≤ Real.sin t
  by_cases good : 0 < a
  · rw [ite_eq_left good, Rat.cast_div]
    have ap : 0 < (a : ℝ) := by exact_mod_cast good
    have prod : (x : ℝ) ≤ d * Real.sin t := mn.trans_eq eq.symm
    have prev : (x : ℝ) / d ≤ Real.sin t := (div_le_iff₀ dp).mpr (by linarith only [prod])
    apply le_trans _ prev
    rw [div_le_div_iff₀ ap dp]
    by_cases neg : x ≤ 0
    · have ax : a = dl := ite_eq_left neg
      rw [ax]; exact mul_le_mul_of_nonpos_left lo (by exact_mod_cast neg)
    · have ax : a = du := ite_eq_right neg
      rw [ax]; exact mul_le_mul_of_nonneg_left hi (by exact_mod_cast (le_of_not_ge neg))
  · rw [ite_eq_right good]; simpa using Real.neg_one_le_sin t

private theorem cap_bound_fast {s : ℚ} (sp : 0 ≤ s) {lsq hsq cu cLo cHi aLo aHi : ℚ}
    {D : ℝ} (dp : 0 < D) (half : D / 2 ≤ 1)
    (bin : (lsq : ℝ) ≤ D^2 ∧ D^2 ≤ (hsq : ℝ))
    (hcu0 : 0 ≤ cu) (hcu2 : hsq ≤ cu * cu)
    (hcLo0 : 0 ≤ cLo) (hcHi0 : 0 ≤ cHi)
    (hcLo2 : cLo * cLo ≤ 1 - hsq / 4) (hcHi2 : 1 - lsq / 4 ≤ cHi * cHi)
    (haLo0 : 0 ≤ aLo) (haLo3 : aLo ≤ 3) (haHi0 : 0 ≤ aHi) (haHi3 : aHi ≤ 3)
    (haLoC : aLo = 0 ∨ cHi ≤ cosLo aLo) (haHiC : cosHi aHi ≤ cLo) :
    apexCap D s ≤ ((max (cu * (1 + cHi) / 2 + s * aHi)
                        (cu * (1 - cLo) / 2 + s * (piBounds.hi - aLo)) : ℚ) : ℝ) := by
  let φ := Real.arcsin (D / 2)
  have sinφ : Real.sin φ = D / 2 := Real.sin_arcsin (by linarith only [dp]) half
  have φ0 : 0 ≤ φ := by dsimp [φ]; simpa using Real.arcsin_le_arcsin (show 0 ≤ D / 2 by linarith)
  have φ2 : φ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have φπ : φ ≤ Real.pi := by linarith only [φ2, Real.pi_pos]
  have cp : 0 ≤ Real.cos φ := Real.cos_arcsin_nonneg _
  have eq : (Real.cos φ)^2 = 1 - D^2 / 4 := by
    have h := Real.sin_sq_add_cos_sq φ; rw [sinφ] at h; nlinarith only [h]
  have ub : D ≤ (cu : ℝ) := by
    have h2 : (hsq : ℝ) ≤ (cu : ℝ)^2 := by
      have : (hsq : ℝ) ≤ (cu : ℝ) * cu := by exact_mod_cast hcu2
      nlinarith only [this]
    exact (sq_le_sq₀ dp.le (by exact_mod_cast hcu0)).mp (bin.2.trans h2)
  have cl : (cLo : ℝ) ≤ Real.cos φ := by
    apply (sq_le_sq₀ (by exact_mod_cast hcLo0) cp).mp
    rw [eq]
    have h : (cLo : ℝ) * cLo ≤ 1 - (hsq : ℝ) / 4 := by exact_mod_cast hcLo2
    nlinarith only [h, bin.2]
  have ch : Real.cos φ ≤ (cHi : ℝ) := by
    apply (sq_le_sq₀ cp (by exact_mod_cast hcHi0)).mp
    rw [eq]
    have h : 1 - (lsq : ℝ) / 4 ≤ (cHi : ℝ) * cHi := by exact_mod_cast hcHi2
    nlinarith only [h, bin.1]
  have hav (x y : ℝ) (x0 : 0 ≤ x) (xπ : x ≤ Real.pi) (y0 : 0 ≤ y) (yπ : y ≤ Real.pi)
      (cc : Real.cos y ≤ Real.cos x) : x ≤ y := by
    have c := Real.arccos_le_arccos cc
    rwa [Real.arccos_cos x0 xπ, Real.arccos_cos y0 yπ] at c
  have below : (aLo : ℝ) ≤ φ := by
    rcases haLoC with zero | guard
    · rw [zero]; simpa using φ0
    · have s := cosLo_le aLo
      exact hav _ _ (by exact_mod_cast haLo0)
        ((show (aLo : ℝ) ≤ 3 by exact_mod_cast haLo3).trans Real.pi_gt_three.le)
        φ0 φπ (ch.trans ((show (cHi : ℝ) ≤ (cosLo aLo : ℝ) by exact_mod_cast guard).trans s))
  have above : φ ≤ (aHi : ℝ) := by
    have s := cosHi_ge aHi
    have guard : (cosHi aHi : ℝ) ≤ (cLo : ℝ) := by exact_mod_cast haHiC
    exact hav _ _ φ0 φπ (by exact_mod_cast haHi0)
      ((show (aHi : ℝ) ≤ 3 by exact_mod_cast haHi3).trans Real.pi_gt_three.le)
      (s.trans (guard.trans cl))
  have rp : 0 ≤ (s : ℝ) := by exact_mod_cast sp
  have acute : (cu : ℝ) * (1 + (cHi : ℝ)) / 2 + (s : ℝ) * (aHi : ℝ) ≤
      ((max (cu * (1 + cHi) / 2 + s * aHi) (cu * (1 - cLo) / 2 + s * (piBounds.hi - aLo)) : ℚ) : ℝ) := by
    exact_mod_cast le_max_left _ _
  have obtuse : (cu : ℝ) * (1 - (cLo : ℝ)) / 2 + (s : ℝ) * (piBounds.hi - (aLo : ℝ)) ≤
      ((max (cu * (1 + cHi) / 2 + s * aHi) (cu * (1 - cLo) / 2 + s * (piBounds.hi - aLo)) : ℚ) : ℝ) := by
    exact_mod_cast le_max_right _ _
  have A := mul_le_mul ub (add_le_add_left ch 1) (by linarith only [cp]) (by exact_mod_cast hcu0)
  have C := mul_le_mul ub (sub_le_sub_left cl 1) (sub_nonneg.mpr (Real.cos_le_one φ)) (by exact_mod_cast hcu0)
  apply max_le
  · linarith only [A, acute, mul_le_mul_of_nonneg_left above rp]
  · linarith only [C, obtuse, mul_le_mul_of_nonneg_left (sub_le_sub pi_contains.2 below) rp]

theorem cell_sound {extra fee : ℚ} {l r : Bool} {V W T : Bounds} {v w δ D t ρ β A : ℝ}
    (H : DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.Local extra v w δ D ρ β A) (turn : t∈Set.Icc (-(Real.pi/2)) (Real.pi/2))
    (sk : D*Real.sin t=(w-v)*Real.cos (δ/2)) (sv:Contains V v) (sw:Contains W w) (st:Contains T δ)
    (ok : cellTest extra l r fee V W T=true) : (fee:ℝ)≤actual l r v w δ D t := by
  unfold cellTest cellTestCore at ok
  obtain ⟨dom, res⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨v0, w0, t0, hh⟩ := of_decide_eq_true dom
  dsimp only [Thunk.pure] at res
  let rowV := angleUpperFast V
  let rowW := angleUpperFast W
  let u := rowV.2 + rowW.2 + extra
  change (if (decide (u < T.lo) && (checkAngleFast V rowV && checkAngleFast W rowW)) = true then true else _) = true at res
  by_cases hStop : (decide (u < T.lo) && (checkAngleFast V rowV && checkAngleFast W rowW)) = true
  · obtain ⟨hlt, hchk⟩ := Bool.and_eq_true_iff.mp hStop
    obtain ⟨hcv, hcw⟩ := Bool.and_eq_true_iff.mp hchk
    have ea := checkAngleFast_sound hcv sv
    have eb := checkAngleFast_sound hcw sw
    have cut : (rowV.2 : ℝ) + (rowW.2 : ℝ) + (extra : ℝ) < (T.lo : ℝ) := by
      exact_mod_cast of_decide_eq_true hlt
    linarith only [cut, ea, eb, H.common, st.1]
  rw [ite_eq_right hStop] at res
  let T' : Bounds :=
    if (decide (u < T.hi) && (checkAngleFast V rowV && checkAngleFast W rowW)) = true then ⟨T.lo, u⟩ else T
  have st' : Contains T' δ ∧ 0 ≤ T'.lo ∧ T'.hi ≤ 1 := by
    dsimp only [T']
    by_cases hClamp : (decide (u < T.hi) && (checkAngleFast V rowV && checkAngleFast W rowW)) = true
    · rw [ite_eq_left hClamp]
      obtain ⟨hlt, hchk⟩ := Bool.and_eq_true_iff.mp hClamp
      obtain ⟨hcv, hcw⟩ := Bool.and_eq_true_iff.mp hchk
      have ea := checkAngleFast_sound hcv sv
      have eb := checkAngleFast_sound hcw sw
      have hu : δ ≤ (u : ℝ) := by
        dsimp only [u]; push_cast; linarith only [ea, eb, H.common]
      have hlt' : u < T.hi := of_decide_eq_true hlt
      exact ⟨⟨st.1, hu⟩, t0, hlt'.le.trans hh⟩
    · rw [ite_eq_right hClamp]
      exact ⟨st, t0, hh⟩
  obtain ⟨low, hi⟩ := chord_range_fast H.turn0 H.turnπ H.law sv sw st'.1 v0 w0 st'.2.1 st'.2.2
  have topD : D ≤ 2 := by
    rw [H.sine]; nlinarith only [mul_le_mul_of_nonneg_left (Real.sin_le_one β) H.R0, H.R1]
  have four : D^2 ≤ 4 := by
    simpa only [show (2 : ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ H.dpos.le topD 2
  change (if decide (4 < zlFast V W T') = true then true else _) = true at res
  by_cases hLong : decide (4 < zlFast V W T') = true
  · have bad : (4 : ℝ) < zlFast V W T' := by exact_mod_cast of_decide_eq_true hLong
    linarith only [bad, low, four]
  rw [ite_eq_right hLong] at res
  obtain ⟨hBill, hValid⟩ := Bool.and_eq_true_iff.mp res
  obtain ⟨hcu0, hcu2, hcLo0, _, hcHi0, hcLo2, hcHi2, haLo0, haLo3, haHi0, haHi3, haLoC, haHiC, posL, root⟩ :=
    of_decide_eq_true hValid
  let lowV := zlFast V W T'
  let lsq := max 0 lowV
  let hsq := min 4 (zuFast V W T')
  let cu := upperRootFast hsq
  let cLo := lowerRootFast (1 - hsq / 4)
  let cHi := upperRootFast (1 - lsq / 4)
  let aLoPair := if 1 ≤ cHi then ((0 : ℚ), (1 : ℚ)) else findCosGe cHi 17 cosTree17
  let aHiPair := if 1 ≤ cLo then ((0 : ℚ), (1 : ℚ)) else findCosLe cLo 17 cosTree17
  let lower := lowerRootFast lsq
  have haLoEq : aLoPair.2 = cosLo aLoPair.1 := by
    dsimp only [aLoPair]; split
    · simp [cosLo]
    · exact findCosGe_eq cHi 17 cosTree17 (mkCosTree_valid 17 0 (1571/1000))
  have haHiEq : aHiPair.2 = cosHi aHiPair.1 := by
    dsimp only [aHiPair]; split
    · simp [cosHi]
    · exact findCosLe_eq cLo 17 cosTree17 (mkCosTree_valid 17 0 (1571/1000))
  have bin : (lsq : ℝ) ≤ D^2 ∧ D^2 ≤ (hsq : ℝ) := by
    simp only [lsq, hsq, Rat.cast_max, Rat.cast_min, Rat.cast_zero, Rat.cast_ofNat, max_le_iff, le_min_iff]
    exact ⟨⟨sq_nonneg D, low⟩, four, hi⟩
  have dl : (lower : ℝ) ≤ D := by
    have p : 0 ≤ (lower : ℝ) := by exact_mod_cast posL
    have sq : (lower : ℝ)^2 ≤ (lsq : ℝ) := by
      have : (lower : ℝ) * lower ≤ (lsq : ℝ) := by exact_mod_cast root
      nlinarith only [this]
    exact (sq_le_sq₀ p H.dpos.le).mp (sq.trans bin.1)
  have du : D ≤ (cu : ℝ) := by
    have h2 : (hsq : ℝ) ≤ (cu : ℝ)^2 := by
      have : (hsq : ℝ) ≤ (cu : ℝ) * cu := by exact_mod_cast hcu2
      nlinarith only [this]
    exact (sq_le_sq₀ H.dpos.le (by exact_mod_cast hcu0)).mp (bin.2.trans h2)
  have half : D / 2 ≤ 1 := by linarith only [topD]
  have cp : apexCap D (rate l r) ≤
      ((max (cu * (1 + cHi) / 2 + rate l r * aHiPair.1)
            (cu * (1 - cLo) / 2 + rate l r * (piBounds.hi - aLoPair.1)) : ℚ) : ℝ) :=
    cap_bound_fast (s := rate l r) (by cases l <;> cases r <;> norm_num [rate, bval, η, h])
      H.dpos half bin hcu0 hcu2 hcLo0 hcHi0 hcLo2 hcHi2 haLo0 haLo3 haHi0 haHi3
      (haLoEq ▸ haLoC) (haHiEq ▸ haHiC)
  have base₀ := sector_bound_fast (slope := totalRate - rate l r) sv sw st'.1 v0 w0 H.turn0 H.turnπ
  let skewVal : ℚ := if l = r then 0 else
    let bound := if l then sinFloorFast V W T' lower cu else sinFloorFast W V T' lower cu
    h * angleFloorFast bound - loss lowV h
  have skewBound : (skewVal : ℝ) ≤ (if l = r then 0 else (h : ℝ) * (if l then t else -t) - skewAllowance (D^2) h) := by
    by_cases equal : l = r
    · simp [skewVal, equal]
    rw [ite_eq_right equal]
    have gl := loss_sound H.dpos low (h := h)
    have hp : 0 ≤ (h : ℝ) := by norm_num [h]
    cases l
    · have neg : D * Real.sin (-t) = (v - w) * Real.cos (δ / 2) := by
        rw [Real.sin_neg]; linear_combination -sk
      have tr : -t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith only [turn.2], by linarith only [turn.1]⟩
      have price := angleFloorFast_sound tr (sine_floor_fast sw sv st'.1 st'.2 H.dpos dl du neg)
      simp only [skewVal, ite_eq_right equal, Bool.false_eq_true, ite_false, Rat.cast_sub, Rat.cast_mul]
      exact sub_le_sub (mul_le_mul_of_nonneg_left price hp) gl
    · have price := angleFloorFast_sound turn (sine_floor_fast sv sw st'.1 st'.2 H.dpos dl du sk)
      simp only [skewVal, ite_eq_right equal, ite_true, Rat.cast_sub, Rat.cast_mul]
      exact sub_le_sub (mul_le_mul_of_nonneg_left price hp) gl
  have bill := of_decide_eq_true hBill
  have cash : (fee : ℝ) ≤ (baseFast (totalRate - rate l r) V W T' : ℝ) -
      ((max (cu * (1 + cHi) / 2 + rate l r * aHiPair.1)
            (cu * (1 - cLo) / 2 + rate l r * (piBounds.hi - aLoPair.1)) : ℚ) : ℝ) +
      (skewVal : ℝ) + ((rebate * (bval l + bval r) / 2 : ℚ) : ℝ) := by
    have : (fee : ℝ) ≤ ((baseFast (totalRate - rate l r) V W T' -
        max (cu * (1 + cHi) / 2 + rate l r * aHiPair.1)
            (cu * (1 - cLo) / 2 + rate l r * (piBounds.hi - aLoPair.1)) +
        skewVal + rebate * (bval l + bval r) / 2 : ℚ) : ℝ) := by exact_mod_cast bill
    simpa only [Rat.cast_add, Rat.cast_sub] using this
  dsimp only [actual]
  linarith only [cash, base₀, cp, skewBound]
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet.Grid
