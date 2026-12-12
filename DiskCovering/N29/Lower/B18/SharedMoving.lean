module

public import DiskCovering.N29.Lower.B18.SharedPrices
public import DiskCovering.N29.Lower.B18.OffsetLeaf
public import DiskCovering.N29.Lower.Classification.NativeIntervalBridge
public import Std.Data.HashMap.Lemmas

meta import DiskCovering.N29.Lower.B18.SharedPrices
meta import DiskCovering.N29.Lower.B18.OffsetLeaf
meta import DiskCovering.N29.Lower.Classification.NativeIntervalBridge
meta import Std.Data.HashMap.Lemmas

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Shared
open Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Circle.HarmonicCircleMass Geometry.Circle.HarmonicCapTree
open DiskCovering.N29.Lower.Classification
open scoped BigOperators

def level (T S : Bounds) (y : ℚ) : Bounds :=
  let w := DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.projectionBox T S y
  addBounds (scaleBounds w (-51/20)) (scaleBounds
    (mulBounds S (subBounds (mulBounds w w) (pointBounds (y/2)))) (6/5))
def atLevel (T S : Bounds) (y : ℚ) := (mulBounds (DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.root S) (level T S y)).hi
def bottom (T S : Bounds) := (DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.gap T S)^2
def nearLeaf (T S : Bounds) := (decide (0<S.lo ∧ CheckSqrt (DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.sineBox S) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.root S)) &&
  Exact.Interval.InverseTrigUpper.acosCheck (S.lo/2) (proposeAngle (S.lo/2))) &&
  decide (proposeAngle (S.lo/2)+max (atLevel T S (bottom T S)) (atLevel T S ((7/20)^2))≤priceCurve T.hi)
@[no_expose] def nearLeafFast (T S : Bounds) : Bool :=
  let p := proposeAngle (S.lo / 2)
  decide (p + max (atLevel T S (bottom T S)) (atLevel T S ((7 / 20) ^ 2)) ≤ priceCurve T.hi) &&
    (decide (0 < S.lo ∧ CheckSqrt (DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.sineBox S) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.root S)) &&
      Exact.Interval.InverseTrigUpper.acosCheck (S.lo / 2) p)
@[csimp] theorem nearLeaf_eq_fast : nearLeaf = nearLeafFast := by
  funext T S; unfold nearLeaf nearLeafFast; rw [Bool.and_comm]
def outside (T S : Bounds) : Bool := decide (7/20<T.lo-S.hi ∨ 7/20<S.lo-T.hi)
def nearRun (T S : Bounds) : ℕ→Bool
  | 0 => outside T S || nearLeaf T S
  | k+1 => (outside T S || nearLeaf T S) ||
    (if S.hi-S.lo≤T.hi-T.lo then nearRun (leftHalf T) S k && nearRun (rightHalf T) S k
     else nearRun T (leftHalf S) k && nearRun T (rightHalf S) k)
def movingRoot := nearRun ⟨151/100,235/100⟩ ⟨116/100,2⟩ 52

private def mSC : Int := 268435456
@[inline] private def divFloorSC (n : Int) : Int := Int.ediv n mSC
@[inline] private def divCeilSC (n : Int) : Int := - Int.ediv (-n) mSC
private def ofQFloor (x : Lower.NativeKernel.Q) : Int := Int.ediv (x.num * mSC) (Int.ofNat x.den)
private def ofQCeil (x : Lower.NativeKernel.Q) : Int := - Int.ediv (- (x.num * mSC)) (Int.ofNat x.den)
private def ofRatFloor (x : ℚ) : Int := ofQFloor (NativeBridge.ofRat x)
private def ofRatCeil (x : ℚ) : Int := ofQCeil (NativeBridge.ofRat x)
private def qKnotArr : Array Lower.NativeKernel.Q := Array.ofFn fun i : Fin 43 => NativeBridge.ofRat (knot i)
@[inline] private def qKnotGet (i : Nat) (hi : i < 43) : Lower.NativeKernel.Q :=
  qKnotArr[i]'(by simp only [qKnotArr, Array.size_ofFn]; exact hi)

private def qPriceCurve (t : Lower.NativeKernel.Q) : Lower.NativeKernel.Q :=
  let base := Lower.NativeKernel.Q.mul ⟨50, 1⟩ (Lower.NativeKernel.Q.sub t ⟨151, 100⟩)
  let dropSum := Fin.foldl 42 (fun sum i =>
    let v := Lower.NativeKernel.Q.sub base (Lower.NativeKernel.Q.ofNat i.val)
    let r := Lower.NativeKernel.Q.max Lower.NativeKernel.Q.zero (Lower.NativeKernel.Q.min Lower.NativeKernel.Q.one v)
    Lower.NativeKernel.Q.add sum (Lower.NativeKernel.Q.mul (Lower.NativeKernel.Q.sub (qKnotGet i.val (by omega)) (qKnotGet (i.val + 1) (by omega))) r))
    Lower.NativeKernel.Q.zero
  Lower.NativeKernel.Q.sub (qKnotGet 0 (by decide)) dropSum

private structure IB where
  lo : Int
  hi : Int
  deriving Inhabited

@[inline] private def ibAdd (a b : IB) : IB := ⟨a.lo + b.lo, a.hi + b.hi⟩
@[inline] private def ibSub (a b : IB) : IB := ⟨a.lo - b.hi, a.hi - b.lo⟩
@[inline] private def ibMul (a b : IB) : IB :=
  let p1 := a.lo * b.lo; let p2 := a.lo * b.hi; let p3 := a.hi * b.lo; let p4 := a.hi * b.hi
  ⟨divFloorSC (min (min p1 p2) (min p3 p4)), divCeilSC (max (max p1 p2) (max p3 p4))⟩

private def cM51_20 : IB := ⟨ofRatFloor (-51/20), ofRatCeil (-51/20)⟩
private def c6_5 : IB := ⟨ofRatFloor (6/5), ofRatCeil (6/5)⟩
private def cY49 : IB := ⟨ofRatFloor (49/400), ofRatCeil (49/400)⟩
private def cY49Half : IB := ⟨ofRatFloor (49/800), ofRatCeil (49/800)⟩

private structure SData where
  ok : Bool
  pSCeil : Int
  loFl : Int
  loCe : Int
  hiFl : Int
  hiCe : Int
  iS : IB
  iS2 : IB
  inv2S : IB
  rootS : IB
  deriving Inhabited

private def mkSData (S : Lower.NativeKernel.Bounds) : SData :=
  let loFl := ofQFloor S.lo; let loCe := ofQCeil S.lo
  let hiFl := ofQFloor S.hi; let hiCe := ofQCeil S.hi
  let iS : IB := ⟨loFl, hiCe⟩
  let iS2 := ibMul iS iS
  let sbLo := Lower.NativeKernel.Q.sub Lower.NativeKernel.Q.one (Lower.NativeKernel.Q.mul (Lower.NativeKernel.Q.sq S.hi) ⟨1, 4⟩)
  let sbHi := Lower.NativeKernel.Q.sub Lower.NativeKernel.Q.one (Lower.NativeKernel.Q.mul (Lower.NativeKernel.Q.sq S.lo) ⟨1, 4⟩)
  let rLo := Lower.NativeKernel.Trig.lowerRoot sbLo
  let rHi := Lower.NativeKernel.Q.add (Lower.NativeKernel.Trig.lowerRoot sbHi) ⟨1, Lower.NativeKernel.Trig.rootScale⟩
  let pS := Lower.NativeKernel.Trig.proposeAngle (Lower.NativeKernel.Q.half S.lo)
  let ok := Lower.NativeKernel.Q.lt Lower.NativeKernel.Q.zero S.lo && (0 < loFl && 0 < hiCe) &&
    Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero sbLo && Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero rLo &&
    Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero rHi && Lower.NativeKernel.Q.le (Lower.NativeKernel.Q.sq rLo) sbLo &&
    Lower.NativeKernel.Q.le sbHi (Lower.NativeKernel.Q.sq rHi) && Lower.NativeKernel.Q.le rLo rHi &&
    Lower.NativeKernel.Trig.acosCheck (Lower.NativeKernel.Q.half S.lo) pS
  let inv2S : IB :=
    if 0 < hiCe && 0 < loFl then
      ⟨ofQFloor (Lower.NativeKernel.Q.div Lower.NativeKernel.Q.one (Lower.NativeKernel.Q.mul ⟨2, 1⟩ S.hi)),
       ofQCeil (Lower.NativeKernel.Q.div Lower.NativeKernel.Q.one (Lower.NativeKernel.Q.mul ⟨2, 1⟩ S.lo))⟩
    else ⟨0, 0⟩
  ⟨ok, ofQCeil pS, loFl, loCe, hiFl, hiCe, iS, iS2, inv2S, ⟨ofQFloor rLo, ofQCeil rHi⟩⟩

private structure TData where
  loFl : Int
  loCe : Int
  hiFl : Int
  hiCe : Int
  iT : IB
  iT2 : IB
  pcFl : Int
  deriving Inhabited

private def mkTData (T : Lower.NativeKernel.Bounds) : TData :=
  let loFl := ofQFloor T.lo; let loCe := ofQCeil T.lo
  let hiFl := ofQFloor T.hi; let hiCe := ofQCeil T.hi
  let iT : IB := ⟨loFl, hiCe⟩
  ⟨loFl, loCe, hiFl, hiCe, iT, ibMul iT iT, ofQFloor (qPriceCurve T.hi)⟩

@[inline] private def atLevelInt (t : TData) (s : SData) (y yHalf : IB) : Int :=
  let w := ibMul (ibSub (ibSub t.iT2 s.iS2) y) s.inv2S
  let lvl := ibAdd (ibMul w cM51_20) (ibMul (ibMul s.iS (ibSub (ibMul w w) yHalf)) c6_5)
  (ibMul s.rootS lvl).hi

@[inline] private def nearGapBot (t : TData) (s : SData) : IB :=
  let gLo := max (0 : Int) (max (t.loFl - s.hiCe) (s.loFl - t.hiCe))
  let gHi := max (0 : Int) (max (t.loCe - s.hiFl) (s.loCe - t.hiFl))
  ⟨divFloorSC (gLo * gLo), divCeilSC (gHi * gHi)⟩

@[inline] private def nearHalfIB (b : IB) : IB :=
  ⟨Int.ediv b.lo 2, - Int.ediv (-b.hi) 2⟩

@[inline] private def nearLeafInt (t : TData) (s : SData) : Bool :=
  if !s.ok then false else
  let yBot := nearGapBot t s
  let a1 := atLevelInt t s yBot (nearHalfIB yBot)
  let a2 := atLevelInt t s cY49 cY49Half
  decide (s.pSCeil + max a1 a2 ≤ t.pcFl)

private abbrev KeyM := Int × Nat × Int × Nat
@[inline] private def keyOfM (b : Lower.NativeKernel.Bounds) : KeyM := (b.lo.num, b.lo.den, b.hi.num, b.hi.den)
private structure MSt where
  mT : Std.HashMap KeyM TData := ∅
  mS : Std.HashMap KeyM SData := ∅

private def getT (B : Lower.NativeKernel.Bounds) (m : Std.HashMap KeyM TData) : TData × Std.HashMap KeyM TData :=
  let k := keyOfM B; match m[k]? with | some v => (v, m) | none => let v := mkTData B; (v, m.insert k v)
private def getS (B : Lower.NativeKernel.Bounds) (m : Std.HashMap KeyM SData) : SData × Std.HashMap KeyM SData :=
  let k := keyOfM B; match m[k]? with | some v => (v, m) | none => let v := mkSData B; (v, m.insert k v)

@[inline] private def outsideQ (T S : Lower.NativeKernel.Bounds) : Bool :=
  Lower.NativeKernel.Q.lt ⟨7, 20⟩ (Lower.NativeKernel.Q.sub T.lo S.hi) ||
  Lower.NativeKernel.Q.lt ⟨7, 20⟩ (Lower.NativeKernel.Q.sub S.lo T.hi)

private def nearRunInt (k : Nat) (T S : Lower.NativeKernel.Bounds) (td : TData) (sd : SData) (st : MSt) : Bool × MSt :=
  if outsideQ T S || nearLeafInt td sd then (true, st)
  else match k with
    | 0 => (false, st)
    | k + 1 =>
      if Lower.NativeKernel.Q.le S.width T.width then
        let tL := T.leftHalf; let tR := T.rightHalf
        let (tdL, mT1) := getT tL st.mT
        let (b1, st1) := nearRunInt k tL S tdL sd { st with mT := mT1 }
        if !b1 then (false, st1) else
        let (tdR, mT2) := getT tR st1.mT
        nearRunInt k tR S tdR sd { st1 with mT := mT2 }
      else
        let sL := S.leftHalf; let sR := S.rightHalf
        let (sdL, mS1) := getS sL st.mS
        let (b1, st1) := nearRunInt k T sL td sdL { st with mS := mS1 }
        if !b1 then (false, st1) else
        let (sdR, mS2) := getS sR st1.mS
        nearRunInt k T sR td sdR { st1 with mS := mS2 }

@[no_expose] def movingRootFast : Bool :=
  let T := NativeIntervalBridge.ofBounds ⟨151/100, 235/100⟩
  let S := NativeIntervalBridge.ofBounds ⟨116/100, 2⟩
  (nearRunInt 52 T S (mkTData T) (mkSData S) {}).1

private def qMSC : ℚ := (mSC : ℚ)

private theorem qMSC_pos : 0 < qMSC := by norm_num [qMSC, mSC]

private def Enc (B : Bounds) (I : IB) : Prop :=
  B.lo ≤ B.hi ∧ (I.lo : ℚ) / qMSC ≤ B.lo ∧ B.hi ≤ (I.hi : ℚ) / qMSC

private theorem divFloor_div_le (n : Int) {d : Int} (hd : 0 < d) :
    ((Int.ediv n d : Int) : ℚ) ≤ (n : ℚ) / (d : ℚ) := by
  have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  rw [le_div_iff₀ hdq]
  exact_mod_cast Int.ediv_mul_le n hd.ne'

private theorem le_divCeil_div (n : Int) {d : Int} (hd : 0 < d) :
    (n : ℚ) / (d : ℚ) ≤ ((- Int.ediv (-n) d : Int) : ℚ) := by
  have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  rw [div_le_iff₀ hdq]
  have hmul : Int.ediv (-n) d * d ≤ -n := Int.ediv_mul_le (-n) hd.ne'
  have hmul' : n ≤ (- Int.ediv (-n) d) * d := by rw [Int.neg_mul]; exact Int.le_neg_of_le_neg (by simpa using hmul)
  exact_mod_cast hmul'

private theorem divFloorSC_le (n : Int) :
    ((divFloorSC n : Int) : ℚ) / qMSC ≤ (n : ℚ) / qMSC ^ 2 := by
  have h := divFloor_div_le n (by decide : 0 < mSC)
  have hq : 0 < qMSC := qMSC_pos
  have h' : ((divFloorSC n : Int) : ℚ) ≤ (n : ℚ) / qMSC := h
  rw [sq, ← div_div]
  exact div_le_div_of_nonneg_right h' hq.le

private theorem le_divCeilSC (n : Int) :
    (n : ℚ) / qMSC ^ 2 ≤ ((divCeilSC n : Int) : ℚ) / qMSC := by
  have h := le_divCeil_div n (by decide : 0 < mSC)
  have hq : 0 < qMSC := qMSC_pos
  have h' : (n : ℚ) / qMSC ≤ ((divCeilSC n : Int) : ℚ) := h
  rw [sq, ← div_div]
  exact div_le_div_of_nonneg_right h' hq.le

private theorem ofQFloor_le {x : Lower.NativeKernel.Q} (hx : 0 < x.den) :
    ((ofQFloor x : Int) : ℚ) / qMSC ≤ NativeBridge.toRat x := by
  have hd : (0 : Int) < Int.ofNat x.den := Int.natCast_pos.mpr hx
  have h := divFloor_div_le (x.num * mSC) hd
  have hm : (0 : ℚ) < qMSC := qMSC_pos
  have hdx : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast hx
  unfold ofQFloor NativeBridge.toRat
  rw [div_le_iff₀ hm, div_mul_eq_mul_div, le_div_iff₀ hdx]
  have h' := (le_div_iff₀ hdx).mp h
  simpa only [qMSC, Int.cast_mul, Int.cast_natCast] using h'

private theorem le_ofQCeil {x : Lower.NativeKernel.Q} (hx : 0 < x.den) :
    NativeBridge.toRat x ≤ ((ofQCeil x : Int) : ℚ) / qMSC := by
  have hd : (0 : Int) < Int.ofNat x.den := Int.natCast_pos.mpr hx
  have h := le_divCeil_div (x.num * mSC) hd
  have hm : (0 : ℚ) < qMSC := qMSC_pos
  have hdx : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast hx
  unfold ofQCeil NativeBridge.toRat
  rw [le_div_iff₀ hm, div_mul_eq_mul_div, div_le_iff₀ hdx]
  have h' := (div_le_iff₀ hdx).mp h
  simpa only [qMSC, Int.cast_mul, Int.cast_natCast] using h'

private theorem ofRatFloor_le (x : ℚ) :
    ((ofRatFloor x : Int) : ℚ) / qMSC ≤ x := by
  simpa [ofRatFloor, NativeBridge.toRat_ofRat] using ofQFloor_le (NativeBridge.ofRat_den_pos x)

private theorem le_ofRatCeil (x : ℚ) :
    x ≤ ((ofRatCeil x : Int) : ℚ) / qMSC := by
  simpa [ofRatCeil, NativeBridge.toRat_ofRat] using le_ofQCeil (NativeBridge.ofRat_den_pos x)

private theorem enc_add {A B : Bounds} {IA IB' : IB} (hA : Enc A IA) (hB : Enc B IB') :
    Enc (addBounds A B) (ibAdd IA IB') := by
  refine ⟨by dsimp [addBounds]; linarith [hA.1, hB.1], ?_, ?_⟩ <;>
    simp only [addBounds, ibAdd, Int.cast_add, add_div] <;> linarith [hA.2.1, hA.2.2, hB.2.1, hB.2.2]

private theorem enc_sub {A B : Bounds} {IA IB' : IB} (hA : Enc A IA) (hB : Enc B IB') :
    Enc (subBounds A B) (ibSub IA IB') := by
  refine ⟨by dsimp [subBounds, addBounds, negBounds]; linarith [hA.1, hB.1], ?_, ?_⟩ <;>
    simp only [subBounds, addBounds, negBounds, ibSub, Int.cast_sub, sub_div] <;>
    linarith [hA.2.1, hA.2.2, hB.2.1, hB.2.2]

private theorem rect_corners {x0 x x1 y0 y y1 : ℚ} (hx0 : x0 ≤ x) (hx1 : x ≤ x1)
    (hy0 : y0 ≤ y) (hy1 : y ≤ y1) :
    min (min (x0 * y0) (x0 * y1)) (min (x1 * y0) (x1 * y1)) ≤ x * y ∧
    x * y ≤ max (max (x0 * y0) (x0 * y1)) (max (x1 * y0) (x1 * y1)) := by
  have hlo : min (min (x0 * y0) (x0 * y1)) (min (x1 * y0) (x1 * y1)) ≤ x * y := by
    rcases le_total 0 y with hy | hy
    · have hxy := mul_le_mul_of_nonneg_right hx0 hy
      rcases le_total 0 x0 with hx | hx
      · exact (min_le_left _ _).trans ((min_le_left _ _).trans ((mul_le_mul_of_nonneg_left hy0 hx).trans hxy))
      · exact (min_le_left _ _).trans ((min_le_right _ _).trans (by nlinarith))
    · have hxy : x1 * y ≤ x * y := by nlinarith
      rcases le_total 0 x1 with hx | hx
      · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by nlinarith))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by nlinarith))
  have hhi : x * y ≤ max (max (x0 * y0) (x0 * y1)) (max (x1 * y0) (x1 * y1)) := by
    rcases le_total 0 y with hy | hy
    · have hxy := mul_le_mul_of_nonneg_right hx1 hy
      rcases le_total 0 x1 with hx | hx
      · exact hxy.trans ((by nlinarith : x1 * y ≤ x1 * y1).trans ((le_max_right _ _).trans (le_max_right _ _)))
      · exact hxy.trans ((by nlinarith : x1 * y ≤ x1 * y0).trans ((le_max_left _ _).trans (le_max_right _ _)))
    · have hxy : x * y ≤ x0 * y := by nlinarith
      rcases le_total 0 x0 with hx | hx
      · exact hxy.trans ((by nlinarith : x0 * y ≤ x0 * y1).trans ((le_max_right _ _).trans (le_max_left _ _)))
      · exact hxy.trans ((by nlinarith : x0 * y ≤ x0 * y0).trans ((le_max_left _ _).trans (le_max_left _ _)))
  exact ⟨hlo, hhi⟩

private theorem enc_mul {A B : Bounds} {IA IB' : IB} (hA : Enc A IA) (hB : Enc B IB') :
    Enc (mulBounds A B) (ibMul IA IB') := by
  have pt_mem (x y : ℚ) (hx : (IA.lo : ℚ) / qMSC ≤ x ∧ x ≤ (IA.hi : ℚ) / qMSC)
      (hy : (IB'.lo : ℚ) / qMSC ≤ y ∧ y ≤ (IB'.hi : ℚ) / qMSC) :
      ((ibMul IA IB').lo : ℚ) / qMSC ≤ x * y ∧ x * y ≤ ((ibMul IA IB').hi : ℚ) / qMSC := by
    let p1 := IA.lo * IB'.lo; let p2 := IA.lo * IB'.hi
    let p3 := IA.hi * IB'.lo; let p4 := IA.hi * IB'.hi
    have ⟨hlo, hhi⟩ := rect_corners hx.1 hx.2 hy.1 hy.2
    have hL : ((min (min p1 p2) (min p3 p4) : Int) : ℚ) / qMSC ^ 2 ≤ x * y := by
      have hmin : ((min (min p1 p2) (min p3 p4) : Int) : ℚ) / qMSC ^ 2 ≤
          min (min (((IA.lo : ℚ) / qMSC) * ((IB'.lo : ℚ) / qMSC)) (((IA.lo : ℚ) / qMSC) * ((IB'.hi : ℚ) / qMSC)))
              (min (((IA.hi : ℚ) / qMSC) * ((IB'.lo : ℚ) / qMSC)) (((IA.hi : ℚ) / qMSC) * ((IB'.hi : ℚ) / qMSC))) := by
        refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;> rw [div_mul_div_comm, ← sq] <;>
          exact div_le_div_of_nonneg_right (by exact_mod_cast (by first
            | exact (min_le_left _ _).trans (min_le_left _ _)
            | exact (min_le_left _ _).trans (min_le_right _ _)
            | exact (min_le_right _ _).trans (min_le_left _ _)
            | exact (min_le_right _ _).trans (min_le_right _ _))) (sq_nonneg _)
      exact hmin.trans hlo
    have hU : x * y ≤ ((max (max p1 p2) (max p3 p4) : Int) : ℚ) / qMSC ^ 2 := by
      have hmax : max (max (((IA.lo : ℚ) / qMSC) * ((IB'.lo : ℚ) / qMSC)) (((IA.lo : ℚ) / qMSC) * ((IB'.hi : ℚ) / qMSC)))
              (max (((IA.hi : ℚ) / qMSC) * ((IB'.lo : ℚ) / qMSC)) (((IA.hi : ℚ) / qMSC) * ((IB'.hi : ℚ) / qMSC))) ≤
          ((max (max p1 p2) (max p3 p4) : Int) : ℚ) / qMSC ^ 2 := by
        refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> rw [div_mul_div_comm, ← sq] <;>
          exact div_le_div_of_nonneg_right (by exact_mod_cast (by first
            | exact (le_max_left _ _).trans (le_max_left _ _)
            | exact (le_max_right _ _).trans (le_max_left _ _)
            | exact (le_max_left _ _).trans (le_max_right _ _)
            | exact (le_max_right _ _).trans (le_max_right _ _))) (sq_nonneg _)
      exact hhi.trans hmax
    exact ⟨(divFloorSC_le _).trans hL, hU.trans (le_divCeilSC _)⟩
  have h1 := pt_mem A.lo B.lo ⟨hA.2.1, hA.1.trans hA.2.2⟩ ⟨hB.2.1, hB.1.trans hB.2.2⟩
  have h2 := pt_mem A.lo B.hi ⟨hA.2.1, hA.1.trans hA.2.2⟩ ⟨hB.2.1.trans hB.1, hB.2.2⟩
  have h3 := pt_mem A.hi B.lo ⟨hA.2.1.trans hA.1, hA.2.2⟩ ⟨hB.2.1, hB.1.trans hB.2.2⟩
  have h4 := pt_mem A.hi B.hi ⟨hA.2.1.trans hA.1, hA.2.2⟩ ⟨hB.2.1.trans hB.1, hB.2.2⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp [mulBounds]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  · dsimp [mulBounds]
    exact le_min (le_min h1.1 h2.1) (le_min h3.1 h4.1)
  · dsimp [mulBounds]
    exact max_le (max_le h1.2 h2.2) (max_le h3.2 h4.2)

private theorem enc_scale {A : Bounds} {IA IC : IB} {k : ℚ} (hA : Enc A IA)
    (hC : Enc (pointBounds k) IC) : Enc (scaleBounds A k) (ibMul IA IC) :=
  enc_mul hA hC

private theorem qPriceCurve_den_pos (t : Lower.NativeKernel.Q) : 0 < (qPriceCurve t).den := by
  unfold qPriceCurve
  exact NativeBridge.sub_den_pos _ _

private theorem qKnotGet_eq (i : Nat) (hi : i < 43) :
    qKnotGet i hi = NativeBridge.ofRat (knot ⟨i, hi⟩) := by
  simp only [qKnotGet, qKnotArr, Array.getElem_ofFn]

private theorem foldl_qadd (m : Nat) (g : Fin 42 → Lower.NativeKernel.Q) (hg : ∀ i, 0 < (g i).den) (hm : m ≤ 42) :
    let res := Fin.foldl m (fun sum (i : Fin m) => Lower.NativeKernel.Q.add sum (g ⟨i.val, by omega⟩)) Lower.NativeKernel.Q.zero
    0 < res.den ∧ NativeBridge.toRat res = ∑ i : Fin m, NativeBridge.toRat (g ⟨i.val, by omega⟩) := by
  induction m with
  | zero =>
    rw [Fin.foldl_zero]
    refine ⟨by decide, by simp [NativeBridge.toRat_zero]⟩
  | succ m ih =>
    obtain ⟨hd, hsum⟩ := ih (by omega)
    dsimp only
    rw [Fin.foldl_succ_last]
    have hsuf : (Fin.foldl m (fun sum (i : Fin m) => sum.add (g ⟨↑i.castSucc, by omega⟩)) Lower.NativeKernel.Q.zero) =
        (Fin.foldl m (fun sum (i : Fin m) => sum.add (g ⟨i.val, by omega⟩)) Lower.NativeKernel.Q.zero) := rfl
    rw [hsuf]
    refine ⟨NativeBridge.add_den_pos _ _, ?_⟩
    rw [NativeBridge.toRat_add hd (hg _), hsum, Fin.sum_univ_castSucc]
    rfl

private theorem toRat_qPriceCurve {t : Lower.NativeKernel.Q} (ht : 0 < t.den) :
    NativeBridge.toRat (qPriceCurve t) = priceCurve (NativeBridge.toRat t) := by
  set base := Lower.NativeKernel.Q.mul ⟨50, 1⟩ (Lower.NativeKernel.Q.sub t ⟨151, 100⟩)
  let g : Fin 42 → Lower.NativeKernel.Q := fun i =>
    let v := Lower.NativeKernel.Q.sub base (Lower.NativeKernel.Q.ofNat i.val)
    let r := Lower.NativeKernel.Q.max Lower.NativeKernel.Q.zero (Lower.NativeKernel.Q.min Lower.NativeKernel.Q.one v)
    Lower.NativeKernel.Q.mul (Lower.NativeKernel.Q.sub (qKnotGet i.val (by omega)) (qKnotGet (i.val + 1) (by omega))) r
  have hgDen : ∀ i : Fin 42, 0 < (g i).den := fun _ => NativeBridge.mul_den_pos _ _
  have ⟨hd, hsum⟩ := foldl_qadd 42 g hgDen le_rfl
  have hgEq : ∀ i : Fin 42, NativeBridge.toRat (g i) = drop i * ramp (NativeBridge.toRat t) i := by
    intro i
    have hbaseDen : 0 < base.den := NativeBridge.mul_den_pos _ _
    have hvDen : 0 < (Lower.NativeKernel.Q.sub base (Lower.NativeKernel.Q.ofNat i.val)).den := NativeBridge.sub_den_pos _ _
    have hminDen : 0 < (Lower.NativeKernel.Q.min Lower.NativeKernel.Q.one (Lower.NativeKernel.Q.sub base (Lower.NativeKernel.Q.ofNat i.val))).den :=
      NativeIntervalBridge.min_den_pos (by decide) hvDen
    have hrDen : 0 < (Lower.NativeKernel.Q.max Lower.NativeKernel.Q.zero (Lower.NativeKernel.Q.min Lower.NativeKernel.Q.one (Lower.NativeKernel.Q.sub base (Lower.NativeKernel.Q.ofNat i.val)))).den :=
      NativeIntervalBridge.max_den_pos (by decide) hminDen
    have hk0 : qKnotGet i.val (by omega) = NativeBridge.ofRat (knot i.castSucc) :=
      qKnotGet_eq i.val (by omega)
    have hk1 : qKnotGet (i.val + 1) (by omega) = NativeBridge.ofRat (knot i.succ) :=
      qKnotGet_eq (i.val + 1) (by omega)
    have hksubDen : 0 < (Lower.NativeKernel.Q.sub (qKnotGet i.val (by omega)) (qKnotGet (i.val + 1) (by omega))).den :=
      NativeBridge.sub_den_pos _ _
    dsimp only [g]
    rw [NativeBridge.toRat_mul hksubDen hrDen,
      NativeBridge.toRat_sub (by rw [hk0]; exact NativeBridge.ofRat_den_pos _) (by rw [hk1]; exact NativeBridge.ofRat_den_pos _),
      hk0, hk1, NativeBridge.toRat_ofRat, NativeBridge.toRat_ofRat]
    have hdrop : drop i = knot i.castSucc - knot i.succ := rfl
    rw [← hdrop]
    refine congrArg (drop i * ·) ?_
    rw [NativeIntervalBridge.toRat_max (by decide) hminDen, NativeBridge.toRat_zero,
      NativeIntervalBridge.toRat_min (by decide) hvDen, NativeBridge.toRat_one,
      NativeBridge.toRat_sub hbaseDen (by simp [Lower.NativeKernel.Q.ofNat] : 0 < (Lower.NativeKernel.Q.ofNat i.val).den)]
    have hbase : NativeBridge.toRat base = 50 * (NativeBridge.toRat t - 151 / 100) := by
      dsimp [base]
      rw [NativeBridge.toRat_mul (by decide) (NativeBridge.sub_den_pos _ _),
        NativeBridge.toRat_sub ht (by decide)]
      norm_num [NativeBridge.toRat]
    have hnat : NativeBridge.toRat (Lower.NativeKernel.Q.ofNat i.val) = (i.val : ℚ) := by
      simp [Lower.NativeKernel.Q.ofNat, NativeBridge.toRat]
    rw [hbase, hnat]
    rfl
  unfold qPriceCurve priceCurve
  have hk0 : qKnotGet 0 (by decide) = NativeBridge.ofRat (knot 0) := qKnotGet_eq 0 (by decide)
  have hfoldEq : Fin.foldl 42 (fun sum (i : Fin 42) => sum.add (g ⟨i.val, i.isLt⟩)) Lower.NativeKernel.Q.zero =
      Fin.foldl 42 (fun sum (i : Fin 42) => sum.add (g i)) Lower.NativeKernel.Q.zero := rfl
  change NativeBridge.toRat ((qKnotGet 0 (by decide)).sub
    (Fin.foldl 42 (fun sum (i : Fin 42) => sum.add (g ⟨i.val, i.isLt⟩)) Lower.NativeKernel.Q.zero)) = _
  rw [hfoldEq, NativeBridge.toRat_sub (by rw [hk0]; exact NativeBridge.ofRat_den_pos _) hd, hk0, NativeBridge.toRat_ofRat, hsum]
  exact congrArg (knot 0 - ·) (Finset.sum_congr rfl fun i _ => hgEq ⟨i.val, i.isLt⟩)

private theorem max_div_nonneg {a b c : ℚ} (hc : 0 ≤ c) :
    max a b / c = max (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc)]

private theorem cY49_enc : Enc (pointBounds ((7 / 20 : ℚ) ^ 2)) cY49 := by
  have h49 : (pointBounds ((7 / 20 : ℚ) ^ 2)).lo = 49 / 400 ∧ (pointBounds ((7 / 20 : ℚ) ^ 2)).hi = 49 / 400 := by
    norm_num [pointBounds]
  exact ⟨le_rfl, h49.1 ▸ ofRatFloor_le (49/400), h49.2 ▸ le_ofRatCeil (49/400)⟩

private theorem cY49Half_enc : Enc (pointBounds ((7 / 20 : ℚ) ^ 2 / 2)) cY49Half := by
  have h49 : (pointBounds ((7 / 20 : ℚ) ^ 2 / 2)).lo = 49 / 800 ∧ (pointBounds ((7 / 20 : ℚ) ^ 2 / 2)).hi = 49 / 800 := by
    norm_num [pointBounds]
  exact ⟨le_rfl, h49.1 ▸ ofRatFloor_le (49/800), h49.2 ▸ le_ofRatCeil (49/800)⟩

private theorem cM51_20_enc : Enc (pointBounds (-51/20)) cM51_20 :=
  ⟨le_rfl, ofRatFloor_le (-51/20), le_ofRatCeil (-51/20)⟩

private theorem c6_5_enc : Enc (pointBounds (6/5)) c6_5 :=
  ⟨le_rfl, ofRatFloor_le (6/5), le_ofRatCeil (6/5)⟩

private theorem atLevelInt_ge {T S : Bounds} {td : TData} {sd : SData} {y : ℚ} {yI yHI : IB}
    (hT2 : Enc (mulBounds T T) td.iT2) (hS1 : Enc S sd.iS) (hS2 : Enc (mulBounds S S) sd.iS2)
    (hInv : Enc ⟨(2 * S.hi)⁻¹, (2 * S.lo)⁻¹⟩ sd.inv2S)
    (hRt : Enc (DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.root S) sd.rootS)
    (hy : Enc (pointBounds y) yI) (hyH : Enc (pointBounds (y / 2)) yHI) :
    atLevel T S y ≤ ((atLevelInt td sd yI yHI : Int) : ℚ) / qMSC := by
  have hw := enc_mul (enc_sub (enc_sub hT2 hS2) hy) hInv
  have h51 := enc_scale hw cM51_20_enc
  have hww := enc_sub (enc_mul hw hw) hyH
  have hsww := enc_mul hS1 hww
  have h65 := enc_scale hsww c6_5_enc
  have hlvl := enc_add h51 h65
  have hmul := enc_mul hRt hlvl
  exact hmul.2.2

private theorem nearLeafInt_sound {T S : Lower.NativeKernel.Bounds} {td : TData} {sd : SData}
    (hT : NativeIntervalBridge.ValidB T) (hS : NativeIntervalBridge.ValidB S)
    (hTn : (NativeIntervalBridge.toBounds T).lo ≤ (NativeIntervalBridge.toBounds T).hi)
    (hSn : (NativeIntervalBridge.toBounds S).lo ≤ (NativeIntervalBridge.toBounds S).hi)
    (htd : td = mkTData T) (hsd : sd = mkSData S)
    (ok : nearLeafInt td sd = true) :
    nearLeaf (NativeIntervalBridge.toBounds T) (NativeIntervalBridge.toBounds S) = true := by
  set T' := NativeIntervalBridge.toBounds T
  set S' := NativeIntervalBridge.toBounds S
  set sbLo := Lower.NativeKernel.Q.sub Lower.NativeKernel.Q.one (Lower.NativeKernel.Q.mul (Lower.NativeKernel.Q.sq S.hi) ⟨1, 4⟩)
  set sbHi := Lower.NativeKernel.Q.sub Lower.NativeKernel.Q.one (Lower.NativeKernel.Q.mul (Lower.NativeKernel.Q.sq S.lo) ⟨1, 4⟩)
  set rLo := Lower.NativeKernel.Trig.lowerRoot sbLo
  set rHi := Lower.NativeKernel.Q.add (Lower.NativeKernel.Trig.lowerRoot sbHi) ⟨1, Lower.NativeKernel.Trig.rootScale⟩
  set pS := Lower.NativeKernel.Trig.proposeAngle (Lower.NativeKernel.Q.half S.lo)
  have hsok : sd.ok = true := by
    by_cases h : sd.ok
    · exact h
    · unfold nearLeafInt at ok; simp [h] at ok
  have hleQ : ((sd.pSCeil + max (atLevelInt td sd (nearGapBot td sd) (nearHalfIB (nearGapBot td sd)))
      (atLevelInt td sd cY49 cY49Half) : Int) : ℚ) ≤ (td.pcFl : ℚ) := by
    unfold nearLeafInt at ok
    simp only [hsok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at ok
    exact_mod_cast ok
  have hsok' : (mkSData S).ok = true := hsd ▸ hsok
  dsimp only [mkSData] at hsok'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsok'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hSposQ, ⟨hLoFl, hHiCe⟩⟩, hSbLoQ⟩, hrLoQ⟩, hrHiQ⟩, hrLoSqQ⟩, hrHiSqQ⟩, hrLoHiQ⟩, hAcosQ⟩ := hsok'
  have hsbLoDen : 0 < sbLo.den := NativeBridge.sub_den_pos _ _
  have hsbHiDen : 0 < sbHi.den := NativeBridge.sub_den_pos _ _
  have hrLoDen : 0 < rLo.den := NativeIntervalBridge.lowerRoot_den_pos _
  have hrHiDen : 0 < rHi.den := NativeBridge.add_den_pos _ _
  have hpSDen : 0 < pS.den := NativeIntervalBridge.proposeAngle_den_pos _
  have hSloPos : 0 < S'.lo := by
    have h := (NativeIntervalBridge.q_lt_iff (by decide : 0 < Lower.NativeKernel.Q.zero.den) hS.1).mp hSposQ
    simpa [NativeBridge.toRat_zero, S', NativeIntervalBridge.toBounds] using h
  have hsbLoVal : NativeBridge.toRat sbLo = (DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.sineBox S').lo := by
    dsimp [sbLo, DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.sineBox, S', NativeIntervalBridge.toBounds]
    rw [NativeBridge.toRat_sub (by decide) (NativeBridge.mul_den_pos _ _), NativeBridge.toRat_one,
      NativeBridge.toRat_mul (NativeIntervalBridge.sq_den_pos _) (by decide),
      NativeIntervalBridge.toRat_sq hS.2, show NativeBridge.toRat ⟨1, 4⟩ = 1 / 4 by norm_num [NativeBridge.toRat]]
    ring
  have hsbHiVal : NativeBridge.toRat sbHi = (DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.sineBox S').hi := by
    dsimp [sbHi, DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.sineBox, S', NativeIntervalBridge.toBounds]
    rw [NativeBridge.toRat_sub (by decide) (NativeBridge.mul_den_pos _ _), NativeBridge.toRat_one,
      NativeBridge.toRat_mul (NativeIntervalBridge.sq_den_pos _) (by decide),
      NativeIntervalBridge.toRat_sq hS.1, show NativeBridge.toRat ⟨1, 4⟩ = 1 / 4 by norm_num [NativeBridge.toRat]]
    ring
  have hrLoVal : NativeBridge.toRat rLo = (DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.root S').lo := by
    dsimp [rLo, DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.root]
    rw [NativeIntervalBridge.toRat_lowerRoot hsbLoDen, hsbLoVal]
    rfl
  have hrHiVal : NativeBridge.toRat rHi = (DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.root S').hi := by
    dsimp [rHi, DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.root]
    have hsc : (0 : Nat) < Lower.NativeKernel.Trig.rootScale := by decide
    rw [NativeBridge.toRat_add (NativeIntervalBridge.lowerRoot_den_pos _) hsc,
      NativeIntervalBridge.toRat_lowerRoot hsbHiDen, hsbHiVal]
    have hrs : NativeBridge.toRat ⟨1, Lower.NativeKernel.Trig.rootScale⟩ = 1 / DiskCovering.N29.Lower.Classification.TenInnerRadial.rootScale := by
      norm_num [NativeBridge.toRat, Lower.NativeKernel.Trig.rootScale, DiskCovering.N29.Lower.Classification.TenInnerRadial.rootScale]
    rw [hrs]; rfl
  have hCheckSqrt : CheckSqrt (DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.sineBox S') (DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.root S') := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← hsbLoVal, ← NativeBridge.toRat_zero]
      exact (NativeBridge.q_le_iff (by decide) hsbLoDen).mp hSbLoQ
    · rw [← hrLoVal, ← NativeBridge.toRat_zero]
      exact (NativeBridge.q_le_iff (by decide) hrLoDen).mp hrLoQ
    · rw [← hrHiVal, ← NativeBridge.toRat_zero]
      exact (NativeBridge.q_le_iff (by decide) hrHiDen).mp hrHiQ
    · rw [← hrLoVal, ← hsbLoVal, ← NativeIntervalBridge.toRat_sq hrLoDen]
      exact (NativeBridge.q_le_iff (NativeIntervalBridge.sq_den_pos _) hsbLoDen).mp hrLoSqQ
    · rw [← hrHiVal, ← hsbHiVal, ← NativeIntervalBridge.toRat_sq hrHiDen]
      exact (NativeBridge.q_le_iff hsbHiDen (NativeIntervalBridge.sq_den_pos _)).mp hrHiSqQ
  have hpSVal : NativeBridge.toRat pS = proposeAngle (S'.lo / 2) := by
    dsimp [pS, S', NativeIntervalBridge.toBounds]
    rw [NativeIntervalBridge.toRat_proposeAngle (NativeIntervalBridge.half_den_pos hS.1),
      NativeIntervalBridge.toRat_half hS.1]
  have hAcos : Exact.Interval.InverseTrigUpper.acosCheck (S'.lo / 2) (proposeAngle (S'.lo / 2)) = true := by
    rw [← hpSVal]
    have hhalf : S'.lo / 2 = NativeBridge.toRat (Lower.NativeKernel.Q.half S.lo) := by
      rw [NativeIntervalBridge.toRat_half hS.1]; rfl
    rw [hhalf, ← NativeIntervalBridge.acosCheck_eq (NativeIntervalBridge.half_den_pos hS.1) hpSDen]
    exact hAcosQ
  have hT_enc : Enc T' td.iT := by
    have : td.iT = ⟨ofQFloor T.lo, ofQCeil T.hi⟩ := by rw [htd]; rfl
    rw [this]; exact ⟨hTn, ofQFloor_le hT.1, le_ofQCeil hT.2⟩
  have hS_enc : Enc S' sd.iS := by
    have : sd.iS = ⟨ofQFloor S.lo, ofQCeil S.hi⟩ := by rw [hsd]; rfl
    rw [this]; exact ⟨hSn, ofQFloor_le hS.1, le_ofQCeil hS.2⟩
  have hT2 : Enc (mulBounds T' T') td.iT2 := by
    have : td.iT2 = ibMul td.iT td.iT := by rw [htd]; rfl
    rw [this]; exact enc_mul hT_enc hT_enc
  have hS2 : Enc (mulBounds S' S') sd.iS2 := by
    have : sd.iS2 = ibMul sd.iS sd.iS := by rw [hsd]; rfl
    rw [this]; exact enc_mul hS_enc hS_enc
  have hInv : Enc ⟨(2 * S'.hi)⁻¹, (2 * S'.lo)⁻¹⟩ sd.inv2S := by
    have hinvVal : sd.inv2S = ⟨ofQFloor (Lower.NativeKernel.Q.div Lower.NativeKernel.Q.one (Lower.NativeKernel.Q.mul ⟨2, 1⟩ S.hi)),
        ofQCeil (Lower.NativeKernel.Q.div Lower.NativeKernel.Q.one (Lower.NativeKernel.Q.mul ⟨2, 1⟩ S.lo))⟩ := by
      rw [hsd]; dsimp only [mkSData]; simp [hLoFl, hHiCe]
    rw [hinvVal]
    refine ⟨?_, ?_, ?_⟩
    · exact inv_anti₀ (mul_pos (by norm_num) hSloPos) (mul_le_mul_of_nonneg_left hSn (by norm_num))
    · have := ofQFloor_le (NativeIntervalBridge.div_den_pos Lower.NativeKernel.Q.one (Lower.NativeKernel.Q.mul ⟨2, 1⟩ S.hi))
      rwa [NativeIntervalBridge.toRat_div (by decide) (NativeBridge.mul_den_pos _ _),
        NativeBridge.toRat_one, NativeBridge.toRat_mul (by decide) hS.2, show NativeBridge.toRat ⟨2, 1⟩ = 2 by norm_num [NativeBridge.toRat],
        one_div] at this
    · have := le_ofQCeil (NativeIntervalBridge.div_den_pos Lower.NativeKernel.Q.one (Lower.NativeKernel.Q.mul ⟨2, 1⟩ S.lo))
      rwa [NativeIntervalBridge.toRat_div (by decide) (NativeBridge.mul_den_pos _ _),
        NativeBridge.toRat_one, NativeBridge.toRat_mul (by decide) hS.1, show NativeBridge.toRat ⟨2, 1⟩ = 2 by norm_num [NativeBridge.toRat],
        one_div] at this
  have hrLoHi : (DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.root S').lo ≤ (DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.root S').hi := by
    rw [← hrLoVal, ← hrHiVal]
    exact (NativeBridge.q_le_iff hrLoDen hrHiDen).mp hrLoHiQ
  have hRt : Enc (DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.root S') sd.rootS := by
    have : sd.rootS = ⟨ofQFloor rLo, ofQCeil rHi⟩ := by rw [hsd]; rfl
    rw [this]; exact ⟨hrLoHi, hrLoVal ▸ ofQFloor_le hrLoDen, hrHiVal ▸ le_ofQCeil hrHiDen⟩
  have htdFl : td.loFl = ofQFloor T.lo ∧ td.loCe = ofQCeil T.lo ∧ td.hiFl = ofQFloor T.hi ∧ td.hiCe = ofQCeil T.hi := by
    rw [htd]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hsdFl : sd.loFl = ofQFloor S.lo ∧ sd.loCe = ofQCeil S.lo ∧ sd.hiFl = ofQFloor S.hi ∧ sd.hiCe = ofQCeil S.hi := by
    rw [hsd]; exact ⟨rfl, rfl, rfl, rfl⟩
  set gLo := max (0 : Int) (max (td.loFl - sd.hiCe) (sd.loFl - td.hiCe))
  set gHi := max (0 : Int) (max (td.loCe - sd.hiFl) (sd.loCe - td.hiFl))
  have hGapLo : ((gLo : Int) : ℚ) / qMSC ≤ DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.gap T' S' := by
    have hq : 0 < qMSC := qMSC_pos
    have h1 : ((td.loFl : ℚ) - (sd.hiCe : ℚ)) / qMSC ≤ T'.lo - S'.hi := by
      rw [sub_div]; exact sub_le_sub (htdFl.1 ▸ ofQFloor_le hT.1) (hsdFl.2.2.2 ▸ le_ofQCeil hS.2)
    have h2 : ((sd.loFl : ℚ) - (td.hiCe : ℚ)) / qMSC ≤ S'.lo - T'.hi := by
      rw [sub_div]; exact sub_le_sub (hsdFl.1 ▸ ofQFloor_le hS.1) (htdFl.2.2.2 ▸ le_ofQCeil hT.2)
    unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.gap
    dsimp only [gLo]; push_cast
    rw [max_div_nonneg hq.le, max_div_nonneg hq.le, zero_div]
    exact max_le (le_max_left _ _) (max_le (h1.trans ((le_max_left _ _).trans (le_max_right _ _)))
      (h2.trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hGapHi : DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.gap T' S' ≤ ((gHi : Int) : ℚ) / qMSC := by
    have hq : 0 < qMSC := qMSC_pos
    have h1 : T'.lo - S'.hi ≤ ((td.loCe : ℚ) - (sd.hiFl : ℚ)) / qMSC := by
      rw [sub_div]; exact sub_le_sub (htdFl.2.1 ▸ le_ofQCeil hT.1) (hsdFl.2.2.1 ▸ ofQFloor_le hS.2)
    have h2 : S'.lo - T'.hi ≤ ((sd.loCe : ℚ) - (td.hiFl : ℚ)) / qMSC := by
      rw [sub_div]; exact sub_le_sub (hsdFl.2.1 ▸ le_ofQCeil hS.1) (htdFl.2.2.1 ▸ ofQFloor_le hT.2)
    unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.gap
    dsimp only [gHi]; push_cast
    rw [max_div_nonneg hq.le, max_div_nonneg hq.le, zero_div]
    exact max_le (le_max_left _ _) (max_le (h1.trans ((le_max_left _ _).trans (le_max_right _ _)))
      (h2.trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hGLoNN : 0 ≤ ((gLo : Int) : ℚ) / qMSC :=
    div_nonneg (by exact_mod_cast (le_max_left (0 : Int) _)) qMSC_pos.le
  have hBotEnc : Enc (pointBounds (bottom T' S')) (nearGapBot td sd) := by
    refine ⟨le_rfl, ?_, ?_⟩
    · have hsq : ((gLo * gLo : Int) : ℚ) / qMSC ^ 2 ≤ bottom T' S' := by
        unfold bottom; rw [sq, Int.cast_mul, sq, ← div_mul_div_comm]
        exact mul_le_mul hGapLo hGapLo hGLoNN (hGLoNN.trans hGapLo)
      exact (divFloorSC_le _).trans hsq
    · have hsq : bottom T' S' ≤ ((gHi * gHi : Int) : ℚ) / qMSC ^ 2 := by
        unfold bottom; rw [sq, Int.cast_mul, sq, ← div_mul_div_comm]
        exact mul_le_mul hGapHi hGapHi (hGLoNN.trans hGapLo) (hGLoNN.trans (hGapLo.trans hGapHi))
      exact hsq.trans (le_divCeilSC _)
  have hBotHalfEnc : Enc (pointBounds (bottom T' S' / 2)) (nearHalfIB (nearGapBot td sd)) := by
    refine ⟨le_rfl, ?_, ?_⟩
    · have h := divFloor_div_le (nearGapBot td sd).lo (by decide : 0 < (2 : Int))
      have hdiv := div_le_div_of_nonneg_right h qMSC_pos.le
      rw [div_right_comm] at hdiv
      exact hdiv.trans (div_le_div_of_nonneg_right hBotEnc.2.1 (by norm_num))
    · have h := le_divCeil_div (nearGapBot td sd).hi (by decide : 0 < (2 : Int))
      have hdiv := div_le_div_of_nonneg_right h qMSC_pos.le
      rw [div_right_comm] at hdiv
      exact (div_le_div_of_nonneg_right hBotEnc.2.2 (by norm_num)).trans hdiv
  have ha1 := atLevelInt_ge hT2 hS_enc hS2 hInv hRt hBotEnc hBotHalfEnc
  have ha2 := atLevelInt_ge hT2 hS_enc hS2 hInv hRt cY49_enc cY49Half_enc
  have hpSLe : proposeAngle (S'.lo / 2) ≤ (sd.pSCeil : ℚ) / qMSC := by
    have : sd.pSCeil = ofQCeil pS := by rw [hsd]; rfl
    rw [this, ← hpSVal]; exact le_ofQCeil hpSDen
  have hpcLe : (td.pcFl : ℚ) / qMSC ≤ priceCurve T'.hi := by
    have : td.pcFl = ofQFloor (qPriceCurve T.hi) := by rw [htd]; rfl
    rw [this]; dsimp [T', NativeIntervalBridge.toBounds]
    rw [← toRat_qPriceCurve hT.2]; exact ofQFloor_le (qPriceCurve_den_pos _)
  have hsumLe : ((sd.pSCeil : ℚ) + max ((atLevelInt td sd (nearGapBot td sd) (nearHalfIB (nearGapBot td sd)) : Int) : ℚ)
      ((atLevelInt td sd cY49 cY49Half : Int) : ℚ)) / qMSC ≤ (td.pcFl : ℚ) / qMSC :=
    div_le_div_of_nonneg_right (by exact_mod_cast hleQ) qMSC_pos.le
  have hpay : proposeAngle (S'.lo / 2) + max (atLevel T' S' (bottom T' S')) (atLevel T' S' ((7 / 20) ^ 2)) ≤ priceCurve T'.hi := by
    rw [add_div] at hsumLe
    have hmax : max (atLevel T' S' (bottom T' S')) (atLevel T' S' ((7 / 20) ^ 2)) ≤
        (max ((atLevelInt td sd (nearGapBot td sd) (nearHalfIB (nearGapBot td sd)) : Int) : ℚ)
          ((atLevelInt td sd cY49 cY49Half : Int) : ℚ)) / qMSC := by
      rw [max_div_nonneg qMSC_pos.le]
      exact max_le_max ha1 ha2
    linarith [hpSLe, hmax, hsumLe, hpcLe]
  unfold nearLeaf
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hSloPos, hCheckSqrt⟩, hAcos⟩, hpay⟩

private theorem outsideQ_eq {T S : Lower.NativeKernel.Bounds}
    (hT : NativeIntervalBridge.ValidB T) (hS : NativeIntervalBridge.ValidB S) :
    outsideQ T S = outside (NativeIntervalBridge.toBounds T) (NativeIntervalBridge.toBounds S) := by
  unfold outsideQ outside NativeIntervalBridge.toBounds
  have h1 := NativeIntervalBridge.q_lt_iff (by decide : 0 < (⟨7, 20⟩ : Lower.NativeKernel.Q).den)
    (NativeBridge.sub_den_pos T.lo S.hi)
  have h2 := NativeIntervalBridge.q_lt_iff (by decide : 0 < (⟨7, 20⟩ : Lower.NativeKernel.Q).den)
    (NativeBridge.sub_den_pos S.lo T.hi)
  rw [NativeBridge.toRat_sub hT.1 hS.2] at h1
  rw [NativeBridge.toRat_sub hS.1 hT.2] at h2
  have h720 : NativeBridge.toRat ⟨7, 20⟩ = 7 / 20 := by norm_num [NativeBridge.toRat]
  rw [h720] at h1 h2
  rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, h1, h2]

private def TMemOk (m : Std.HashMap KeyM TData) : Prop :=
  ∀ k v, m[k]? = some v → ∀ B, keyOfM B = k → v = mkTData B

private def SMemOk (m : Std.HashMap KeyM SData) : Prop :=
  ∀ k v, m[k]? = some v → ∀ B, keyOfM B = k → v = mkSData B

private theorem keyOfM_inj {A B : Lower.NativeKernel.Bounds} (h : keyOfM A = keyOfM B) : A = B := by
  cases A with | mk alo ahi => cases B with | mk blo bhi =>
  cases alo; cases ahi; cases blo; cases bhi
  simp [keyOfM] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

private theorem getT_spec (B : Lower.NativeKernel.Bounds) {m : Std.HashMap KeyM TData} (hm : TMemOk m) :
    (getT B m).1 = mkTData B ∧ TMemOk (getT B m).2 := by
  dsimp only [getT]
  cases h : m[keyOfM B]? with
  | some v =>
    exact ⟨hm _ _ h B rfl, hm⟩
  | none =>
    refine ⟨rfl, ?_⟩
    intro k v hk B' hB'
    rw [Std.HashMap.getElem?_insert] at hk
    split at hk
    · rename_i heq
      have hkey : keyOfM B = k := beq_iff_eq.mp heq
      cases keyOfM_inj (hkey.trans hB'.symm)
      cases hk; rfl
    · exact hm k v hk B' hB'

private theorem getS_spec (B : Lower.NativeKernel.Bounds) {m : Std.HashMap KeyM SData} (hm : SMemOk m) :
    (getS B m).1 = mkSData B ∧ SMemOk (getS B m).2 := by
  dsimp only [getS]
  cases h : m[keyOfM B]? with
  | some v =>
    exact ⟨hm _ _ h B rfl, hm⟩
  | none =>
    refine ⟨rfl, ?_⟩
    intro k v hk B' hB'
    rw [Std.HashMap.getElem?_insert] at hk
    split at hk
    · rename_i heq
      have hkey : keyOfM B = k := beq_iff_eq.mp heq
      cases keyOfM_inj (hkey.trans hB'.symm)
      cases hk; rfl
    · exact hm k v hk B' hB'

private theorem nearRunInt_sound (k : Nat) (T S : Lower.NativeKernel.Bounds) (td : TData) (sd : SData) (st : MSt)
    (hT : NativeIntervalBridge.ValidB T) (hS : NativeIntervalBridge.ValidB S)
    (hTn : (NativeIntervalBridge.toBounds T).lo ≤ (NativeIntervalBridge.toBounds T).hi)
    (hSn : (NativeIntervalBridge.toBounds S).lo ≤ (NativeIntervalBridge.toBounds S).hi)
    (htd : td = mkTData T) (hsd : sd = mkSData S) (hmT : TMemOk st.mT) (hmS : SMemOk st.mS) :
    (TMemOk (nearRunInt k T S td sd st).2.mT ∧ SMemOk (nearRunInt k T S td sd st).2.mS) ∧
    ((nearRunInt k T S td sd st).1 = true → nearRun (NativeIntervalBridge.toBounds T) (NativeIntervalBridge.toBounds S) k = true) := by
  induction k generalizing T S td sd st with
  | zero =>
    dsimp only [nearRunInt, nearRun]
    by_cases hleaf : (outsideQ T S || nearLeafInt td sd) = true
    · simp only [hleaf, ↓reduceIte]
      refine ⟨⟨hmT, hmS⟩, fun _ => ?_⟩
      rcases Bool.or_eq_true_iff.mp hleaf with ho | hn
      · rw [← outsideQ_eq hT hS, ho]; exact Bool.true_or _
      · rw [nearLeafInt_sound hT hS hTn hSn htd hsd hn]; exact Bool.or_true _
    · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨hmT, hmS⟩, fun h => False.elim h⟩
  | succ k ih =>
    dsimp only [nearRunInt, nearRun]
    by_cases hleaf : (outsideQ T S || nearLeafInt td sd) = true
    · simp only [hleaf, ↓reduceIte]
      refine ⟨⟨hmT, hmS⟩, fun _ => ?_⟩
      rcases Bool.or_eq_true_iff.mp hleaf with ho | hn
      · rw [← outsideQ_eq hT hS, ho]; exact Bool.true_or _
      · rw [nearLeafInt_sound hT hS hTn hSn htd hsd hn]; simp only [Bool.or_true, Bool.true_or]
    · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]
      by_cases hcmp : Lower.NativeKernel.Q.le S.width T.width = true
      · simp only [hcmp, ↓reduceIte]
        have hTLn : (NativeIntervalBridge.toBounds T.leftHalf).lo ≤ (NativeIntervalBridge.toBounds T.leftHalf).hi := by
          rw [NativeIntervalBridge.toBounds_leftHalf hT]; dsimp [leftHalf, Geometry.Circle.HarmonicCapTree.midpoint]; linarith [hTn]
        have hTRn : (NativeIntervalBridge.toBounds T.rightHalf).lo ≤ (NativeIntervalBridge.toBounds T.rightHalf).hi := by
          rw [NativeIntervalBridge.toBounds_rightHalf hT]; dsimp [rightHalf, Geometry.Circle.HarmonicCapTree.midpoint]; linarith [hTn]
        have hT1 := getT_spec T.leftHalf hmT
        have hstep1 := ih T.leftHalf S (getT T.leftHalf st.mT).1 sd { mT := (getT T.leftHalf st.mT).2, mS := st.mS }
          (NativeIntervalBridge.leftHalf_valid hT) hS hTLn hSn hT1.1 hsd hT1.2 hmS
        cases hres1 : nearRunInt k T.leftHalf S (getT T.leftHalf st.mT).1 sd { mT := (getT T.leftHalf st.mT).2, mS := st.mS } with
        | mk b1 st1 =>
          rw [hres1] at hstep1
          cases b1 with
          | false =>
            exact ⟨hstep1.1, fun h => False.elim (Bool.false_ne_true h)⟩
          | true =>
            have hT2 := getT_spec T.rightHalf hstep1.1.1
            have hstep2 := ih T.rightHalf S (getT T.rightHalf st1.mT).1 sd { mT := (getT T.rightHalf st1.mT).2, mS := st1.mS }
              (NativeIntervalBridge.rightHalf_valid hT) hS hTRn hSn hT2.1 hsd hT2.2 hstep1.1.2
            refine ⟨hstep2.1, fun h => ?_⟩
            have hcmp' : (NativeIntervalBridge.toBounds S).hi - (NativeIntervalBridge.toBounds S).lo ≤
                (NativeIntervalBridge.toBounds T).hi - (NativeIntervalBridge.toBounds T).lo := by
              have := (NativeBridge.q_le_iff (NativeBridge.sub_den_pos _ _) (NativeBridge.sub_den_pos _ _)).mp hcmp
              change NativeBridge.toRat S.width ≤ NativeBridge.toRat T.width at this
              rwa [NativeIntervalBridge.toRat_width hS, NativeIntervalBridge.toRat_width hT] at this
            simp only [hcmp', ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true]
            right
            refine ⟨?_, ?_⟩
            · rw [← NativeIntervalBridge.toBounds_leftHalf hT]; exact hstep1.2 rfl
            · rw [← NativeIntervalBridge.toBounds_rightHalf hT]; exact hstep2.2 h
      · simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
        have hSLn : (NativeIntervalBridge.toBounds S.leftHalf).lo ≤ (NativeIntervalBridge.toBounds S.leftHalf).hi := by
          rw [NativeIntervalBridge.toBounds_leftHalf hS]; dsimp [leftHalf, Geometry.Circle.HarmonicCapTree.midpoint]; linarith [hSn]
        have hSRn : (NativeIntervalBridge.toBounds S.rightHalf).lo ≤ (NativeIntervalBridge.toBounds S.rightHalf).hi := by
          rw [NativeIntervalBridge.toBounds_rightHalf hS]; dsimp [rightHalf, Geometry.Circle.HarmonicCapTree.midpoint]; linarith [hSn]
        have hS1 := getS_spec S.leftHalf hmS
        have hstep1 := ih T S.leftHalf td (getS S.leftHalf st.mS).1 { mT := st.mT, mS := (getS S.leftHalf st.mS).2 }
          hT (NativeIntervalBridge.leftHalf_valid hS) hTn hSLn htd hS1.1 hmT hS1.2
        cases hres1 : nearRunInt k T S.leftHalf td (getS S.leftHalf st.mS).1 { mT := st.mT, mS := (getS S.leftHalf st.mS).2 } with
        | mk b1 st1 =>
          rw [hres1] at hstep1
          cases b1 with
          | false =>
            exact ⟨hstep1.1, fun h => False.elim (Bool.false_ne_true h)⟩
          | true =>
            have hS2 := getS_spec S.rightHalf hstep1.1.2
            have hstep2 := ih T S.rightHalf td (getS S.rightHalf st1.mS).1 { mT := st1.mT, mS := (getS S.rightHalf st1.mS).2 }
              hT (NativeIntervalBridge.rightHalf_valid hS) hTn hSRn htd hS2.1 hstep1.1.1 hS2.2
            refine ⟨hstep2.1, fun h => ?_⟩
            have hcmp' : ¬ ((NativeIntervalBridge.toBounds S).hi - (NativeIntervalBridge.toBounds S).lo ≤
                (NativeIntervalBridge.toBounds T).hi - (NativeIntervalBridge.toBounds T).lo) := by
              intro hle
              apply hcmp
              exact (NativeBridge.q_le_iff (NativeBridge.sub_den_pos _ _) (NativeBridge.sub_den_pos _ _)).mpr
                (by change NativeBridge.toRat S.width ≤ NativeBridge.toRat T.width; rwa [NativeIntervalBridge.toRat_width hS, NativeIntervalBridge.toRat_width hT])
            simp only [hcmp', ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true]
            right
            refine ⟨?_, ?_⟩
            · rw [← NativeIntervalBridge.toBounds_leftHalf hS]; exact hstep1.2 rfl
            · rw [← NativeIntervalBridge.toBounds_rightHalf hS]; exact hstep2.2 h

theorem movingRootFast_sound : movingRootFast = true → movingRoot = true := by
  intro h
  let T := NativeIntervalBridge.ofBounds ⟨151/100, 235/100⟩
  let S := NativeIntervalBridge.ofBounds ⟨116/100, 2⟩
  have hT := NativeIntervalBridge.ofBounds_valid ⟨151/100, 235/100⟩
  have hS := NativeIntervalBridge.ofBounds_valid ⟨116/100, 2⟩
  have hTn : (NativeIntervalBridge.toBounds T).lo ≤ (NativeIntervalBridge.toBounds T).hi := by
    rw [NativeIntervalBridge.toBounds_ofBounds]; norm_num
  have hSn : (NativeIntervalBridge.toBounds S).lo ≤ (NativeIntervalBridge.toBounds S).hi := by
    rw [NativeIntervalBridge.toBounds_ofBounds]; norm_num
  have hm0T : TMemOk (∅ : Std.HashMap KeyM TData) := by intro k v hk; simp at hk
  have hm0S : SMemOk (∅ : Std.HashMap KeyM SData) := by intro k v hk; simp at hk
  have res := (nearRunInt_sound 52 T S (mkTData T) (mkSData S) {} hT hS hTn hSn rfl rfl hm0T hm0S).2 h
  rwa [NativeIntervalBridge.toBounds_ofBounds, NativeIntervalBridge.toBounds_ofBounds] at res

noncomputable section

theorem leaf_moving {T S : Bounds} (ok : nearLeaf T S=true) {t s y : ℝ}
    (ht : Contains T t) (hs : Contains S s) (hi : y≤(7/20:ℝ)^2) (dy : (t-s)^2≤y) :
    capMass (-51/20) (6/5) t s y≤moving t := by
  obtain ⟨h1,pay⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨h',angle⟩ := Bool.and_eq_true_iff.mp h1
  obtain ⟨sp,rt⟩ := of_decide_eq_true h'
  have sp' : (0:ℝ)<S.lo := by exact_mod_cast sp
  have sr := Exact.Interval.sqrt rt (x:=1-s^2/4) (by
    constructor <;> dsimp [DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.sineBox] <;> push_cast <;>
      nlinarith only [pow_le_pow_left₀ sp'.le hs.1 2,pow_le_pow_left₀ (sp'.trans_le hs.1).le hs.2 2])
  have ar := Exact.Interval.InverseTrigUpper.acos_sound angle (show ((S.lo/2:ℚ):ℝ)≤s/2 by push_cast; linarith [hs.1])
  have bound (v : ℚ) : capMass (-51/20) (6/5) t s v≤(proposeAngle (S.lo/2):ℝ)+(atLevel T S v:ℝ) := by
    let w := (t^2-s^2-(v:ℝ))/(2*s)
    have proj : Contains (DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.projectionBox T S v) w := DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.projection_mem ht hs sp v
    have half : Contains (pointBounds (v/2)) ((v:ℝ)/2) := by simpa only [Rat.cast_div,Rat.cast_ofNat] using pointBounds_contains (v/2)
    have B := addBounds_contains (scaleBounds_contains proj (-51/20))
      (scaleBounds_contains (mulBounds_contains hs (subBounds_contains (mulBounds_contains proj proj) half)) (6/5))
    have rhs := (mulBounds_contains sr B).2
    change Real.sqrt (1-s^2/4)*(w*((-51/20:ℚ):ℝ)+(s*(w*w-(v:ℝ)/2))*((6/5:ℚ):ℝ))≤(atLevel T S v:ℝ) at rhs
    push_cast at rhs
    change Real.arccos (s/2)+Real.sqrt (1-s^2/4)*((-51/20)*w+(6/5)*s*(w^2-(v:ℝ)/2))≤_
    nlinarith only [ar,rhs]
  have gap' : (DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.gap T S:ℝ)≤|t-s| := by
    unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.gap; push_cast
    exact max_le (abs_nonneg _) (max_le (by linarith [ht.1,hs.2,le_abs_self (t-s)])
      (by linarith [hs.1,ht.2,neg_le_abs (t-s)]))
  have low : (bottom T S:ℝ)≤y := by
    unfold bottom; push_cast
    have := pow_le_pow_left₀ (show (0:ℝ)≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.gap T S:ℝ) by unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.gap; push_cast; exact le_max_left _ _) gap' 2
    rw [sq_abs] at this; exact this.trans dy
  have pay' : (proposeAngle (S.lo/2):ℝ)+max (atLevel T S (bottom T S):ℝ) (atLevel T S ((7/20)^2):ℝ)≤(priceCurve T.hi:ℝ) :=
    by exact_mod_cast (of_decide_eq_true pay)
  apply le_trans _ (curve_antitone ht.2)
  rw [←curve_cast]
  apply Geometry.Circle.HarmonicCapEnvelope.capMass_le_of_y_endpoints
    (low:=(bottom T S:ℝ)) (high:=((((7/20:ℚ)^2):ℚ):ℝ)) (by norm_num) (sp'.trans_le hs.1) ⟨low,by norm_num at hi ⊢; exact hi⟩
  · exact (bound (bottom T S)).trans ((add_le_add_right (le_max_left _ _) _).trans pay')
  · exact (bound _).trans ((add_le_add_right (le_max_right _ _) _).trans pay')

theorem moving_domain {k : ℕ} {T S : Bounds} (ok : nearRun T S k=true) {t s y : ℝ}
    (ht : Contains T t) (hs : Contains S s) (hi : y≤(7/20:ℝ)^2) (dy : (t-s)^2≤y) (dif : |t-s|≤7/20) :
    capMass (-51/20) (6/5) t s y≤moving t := by
  have leaf {J K : Bounds} (h : (outside J K || nearLeaf J K)=true) (u : Contains J t) (v : Contains K s) :
      capMass (-51/20) (6/5) t s y≤moving t := by
    rcases Bool.or_eq_true_iff.mp h with empty|h
    · unfold outside at empty
      obtain ⟨d,e⟩ := _root_.abs_le.mp dif
      rcases of_decide_eq_true empty with h|h
      · have := (show (7/20:ℝ)<(J.lo:ℝ)-K.hi by
          simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_sub] using (Rat.cast_lt (K := ℝ)).2 h)
        exfalso; linarith [u.1,v.2]
      · have := (show (7/20:ℝ)<(K.lo:ℝ)-J.hi by
          simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_sub] using (Rat.cast_lt (K := ℝ)).2 h)
        exfalso; linarith [u.2,v.1]
    · exact leaf_moving h u v hi dy
  induction k generalizing T S with
  | zero => exact leaf ok ht hs
  | succ k ih =>
    rcases Bool.or_eq_true_iff.mp ok with h|h
    · exact leaf h ht hs
    · split at h
      · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
        rcases midpoint_cases ht with v|v
        · exact ih l v hs
        · exact ih r v hs
      · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
        rcases midpoint_cases hs with v|v
        · exact ih l ht v
        · exact ih r ht v

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Shared
