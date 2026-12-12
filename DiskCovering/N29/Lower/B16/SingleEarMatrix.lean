module

public import DiskCovering.N29.Lower.B16.SingleEarApexPrice
public import DiskCovering.N29.Lower.B17.OwnerAngle
public import DiskCovering.N29.Lower.Classification.NativeIntervalBridge
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Classification.NativeIntervalBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix
open Exact.Interval Geometry.Circle.HarmonicCapTree DiskCovering.N29.Lower.Classification.TenInnerRadial Exact.Interval.ScalarTrigInterval DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot
open DiskCovering.N29.Lower.Classification.AnnularPrice (Price propose valid cost base zl zu sector_bound chord_range band_sound)
open scoped Classical
structure Local (extra : ℚ) (v w t d R β A : ℝ) : Prop where
  turn0 : 0≤t
  turnπ : t≤Real.pi
  common : t≤beta (q:ℝ) v+beta (q:ℝ) w+(extra:ℝ)
  dpos : 0<d
  R0 : 0≤R
  R1 : R≤1
  apex : β∈Set.Ioo 0 Real.pi
  sine : d=2*R*Real.sin β
  law : d^2=(v-w)^2+4*v*w*(Real.sin (t/2))^2
  area : A≤R^2*(Real.sin (2*β)/2+Real.sin β)

def turnStop (extra : ℚ) (V W T : Bounds) :=
  let a := angleRow V q
  let b := angleRow W q
  (a.check V q && b.check W q) && decide (a.upper+b.upper+extra<T.lo)

@[no_expose] def turnStopPrepared (extra : ℚ) (V W T : Bounds) : Bool :=
  let a := angleRow V q
  let b := angleRow W q
  decide (a.upper+b.upper+extra<T.lo) && (a.check V q && b.check W q)

@[csimp] theorem turnStop_eq_prepared : turnStop = turnStopPrepared := by
  funext extra V W T
  simp only [turnStop, turnStopPrepared, Bool.and_comm]

def paid (c : Price) (V W T : Bounds) :=
  let v := propose (zl V W T) (zu V W T)
  valid v && decide (cost c.rate v+c.intercept≤base c V W T)

def leaf (extra : ℚ) (c : Price) (V W T : Bounds) :=
  decide (0≤V.lo ∧ 0≤W.lo ∧ 0≤T.lo ∧ T.hi≤1 ∧ 0≤c.rate) &&
    ((turnStop extra V W T || decide (4<zl V W T)) || paid c V W T)

@[no_expose] def leafPrepared (extra : ℚ) (c : Price) (V W T : Bounds) : Bool :=
  decide (0≤V.lo ∧ 0≤W.lo ∧ 0≤T.lo ∧ T.hi≤1 ∧ 0≤c.rate) &&
    (turnStop extra V W T ||
      let low := zl V W T
      decide (4<low) ||
        let band := propose low (zu V W T)
        decide (cost c.rate band+c.intercept≤base c V W T) && valid band)

theorem leaf_eq_prepared : @leaf = @leafPrepared := by
  funext extra c V W T
  unfold leaf leafPrepared paid
  rw [Bool.or_assoc, Bool.and_comm (valid _)]

theorem leaf_sound {extra : ℚ} {c : Price} {V W T : Bounds} {v w t d R β A : ℝ} (H : Local extra v w t d R β A)
    (sv : Contains V v) (sw : Contains W w) (st : Contains T t) (ok : leaf extra c V W T=true) :
    (c.slope:ℝ)*t+c.intercept≤v*w*Real.sin t/2-(A+(c.rate:ℝ)*β) := by
  obtain ⟨dom,res⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨v0,w0,l0,h1,rate⟩ := of_decide_eq_true dom
  obtain ⟨low,hi⟩ := chord_range H.turn0 H.turnπ H.law sv sw st v0 w0 l0 (by linarith only [h1])
  have top := calc
    d = 2*R*Real.sin β := H.sine
    _ ≤ 2*R*1 := mul_le_mul_of_nonneg_left (Real.sin_le_one _) (by linarith [H.R0])
    _ ≤ 2 := by linarith only [H.R1]
  have four : d^2≤4 := by simpa only [show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ H.dpos.le top 2
  rcases Bool.or_eq_true_iff.mp res with reject|yes
  · rcases Bool.or_eq_true_iff.mp reject with outside|long
    · obtain ⟨both,price⟩ := Bool.and_eq_true_iff.mp outside
      obtain ⟨u,v'⟩ := Bool.and_eq_true_iff.mp both
      have a := (angleRow V q).sound u sv
      have b := (angleRow W q).sound v' sw
      have cut : ((angleRow V q).upper:ℝ)+(angleRow W q).upper+(extra:ℝ)<T.lo := by exact_mod_cast of_decide_eq_true price
      linarith only [H.common,a,b,cut,st.1]
    · have : (4:ℝ)<zl V W T := by exact_mod_cast of_decide_eq_true long
      linarith
  · obtain ⟨cert,pr⟩ := Bool.and_eq_true_iff.mp yes
    let B := propose (zl V W T) (zu V W T)
    have physical : (B.loSq:ℝ) ≤ d^2 ∧ d^2 ≤ (B.hiSq:ℝ) := by
      simpa [B,propose] using
        (show (0 ≤ d^2 ∧ (zl V W T:ℝ) ≤ d^2) ∧ d^2 ≤ 4 ∧ d^2 ≤ (zu V W T:ℝ)
          from ⟨⟨sq_nonneg d, low⟩, four, hi⟩)
    have cap := band_sound rate cert H.dpos H.R0 H.R1 H.apex H.sine physical
    have eq : (cost c.rate B:ℝ)+c.intercept≤(base c V W T:ℝ) := by exact_mod_cast of_decide_eq_true pr
    linarith only [cap,H.area,eq,sector_bound (c:=c) sv sw st v0 w0 H.turn0 H.turnπ (by linarith only [h1])]

def run (extra : ℚ) (c : Price) (V W T : Bounds) : ℕ→Bool
  | 0 => leaf extra c V W T
  | k+1 => leaf extra c V W T || (
      if 3*(T.hi-T.lo)≥max (V.hi-V.lo) (W.hi-W.lo) then
        run extra c V W (leftHalf T) k && run extra c V W (rightHalf T) k
      else if V.hi-V.lo≥W.hi-W.lo then
        run extra c (leftHalf V) W T k && run extra c (rightHalf V) W T k
      else run extra c V (leftHalf W) T k && run extra c V (rightHalf W) T k)

private theorem turnStop_native_eq {extra : Lower.NativeKernel.Q}
    {V W T : Lower.NativeKernel.Bounds}
    (he : 0 < extra.den) (hV : Lower.Classification.NativeIntervalBridge.ValidB V)
    (hW : Lower.Classification.NativeIntervalBridge.ValidB W)
    (hT : Lower.Classification.NativeIntervalBridge.ValidB T) :
    Lower.NativeKernel.Interval.turnStop extra V W T =
      turnStop (Lower.Classification.NativeBridge.toRat extra)
        (Lower.Classification.NativeIntervalBridge.toBounds V)
        (Lower.Classification.NativeIntervalBridge.toBounds W)
        (Lower.Classification.NativeIntervalBridge.toBounds T) := by
  rw [Lower.Classification.NativeIntervalBridge.turnStop_eq he hV hW hT]
  rfl

@[no_expose] def turnStopNative (extra : ℚ) (V W T : Bounds) : Bool :=
  Lower.NativeKernel.Interval.turnStop
    (Lower.Classification.NativeBridge.ofRat extra)
    (Lower.Classification.NativeIntervalBridge.ofBounds V)
    (Lower.Classification.NativeIntervalBridge.ofBounds W)
    (Lower.Classification.NativeIntervalBridge.ofBounds T)

@[csimp] theorem turnStop_eq_native : turnStop = turnStopNative := by
  funext extra V W T
  unfold turnStopNative
  symm
  rw [turnStop_native_eq (Lower.Classification.NativeBridge.ofRat_den_pos extra)
      (Lower.Classification.NativeIntervalBridge.ofBounds_valid V)
      (Lower.Classification.NativeIntervalBridge.ofBounds_valid W)
      (Lower.Classification.NativeIntervalBridge.ofBounds_valid T),
      Lower.Classification.NativeBridge.toRat_ofRat,
      Lower.Classification.NativeIntervalBridge.toBounds_ofBounds,
      Lower.Classification.NativeIntervalBridge.toBounds_ofBounds,
      Lower.Classification.NativeIntervalBridge.toBounds_ofBounds]

theorem matrixLeafCached_eq {extra rate slope intercept : Lower.NativeKernel.Q}
    {V W T : Lower.NativeKernel.Bounds}
    {C : Lower.NativeKernel.Interval.VWCached}
    (he : 0 < extra.den) (hr : 0 < rate.den) (_hs : 0 < slope.den) (hi : 0 < intercept.den)
    (hV : Lower.Classification.NativeIntervalBridge.ValidB V)
    (hW : Lower.Classification.NativeIntervalBridge.ValidB W)
    (hT : Lower.Classification.NativeIntervalBridge.ValidB T)
    (hTle : Lower.Classification.NativeBridge.toRat T.lo ≤ Lower.Classification.NativeBridge.toRat T.hi)
    (hC : Lower.Classification.NativeIntervalBridge.VWCachedOk slope V W C) :
    let res := Lower.NativeKernel.Interval.matrixLeafCached extra rate intercept V W T C
    res.1 = leaf (Lower.Classification.NativeBridge.toRat extra)
        ⟨Lower.Classification.NativeBridge.toRat rate,
         Lower.Classification.NativeBridge.toRat slope,
         Lower.Classification.NativeBridge.toRat intercept⟩
        (Lower.Classification.NativeIntervalBridge.toBounds V)
        (Lower.Classification.NativeIntervalBridge.toBounds W)
        (Lower.Classification.NativeIntervalBridge.toBounds T) ∧
      Lower.Classification.NativeIntervalBridge.VWCachedOk slope V W res.2 := by
  open Lower.Classification.NativeBridge Lower.Classification.NativeIntervalBridge in
  dsimp only
  unfold Lower.NativeKernel.Interval.matrixLeafCached leaf paid
  have h0d : 0 < Lower.NativeKernel.Q.zero.den := by decide
  have h1d : 0 < Lower.NativeKernel.Q.one.den := by decide
  have h4d : 0 < (⟨4, 1⟩ : Lower.NativeKernel.Q).den := by decide
  have h4r : toRat ⟨4, 1⟩ = 4 := by norm_num [toRat]
  have hdom :
      (Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero V.lo &&
       Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero W.lo &&
       Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero T.lo &&
       Lower.NativeKernel.Q.le T.hi Lower.NativeKernel.Q.one &&
       Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero rate) = true ↔
      (0 ≤ (toBounds V).lo ∧ 0 ≤ (toBounds W).lo ∧ 0 ≤ (toBounds T).lo ∧
       (toBounds T).hi ≤ 1 ∧ 0 ≤ toRat rate) := by
    simp only [Bool.and_eq_true, q_le_iff, h0d, h1d, hV.1, hW.1, hT.1, hT.2, hr,
      toRat_zero, toRat_one, toBounds]
    tauto
  by_cases hd :
      (Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero V.lo &&
       Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero W.lo &&
       Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero T.lo &&
       Lower.NativeKernel.Q.le T.hi Lower.NativeKernel.Q.one &&
       Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero rate) = true
  · simp only [hd, Bool.not_true, Bool.false_eq_true, ite_false]
    have hdom' := hdom.mp hd
    obtain ⟨htsEq, hC1⟩ := turnStopCached_eq he hV hW hT hC
    set C1 := (Lower.NativeKernel.Interval.turnStopCached extra V W T C).2
    rw [htsEq, turnStop_native_eq he hV hW hT]
    by_cases hts : turnStop (toRat extra) (toBounds V) (toBounds W) (toBounds T) = true
    · simp only [hts, ite_true, Bool.true_or, Bool.and_true]
      exact ⟨by simp [decide_eq_true hdom'], hC1⟩
    · simp only [hts, Bool.false_eq_true, ite_false, Bool.false_or]
      set low := Lower.NativeKernel.Interval.zlCached C1 T
      have hlowD : 0 < low.den := zlCached_den_pos hC1 hT
      have hlowR : toRat low = zl (toBounds V) (toBounds W) (toBounds T) := toRat_zlCached hC1 hT
      by_cases h4 : Lower.NativeKernel.Q.lt ⟨4, 1⟩ low = true
      · have h4' : 4 < zl (toBounds V) (toBounds W) (toBounds T) := by
          simpa [h4r, hlowR] using (q_lt_iff h4d hlowD).mp h4
        simp only [h4, ite_true]
        exact ⟨by simp [decide_eq_true hdom', decide_eq_true h4'], hC1⟩
      · have h4' : ¬ 4 < zl (toBounds V) (toBounds W) (toBounds T) := by
          simpa [h4r, hlowR] using mt (q_lt_iff h4d hlowD).mpr h4
        simp only [h4, Bool.false_eq_true, ite_false]
        refine ⟨?_, hC1⟩
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hdom', true_and, h4', false_or]
        set b := Lower.NativeKernel.Interval.proposeBand low (Lower.NativeKernel.Interval.zuCached C1 T)
        have hbV : ValidBand b := proposeBand_valid hlowD (zuCached_den_pos hC1 hT)
        have hbR : toBand b = propose (zl (toBounds V) (toBounds W) (toBounds T)) (zu (toBounds V) (toBounds W) (toBounds T)) := by
          rw [toBand_proposeBand hlowD (zuCached_den_pos hC1 hT), hlowR, toRat_zuCached hC1 hT]
        rw [q_le_iff (addRaw_den_pos (costBand_den_pos hr hbV) hi) (basePriceCached_den_pos hC1 hT),
            toRat_addRaw (costBand_den_pos hr hbV) hi, toRat_costBand hr hbV,
            toRat_basePriceCached hC1 hT hTle (toRat rate) (toRat intercept),
            validBand_eq hbV, hbR, and_comm]
  · simp only [Bool.not_eq_true] at hd
    simp only [hd, Bool.not_false, ite_true]
    refine ⟨?_, hC⟩
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq, false_iff]
    intro hall
    have := hdom.mpr hall.1
    rw [hd] at this; exact Bool.noConfusion this

private theorem matrixRunAux_eq {extra rate slope intercept : Lower.NativeKernel.Q}
    (he : 0 < extra.den) (hr : 0 < rate.den) (hs : 0 < slope.den) (hi : 0 < intercept.den)
    (k : ℕ) {V W T : Lower.NativeKernel.Bounds}
    {C : Lower.NativeKernel.Interval.VWCached}
    (hV : Lower.Classification.NativeIntervalBridge.ValidB V)
    (hW : Lower.Classification.NativeIntervalBridge.ValidB W)
    (hT : Lower.Classification.NativeIntervalBridge.ValidB T)
    (hTle : Lower.Classification.NativeBridge.toRat T.lo ≤ Lower.Classification.NativeBridge.toRat T.hi)
    (hC : Lower.Classification.NativeIntervalBridge.VWCachedOk slope V W C) :
    Lower.NativeKernel.Interval.matrixRunAux extra rate slope intercept V W T C k =
      run (Lower.Classification.NativeBridge.toRat extra)
        ⟨Lower.Classification.NativeBridge.toRat rate,
         Lower.Classification.NativeBridge.toRat slope,
         Lower.Classification.NativeBridge.toRat intercept⟩
        (Lower.Classification.NativeIntervalBridge.toBounds V)
        (Lower.Classification.NativeIntervalBridge.toBounds W)
        (Lower.Classification.NativeIntervalBridge.toBounds T) k := by
  open Lower.Classification.NativeBridge Lower.Classification.NativeIntervalBridge in
  induction k generalizing V W T C with
  | zero => exact (matrixLeafCached_eq he hr hs hi hV hW hT hTle hC).1
  | succ k ih =>
    unfold Lower.NativeKernel.Interval.matrixRunAux run
    obtain ⟨hlfEq, hC1⟩ := matrixLeafCached_eq he hr hs hi hV hW hT hTle hC
    dsimp only
    rw [hlfEq]
    by_cases hlf : leaf (toRat extra) ⟨toRat rate, toRat slope, toRat intercept⟩ (toBounds V) (toBounds W) (toBounds T) = true
    · simp [hlf]
    · simp only [hlf, Bool.false_eq_true, ite_false, Bool.false_or]
      have h3d : 0 < (⟨3, 1⟩ : Lower.NativeKernel.Q).den := by decide
      have h3r : toRat ⟨3, 1⟩ = 3 := by norm_num [toRat]
      have hdV : 0 < V.width.den := sub_den_pos _ _
      have hdW : 0 < W.width.den := sub_den_pos _ _
      have hdT : 0 < T.width.den := sub_den_pos _ _
      have hc1 : Lower.NativeKernel.Q.le (Lower.NativeKernel.Q.max V.width W.width)
          (Lower.NativeKernel.Q.mulRaw ⟨3, 1⟩ T.width) = true ↔
          3 * ((toBounds T).hi - (toBounds T).lo) ≥ max ((toBounds V).hi - (toBounds V).lo) ((toBounds W).hi - (toBounds W).lo) := by
        rw [q_le_iff (max_den_pos hdV hdW) (mulRaw_den_pos h3d hdT),
            toRat_max hdV hdW, toRat_mulRaw h3d hdT, h3r,
            toRat_width hV, toRat_width hW, toRat_width hT]
      have hc2 : Lower.NativeKernel.Q.le W.width V.width = true ↔
          (toBounds V).hi - (toBounds V).lo ≥ (toBounds W).hi - (toBounds W).lo := by
        rw [q_le_iff hdW hdV, toRat_width hW, toRat_width hV]
      by_cases h1 : Lower.NativeKernel.Q.le (Lower.NativeKernel.Q.max V.width W.width)
          (Lower.NativeKernel.Q.mulRaw ⟨3, 1⟩ T.width) = true
      · rw [ite_eq_left h1, ite_eq_left (hc1.mp h1)]
        have hLle : toRat T.leftHalf.lo ≤ toRat T.leftHalf.hi := by
          change toRat T.lo ≤ toRat (Lower.NativeKernel.Q.mid T.lo T.hi)
          rw [toRat_mid hT.1 hT.2]; linarith
        have hRle : toRat T.rightHalf.lo ≤ toRat T.rightHalf.hi := by
          change toRat (Lower.NativeKernel.Q.mid T.lo T.hi) ≤ toRat T.hi
          rw [toRat_mid hT.1 hT.2]; linarith
        rw [ih hV hW (leftHalf_valid hT) hLle hC1, ih hV hW (rightHalf_valid hT) hRle hC1,
            toBounds_leftHalf hT, toBounds_rightHalf hT]
      · rw [ite_eq_right h1, ite_eq_right (mt hc1.mpr h1)]
        by_cases h2 : Lower.NativeKernel.Q.le W.width V.width = true
        · rw [ite_eq_left h2, ite_eq_left (hc2.mp h2),
              ih (leftHalf_valid hV) hW hT hTle (mkVWCached_ok hs (leftHalf_valid hV) hW),
              ih (rightHalf_valid hV) hW hT hTle (mkVWCached_ok hs (rightHalf_valid hV) hW),
              toBounds_leftHalf hV, toBounds_rightHalf hV]
        · rw [ite_eq_right h2, ite_eq_right (mt hc2.mpr h2),
              ih hV (leftHalf_valid hW) hT hTle (mkVWCached_ok hs hV (leftHalf_valid hW)),
              ih hV (rightHalf_valid hW) hT hTle (mkVWCached_ok hs hV (rightHalf_valid hW)),
              toBounds_leftHalf hW, toBounds_rightHalf hW]

private theorem matrixRun_eq {extra rate slope intercept : Lower.NativeKernel.Q}
    (he : 0 < extra.den) (hr : 0 < rate.den) (hs : 0 < slope.den) (hi : 0 < intercept.den)
    (k : ℕ) {V W T : Lower.NativeKernel.Bounds}
    (hV : Lower.Classification.NativeIntervalBridge.ValidB V)
    (hW : Lower.Classification.NativeIntervalBridge.ValidB W)
    (hT : Lower.Classification.NativeIntervalBridge.ValidB T)
    (hTle : Lower.Classification.NativeBridge.toRat T.lo ≤ Lower.Classification.NativeBridge.toRat T.hi) :
    Lower.NativeKernel.Interval.matrixRun extra rate slope intercept V W T k =
      run (Lower.Classification.NativeBridge.toRat extra)
        ⟨Lower.Classification.NativeBridge.toRat rate,
         Lower.Classification.NativeBridge.toRat slope,
         Lower.Classification.NativeBridge.toRat intercept⟩
        (Lower.Classification.NativeIntervalBridge.toBounds V)
        (Lower.Classification.NativeIntervalBridge.toBounds W)
        (Lower.Classification.NativeIntervalBridge.toBounds T) k :=
  matrixRunAux_eq he hr hs hi k hV hW hT hTle
    (Lower.Classification.NativeIntervalBridge.mkVWCached_ok hs hV hW)

section TrigFastMatrix

open Lower.NativeKernel
open Lower.Classification.NativeBridge
open Lower.Classification.NativeIntervalBridge

private theorem fst_ite {α β : Type} (c : Prop) [Decidable c] (x y : α × β) :
    (if c then x else y).1 = if c then x.1 else y.1 := by
  split_ifs <;> rfl

private theorem snd_ite {α β : Type} (c : Prop) [Decidable c] (x y : α × β) :
    (if c then x else y).2 = if c then x.2 else y.2 := by
  split_ifs <;> rfl

private theorem matrixLeafFastCached_snd (extra rate intercept : Q)
    (V W T : Lower.NativeKernel.Bounds) (C : Interval.VWCached) :
    (TrigFast.matrixLeafFastCached extra rate intercept V W T C).2 =
      if !(Q.le Q.zero V.lo && Q.le Q.zero W.lo && Q.le Q.zero T.lo && Q.le T.hi Q.one && Q.le Q.zero rate) then C
      else (TrigFast.turnStopFastCached extra V W T C).2 := by
  unfold TrigFast.matrixLeafFastCached
  by_cases h : (!(Q.le Q.zero V.lo && Q.le Q.zero W.lo && Q.le Q.zero T.lo && Q.le T.hi Q.one && Q.le Q.zero rate)) = true
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right h]
    cases TrigFast.turnStopFastCached extra V W T C with | mk ts C1 =>
    dsimp only
    by_cases h1 : ts = true
    · simp only [h1, ↓reduceIte]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (!Q.le Q.zero C1.vwHi4) = true
      · simp only [h2, ↓reduceIte]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        cases TrigFast.matrixLeafFast27 rate intercept T C1 <;> rfl

private theorem matrixLeafCached_inner_eq {rate slope intercept : Q}
    {V W T : Lower.NativeKernel.Bounds} {C1 : Interval.VWCached}
    (hr : 0 < rate.den) (_hs : 0 < slope.den) (hi : 0 < intercept.den)
    (_hV : ValidB V) (_hW : ValidB W) (hT : ValidB T)
    (_hTle : toRat T.lo ≤ toRat T.hi) (hC1 : VWCachedOk slope V W C1) :
    TrigFast.matrixLeafFastExact rate intercept V T C1 =
      (let low := Interval.zlCached C1 T
       if Q.lt ⟨4, 1⟩ low then true
       else
         let high := Interval.zuCached C1 T
         let band := Interval.proposeBand low high
         Q.le (Q.addRaw (Interval.costBand rate band) intercept) (Interval.basePriceCached C1 T) &&
           Interval.validBand band) := by
  have h4d : 0 < (⟨4, 1⟩ : Q).den := by decide
  have hLspec := sinSqLoCached_spec (half_den_pos hT.1)
  have hHspec := sinSqHiCached_spec (half_den_pos hT.2)
  have hTspec := sinLoCached_spec hT.2
  unfold TrigFast.matrixLeafFastExact
  dsimp only
  set lowF := Q.addRaw C1.dlSq (Q.mulRaw C1.vwLo4 (TrigFast.sinSqLoCached (Q.half T.lo)))
  set lowO := Interval.zlCached C1 T
  have hlowFD : 0 < lowF.den := addRaw_den_pos hC1.dlSq_den (mulRaw_den_pos hC1.vwLo4_den hLspec.1)
  have hlowOD : 0 < lowO.den := zlCached_den_pos hC1 hT
  have hlowEq : toRat lowF = toRat lowO := by
    unfold lowF lowO Interval.zlCached
    rw [toRat_addRaw hC1.dlSq_den (mulRaw_den_pos hC1.vwLo4_den hLspec.1),
        toRat_addRaw hC1.dlSq_den (mulRaw_den_pos hC1.vwLo4_den (sqRaw_den_pos (max_den_pos (by decide) (sinLoRaw_den_pos (half_den_pos hT.1))))),
        toRat_mulRaw hC1.vwLo4_den hLspec.1,
        toRat_mulRaw hC1.vwLo4_den (sqRaw_den_pos (max_den_pos (by decide) (sinLoRaw_den_pos (half_den_pos hT.1)))),
        hLspec.2]
  have hltEq : Q.lt ⟨4, 1⟩ lowF = Q.lt ⟨4, 1⟩ lowO := by
    apply Bool.eq_iff_iff.mpr
    rw [q_lt_iff h4d hlowFD, q_lt_iff h4d hlowOD, hlowEq]
  rw [hltEq]
  by_cases h4 : Q.lt ⟨4, 1⟩ lowO = true
  · simp only [h4, ↓reduceIte]
  · simp only [h4, Bool.false_eq_true, ↓reduceIte]
    set hiF := Q.addRaw C1.duSq (Q.mulRaw C1.vwHi4 (TrigFast.sinSqHiCached (Q.half T.hi)))
    set hiO := Interval.zuCached C1 T
    have hhiFD : 0 < hiF.den := addRaw_den_pos hC1.duSq_den (mulRaw_den_pos hC1.vwHi4_den hHspec.1)
    have hhiOD : 0 < hiO.den := zuCached_den_pos hC1 hT
    have hhiEq : toRat hiF = toRat hiO := by
      unfold hiF hiO Interval.zuCached
      rw [toRat_addRaw hC1.duSq_den (mulRaw_den_pos hC1.vwHi4_den hHspec.1),
          toRat_addRaw hC1.duSq_den (mulRaw_den_pos hC1.vwHi4_den (sqRaw_den_pos (sinHiRaw_den_pos (half_den_pos hT.2)))),
          toRat_mulRaw hC1.vwHi4_den hHspec.1,
          toRat_mulRaw hC1.vwHi4_den (sqRaw_den_pos (sinHiRaw_den_pos (half_den_pos hT.2))),
          hHspec.2]
    obtain ⟨hbFV, hbFR⟩ := proposeBandFast_spec hlowFD hhiFD
    have hbOV : ValidBand (Interval.proposeBand lowO hiO) := proposeBand_valid hlowOD hhiOD
    have hbEq : toBand (TrigFast.proposeBandFast lowF hiF) = toBand (Interval.proposeBand lowO hiO) := by
      rw [hbFR, toBand_proposeBand hlowOD hhiOD, hlowEq, hhiEq]
    set bpF := Q.addRaw (Lower.NativeKernel.Bounds.scaleLoRaw T C1.cSlope) (Q.mulRaw C1.vwLoHalf (Q.subRaw (TrigFast.sinLoCached T.hi) T.hi))
    set bpO := Interval.basePriceCached C1 T
    have hbpFD : 0 < bpF.den := addRaw_den_pos (scaleLoRaw_den_pos hT hC1.cSlope_den)
      (mulRaw_den_pos hC1.vwLoHalf_den (subRaw_den_pos hTspec.1 hT.2))
    have hbpOD : 0 < bpO.den := basePriceCached_den_pos hC1 hT
    have hbpEq : toRat bpF = toRat bpO := by
      unfold bpF bpO Interval.basePriceCached
      rw [toRat_addRaw (scaleLoRaw_den_pos hT hC1.cSlope_den) (mulRaw_den_pos hC1.vwLoHalf_den (subRaw_den_pos hTspec.1 hT.2)),
          toRat_addRaw (scaleLoRaw_den_pos hT hC1.cSlope_den) (mulRaw_den_pos hC1.vwLoHalf_den (subRaw_den_pos (sinLoRaw_den_pos hT.2) hT.2)),
          toRat_mulRaw hC1.vwLoHalf_den (subRaw_den_pos hTspec.1 hT.2),
          toRat_mulRaw hC1.vwLoHalf_den (subRaw_den_pos (sinLoRaw_den_pos hT.2) hT.2),
          toRat_subRaw hTspec.1 hT.2, toRat_subRaw (sinLoRaw_den_pos hT.2) hT.2, hTspec.2]
    have hleEq : Q.le (Q.addRaw (Interval.costBand rate (TrigFast.proposeBandFast lowF hiF)) intercept) bpF =
        Q.le (Q.addRaw (Interval.costBand rate (Interval.proposeBand lowO hiO)) intercept) bpO := by
      apply Bool.eq_iff_iff.mpr
      rw [q_le_iff (addRaw_den_pos (costBand_den_pos hr hbFV) hi) hbpFD,
          q_le_iff (addRaw_den_pos (costBand_den_pos hr hbOV) hi) hbpOD,
          toRat_addRaw (costBand_den_pos hr hbFV) hi, toRat_addRaw (costBand_den_pos hr hbOV) hi,
          toRat_costBand hr hbFV, toRat_costBand hr hbOV, hbEq, hbpEq]
    have hvalEq : TrigFast.validBandFast (TrigFast.proposeBandFast lowF hiF) =
        Interval.validBand (Interval.proposeBand lowO hiO) := by
      rw [validBandFast_eq hbFV, validBand_eq hbFV, validBand_eq hbOV, hbEq]
    rw [hleEq, hvalEq]

private theorem turnStopCached_fields (extra : Q) (V W T : Lower.NativeKernel.Bounds) (C : Interval.VWCached) :
    let C1 := (Interval.turnStopCached extra V W T C).2
    C1.dlSq = C.dlSq ∧ C1.duSq = C.duSq ∧ C1.vwLo4 = C.vwLo4 ∧
      C1.vwHi4 = C.vwHi4 ∧ C1.vwLoHalf = C.vwLoHalf ∧ C1.cSlope = C.cSlope := by
  unfold Interval.turnStopCached
  rcases Trig.angleRow V Interval.chordQ with ⟨ca, ua⟩
  rcases Trig.angleRow W Interval.chordQ with ⟨cb, ub⟩
  dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem turnStopFastCached_fields (extra : Q) (V W T : Lower.NativeKernel.Bounds) (C : Interval.VWCached) :
    let C1 := (TrigFast.turnStopFastCached extra V W T C).2
    C1.dlSq = C.dlSq ∧ C1.duSq = C.duSq ∧ C1.vwLo4 = C.vwLo4 ∧
      C1.vwHi4 = C.vwHi4 ∧ C1.vwLoHalf = C.vwLoHalf ∧ C1.cSlope = C.cSlope := by
  unfold TrigFast.turnStopFastCached
  dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem matrixLeafFastCached_eq {extra rate slope intercept : Lower.NativeKernel.Q}
    {V W T : Lower.NativeKernel.Bounds} {C : Interval.VWCached}
    (he : 0 < extra.den) (hr : 0 < rate.den) (hs : 0 < slope.den) (hi : 0 < intercept.den)
    (hV : ValidB V) (hW : ValidB W) (hT : ValidB T)
    (hTle : toRat T.lo ≤ toRat T.hi) (hC : VWCachedOk slope V W C) :
    let res := TrigFast.matrixLeafFastCached extra rate intercept V W T C
    res.1 = leaf (toRat extra) ⟨toRat rate, toRat slope, toRat intercept⟩
        (toBounds V) (toBounds W) (toBounds T) ∧
      VWCachedOk slope V W res.2 := by
  dsimp only
  refine ⟨?_, ?_⟩
  swap
  · rw [matrixLeafFastCached_snd]
    split_ifs
    · exact hC
    · exact (turnStopFastCached_spec he hV hW hT hC).2
  have horig := matrixLeafCached_eq he hr hs hi hV hW hT hTle hC
  dsimp only at horig
  rw [← horig.1]
  have htsSpec := turnStopFastCached_spec (slope := slope) he hV hW hT hC
  dsimp only at htsSpec
  unfold TrigFast.matrixLeafFastCached Interval.matrixLeafCached
  rcases htf : TrigFast.turnStopFastCached extra V W T C with ⟨tsF, C1⟩
  rcases hto : Interval.turnStopCached extra V W T C with ⟨tsO, C0⟩
  rw [htf, hto] at htsSpec
  dsimp only at htsSpec
  have htsEq : tsF = tsO := htsSpec.1
  rw [htsEq]
  simp only [fst_ite]
  by_cases hdom : (Q.le Q.zero V.lo && Q.le Q.zero W.lo && Q.le Q.zero T.lo && Q.le T.hi Q.one && Q.le Q.zero rate) = false
  · simp only [hdom, Bool.not_false, ↓reduceIte]
  · have hdomOK : (Q.le Q.zero V.lo && Q.le Q.zero W.lo && Q.le Q.zero T.lo && Q.le T.hi Q.one && Q.le Q.zero rate) = true :=
      Bool.eq_true_of_not_eq_false hdom
    simp only [hdomOK, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hC1 : VWCachedOk slope V W C1 := htsSpec.2
    have hF := turnStopFastCached_fields extra V W T C
    rw [htf] at hF
    have hO := turnStopCached_fields extra V W T C
    rw [hto] at hO
    have hzlEq : Interval.zlCached C0 T = Interval.zlCached C1 T := by
      unfold Interval.zlCached; rw [hO.1, hO.2.2.1, hF.1, hF.2.2.1]
    have hzuEq : Interval.zuCached C0 T = Interval.zuCached C1 T := by
      unfold Interval.zuCached; rw [hO.2.1, hO.2.2.2.1, hF.2.1, hF.2.2.2.1]
    have hbpEq : Interval.basePriceCached C0 T = Interval.basePriceCached C1 T := by
      unfold Interval.basePriceCached; rw [hO.2.2.2.2.1, hO.2.2.2.2.2, hF.2.2.2.2.1, hF.2.2.2.2.2]
    rw [hzlEq, hzuEq, hbpEq]
    by_cases hts : tsO = true
    · simp only [hts, ↓reduceIte]
    · simp only [hts, Bool.false_eq_true, ↓reduceIte]
      have hinner := matrixLeafCached_inner_eq hr hs hi hV hW hT hTle hC1
      by_cases hvh : Q.le Q.zero C1.vwHi4 = false
      · simp only [hvh, Bool.not_false, ↓reduceIte]
        exact hinner
      · have hvhT : Q.le Q.zero C1.vwHi4 = true := Bool.eq_true_of_not_eq_false hvh
        simp only [hvhT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases h27 : TrigFast.matrixLeafFast27 rate intercept T C1 with
        | none =>
          dsimp only; rw [hinner]
        | some res =>
          have h27eq := matrixLeafFast27_sound hr hi hT hTle hC1 h27
          dsimp only; rw [h27eq, hinner]

private theorem matrixRunFastAux_eq {extra rate slope intercept : Lower.NativeKernel.Q}
    (he : 0 < extra.den) (hr : 0 < rate.den) (hs : 0 < slope.den) (hi : 0 < intercept.den)
    (k : ℕ) {V W T : Lower.NativeKernel.Bounds} {C : Interval.VWCached}
    (hV : ValidB V) (hW : ValidB W) (hT : ValidB T)
    (hTle : toRat T.lo ≤ toRat T.hi) (hC : VWCachedOk slope V W C) :
    TrigFast.matrixRunFastAux extra rate slope intercept V W T C k =
      run (toRat extra) ⟨toRat rate, toRat slope, toRat intercept⟩
        (toBounds V) (toBounds W) (toBounds T) k := by
  induction k generalizing V W T C with
  | zero => exact (matrixLeafFastCached_eq he hr hs hi hV hW hT hTle hC).1
  | succ k ih =>
    unfold TrigFast.matrixRunFastAux run
    obtain ⟨hlfEq, hC1⟩ := matrixLeafFastCached_eq he hr hs hi hV hW hT hTle hC
    dsimp only
    rw [hlfEq]
    by_cases hlf : leaf (toRat extra) ⟨toRat rate, toRat slope, toRat intercept⟩ (toBounds V) (toBounds W) (toBounds T) = true
    · simp [hlf]
    · simp only [hlf, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      have h3d : 0 < (⟨3, 1⟩ : Q).den := by decide
      have h3r : toRat ⟨3, 1⟩ = 3 := by norm_num [toRat]
      have hdV : 0 < (Q.subRaw V.hi V.lo).den := subRaw_den_pos hV.2 hV.1
      have hdW : 0 < (Q.subRaw W.hi W.lo).den := subRaw_den_pos hW.2 hW.1
      have hdT : 0 < (Q.subRaw T.hi T.lo).den := subRaw_den_pos hT.2 hT.1
      have hwV : toRat (Q.subRaw V.hi V.lo) = (toBounds V).hi - (toBounds V).lo := by
        rw [toRat_subRaw hV.2 hV.1]; rfl
      have hwW : toRat (Q.subRaw W.hi W.lo) = (toBounds W).hi - (toBounds W).lo := by
        rw [toRat_subRaw hW.2 hW.1]; rfl
      have hwT : toRat (Q.subRaw T.hi T.lo) = (toBounds T).hi - (toBounds T).lo := by
        rw [toRat_subRaw hT.2 hT.1]; rfl
      have hc1 : Q.le (Q.max (Q.subRaw V.hi V.lo) (Q.subRaw W.hi W.lo)) (Q.mulRaw ⟨3, 1⟩ (Q.subRaw T.hi T.lo)) = true ↔
          3 * ((toBounds T).hi - (toBounds T).lo) ≥ max ((toBounds V).hi - (toBounds V).lo) ((toBounds W).hi - (toBounds W).lo) := by
        rw [q_le_iff (max_den_pos hdV hdW) (mulRaw_den_pos h3d hdT),
            toRat_max hdV hdW, toRat_mulRaw h3d hdT, h3r, hwV, hwW, hwT]
      have hc2 : Q.le (Q.subRaw W.hi W.lo) (Q.subRaw V.hi V.lo) = true ↔
          (toBounds V).hi - (toBounds V).lo ≥ (toBounds W).hi - (toBounds W).lo := by
        rw [q_le_iff hdW hdV, hwW, hwV]
      by_cases h1 : Q.le (Q.max (Q.subRaw V.hi V.lo) (Q.subRaw W.hi W.lo)) (Q.mulRaw ⟨3, 1⟩ (Q.subRaw T.hi T.lo)) = true
      · rw [ite_eq_left h1, ite_eq_left (hc1.mp h1)]
        have hLle : toRat T.leftHalf.lo ≤ toRat T.leftHalf.hi := by
          change toRat T.lo ≤ toRat (Q.mid T.lo T.hi); rw [toRat_mid hT.1 hT.2]; linarith
        have hRle : toRat T.rightHalf.lo ≤ toRat T.rightHalf.hi := by
          change toRat (Q.mid T.lo T.hi) ≤ toRat T.hi; rw [toRat_mid hT.1 hT.2]; linarith
        congr 1
        · exact (ih hV hW (leftHalf_valid hT) hLle hC1).trans (by rw [toBounds_leftHalf hT])
        · exact (ih hV hW (rightHalf_valid hT) hRle hC1).trans (by rw [toBounds_rightHalf hT])
      · rw [ite_eq_right h1, ite_eq_right (mt hc1.mpr h1)]
        by_cases h2 : Q.le (Q.subRaw W.hi W.lo) (Q.subRaw V.hi V.lo) = true
        · rw [ite_eq_left h2, ite_eq_left (hc2.mp h2)]
          congr 1
          · exact (ih (leftHalf_valid hV) hW hT hTle (mkVWCached_ok hs (leftHalf_valid hV) hW)).trans
              (by rw [toBounds_leftHalf hV])
          · exact (ih (rightHalf_valid hV) hW hT hTle (mkVWCached_ok hs (rightHalf_valid hV) hW)).trans
              (by rw [toBounds_rightHalf hV])
        · rw [ite_eq_right h2, ite_eq_right (mt hc2.mpr h2)]
          congr 1
          · exact (ih hV (leftHalf_valid hW) hT hTle (mkVWCached_ok hs hV (leftHalf_valid hW))).trans
              (by rw [toBounds_leftHalf hW])
          · exact (ih hV (rightHalf_valid hW) hT hTle (mkVWCached_ok hs hV (rightHalf_valid hW))).trans
              (by rw [toBounds_rightHalf hW])

theorem matrixRunFast_eq (extra rate slope intercept : ℚ)
    (V W T : Exact.Interval.Bounds) (k : ℕ) (hT : T.lo ≤ T.hi) :
    TrigFast.matrixRunFast (ofRat extra) (ofRat rate) (ofRat slope) (ofRat intercept)
        (ofBounds V) (ofBounds W) (ofBounds T) k =
      run extra ⟨rate, slope, intercept⟩ V W T k := by
  unfold TrigFast.matrixRunFast
  have h := matrixRunFastAux_eq
    (ofRat_den_pos extra) (ofRat_den_pos rate) (ofRat_den_pos slope) (ofRat_den_pos intercept) k
    (ofBounds_valid V) (ofBounds_valid W) (ofBounds_valid T)
    (by simpa [ofBounds, toRat_ofRat] using hT)
    (mkVWCached_ok (ofRat_den_pos slope) (ofBounds_valid V) (ofBounds_valid W))
  simpa only [toRat_ofRat, toBounds_ofBounds] using h

end TrigFastMatrix

@[no_expose] def runNative (extra : ℚ) (c : Price) (V W T : Bounds) (k : ℕ) : Bool :=
  if T.lo ≤ T.hi then
    Lower.NativeKernel.TrigFast.matrixRunFast
      (Lower.Classification.NativeBridge.ofRat extra)
      (Lower.Classification.NativeBridge.ofRat c.rate)
      (Lower.Classification.NativeBridge.ofRat c.slope)
      (Lower.Classification.NativeBridge.ofRat c.intercept)
      (Lower.Classification.NativeIntervalBridge.ofBounds V)
      (Lower.Classification.NativeIntervalBridge.ofBounds W)
      (Lower.Classification.NativeIntervalBridge.ofBounds T) k
  else run extra c V W T k

@[csimp] theorem run_eq_native : run = runNative := by
  funext extra c V W T k
  unfold runNative
  by_cases hT : T.lo ≤ T.hi
  · rw [ite_eq_left hT]
    exact (matrixRunFast_eq extra c.rate c.slope c.intercept V W T k hT).symm
  · rw [ite_eq_right hT]

@[no_expose] def leafNative (extra : ℚ) (c : Price) (V W T : Bounds) : Bool :=
  runNative extra c V W T 0

@[csimp] theorem leaf_eq_native : leaf = leafNative := by
  funext extra c V W T
  unfold leafNative
  rw [← run_eq_native]
  rfl

theorem run_sound {extra : ℚ} {c : Price} {v w t d R β A : ℝ} (H : Local extra v w t d R β A) (k : ℕ)
    {V W T : Bounds} (sv : Contains V v) (sw : Contains W w) (st : Contains T t)
    (ok : run extra c V W T k=true) : (c.slope:ℝ)*t+c.intercept≤v*w*Real.sin t/2-(A+(c.rate:ℝ)*β) := by
  induction k generalizing V W T with
  | zero => exact leaf_sound H sv sw st ok
  | succ k ih =>
    rw [run,Bool.or_eq_true_iff] at ok
    rcases ok with paid|both
    · exact leaf_sound H sv sw st paid
    split at both
    · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp both
      exact (midpoint_cases st).elim (fun s => ih sv sw s l) (fun s => ih sv sw s r)
    · split at both
      · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp both
        exact (midpoint_cases sv).elim (fun s => ih s sw st l) (fun s => ih s sw st r)
      · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp both
        exact (midpoint_cases sw).elim (fun s => ih sv s st l) (fun s => ih sv s st r)

end DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix
