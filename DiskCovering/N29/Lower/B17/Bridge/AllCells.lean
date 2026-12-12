module

public import DiskCovering.N29.Lower.B17.Bridge.EdgeGeometry
public import DiskCovering.N29.Lower.Classification.NativeIntervalBridge
meta import DiskCovering.N29.Lower.B17.Bridge.EdgeGeometry
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Classification.NativeIntervalBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics.Cells
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain K11.Classification.SeventeenEleven.Domain Exact.Interval Geometry.Circle.HarmonicCapTree DiskCovering.N29.Lower.Classification.TenInnerRadial DiskCovering.N29.Lower.Classification.AnnularPrice B15.Classification.AnnularPrice
open scoped Classical

def earBound : ℚ := 22352475/100000000
def halfLimit (v : Bool) : ℚ := if v then 60601634/100000000 else 28879660/100000000

theorem angles : Exact.Interval.InverseTrigUpper.asinCheck (1/B18.Classification.Eighteen.Chord.q) earBound=true ∧
    ∀ v : Bool,Exact.Interval.InverseTrigUpper.asinCheck ((if v then 2 else 1)/(B18.Classification.Eighteen.Chord.q-1)) (halfLimit v)=true := by native_decide

def domainGuard (V W T : Bounds) := decide (0≤V.lo ∧ 0≤W.lo ∧ 0≤T.lo ∧ T.hi≤3/2)
def curve : DiskCovering.N29.Lower.Classification.AnnularPrice.Price := ⟨DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta,slope,0⟩
def discard (k : ℕ) (virtual : Bool) (V W T : Bounds) :=
  let v := angleRow V B18.Classification.Eighteen.Chord.q
  let w := angleRow W B18.Classification.Eighteen.Chord.q
  let maxChord : ℚ := if virtual then 4 else 2
  decide (maxChord^2<zl V W T ∨ 2*halfLimit virtual<T.lo) ||
    ((v.check V B18.Classification.Eighteen.Chord.q && w.check W B18.Classification.Eighteen.Chord.q) && decide (v.upper+w.upper+2*((k:ℚ)-1)*earBound<T.lo))
def accept (k : ℕ) (virtual : Bool) (floor : ℚ) (V W T : Bounds) :=
  let L := zl V W T
  let H := zu V W T
  domainGuard V W T && (discard k virtual V W T ||
    (if virtual then
      let B := propose (L/4) (H/4)
      let dl := lowerRoot (max 0 L)
      let fee := base curve V W T-floor
      DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.check DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta dl fee B
    else
      let B := propose L H
      valid B && decide (cost DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta B+floor≤base curve V W T)))

def run (k : ℕ) (virtual : Bool) (floor : ℚ) (V W T : Bounds) : ℕ→Bool
  | 0 => accept k virtual floor V W T
  | h+1 => accept k virtual floor V W T ||
      (if 2*(T.hi-T.lo)≥max (V.hi-V.lo) (W.hi-W.lo) then
        run k virtual floor V W (Geometry.Circle.HarmonicCapTree.leftHalf T) h && run k virtual floor V W (Geometry.Circle.HarmonicCapTree.rightHalf T) h
       else if V.hi-V.lo≥W.hi-W.lo then
        run k virtual floor (Geometry.Circle.HarmonicCapTree.leftHalf V) W T h && run k virtual floor (Geometry.Circle.HarmonicCapTree.rightHalf V) W T h
       else run k virtual floor V (Geometry.Circle.HarmonicCapTree.leftHalf W) T h && run k virtual floor V (Geometry.Circle.HarmonicCapTree.rightHalf W) T h)

private theorem allCellsAcceptCached_eq (k : ℕ) (virtual : Bool)
    {eta sl floor : Lower.NativeKernel.Q}
    (heta : Lower.Classification.NativeBridge.toRat eta = DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta)
    (hsl : Lower.Classification.NativeBridge.toRat sl = slope)
    (heD : 0 < eta.den) (_hsD : 0 < sl.den) (hfD : 0 < floor.den)
    {V W T : Lower.NativeKernel.Bounds}
    {C : Lower.NativeKernel.Interval.VWCached}
    (hV : Lower.Classification.NativeIntervalBridge.ValidB V)
    (hW : Lower.Classification.NativeIntervalBridge.ValidB W)
    (hT : Lower.Classification.NativeIntervalBridge.ValidB T)
    (hTle : Lower.Classification.NativeBridge.toRat T.lo ≤ Lower.Classification.NativeBridge.toRat T.hi)
    (hC : Lower.Classification.NativeIntervalBridge.VWCachedOk sl V W C) :
    let res := Lower.NativeKernel.Interval.allCellsAcceptCached k virtual eta floor V W T C
    res.1 = accept k virtual (Lower.Classification.NativeBridge.toRat floor)
        (Lower.Classification.NativeIntervalBridge.toBounds V)
        (Lower.Classification.NativeIntervalBridge.toBounds W)
        (Lower.Classification.NativeIntervalBridge.toBounds T) ∧
      Lower.Classification.NativeIntervalBridge.VWCachedOk sl V W res.2 := by
  open Lower.Classification.NativeBridge Lower.Classification.NativeIntervalBridge in
  dsimp only
  unfold Lower.NativeKernel.Interval.allCellsAcceptCached accept domainGuard discard
  have h0d : 0 < Lower.NativeKernel.Q.zero.den := by decide
  have h1d : 0 < Lower.NativeKernel.Q.one.den := by decide
  have h2d : 0 < (⟨2, 1⟩ : Lower.NativeKernel.Q).den := by decide
  have h32d : 0 < (⟨3, 2⟩ : Lower.NativeKernel.Q).den := by decide
  have h2r : toRat ⟨2, 1⟩ = 2 := by norm_num [toRat]
  have h32r : toRat ⟨3, 2⟩ = 3 / 2 := by norm_num [toRat]
  have hdom :
      (Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero V.lo &&
       Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero W.lo &&
       Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero T.lo &&
       Lower.NativeKernel.Q.le T.hi ⟨3, 2⟩) = true ↔
      (0 ≤ (toBounds V).lo ∧ 0 ≤ (toBounds W).lo ∧ 0 ≤ (toBounds T).lo ∧ (toBounds T).hi ≤ 3 / 2) := by
    simp only [Bool.and_eq_true, q_le_iff, h0d, h32d, hV.1, hW.1, hT.1, hT.2, toRat_zero, h32r, toBounds]
    tauto
  by_cases hd :
      (Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero V.lo &&
       Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero W.lo &&
       Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero T.lo &&
       Lower.NativeKernel.Q.le T.hi ⟨3, 2⟩) = true
  · simp only [hd, Bool.not_true, Bool.false_eq_true, ite_false]
    have hdom' := hdom.mp hd
    set L := Lower.NativeKernel.Interval.zlCached C T
    have hLD : 0 < L.den := zlCached_den_pos hC hT
    have hLR : toRat L = zl (toBounds V) (toBounds W) (toBounds T) := toRat_zlCached hC hT
    set maxChordSq : Lower.NativeKernel.Q := if virtual then ⟨16, 1⟩ else ⟨4, 1⟩
    have hmD : 0 < maxChordSq.den := by cases virtual <;> decide
    have hmR : toRat maxChordSq = (if virtual then (4 : ℚ) else 2) ^ 2 := by
      cases virtual <;> norm_num [maxChordSq, toRat]
    set hl : Lower.NativeKernel.Q :=
      if virtual then Lower.NativeKernel.Interval.halfLimitTrue
      else Lower.NativeKernel.Interval.halfLimitFalse
    have hhlD : 0 < hl.den := by cases virtual <;> decide
    have hhlR : toRat hl = halfLimit virtual := by
      cases virtual <;> norm_num [hl, halfLimit, toRat,
        Lower.NativeKernel.Interval.halfLimitTrue,
        Lower.NativeKernel.Interval.halfLimitFalse]
    have hhard :
        (Lower.NativeKernel.Q.lt maxChordSq L ||
         Lower.NativeKernel.Q.lt (Lower.NativeKernel.Q.mulRaw ⟨2, 1⟩ hl) T.lo) = true ↔
        ((if virtual then (4 : ℚ) else 2) ^ 2 < zl (toBounds V) (toBounds W) (toBounds T) ∨
         2 * halfLimit virtual < (toBounds T).lo) := by
      rw [Bool.or_eq_true, q_lt_iff hmD hLD, q_lt_iff (mulRaw_den_pos h2d hhlD) hT.1,
          toRat_mulRaw h2d hhlD, hmR, hLR, h2r, hhlR]; rfl
    by_cases h1 : (Lower.NativeKernel.Q.lt maxChordSq L ||
        Lower.NativeKernel.Q.lt (Lower.NativeKernel.Q.mulRaw ⟨2, 1⟩ hl) T.lo) = true
    · simp only [h1, ite_true]
      refine ⟨?_, hC⟩
      have h1' := hhard.mp h1
      cases virtual <;> simp only [ite_true, Bool.false_eq_true, ite_false] at h1' ⊢ <;>
        simp [decide_eq_true hdom', decide_eq_true h1']
    · simp only [h1, Bool.false_eq_true, ite_false]
      have h1' := mt hhard.mpr h1
      set extra := Lower.NativeKernel.Q.mulRaw
        (Lower.NativeKernel.Q.mulRaw ⟨2, 1⟩
          (Lower.NativeKernel.Q.subRaw (Lower.NativeKernel.Q.ofNat k) Lower.NativeKernel.Q.one))
        Lower.NativeKernel.Interval.earBound
      have hknD : 0 < (Lower.NativeKernel.Q.ofNat k).den := by
        simp [Lower.NativeKernel.Q.ofNat]
      have hebD : 0 < Lower.NativeKernel.Interval.earBound.den := by decide
      have hexd : 0 < extra.den := mulRaw_den_pos (mulRaw_den_pos h2d (subRaw_den_pos hknD h1d)) hebD
      have hexr : toRat extra = 2 * ((k : ℚ) - 1) * earBound := by
        have hebR : toRat Lower.NativeKernel.Interval.earBound = earBound := by
          norm_num [toRat, Lower.NativeKernel.Interval.earBound, earBound]
        have hknR : toRat (Lower.NativeKernel.Q.ofNat k) = (k : ℚ) := by
          simp [toRat, Lower.NativeKernel.Q.ofNat]
        rw [toRat_mulRaw (mulRaw_den_pos h2d (subRaw_den_pos hknD h1d)) hebD,
            toRat_mulRaw h2d (subRaw_den_pos hknD h1d),
            toRat_subRaw hknD h1d, h2r, hknR, toRat_one, hebR]
      obtain ⟨htsEq, hC1⟩ := turnStopCached_eq hexd hV hW hT hC
      set C1 := (Lower.NativeKernel.Interval.turnStopCached extra V W T C).2
      have hts := turnStop_eq hexd hV hW hT
      rw [hexr] at hts
      have hchord : B18.Classification.Eighteen.Chord.q = 3609 / 800 := rfl
      rw [htsEq]
      by_cases h2 : Lower.NativeKernel.Interval.turnStop extra V W T = true
      · simp only [h2, ite_true]
        refine ⟨?_, hC1⟩
        rw [hts] at h2
        simp only [hchord, decide_eq_true hdom', Bool.true_and, h2, Bool.or_true, Bool.true_or]
      · simp only [h2, Bool.false_eq_true, ite_false]
        refine ⟨?_, by cases virtual <;> exact hC1⟩
        rw [hts] at h2
        apply Bool.eq_iff_iff.mpr
        simp only [hchord, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hdom', true_and, h2,
          Bool.false_eq_true, or_false, h1', false_or]
        set H := Lower.NativeKernel.Interval.zuCached C1 T
        have hHD : 0 < H.den := zuCached_den_pos hC1 hT
        have hHR : toRat H = zu (toBounds V) (toBounds W) (toBounds T) := toRat_zuCached hC1 hT
        cases virtual
        · simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq]
          set b := Lower.NativeKernel.Interval.proposeBand L H
          have hbV : ValidBand b := proposeBand_valid hLD hHD
          have hbR : toBand b = propose (zl (toBounds V) (toBounds W) (toBounds T)) (zu (toBounds V) (toBounds W) (toBounds T)) := by
            rw [toBand_proposeBand hLD hHD, hLR, hHR]
          rw [q_le_iff (addRaw_den_pos (costBand_den_pos heD hbV) hfD) (basePriceCached_den_pos hC1 hT),
              toRat_addRaw (costBand_den_pos heD hbV) hfD, toRat_costBand heD hbV, heta,
              toRat_basePriceCached hC1 hT hTle DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta 0, hsl, validBand_eq hbV, hbR]
          change (_ ∧ _) ↔ (_ ∧ _); rw [and_comm]; rfl
        · simp only [ite_true]
          set b := Lower.NativeKernel.Interval.proposeBand
            (Lower.NativeKernel.Q.div4Raw L)
            (Lower.NativeKernel.Q.div4Raw H)
          have hbV : ValidBand b := proposeBand_valid (div4Raw_den_pos hLD) (div4Raw_den_pos hHD)
          have hbR : toBand b = propose (zl (toBounds V) (toBounds W) (toBounds T) / 4) (zu (toBounds V) (toBounds W) (toBounds T) / 4) := by
            rw [toBand_proposeBand (div4Raw_den_pos hLD) (div4Raw_den_pos hHD),
                toRat_div4Raw hLD, toRat_div4Raw hHD, hLR, hHR]
          set dlVal := Lower.NativeKernel.Trig.lowerRoot (Lower.NativeKernel.Q.max Lower.NativeKernel.Q.zero L)
          have hdlD : 0 < dlVal.den := lowerRoot_den_pos _
          have hdlR : toRat dlVal = lowerRoot (max 0 (zl (toBounds V) (toBounds W) (toBounds T))) := by
            rw [toRat_lowerRoot (max_den_pos h0d hLD), toRat_max h0d hLD, toRat_zero, hLR]
          set fee := Lower.NativeKernel.Q.subRaw (Lower.NativeKernel.Interval.basePriceCached C1 T) floor
          have hfeeD : 0 < fee.den := subRaw_den_pos (basePriceCached_den_pos hC1 hT) hfD
          have hfeeR : toRat fee = base curve (toBounds V) (toBounds W) (toBounds T) - toRat floor := by
            rw [toRat_subRaw (basePriceCached_den_pos hC1 hT) hfD,
                toRat_basePriceCached hC1 hT hTle DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta 0, hsl]; rfl
          rw [bridgePriceCheck_eq heD hdlD hfeeD hbV, heta, hdlR, hfeeR, hbR]
  · simp only [Bool.not_eq_true] at hd
    simp only [hd, Bool.not_false, ite_true]
    refine ⟨?_, hC⟩
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq, false_iff]
    intro hall
    have := hdom.mpr hall.1
    rw [hd] at this; exact Bool.noConfusion this

private theorem allCellsRunAux_eq (k : ℕ) (virtual : Bool)
    {eta sl floor : Lower.NativeKernel.Q}
    (heta : Lower.Classification.NativeBridge.toRat eta = DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta)
    (hsl : Lower.Classification.NativeBridge.toRat sl = slope)
    (heD : 0 < eta.den) (hsD : 0 < sl.den) (hfD : 0 < floor.den)
    (h : ℕ) {V W T : Lower.NativeKernel.Bounds}
    {C : Lower.NativeKernel.Interval.VWCached}
    (hV : Lower.Classification.NativeIntervalBridge.ValidB V)
    (hW : Lower.Classification.NativeIntervalBridge.ValidB W)
    (hT : Lower.Classification.NativeIntervalBridge.ValidB T)
    (hTle : Lower.Classification.NativeBridge.toRat T.lo ≤ Lower.Classification.NativeBridge.toRat T.hi)
    (hC : Lower.Classification.NativeIntervalBridge.VWCachedOk sl V W C) :
    Lower.NativeKernel.Interval.allCellsRunAux k virtual eta sl floor V W T C h =
      run k virtual (Lower.Classification.NativeBridge.toRat floor)
        (Lower.Classification.NativeIntervalBridge.toBounds V)
        (Lower.Classification.NativeIntervalBridge.toBounds W)
        (Lower.Classification.NativeIntervalBridge.toBounds T) h := by
  open Lower.Classification.NativeBridge Lower.Classification.NativeIntervalBridge in
  induction h generalizing V W T C with
  | zero => exact (allCellsAcceptCached_eq k virtual heta hsl heD hsD hfD hV hW hT hTle hC).1
  | succ h ih =>
    unfold Lower.NativeKernel.Interval.allCellsRunAux run
    obtain ⟨haccEq, hC1⟩ := allCellsAcceptCached_eq k virtual heta hsl heD hsD hfD hV hW hT hTle hC
    dsimp only
    rw [haccEq]
    by_cases hacc : accept k virtual (toRat floor) (toBounds V) (toBounds W) (toBounds T) = true
    · simp [hacc]
    · simp only [hacc, Bool.false_eq_true, ite_false, Bool.false_or]
      have h2d : 0 < (⟨2, 1⟩ : Lower.NativeKernel.Q).den := by decide
      have h2r : toRat ⟨2, 1⟩ = 2 := by norm_num [toRat]
      have hdV : 0 < V.width.den := sub_den_pos _ _
      have hdW : 0 < W.width.den := sub_den_pos _ _
      have hdT : 0 < T.width.den := sub_den_pos _ _
      have hc1 : Lower.NativeKernel.Q.le (Lower.NativeKernel.Q.max V.width W.width)
          (Lower.NativeKernel.Q.mulRaw ⟨2, 1⟩ T.width) = true ↔
          2 * ((toBounds T).hi - (toBounds T).lo) ≥ max ((toBounds V).hi - (toBounds V).lo) ((toBounds W).hi - (toBounds W).lo) := by
        rw [q_le_iff (max_den_pos hdV hdW) (mulRaw_den_pos h2d hdT),
            toRat_max hdV hdW, toRat_mulRaw h2d hdT, h2r,
            toRat_width hV, toRat_width hW, toRat_width hT]
      have hc2 : Lower.NativeKernel.Q.le W.width V.width = true ↔
          (toBounds V).hi - (toBounds V).lo ≥ (toBounds W).hi - (toBounds W).lo := by
        rw [q_le_iff hdW hdV, toRat_width hW, toRat_width hV]
      by_cases h1 : Lower.NativeKernel.Q.le (Lower.NativeKernel.Q.max V.width W.width)
          (Lower.NativeKernel.Q.mulRaw ⟨2, 1⟩ T.width) = true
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
              ih (leftHalf_valid hV) hW hT hTle (mkVWCached_ok hsD (leftHalf_valid hV) hW),
              ih (rightHalf_valid hV) hW hT hTle (mkVWCached_ok hsD (rightHalf_valid hV) hW),
              toBounds_leftHalf hV, toBounds_rightHalf hV]
        · rw [ite_eq_right h2, ite_eq_right (mt hc2.mpr h2),
              ih hV (leftHalf_valid hW) hT hTle (mkVWCached_ok hsD hV (leftHalf_valid hW)),
              ih hV (rightHalf_valid hW) hT hTle (mkVWCached_ok hsD hV (rightHalf_valid hW)),
              toBounds_leftHalf hW, toBounds_rightHalf hW]

private theorem allCellsRun_eq (k : ℕ) (virtual : Bool)
    {eta sl floor : Lower.NativeKernel.Q}
    (heta : Lower.Classification.NativeBridge.toRat eta = DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta)
    (hsl : Lower.Classification.NativeBridge.toRat sl = slope)
    (heD : 0 < eta.den) (hsD : 0 < sl.den) (hfD : 0 < floor.den)
    (h : ℕ) {V W T : Lower.NativeKernel.Bounds}
    (hV : Lower.Classification.NativeIntervalBridge.ValidB V)
    (hW : Lower.Classification.NativeIntervalBridge.ValidB W)
    (hT : Lower.Classification.NativeIntervalBridge.ValidB T)
    (hTle : Lower.Classification.NativeBridge.toRat T.lo ≤ Lower.Classification.NativeBridge.toRat T.hi) :
    Lower.NativeKernel.Interval.allCellsRun k virtual eta sl floor V W T h =
      run k virtual (Lower.Classification.NativeBridge.toRat floor)
        (Lower.Classification.NativeIntervalBridge.toBounds V)
        (Lower.Classification.NativeIntervalBridge.toBounds W)
        (Lower.Classification.NativeIntervalBridge.toBounds T) h :=
  allCellsRunAux_eq k virtual heta hsl heD hsD hfD h hV hW hT hTle
    (Lower.Classification.NativeIntervalBridge.mkVWCached_ok hsD hV hW)

@[no_expose] def runNative (k : ℕ) (virtual : Bool) (floor : ℚ) (V W T : Bounds) (h : ℕ) : Bool :=
  if T.lo ≤ T.hi then
    Lower.NativeKernel.Interval.allCellsRun k virtual
      (Lower.Classification.NativeBridge.ofRat DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta)
      (Lower.Classification.NativeBridge.ofRat slope)
      (Lower.Classification.NativeBridge.ofRat floor)
      (Lower.Classification.NativeIntervalBridge.ofBounds V)
      (Lower.Classification.NativeIntervalBridge.ofBounds W)
      (Lower.Classification.NativeIntervalBridge.ofBounds T) h
  else run k virtual floor V W T h

@[csimp] theorem run_eq_native : run = runNative := by
  funext k virtual floor V W T h
  unfold runNative
  by_cases hT : T.lo ≤ T.hi
  · rw [ite_eq_left hT]
    have heq := allCellsRun_eq k virtual
      (Lower.Classification.NativeBridge.toRat_ofRat DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta)
      (Lower.Classification.NativeBridge.toRat_ofRat slope)
      (Lower.Classification.NativeBridge.ofRat_den_pos DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta)
      (Lower.Classification.NativeBridge.ofRat_den_pos slope)
      (Lower.Classification.NativeBridge.ofRat_den_pos floor)
      h
      (Lower.Classification.NativeIntervalBridge.ofBounds_valid V)
      (Lower.Classification.NativeIntervalBridge.ofBounds_valid W)
      (Lower.Classification.NativeIntervalBridge.ofBounds_valid T)
      (by simpa [Lower.Classification.NativeIntervalBridge.ofBounds, Lower.Classification.NativeBridge.toRat_ofRat] using hT)
    simpa only [Lower.Classification.NativeBridge.toRat_ofRat,
      Lower.Classification.NativeIntervalBridge.toBounds_ofBounds] using heq.symm
  · rw [ite_eq_right hT]

noncomputable section
variable {v w t d score : ℝ} {k : ℕ} {b : Bool} {V W T : Bounds}

private theorem impossible (h : EdgeGeometry k b v w t d score) (k0 : 1≤k) (sv : Contains V v) (sw : Contains W w)
    (st : Contains T t) (sq : (zl V W T:ℝ)≤d^2) (ck : discard k b V W T=true) : False := by
  rcases Bool.or_eq_true_iff.mp ck with hard|feet
  · rcases of_decide_eq_true hard with z|endcap
    · have lower := (Rat.cast_lt (K:=ℝ)).2 z
      have u := pow_le_pow_left₀ h.length0.le h.length_cap 2
      cases b <;> norm_num at lower u <;> linarith only [lower,u,sq]
    · have upper := Exact.Interval.InverseTrigUpper.asin_sound (angles.2 b) (le_rfl : (((if b then 2 else 1)/(B18.Classification.Eighteen.Chord.q-1):ℚ):ℝ)≤_)
      have cap := h.advance_cap
      have bottom : (2:ℝ)*(halfLimit b:ℝ)<(T.lo:ℝ) := by exact_mod_cast endcap
      cases b <;> norm_num at upper cap <;> linarith only [upper,cap,st.1,bottom]
  · have pair := Bool.and_eq_true_iff.mp feet
    have first := Bool.and_eq_true_iff.mp pair.1
    have m := (angleRow V B18.Classification.Eighteen.Chord.q).sound first.1 sv
    have n := (angleRow W B18.Classification.Eighteen.Chord.q).sound first.2 sw
    have a := Exact.Interval.InverseTrigUpper.asin_sound angles.1 (le_rfl : ((1/B18.Classification.Eighteen.Chord.q:ℚ):ℝ)≤_)
    have ratio : Real.arcsin (1/(B18.Classification.Eighteen.Chord.q:ℝ))≤(earBound:ℝ) := by simpa using a
    have count : (1:ℝ)≤k := by exact_mod_cast k0
    have add := mul_le_mul_of_nonneg_left ratio (show 0≤2*((k:ℝ)-1) by linarith only [count])
    have stop : ((angleRow V B18.Classification.Eighteen.Chord.q).upper:ℝ)+(angleRow W B18.Classification.Eighteen.Chord.q).upper+2*((k:ℝ)-1)*(earBound:ℝ)<(T.lo:ℝ) := by exact_mod_cast of_decide_eq_true pair.2
    linarith only [st.1,stop,add,m,n,h.footprint]

theorem accept_sound (h : EdgeGeometry k b v w t d score) (k0 : 1≤k) {floor : ℚ}
    (sv : Contains V v) (sw : Contains W w) (st : Contains T t) (ok : accept k b floor V W T=true) : (floor:ℝ)≤score := by
  obtain ⟨guard,branches⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨v0,w0,t0,t1⟩ := of_decide_eq_true guard
  obtain ⟨low,high⟩ := chord_range h.nonnegative h.turnπ h.chord sv sw st v0 w0 t0 t1
  have sector := sector_bound (c:=curve) sv sw st v0 w0 h.nonnegative h.turnπ t1
  change (base curve V W T:ℝ)≤v*w*Real.sin t/2-(slope:ℝ)*t at sector
  rcases Bool.or_eq_true_iff.mp branches with reject|yes
  · exact (impossible h k0 sv sw st low reject).elim
  cases b with
  | false =>
    obtain ⟨valid,paid⟩ := Bool.and_eq_true_iff.mp yes
    let B := propose (zl V W T) (zu V W T)
    have upper : d^2≤4 := by have h2 : d≤2 := h.length_cap;nlinarith only [mul_nonneg (sub_nonneg.mpr h2) (show 0≤2+d by linarith only [h.length0])]
    obtain ⟨R,β,A,r0,r1,br,ds,ar,eq⟩ := h.price
    have fee := band_sound (by norm_num [DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta] : 0≤DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta) valid h.length0 r0 r1 br ds
      (show (B.loSq:ℝ)≤d^2 ∧ d^2≤(B.hiSq:ℝ) by simpa [B,propose] using And.intro (And.intro (sq_nonneg d) low) (And.intro upper high))
    have p : (cost DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta B:ℝ)+(floor:ℝ)≤(base curve V W T:ℝ) := by exact_mod_cast of_decide_eq_true paid
    linarith only [sector,fee,ar,eq,p]
  | true =>
    let B := propose (zl V W T/4) (zu V W T/4)
    have cap : d≤4 := h.length_cap
    have ub : d^2≤16 := by nlinarith only [mul_nonneg (sub_nonneg.mpr cap) (show 0≤4+d by linarith only [h.length0])]
    have bound : ((4*B.loSq:ℚ):ℝ)≤d^2 ∧ d^2≤((4*B.hiSq:ℚ):ℝ) := by
      have f : max 0 ((zl V W T:ℝ)/4)≤d^2/4 := max_le (by positivity) (by linarith only [low])
      have g : d^2/4≤min 4 ((zu V W T:ℝ)/4) := le_min (by linarith only [ub]) (by linarith only [high])
      change (↑(4*max 0 (zl V W T/4):ℚ):ℝ)≤d^2 ∧ d^2≤(↑(4*min 4 (zu V W T/4):ℚ):ℝ)
      push_cast;constructor <;> linarith only [f,g]
    have fee := DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.bin_upper B yes h.length0.le cap bound
    change DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.endpoint DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta d≤((base curve V W T-floor:ℚ):ℝ) at fee
    push_cast at fee
    have sum := h.price
    change v*w*Real.sin t/2-(slope:ℝ)*t-DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.endpoint DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta d≤score at sum
    linarith only [sector,fee,sum]

theorem sound (h : EdgeGeometry k b v w t d score) (k0 : 1≤k) {floor : ℚ} (fuel : ℕ)
    (sv : Contains V v) (sw : Contains W w) (st : Contains T t) (ok : run k b floor V W T fuel=true) : (floor:ℝ)≤score := by
  induction fuel generalizing V W T with
  | zero => exact accept_sound h k0 sv sw st ok
  | succ f ih =>
    rcases Bool.or_eq_true_iff.mp ok with stop|grow
    · exact accept_sound h k0 sv sw st stop
    split_ifs at grow with tBranch vBranch
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp grow
      rcases midpoint_cases st with l|r
      · exact ih sv sw l a
      · exact ih sv sw r b
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp grow
      rcases midpoint_cases sv with l|r
      · exact ih l sw st a
      · exact ih r sw st b
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp grow
      rcases midpoint_cases sw with l|r
      · exact ih sv l st a
      · exact ih sv r st b

end
end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics.Cells
