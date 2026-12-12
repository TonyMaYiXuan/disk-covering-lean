module

public import DiskCovering.N29.Lower.B16.SingleEarMatrix
public import DiskCovering.N29.Lower.B16.Leaf.TariffData
public import DiskCovering.N29.Lower.B17.Bridge.EndpointTerms
public import DiskCovering.N29.Lower.Classification.NativeIntervalBridge
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Classification.NativeIntervalBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery
namespace Endpoint
open DiskCovering.N29.Lower.Classification.AnnularPrice DiskCovering.N29.Lower.Classification.AnnularPrice.Band
def frontCap (rate : ℚ) (b : Band) :=
  max (2*cu b*Cᵤ b+rate*(2*Aᵤ b)) (rate*(3927/1250))

end Endpoint
namespace Market
open DiskCovering.N29.Lower.Classification.AnnularPrice DiskCovering.N29.Lower.Classification.AnnularPrice.Band Exact.Interval Geometry.Circle.HarmonicCapTree B17.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.TenInnerRadial
def extra (g : Bool) : ℚ := if g then 4*halfFoot else 2*halfFoot
def rule (g : Bool) (fee : ℚ) : Price := ⟨DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g,slope g,fee⟩
def lowerSq (g : Bool) (V W T : Bounds) : ℚ := max (if g then 9 else 0) (zl V W T)
def jumpBand (g : Bool) (V W T : Bounds) := propose (lowerSq g V W T/4) (zu V W T/4)
def jumpPay (g : Bool) (fee : ℚ) (V W T : Bounds) :=
  let b:=jumpBand g V W T
  let top:=base (rule g fee) V W T-fee
  if !g && decide (zu V W T≤25/4) then valid b && decide (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Endpoint.frontCap (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g) b≤top)
  else B17.Bridge.Classification.SeventeenBridgeCorner.Price.check (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g) (lowerRoot (max 0 (lowerSq g V W T))) top b
def dropLeaf (g : Bool) (V W T : Bounds) := decide (16<zl V W T ∨ (g=true ∧ zu V W T≤9))
def test (g : Bool) (fee : ℚ) (V W T : Bounds) :=
  decide (0≤V.lo ∧ 0≤W.lo ∧ 0≤T.lo ∧ T.hi≤3/2) &&
    ((DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.turnStop (extra g) V W T || dropLeaf g V W T) || jumpPay g fee V W T)

def run (g : Bool) (fee : ℚ) (V W T : Bounds) : ℕ→Bool
  | 0 => test g fee V W T
  | k+1 => test g fee V W T || (
      if 3*(T.hi-T.lo)≥max (V.hi-V.lo) (W.hi-W.lo) then
        run g fee V W (leftHalf T) k && run g fee V W (rightHalf T) k
      else if V.hi-V.lo≥W.hi-W.lo then
        run g fee (leftHalf V) W T k && run g fee (rightHalf V) W T k
      else run g fee V (leftHalf W) T k && run g fee V (rightHalf W) T k)

private theorem marketTestCached_spec_inner (g : Bool)
    {rateQ slopeQ feeQ : Lower.NativeKernel.Q}
    (hRate : Lower.Classification.NativeBridge.toRat rateQ = DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g)
    (hSlope : Lower.Classification.NativeBridge.toRat slopeQ = slope g)
    (hrD : 0 < rateQ.den) (hfD : 0 < feeQ.den)
    {V W T : Lower.NativeKernel.Bounds}
    {C1 : Lower.NativeKernel.Interval.VWCached}
    (hT : Lower.Classification.NativeIntervalBridge.ValidB T)
    (hTle : Lower.Classification.NativeBridge.toRat T.lo ≤ Lower.Classification.NativeBridge.toRat T.hi)
    (hC1 : Lower.Classification.NativeIntervalBridge.VWCachedOk slopeQ V W C1) :
    (let L := Lower.NativeKernel.Interval.zlCached C1 T
     if Lower.NativeKernel.Q.lt ⟨16, 1⟩ L then true
     else
       let H := Lower.NativeKernel.Interval.zuCached C1 T
       if g && Lower.NativeKernel.Q.le H ⟨9, 1⟩ then true
       else
         let lowSq := Lower.NativeKernel.Q.max (if g then ⟨9, 1⟩ else Lower.NativeKernel.Q.zero) L
         let b := Lower.NativeKernel.Interval.proposeBand
           (Lower.NativeKernel.Q.div4Raw lowSq) (Lower.NativeKernel.Q.div4Raw H)
         let top := Lower.NativeKernel.Q.subRaw (Lower.NativeKernel.Interval.basePriceCached C1 T) feeQ
         if !g && Lower.NativeKernel.Q.le H ⟨25, 4⟩ then
           let fc := Lower.NativeKernel.Q.max
             (Lower.NativeKernel.Q.addRaw
               (Lower.NativeKernel.Q.mulRaw ⟨2, 1⟩ (Lower.NativeKernel.Q.mulRaw b.cu b.cHi))
               (Lower.NativeKernel.Q.mulRaw rateQ (Lower.NativeKernel.Q.mulRaw ⟨2, 1⟩ b.aHi)))
             (Lower.NativeKernel.Q.mulRaw rateQ ⟨3927, 1250⟩)
           Lower.NativeKernel.Q.le fc top && Lower.NativeKernel.Interval.validBand b
         else
           let dlVal := Lower.NativeKernel.Trig.lowerRoot
             (Lower.NativeKernel.Q.max Lower.NativeKernel.Q.zero lowSq)
           Lower.NativeKernel.Interval.bridgePriceCheck rateQ dlVal top b) =
      (dropLeaf g (Lower.Classification.NativeIntervalBridge.toBounds V)
          (Lower.Classification.NativeIntervalBridge.toBounds W)
          (Lower.Classification.NativeIntervalBridge.toBounds T) ||
       jumpPay g (Lower.Classification.NativeBridge.toRat feeQ)
          (Lower.Classification.NativeIntervalBridge.toBounds V)
          (Lower.Classification.NativeIntervalBridge.toBounds W)
          (Lower.Classification.NativeIntervalBridge.toBounds T)) := by
  open Lower.Classification.NativeBridge Lower.Classification.NativeIntervalBridge in
  dsimp only
  unfold dropLeaf jumpPay jumpBand lowerSq rule
  have h0d : 0 < Lower.NativeKernel.Q.zero.den := by decide
  have h2d : 0 < (⟨2, 1⟩ : Lower.NativeKernel.Q).den := by decide
  have h9d : 0 < (⟨9, 1⟩ : Lower.NativeKernel.Q).den := by decide
  have h16d : 0 < (⟨16, 1⟩ : Lower.NativeKernel.Q).den := by decide
  have h254d : 0 < (⟨25, 4⟩ : Lower.NativeKernel.Q).den := by decide
  have hpid : 0 < (⟨3927, 1250⟩ : Lower.NativeKernel.Q).den := by decide
  have h2r : toRat ⟨2, 1⟩ = 2 := by norm_num [toRat]
  have h9r : toRat ⟨9, 1⟩ = 9 := by norm_num [toRat]
  have h16r : toRat ⟨16, 1⟩ = 16 := by norm_num [toRat]
  have h254r : toRat ⟨25, 4⟩ = 25 / 4 := by norm_num [toRat]
  have hpir : toRat ⟨3927, 1250⟩ = 3927 / 1250 := by norm_num [toRat]
  set L := Lower.NativeKernel.Interval.zlCached C1 T
  have hLD : 0 < L.den := zlCached_den_pos hC1 hT
  have hLR : toRat L = zl (toBounds V) (toBounds W) (toBounds T) := toRat_zlCached hC1 hT
  by_cases h16 : Lower.NativeKernel.Q.lt ⟨16, 1⟩ L = true
  · have h16' : 16 < zl (toBounds V) (toBounds W) (toBounds T) := by
      simpa [h16r, hLR] using (q_lt_iff h16d hLD).mp h16
    simp only [h16, ite_true]
    simp [decide_eq_true (Or.inl h16')]
  · have h16' : ¬ 16 < zl (toBounds V) (toBounds W) (toBounds T) := by
      simpa [h16r, hLR] using mt (q_lt_iff h16d hLD).mpr h16
    simp only [h16, Bool.false_eq_true, ite_false]
    set H := Lower.NativeKernel.Interval.zuCached C1 T
    have hHD : 0 < H.den := zuCached_den_pos hC1 hT
    have hHR : toRat H = zu (toBounds V) (toBounds W) (toBounds T) := toRat_zuCached hC1 hT
    have hdrop : (g && Lower.NativeKernel.Q.le H ⟨9, 1⟩) = true ↔
        (g = true ∧ zu (toBounds V) (toBounds W) (toBounds T) ≤ 9) := by
      rw [Bool.and_eq_true, q_le_iff hHD h9d, hHR, h9r]
    by_cases hg9 : (g && Lower.NativeKernel.Q.le H ⟨9, 1⟩) = true
    · simp only [hg9, ite_true]
      simp [decide_eq_true (Or.inr (hdrop.mp hg9))]
    · have hg9' := mt hdrop.mpr hg9
      simp only [hg9, Bool.false_eq_true, ite_false]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq, h16', hg9', or_self, false_or]
      set base9 : Lower.NativeKernel.Q := if g then ⟨9, 1⟩ else Lower.NativeKernel.Q.zero
      have hb9D : 0 < base9.den := by cases g <;> decide
      have hb9R : toRat base9 = if g then 9 else 0 := by cases g <;> simp [base9, h9r, toRat_zero]
      set lowSq := Lower.NativeKernel.Q.max base9 L
      have hlowD : 0 < lowSq.den := max_den_pos hb9D hLD
      have hlowR : toRat lowSq = max (if g then 9 else 0) (zl (toBounds V) (toBounds W) (toBounds T)) := by
        rw [toRat_max hb9D hLD, hb9R, hLR]
      set b := Lower.NativeKernel.Interval.proposeBand
        (Lower.NativeKernel.Q.div4Raw lowSq)
        (Lower.NativeKernel.Q.div4Raw H)
      have hbV : ValidBand b := proposeBand_valid (div4Raw_den_pos hlowD) (div4Raw_den_pos hHD)
      have hbR : toBand b = propose (max (if g then 9 else 0) (zl (toBounds V) (toBounds W) (toBounds T)) / 4)
          (zu (toBounds V) (toBounds W) (toBounds T) / 4) := by
        rw [toBand_proposeBand (div4Raw_den_pos hlowD) (div4Raw_den_pos hHD),
            toRat_div4Raw hlowD, toRat_div4Raw hHD, hlowR, hHR]
      set top := Lower.NativeKernel.Q.subRaw
        (Lower.NativeKernel.Interval.basePriceCached C1 T) feeQ
      have htopD : 0 < top.den := subRaw_den_pos (basePriceCached_den_pos hC1 hT) hfD
      have htopR : toRat top = base ⟨DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g, slope g, toRat feeQ⟩ (toBounds V) (toBounds W) (toBounds T) - toRat feeQ := by
        rw [toRat_subRaw (basePriceCached_den_pos hC1 hT) hfD,
            toRat_basePriceCached hC1 hT hTle (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g) (toRat feeQ), hSlope]
      have h25 : (!g && Lower.NativeKernel.Q.le H ⟨25, 4⟩) = true ↔
          (!g && decide (zu (toBounds V) (toBounds W) (toBounds T) ≤ 25 / 4)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, q_le_iff hHD h254d, hHR, h254r]
      by_cases hfc : (!g && decide (zu (toBounds V) (toBounds W) (toBounds T) ≤ 25 / 4)) = true
      · rw [ite_eq_left (h25.mpr hfc), ite_eq_left hfc]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        have hfcD : 0 < (Lower.NativeKernel.Q.max
            (Lower.NativeKernel.Q.addRaw
              (Lower.NativeKernel.Q.mulRaw ⟨2, 1⟩ (Lower.NativeKernel.Q.mulRaw b.cu b.cHi))
              (Lower.NativeKernel.Q.mulRaw rateQ (Lower.NativeKernel.Q.mulRaw ⟨2, 1⟩ b.aHi)))
            (Lower.NativeKernel.Q.mulRaw rateQ ⟨3927, 1250⟩)).den :=
          max_den_pos (addRaw_den_pos (mulRaw_den_pos h2d (mulRaw_den_pos hbV.2.2.1 hbV.2.2.2.2.1))
            (mulRaw_den_pos hrD (mulRaw_den_pos h2d hbV.2.2.2.2.2.2))) (mulRaw_den_pos hrD hpid)
        have hfcR : toRat (Lower.NativeKernel.Q.max
            (Lower.NativeKernel.Q.addRaw
              (Lower.NativeKernel.Q.mulRaw ⟨2, 1⟩ (Lower.NativeKernel.Q.mulRaw b.cu b.cHi))
              (Lower.NativeKernel.Q.mulRaw rateQ (Lower.NativeKernel.Q.mulRaw ⟨2, 1⟩ b.aHi)))
            (Lower.NativeKernel.Q.mulRaw rateQ ⟨3927, 1250⟩)) =
            DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Endpoint.frontCap (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g) (toBand b) := by
          unfold DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Endpoint.frontCap toBand
          rw [toRat_max (addRaw_den_pos (mulRaw_den_pos h2d (mulRaw_den_pos hbV.2.2.1 hbV.2.2.2.2.1))
                (mulRaw_den_pos hrD (mulRaw_den_pos h2d hbV.2.2.2.2.2.2))) (mulRaw_den_pos hrD hpid),
              toRat_addRaw (mulRaw_den_pos h2d (mulRaw_den_pos hbV.2.2.1 hbV.2.2.2.2.1))
                (mulRaw_den_pos hrD (mulRaw_den_pos h2d hbV.2.2.2.2.2.2)),
              toRat_mulRaw h2d (mulRaw_den_pos hbV.2.2.1 hbV.2.2.2.2.1),
              toRat_mulRaw hbV.2.2.1 hbV.2.2.2.2.1,
              toRat_mulRaw hrD (mulRaw_den_pos h2d hbV.2.2.2.2.2.2),
              toRat_mulRaw h2d hbV.2.2.2.2.2.2,
              toRat_mulRaw hrD hpid, h2r, hRate, hpir]
          congr 1; ring
        rw [q_le_iff hfcD htopD, hfcR, htopR, validBand_eq hbV, hbR, and_comm]
      · rw [ite_eq_right (mt h25.mp hfc), ite_eq_right hfc]
        set dlVal := Lower.NativeKernel.Trig.lowerRoot
          (Lower.NativeKernel.Q.max Lower.NativeKernel.Q.zero lowSq)
        have hdlD : 0 < dlVal.den := lowerRoot_den_pos _
        have hdlR : toRat dlVal = lowerRoot (max 0 (max (if g then 9 else 0) (zl (toBounds V) (toBounds W) (toBounds T)))) := by
          rw [toRat_lowerRoot (max_den_pos h0d hlowD), toRat_max h0d hlowD, toRat_zero, hlowR]
        rw [bridgePriceCheck_eq hrD hdlD htopD hbV, hRate, hdlR, htopR, hbR]

theorem marketTestCached_eq (g : Bool)
    {extQ rateQ slopeQ feeQ : Lower.NativeKernel.Q}
    (hExt : Lower.Classification.NativeBridge.toRat extQ = extra g)
    (hRate : Lower.Classification.NativeBridge.toRat rateQ = DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g)
    (hSlope : Lower.Classification.NativeBridge.toRat slopeQ = slope g)
    (heD : 0 < extQ.den) (hrD : 0 < rateQ.den) (_hsD : 0 < slopeQ.den) (hfD : 0 < feeQ.den)
    {V W T : Lower.NativeKernel.Bounds}
    {C : Lower.NativeKernel.Interval.VWCached}
    (hV : Lower.Classification.NativeIntervalBridge.ValidB V)
    (hW : Lower.Classification.NativeIntervalBridge.ValidB W)
    (hT : Lower.Classification.NativeIntervalBridge.ValidB T)
    (hTle : Lower.Classification.NativeBridge.toRat T.lo ≤ Lower.Classification.NativeBridge.toRat T.hi)
    (hC : Lower.Classification.NativeIntervalBridge.VWCachedOk slopeQ V W C) :
    let res := Lower.NativeKernel.Interval.marketTestCached g extQ rateQ feeQ V W T C
    res.1 = test g (Lower.Classification.NativeBridge.toRat feeQ)
        (Lower.Classification.NativeIntervalBridge.toBounds V)
        (Lower.Classification.NativeIntervalBridge.toBounds W)
        (Lower.Classification.NativeIntervalBridge.toBounds T) ∧
      Lower.Classification.NativeIntervalBridge.VWCachedOk slopeQ V W res.2 := by
  open Lower.Classification.NativeBridge Lower.Classification.NativeIntervalBridge in
  dsimp only
  unfold Lower.NativeKernel.Interval.marketTestCached test dropLeaf jumpPay jumpBand lowerSq rule
  have h0d : 0 < Lower.NativeKernel.Q.zero.den := by decide
  have h2d : 0 < (⟨2, 1⟩ : Lower.NativeKernel.Q).den := by decide
  have h9d : 0 < (⟨9, 1⟩ : Lower.NativeKernel.Q).den := by decide
  have h16d : 0 < (⟨16, 1⟩ : Lower.NativeKernel.Q).den := by decide
  have h32d : 0 < (⟨3, 2⟩ : Lower.NativeKernel.Q).den := by decide
  have h254d : 0 < (⟨25, 4⟩ : Lower.NativeKernel.Q).den := by decide
  have hpid : 0 < (⟨3927, 1250⟩ : Lower.NativeKernel.Q).den := by decide
  have h2r : toRat ⟨2, 1⟩ = 2 := by norm_num [toRat]
  have h9r : toRat ⟨9, 1⟩ = 9 := by norm_num [toRat]
  have h16r : toRat ⟨16, 1⟩ = 16 := by norm_num [toRat]
  have h32r : toRat ⟨3, 2⟩ = 3 / 2 := by norm_num [toRat]
  have h254r : toRat ⟨25, 4⟩ = 25 / 4 := by norm_num [toRat]
  have hpir : toRat ⟨3927, 1250⟩ = 3927 / 1250 := by norm_num [toRat]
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
    obtain ⟨htsEq, hC1⟩ := turnStopCached_eq heD hV hW hT hC
    set C1 := (Lower.NativeKernel.Interval.turnStopCached extQ V W T C).2
    have hts : Lower.NativeKernel.Interval.turnStop extQ V W T =
        DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.turnStop (extra g) (toBounds V) (toBounds W) (toBounds T) := by
      rw [turnStop_eq heD hV hW hT, hExt]; rfl
    rw [htsEq, hts]
    by_cases h1 : DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.turnStop (extra g) (toBounds V) (toBounds W) (toBounds T) = true
    · simp only [h1, ite_true, Bool.true_or]
      exact ⟨by simp [decide_eq_true hdom'], hC1⟩
    · simp only [h1, Bool.false_eq_true, ite_false, Bool.false_or, decide_eq_true hdom', Bool.true_and]
      refine ⟨?_, by split_ifs <;> exact hC1⟩
      simp only [apply_ite Prod.fst]
      exact marketTestCached_spec_inner g hRate hSlope hrD hfD hT hTle hC1
  · simp only [Bool.not_eq_true] at hd
    simp only [hd, Bool.not_false, ite_true]
    refine ⟨?_, hC⟩
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq, false_iff]
    intro hall
    have := hdom.mpr hall.1
    rw [hd] at this; exact Bool.noConfusion this

private theorem marketRunAux_eq (g : Bool)
    {extQ rateQ slopeQ feeQ : Lower.NativeKernel.Q}
    (hExt : Lower.Classification.NativeBridge.toRat extQ = extra g)
    (hRate : Lower.Classification.NativeBridge.toRat rateQ = DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g)
    (hSlope : Lower.Classification.NativeBridge.toRat slopeQ = slope g)
    (heD : 0 < extQ.den) (hrD : 0 < rateQ.den) (hsD : 0 < slopeQ.den) (hfD : 0 < feeQ.den)
    (k : ℕ) {V W T : Lower.NativeKernel.Bounds}
    {C : Lower.NativeKernel.Interval.VWCached}
    (hV : Lower.Classification.NativeIntervalBridge.ValidB V)
    (hW : Lower.Classification.NativeIntervalBridge.ValidB W)
    (hT : Lower.Classification.NativeIntervalBridge.ValidB T)
    (hTle : Lower.Classification.NativeBridge.toRat T.lo ≤ Lower.Classification.NativeBridge.toRat T.hi)
    (hC : Lower.Classification.NativeIntervalBridge.VWCachedOk slopeQ V W C) :
    Lower.NativeKernel.Interval.marketRunAux g extQ rateQ slopeQ feeQ V W T C k =
      run g (Lower.Classification.NativeBridge.toRat feeQ)
        (Lower.Classification.NativeIntervalBridge.toBounds V)
        (Lower.Classification.NativeIntervalBridge.toBounds W)
        (Lower.Classification.NativeIntervalBridge.toBounds T) k := by
  open Lower.Classification.NativeBridge Lower.Classification.NativeIntervalBridge in
  induction k generalizing V W T C with
  | zero => exact (marketTestCached_eq g hExt hRate hSlope heD hrD hsD hfD hV hW hT hTle hC).1
  | succ k ih =>
    unfold Lower.NativeKernel.Interval.marketRunAux run
    obtain ⟨hlfEq, hC1⟩ := marketTestCached_eq g hExt hRate hSlope heD hrD hsD hfD hV hW hT hTle hC
    dsimp only
    rw [hlfEq]
    by_cases hlf : test g (toRat feeQ) (toBounds V) (toBounds W) (toBounds T) = true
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
              ih (leftHalf_valid hV) hW hT hTle (mkVWCached_ok hsD (leftHalf_valid hV) hW),
              ih (rightHalf_valid hV) hW hT hTle (mkVWCached_ok hsD (rightHalf_valid hV) hW),
              toBounds_leftHalf hV, toBounds_rightHalf hV]
        · rw [ite_eq_right h2, ite_eq_right (mt hc2.mpr h2),
              ih hV (leftHalf_valid hW) hT hTle (mkVWCached_ok hsD hV (leftHalf_valid hW)),
              ih hV (rightHalf_valid hW) hT hTle (mkVWCached_ok hsD hV (rightHalf_valid hW)),
              toBounds_leftHalf hW, toBounds_rightHalf hW]

private theorem marketRunNative_eq (g : Bool)
    {extQ rateQ slopeQ feeQ : Lower.NativeKernel.Q}
    (hExt : Lower.Classification.NativeBridge.toRat extQ = extra g)
    (hRate : Lower.Classification.NativeBridge.toRat rateQ = DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g)
    (hSlope : Lower.Classification.NativeBridge.toRat slopeQ = slope g)
    (heD : 0 < extQ.den) (hrD : 0 < rateQ.den) (hsD : 0 < slopeQ.den) (hfD : 0 < feeQ.den)
    (k : ℕ) {V W T : Lower.NativeKernel.Bounds}
    (hV : Lower.Classification.NativeIntervalBridge.ValidB V)
    (hW : Lower.Classification.NativeIntervalBridge.ValidB W)
    (hT : Lower.Classification.NativeIntervalBridge.ValidB T)
    (hTle : Lower.Classification.NativeBridge.toRat T.lo ≤ Lower.Classification.NativeBridge.toRat T.hi) :
    Lower.NativeKernel.Interval.marketRun g extQ rateQ slopeQ feeQ V W T k =
      run g (Lower.Classification.NativeBridge.toRat feeQ)
        (Lower.Classification.NativeIntervalBridge.toBounds V)
        (Lower.Classification.NativeIntervalBridge.toBounds W)
        (Lower.Classification.NativeIntervalBridge.toBounds T) k :=
  marketRunAux_eq g hExt hRate hSlope heD hrD hsD hfD k hV hW hT hTle
    (Lower.Classification.NativeIntervalBridge.mkVWCached_ok hsD hV hW)

section TrigFastMarket

open Lower.NativeKernel
open Lower.Classification.NativeBridge
open Lower.Classification.NativeIntervalBridge

private theorem fst_ite {α β : Type} (c : Prop) [Decidable c] (x y : α × β) :
    (if c then x else y).1 = if c then x.1 else y.1 := by
  split_ifs <;> rfl

private theorem snd_ite {α β : Type} (c : Prop) [Decidable c] (x y : α × β) :
    (if c then x else y).2 = if c then x.2 else y.2 := by
  split_ifs <;> rfl

private theorem marketTestFastCached_snd (g : Bool) (extQ rateQ feeQ : Lower.NativeKernel.Q)
    (V W T : Lower.NativeKernel.Bounds) (C : Interval.VWCached) :
    (TrigFast.marketTestFastCached g extQ rateQ feeQ V W T C).2 =
      if !(Q.le Q.zero V.lo && Q.le Q.zero W.lo && Q.le Q.zero T.lo && Q.le T.hi ⟨3, 2⟩) then C
      else (TrigFast.turnStopFastCached extQ V W T C).2 := by
  unfold TrigFast.marketTestFastCached
  by_cases h : (!(Q.le Q.zero V.lo && Q.le Q.zero W.lo && Q.le Q.zero T.lo && Q.le T.hi ⟨3, 2⟩)) = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> try rfl
    cases TrigFast.marketTestFast27 g rateQ feeQ T (TrigFast.turnStopFastCached extQ V W T C).2 <;> rfl

private theorem marketTestCached_inner_eq (g : Bool)
    {rateQ slopeQ feeQ : Lower.NativeKernel.Q}
    (hrD : 0 < rateQ.den) (_hsD : 0 < slopeQ.den) (hfD : 0 < feeQ.den)
    {V W T : Lower.NativeKernel.Bounds} {C1 : Interval.VWCached}
    (_hV : ValidB V) (_hW : ValidB W) (hT : ValidB T)
    (hTle : toRat T.lo ≤ toRat T.hi) (hC1 : VWCachedOk slopeQ V W C1) :
    TrigFast.marketTestFastExact g rateQ feeQ T C1 =
      (let L := Interval.zlCached C1 T
       if Q.lt ⟨16, 1⟩ L then true
       else
         let H := Interval.zuCached C1 T
         if g && Q.le H ⟨9, 1⟩ then true
         else
           let lowSq := Q.max (if g then ⟨9, 1⟩ else Q.zero) L
           let b := Interval.proposeBand (Q.div4Raw lowSq) (Q.div4Raw H)
           let top := Q.subRaw (Interval.basePriceCached C1 T) feeQ
           if !g && Q.le H ⟨25, 4⟩ then
             let fc := Q.max (Q.addRaw (Q.mulRaw ⟨2, 1⟩ (Q.mulRaw b.cu b.cHi)) (Q.mulRaw rateQ (Q.mulRaw ⟨2, 1⟩ b.aHi)))
                             (Q.mulRaw rateQ ⟨3927, 1250⟩)
             Q.le fc top && Interval.validBand b
           else
             let dlVal := Trig.lowerRoot (Q.max Q.zero lowSq)
             Interval.bridgePriceCheck rateQ dlVal top b) := by
  unfold TrigFast.marketTestFastExact
  dsimp only
  have h0d : 0 < Q.zero.den := by decide
  have h2d : 0 < (⟨2, 1⟩ : Q).den := by decide
  have h9d : 0 < (⟨9, 1⟩ : Q).den := by decide
  have h16d : 0 < (⟨16, 1⟩ : Q).den := by decide
  have h254d : 0 < (⟨25, 4⟩ : Q).den := by decide
  have hpid : 0 < (⟨3927, 1250⟩ : Q).den := by decide
  obtain ⟨hLFD, hLFR⟩ := zlFastCached_spec hC1 hT
  set LF := TrigFast.zlFastCached C1 T
  set LO := Interval.zlCached C1 T
  have hLOD : 0 < LO.den := zlCached_den_pos hC1 hT
  have hLEq : toRat LF = toRat LO := by rw [hLFR, toRat_zlCached hC1 hT]
  have hlt16 : Q.lt ⟨16, 1⟩ LF = Q.lt ⟨16, 1⟩ LO := by
    apply Bool.eq_iff_iff.mpr; rw [q_lt_iff h16d hLFD, q_lt_iff h16d hLOD, hLEq]
  rw [hlt16]
  by_cases h16 : Q.lt ⟨16, 1⟩ LO = true
  · simp only [h16, ↓reduceIte]
  · simp only [h16, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hHFD, hHFR⟩ := zuFastCached_spec hC1 hT
    set HF := TrigFast.zuFastCached C1 T
    set HO := Interval.zuCached C1 T
    have hHOD : 0 < HO.den := zuCached_den_pos hC1 hT
    have hHEq : toRat HF = toRat HO := by rw [hHFR, toRat_zuCached hC1 hT]
    have hle9 : Q.le HF ⟨9, 1⟩ = Q.le HO ⟨9, 1⟩ := by
      apply Bool.eq_iff_iff.mpr; rw [q_le_iff hHFD h9d, q_le_iff hHOD h9d, hHEq]
    rw [hle9]
    by_cases hg9 : (g && Q.le HO ⟨9, 1⟩) = true
    · simp only [hg9, ↓reduceIte]
    · simp only [hg9, Bool.false_eq_true, ↓reduceIte]
      set base9 : Q := if g then ⟨9, 1⟩ else Q.zero
      have hb9D : 0 < base9.den := by cases g <;> decide
      set lowSqF := Q.max base9 LF
      set lowSqO := Q.max base9 LO
      have hlowFD : 0 < lowSqF.den := max_den_pos hb9D hLFD
      have hlowOD : 0 < lowSqO.den := max_den_pos hb9D hLOD
      have hlowEq : toRat lowSqF = toRat lowSqO := by
        rw [toRat_max hb9D hLFD, toRat_max hb9D hLOD, hLEq]
      obtain ⟨hbFV, hbFR⟩ := proposeBandFast_spec (div4Raw_den_pos hlowFD) (div4Raw_den_pos hHFD)
      have hbOV : ValidBand (Interval.proposeBand (Q.div4Raw lowSqO) (Q.div4Raw HO)) :=
        proposeBand_valid (div4Raw_den_pos hlowOD) (div4Raw_den_pos hHOD)
      have hbEq : toBand (TrigFast.proposeBandFast (Q.div4Raw lowSqF) (Q.div4Raw HF)) =
          toBand (Interval.proposeBand (Q.div4Raw lowSqO) (Q.div4Raw HO)) := by
        rw [hbFR, toBand_proposeBand (div4Raw_den_pos hlowOD) (div4Raw_den_pos hHOD),
            toRat_div4Raw hlowFD, toRat_div4Raw hHFD,
            toRat_div4Raw hlowOD, toRat_div4Raw hHOD, hlowEq, hHEq]
      obtain ⟨hbpFD, hbpFR⟩ := basePriceFastCached_spec hC1 hT hTle (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g) 0
      set bpO := Interval.basePriceCached C1 T
      have hbpOD : 0 < bpO.den := basePriceCached_den_pos hC1 hT
      have hbpEq : toRat (TrigFast.basePriceFastCached C1 T) = toRat bpO := by
        rw [hbpFR, toRat_basePriceCached hC1 hT hTle (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g) 0]
      set topF := Q.subRaw (TrigFast.basePriceFastCached C1 T) feeQ
      set topO := Q.subRaw bpO feeQ
      have htopFD : 0 < topF.den := subRaw_den_pos hbpFD hfD
      have htopOD : 0 < topO.den := subRaw_den_pos hbpOD hfD
      have htopEq : toRat topF = toRat topO := by
        rw [toRat_subRaw hbpFD hfD, toRat_subRaw hbpOD hfD, hbpEq]
      have hle25 : Q.le HF ⟨25, 4⟩ = Q.le HO ⟨25, 4⟩ := by
        apply Bool.eq_iff_iff.mpr; rw [q_le_iff hHFD h254d, q_le_iff hHOD h254d, hHEq]
      rw [hle25]
      by_cases h25 : (!g && Q.le HO ⟨25, 4⟩) = true
      · simp only [h25, ↓reduceIte]
        set bF := TrigFast.proposeBandFast (Q.div4Raw lowSqF) (Q.div4Raw HF)
        set bO := Interval.proposeBand (Q.div4Raw lowSqO) (Q.div4Raw HO)
        set fcF := Q.max (Q.addRaw (Q.mulRaw ⟨2, 1⟩ (Q.mulRaw bF.cu bF.cHi)) (Q.mulRaw rateQ (Q.mulRaw ⟨2, 1⟩ bF.aHi)))
          (Q.mulRaw rateQ ⟨3927, 1250⟩)
        set fcO := Q.max (Q.addRaw (Q.mulRaw ⟨2, 1⟩ (Q.mulRaw bO.cu bO.cHi)) (Q.mulRaw rateQ (Q.mulRaw ⟨2, 1⟩ bO.aHi)))
          (Q.mulRaw rateQ ⟨3927, 1250⟩)
        have hfcFD : 0 < fcF.den := max_den_pos (addRaw_den_pos (mulRaw_den_pos h2d (mulRaw_den_pos hbFV.2.2.1 hbFV.2.2.2.2.1))
          (mulRaw_den_pos hrD (mulRaw_den_pos h2d hbFV.2.2.2.2.2.2))) (mulRaw_den_pos hrD hpid)
        have hfcOD : 0 < fcO.den := max_den_pos (addRaw_den_pos (mulRaw_den_pos h2d (mulRaw_den_pos hbOV.2.2.1 hbOV.2.2.2.2.1))
          (mulRaw_den_pos hrD (mulRaw_den_pos h2d hbOV.2.2.2.2.2.2))) (mulRaw_den_pos hrD hpid)
        have hfcEq : toRat fcF = toRat fcO := by
          have hbcu : toRat bF.cu = toRat bO.cu := congrArg DiskCovering.N29.Lower.Classification.AnnularPrice.Band.cu hbEq
          have hbcHi : toRat bF.cHi = toRat bO.cHi := congrArg DiskCovering.N29.Lower.Classification.AnnularPrice.Band.Cᵤ hbEq
          have hbaHi : toRat bF.aHi = toRat bO.aHi := congrArg DiskCovering.N29.Lower.Classification.AnnularPrice.Band.Aᵤ hbEq
          unfold fcF fcO
          rw [toRat_max (addRaw_den_pos (mulRaw_den_pos h2d (mulRaw_den_pos hbFV.2.2.1 hbFV.2.2.2.2.1))
                (mulRaw_den_pos hrD (mulRaw_den_pos h2d hbFV.2.2.2.2.2.2))) (mulRaw_den_pos hrD hpid),
              toRat_max (addRaw_den_pos (mulRaw_den_pos h2d (mulRaw_den_pos hbOV.2.2.1 hbOV.2.2.2.2.1))
                (mulRaw_den_pos hrD (mulRaw_den_pos h2d hbOV.2.2.2.2.2.2))) (mulRaw_den_pos hrD hpid),
              toRat_addRaw (mulRaw_den_pos h2d (mulRaw_den_pos hbFV.2.2.1 hbFV.2.2.2.2.1))
                (mulRaw_den_pos hrD (mulRaw_den_pos h2d hbFV.2.2.2.2.2.2)),
              toRat_addRaw (mulRaw_den_pos h2d (mulRaw_den_pos hbOV.2.2.1 hbOV.2.2.2.2.1))
                (mulRaw_den_pos hrD (mulRaw_den_pos h2d hbOV.2.2.2.2.2.2)),
              toRat_mulRaw h2d (mulRaw_den_pos hbFV.2.2.1 hbFV.2.2.2.2.1),
              toRat_mulRaw h2d (mulRaw_den_pos hbOV.2.2.1 hbOV.2.2.2.2.1),
              toRat_mulRaw hbFV.2.2.1 hbFV.2.2.2.2.1, toRat_mulRaw hbOV.2.2.1 hbOV.2.2.2.2.1,
              toRat_mulRaw hrD (mulRaw_den_pos h2d hbFV.2.2.2.2.2.2),
              toRat_mulRaw hrD (mulRaw_den_pos h2d hbOV.2.2.2.2.2.2),
              toRat_mulRaw h2d hbFV.2.2.2.2.2.2, toRat_mulRaw h2d hbOV.2.2.2.2.2.2,
              hbcu, hbcHi, hbaHi]
        have hleEq : Q.le fcF topF = Q.le fcO topO := by
          apply Bool.eq_iff_iff.mpr; rw [q_le_iff hfcFD htopFD, q_le_iff hfcOD htopOD, hfcEq, htopEq]
        have hvalEq : TrigFast.validBandFast bF = Interval.validBand bO := by
          rw [validBandFast_eq hbFV, validBand_eq hbFV, validBand_eq hbOV, hbEq]
        change (Q.le fcF topF && TrigFast.validBandFast bF) = (Q.le fcO topO && Interval.validBand bO)
        rw [hleEq, hvalEq]
      · simp only [h25, Bool.false_eq_true, ↓reduceIte]
        set bF := TrigFast.proposeBandFast (Q.div4Raw lowSqF) (Q.div4Raw HF)
        set bO := Interval.proposeBand (Q.div4Raw lowSqO) (Q.div4Raw HO)
        set dlF := Trig.lowerRoot (Q.max Q.zero lowSqF)
        set dlO := Trig.lowerRoot (Q.max Q.zero lowSqO)
        have hdlFD : 0 < dlF.den := lowerRoot_den_pos _
        have hdlOD : 0 < dlO.den := lowerRoot_den_pos _
        have hdlEq : toRat dlF = toRat dlO := by
          rw [toRat_lowerRoot (max_den_pos h0d hlowFD), toRat_lowerRoot (max_den_pos h0d hlowOD),
              toRat_max h0d hlowFD, toRat_max h0d hlowOD, hlowEq]
        change Interval.bridgePriceCheck rateQ dlF topF bF =
          Interval.bridgePriceCheck rateQ dlO topO bO
        rw [bridgePriceCheck_eq hrD hdlFD htopFD hbFV, bridgePriceCheck_eq hrD hdlOD htopOD hbOV,
            hdlEq, htopEq, hbEq]

theorem marketTestFastCached_eq (g : Bool)
    {extQ rateQ slopeQ feeQ : Lower.NativeKernel.Q}
    (hExt : toRat extQ = extra g)
    (hRate : toRat rateQ = DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g)
    (hSlope : toRat slopeQ = slope g)
    (heD : 0 < extQ.den) (hrD : 0 < rateQ.den) (hsD : 0 < slopeQ.den) (hfD : 0 < feeQ.den)
    {V W T : Lower.NativeKernel.Bounds} {C : Interval.VWCached}
    (hV : ValidB V) (hW : ValidB W) (hT : ValidB T)
    (hTle : toRat T.lo ≤ toRat T.hi) (hC : VWCachedOk slopeQ V W C) :
    let res := TrigFast.marketTestFastCached g extQ rateQ feeQ V W T C
    res.1 = test g (toRat feeQ) (toBounds V) (toBounds W) (toBounds T) ∧
      VWCachedOk slopeQ V W res.2 := by
  dsimp only
  refine ⟨?_, ?_⟩
  swap
  · rw [marketTestFastCached_snd]
    split_ifs
    · exact hC
    · exact (turnStopFastCached_spec heD hV hW hT hC).2
  unfold TrigFast.marketTestFastCached test dropLeaf jumpPay jumpBand lowerSq rule
  have h0d : 0 < Q.zero.den := by decide
  have h32d : 0 < (⟨3, 2⟩ : Q).den := by decide
  have h32r : toRat ⟨3, 2⟩ = 3 / 2 := by norm_num [toRat]
  have hdom :
      (Q.le Q.zero V.lo && Q.le Q.zero W.lo && Q.le Q.zero T.lo && Q.le T.hi ⟨3, 2⟩) = true ↔
      (0 ≤ (toBounds V).lo ∧ 0 ≤ (toBounds W).lo ∧ 0 ≤ (toBounds T).lo ∧ (toBounds T).hi ≤ 3 / 2) := by
    simp only [Bool.and_eq_true, q_le_iff, h0d, h32d, hV.1, hW.1, hT.1, hT.2, toRat_zero, h32r, toBounds]
    tauto
  rw [fst_ite]
  by_cases hd : (!(Q.le Q.zero V.lo && Q.le Q.zero W.lo && Q.le Q.zero T.lo && Q.le T.hi ⟨3, 2⟩)) = true
  · simp only [hd, ↓reduceIte]
    have hdF : (Q.le Q.zero V.lo && Q.le Q.zero W.lo && Q.le Q.zero T.lo && Q.le T.hi ⟨3, 2⟩) = false := by
      cases hq : (Q.le Q.zero V.lo && Q.le Q.zero W.lo && Q.le Q.zero T.lo && Q.le T.hi ⟨3, 2⟩)
      · rfl
      · simp [hq] at hd
    apply Eq.symm
    apply Bool.eq_false_iff.mpr
    intro hall
    have := hdom.mpr (of_decide_eq_true (Bool.and_eq_true_iff.mp hall).1)
    rw [hdF] at this; exact Bool.noConfusion this
  · have hdF := Bool.eq_false_of_not_eq_true hd
    simp only [hd, Bool.false_eq_true, ↓reduceIte]
    have hdT : (Q.le Q.zero V.lo && Q.le Q.zero W.lo && Q.le Q.zero T.lo && Q.le T.hi ⟨3, 2⟩) = true := by
      simpa using hdF
    have hdom' := hdom.mp hdT
    obtain ⟨htsF, hC1⟩ := turnStopFastCached_spec (slope := slopeQ) heD hV hW hT hC
    obtain ⟨htsC, _⟩ := turnStopCached_eq heD hV hW hT hC
    have hts : Interval.turnStop extQ V W T =
        DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.turnStop (extra g) (toBounds V) (toBounds W) (toBounds T) := by
      rw [turnStop_eq heD hV hW hT, hExt]; rfl
    have htsEq : (TrigFast.turnStopFastCached extQ V W T C).1 =
        DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.turnStop (extra g) (toBounds V) (toBounds W) (toBounds T) := by
      rw [htsF, htsC, hts]
    set tsRes := TrigFast.turnStopFastCached extQ V W T C
    set C1 := tsRes.2
    by_cases htsB : tsRes.1 = true
    · simp only [htsB, ↓reduceIte]
      rw [← htsEq, htsB]
      simp [decide_eq_true hdom']
    · have htsF' : tsRes.1 = false := Bool.eq_false_of_not_eq_true htsB
      have htsM : DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.turnStop (extra g) (toBounds V) (toBounds W) (toBounds T) = false := by
        rw [← htsEq, htsF']
      simp only [htsB, Bool.false_eq_true, ↓reduceIte, htsM, decide_eq_true hdom', Bool.false_or, Bool.true_and, fst_ite]
      have hinner := (marketTestCached_inner_eq g hrD hsD hfD hV hW hT hTle hC1).trans
        (marketTestCached_spec_inner g hRate hSlope hrD hfD hT hTle hC1)
      by_cases hvh : Q.le Q.zero C1.vwHi4 = false
      · simp only [hvh, Bool.not_false, ↓reduceIte]
        exact hinner
      · have hvhT : Q.le Q.zero C1.vwHi4 = true := Bool.eq_true_of_not_eq_false hvh
        simp only [hvhT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases h27 : TrigFast.marketTestFast27 g rateQ feeQ T C1 with
        | none => exact hinner
        | some res =>
          exact (marketTestFast27_sound
            g hrD hfD hT hTle hC1 h27).trans hinner
private theorem marketRunFastAux_eq (g : Bool)
    {extQ rateQ slopeQ feeQ : Lower.NativeKernel.Q}
    (hExt : toRat extQ = extra g)
    (hRate : toRat rateQ = DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g)
    (hSlope : toRat slopeQ = slope g)
    (heD : 0 < extQ.den) (hrD : 0 < rateQ.den) (hsD : 0 < slopeQ.den) (hfD : 0 < feeQ.den)
    (k : ℕ) {V W T : Lower.NativeKernel.Bounds} {C : Interval.VWCached}
    (hV : ValidB V) (hW : ValidB W) (hT : ValidB T)
    (hTle : toRat T.lo ≤ toRat T.hi) (hC : VWCachedOk slopeQ V W C) :
    TrigFast.marketRunFastAux g extQ rateQ slopeQ feeQ V W T C k =
      run g (toRat feeQ) (toBounds V) (toBounds W) (toBounds T) k := by
  induction k generalizing V W T C with
  | zero => exact (marketTestFastCached_eq g hExt hRate hSlope heD hrD hsD hfD hV hW hT hTle hC).1
  | succ k ih =>
    unfold TrigFast.marketRunFastAux run
    obtain ⟨hlfEq, hC1⟩ := marketTestFastCached_eq g hExt hRate hSlope heD hrD hsD hfD hV hW hT hTle hC
    dsimp only
    rw [hlfEq]
    by_cases hlf : test g (toRat feeQ) (toBounds V) (toBounds W) (toBounds T) = true
    · simp [hlf]
    · simp only [hlf, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      have h3d : 0 < (⟨3, 1⟩ : Lower.NativeKernel.Q).den := by decide
      have h3r : toRat ⟨3, 1⟩ = 3 := by norm_num [toRat]
      have hdV : 0 < (Q.subRaw V.hi V.lo).den := subRaw_den_pos hV.2 hV.1
      have hdW : 0 < (Q.subRaw W.hi W.lo).den := subRaw_den_pos hW.2 hW.1
      have hdT : 0 < (Q.subRaw T.hi T.lo).den := subRaw_den_pos hT.2 hT.1
      have hrV : toRat (Q.subRaw V.hi V.lo) = (toBounds V).hi - (toBounds V).lo := toRat_subRaw hV.2 hV.1
      have hrW : toRat (Q.subRaw W.hi W.lo) = (toBounds W).hi - (toBounds W).lo := toRat_subRaw hW.2 hW.1
      have hrT : toRat (Q.subRaw T.hi T.lo) = (toBounds T).hi - (toBounds T).lo := toRat_subRaw hT.2 hT.1
      have hc1 : Q.le (Q.max (Q.subRaw V.hi V.lo) (Q.subRaw W.hi W.lo)) (Q.mulRaw ⟨3, 1⟩ (Q.subRaw T.hi T.lo)) = true ↔
          3 * ((toBounds T).hi - (toBounds T).lo) ≥ max ((toBounds V).hi - (toBounds V).lo) ((toBounds W).hi - (toBounds W).lo) := by
        rw [q_le_iff (max_den_pos hdV hdW) (mulRaw_den_pos h3d hdT),
            toRat_max hdV hdW, toRat_mulRaw h3d hdT, h3r, hrV, hrW, hrT]
      have hc2 : Q.le (Q.subRaw W.hi W.lo) (Q.subRaw V.hi V.lo) = true ↔
          (toBounds V).hi - (toBounds V).lo ≥ (toBounds W).hi - (toBounds W).lo := by
        rw [q_le_iff hdW hdV, hrW, hrV]
      by_cases h1 : Q.le (Q.max (Q.subRaw V.hi V.lo) (Q.subRaw W.hi W.lo)) (Q.mulRaw ⟨3, 1⟩ (Q.subRaw T.hi T.lo)) = true
      · rw [ite_eq_left h1, ite_eq_left (hc1.mp h1)]
        have hLle : toRat T.leftHalf.lo ≤ toRat T.leftHalf.hi := by
          change toRat T.lo ≤ toRat (Q.mid T.lo T.hi); rw [toRat_mid hT.1 hT.2]; linarith
        have hRle : toRat T.rightHalf.lo ≤ toRat T.rightHalf.hi := by
          change toRat (Q.mid T.lo T.hi) ≤ toRat T.hi; rw [toRat_mid hT.1 hT.2]; linarith
        have hL := ih hV hW (leftHalf_valid hT) hLle hC1
        have hR := ih hV hW (rightHalf_valid hT) hRle hC1
        dsimp only [Lower.NativeKernel.Bounds.leftHalf, Lower.NativeKernel.Bounds.rightHalf] at hL hR
        rw [hL, hR, ← Lower.NativeKernel.Bounds.leftHalf, ← Lower.NativeKernel.Bounds.rightHalf,
            toBounds_leftHalf hT, toBounds_rightHalf hT]
      · rw [ite_eq_right h1, ite_eq_right (mt hc1.mpr h1)]
        by_cases h2 : Q.le (Q.subRaw W.hi W.lo) (Q.subRaw V.hi V.lo) = true
        · rw [ite_eq_left h2, ite_eq_left (hc2.mp h2)]
          have hL := ih (leftHalf_valid hV) hW hT hTle (mkVWCached_ok hsD (leftHalf_valid hV) hW)
          have hR := ih (rightHalf_valid hV) hW hT hTle (mkVWCached_ok hsD (rightHalf_valid hV) hW)
          dsimp only [Lower.NativeKernel.Bounds.leftHalf, Lower.NativeKernel.Bounds.rightHalf] at hL hR
          rw [hL, hR, ← Lower.NativeKernel.Bounds.leftHalf, ← Lower.NativeKernel.Bounds.rightHalf,
              toBounds_leftHalf hV, toBounds_rightHalf hV]
        · rw [ite_eq_right h2, ite_eq_right (mt hc2.mpr h2)]
          have hL := ih hV (leftHalf_valid hW) hT hTle (mkVWCached_ok hsD hV (leftHalf_valid hW))
          have hR := ih hV (rightHalf_valid hW) hT hTle (mkVWCached_ok hsD hV (rightHalf_valid hW))
          dsimp only [Lower.NativeKernel.Bounds.leftHalf, Lower.NativeKernel.Bounds.rightHalf] at hL hR
          rw [hL, hR, ← Lower.NativeKernel.Bounds.leftHalf, ← Lower.NativeKernel.Bounds.rightHalf,
              toBounds_leftHalf hW, toBounds_rightHalf hW]

private theorem marketRunFastNative_eq (g : Bool)
    {extQ rateQ slopeQ feeQ : Lower.NativeKernel.Q}
    (hExt : toRat extQ = extra g)
    (hRate : toRat rateQ = DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g)
    (hSlope : toRat slopeQ = slope g)
    (heD : 0 < extQ.den) (hrD : 0 < rateQ.den) (hsD : 0 < slopeQ.den) (hfD : 0 < feeQ.den)
    (k : ℕ) {V W T : Lower.NativeKernel.Bounds}
    (hV : ValidB V) (hW : ValidB W) (hT : ValidB T)
    (hTle : toRat T.lo ≤ toRat T.hi) :
    TrigFast.marketRunFast g extQ rateQ slopeQ feeQ V W T k =
      run g (toRat feeQ) (toBounds V) (toBounds W) (toBounds T) k :=
  marketRunFastAux_eq g hExt hRate hSlope heD hrD hsD hfD k hV hW hT hTle (mkVWCached_ok hsD hV hW)

end TrigFastMarket

@[no_expose] def runNative (g : Bool) (fee : ℚ) (V W T : Bounds) (k : ℕ) : Bool :=
  if T.lo ≤ T.hi then
    Lower.NativeKernel.TrigFast.marketRunFast g
      (Lower.Classification.NativeBridge.ofRat (extra g))
      (Lower.Classification.NativeBridge.ofRat (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g))
      (Lower.Classification.NativeBridge.ofRat (slope g))
      (Lower.Classification.NativeBridge.ofRat fee)
      (Lower.Classification.NativeIntervalBridge.ofBounds V)
      (Lower.Classification.NativeIntervalBridge.ofBounds W)
      (Lower.Classification.NativeIntervalBridge.ofBounds T) k
  else run g fee V W T k

@[csimp] theorem run_eq_native : run = runNative := by
  funext g fee V W T k
  unfold runNative
  by_cases hT : T.lo ≤ T.hi
  · rw [ite_eq_left hT]
    have h := marketRunFastNative_eq g
      (Lower.Classification.NativeBridge.toRat_ofRat (extra g))
      (Lower.Classification.NativeBridge.toRat_ofRat (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g))
      (Lower.Classification.NativeBridge.toRat_ofRat (slope g))
      (Lower.Classification.NativeBridge.ofRat_den_pos (extra g))
      (Lower.Classification.NativeBridge.ofRat_den_pos (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g))
      (Lower.Classification.NativeBridge.ofRat_den_pos (slope g))
      (Lower.Classification.NativeBridge.ofRat_den_pos fee)
      k
      (Lower.Classification.NativeIntervalBridge.ofBounds_valid V)
      (Lower.Classification.NativeIntervalBridge.ofBounds_valid W)
      (Lower.Classification.NativeIntervalBridge.ofBounds_valid T)
      (by simpa [Lower.Classification.NativeIntervalBridge.ofBounds, Lower.Classification.NativeBridge.toRat_ofRat] using hT)
    simpa only [Lower.Classification.NativeBridge.toRat_ofRat,
      Lower.Classification.NativeIntervalBridge.toBounds_ofBounds] using h.symm
  · rw [ite_eq_right hT]

@[no_expose] def testNative (g : Bool) (fee : ℚ) (V W T : Bounds) : Bool :=
  runNative g fee V W T 0

@[csimp] theorem test_eq_native : test = testNative := by
  funext g fee V W T
  unfold testNative
  rw [← run_eq_native]
  rfl

end Market
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery
