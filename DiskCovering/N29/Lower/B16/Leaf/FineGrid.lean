module

public import DiskCovering.N29.Lower.B16.Leaf.MarketCheck
public import DiskCovering.N29.Lower.B16.Leaf.FineData
meta import DiskCovering.N29.Lower.B16.Leaf.MarketCheck
meta import DiskCovering.N29.Lower.B16.Leaf.FineData
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Classification.NativeIntervalBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Fine
open Exact.Interval B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.Classification.AnnularPrice B17.Classification.SeventeenEleven.Domain Geometry.Circle.HarmonicCapTree
abbrev Bin:=Fin 256
def node (k : ℕ) : ℚ := B18.Classification.Eighteen.Chord.q-1+(k:ℚ)^2/256^2
def box (i:Bin) : Bounds := ⟨node i.val,node (i.val+1)⟩
def ordinate (k j:ℕ) : ℚ := ((ordinates[257*k+j]?.getD 0:ℤ):ℚ)/100000000
def incline (k:ℕ) (i:Bin) : ℚ := (ordinate k (i.val+1)-ordinate k i.val)/(node (i.val+1)-node i.val)
def enclosure (k:ℕ) (i:Bin) (V:Bounds) : Bounds :=
  addBounds (pointBounds (ordinate k i.val)) (scaleBounds (subBounds V (pointBounds (node i.val))) (incline k i))
def minimum : ℚ := (rawMinimum:ℚ)/100000000
def jumpFee (i j:Bin) (V W:Bounds) := minimum-(enclosure 7 i V).lo-(enclosure 7 j W).lo
def difference (i j:Bin) (V W:Bounds) (k:ℕ) :=
  max ((enclosure (k+1) i V).hi-(enclosure k j W).lo) ((enclosure (k+1) j W).hi-(enclosure k i V).lo)
def ordinaryFee (i j:Bin) (V W:Bounds) := (List.range 7).foldl (fun f k=>max f (difference i j V W k)) (-200)
def test (jump:Bool) (i j:Bin) (V W T:Bounds) :=
  if jump then DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.test false (jumpFee i j V W) V W T
  else DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.leaf 0 (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.rule false (ordinaryFee i j V W)) V W T
def vwScale (i j : Bin) : ℤ := if i.val < 8 ∨ j.val < 8 then 4 else 1
def run (jump:Bool) (i j:Bin) (V W T:Bounds) : ℕ→Bool
  | 0 => test jump i j V W T
  | k+1 => test jump i j V W T || (
      if (vwScale i j : ℚ) * max (V.hi-V.lo) (W.hi-W.lo) ≤ (T.hi-T.lo) then
        run jump i j V W (leftHalf T) k && run jump i j V W (rightHalf T) k
      else if V.hi-V.lo≥W.hi-W.lo then
        run jump i j (leftHalf V) W T k && run jump i j (rightHalf V) W T k
      else run jump i j V (leftHalf W) T k && run jump i j V (rightHalf W) T k)

section TrigFastFine

open Lower.NativeKernel
open Lower.Classification.NativeBridge
open Lower.Classification.NativeIntervalBridge

@[no_expose] def fineBin (i : Bin) : TrigFast.FineBin :=
  { node := ofRat (node i.val)
    ord := Array.ofFn fun k : Fin 8 => ofRat (ordinate k.val i.val)
    inc := Array.ofFn fun k : Fin 8 => ofRat (incline k.val i) }

@[no_expose] def fineBins : Array TrigFast.FineBin := Array.ofFn fineBin

private theorem fineBins_getD (i : Bin) :
    fineBins.getD i.val ⟨Q.zero, #[], #[]⟩ = fineBin i := by
  have hi : i.val < fineBins.size := by simp [fineBins]
  simp only [Array.getD_eq_getD_getElem?, hi, getElem?_pos, Option.getD_some]
  simp only [fineBins, Array.getElem_ofFn, Fin.eta]

private theorem fineBin_node_pos (i : Bin) : 0 < (fineBin i).node.den :=
  ofRat_den_pos _

private theorem fineBin_node_rat (i : Bin) : toRat (fineBin i).node = node i.val :=
  toRat_ofRat _

private theorem fineBin_ord_spec (i : Bin) (k : ℕ) (hk : k < 8) :
    0 < ((fineBin i).ord.getD k Q.zero).den ∧
    toRat ((fineBin i).ord.getD k Q.zero) = ordinate k i.val := by
  have hs : k < (fineBin i).ord.size := by simp [fineBin, hk]
  simp only [Array.getD_eq_getD_getElem?, hs, getElem?_pos, Option.getD_some]
  simp only [fineBin, Array.getElem_ofFn]
  exact ⟨ofRat_den_pos _, toRat_ofRat _⟩

private theorem fineBin_inc_spec (i : Bin) (k : ℕ) (hk : k < 8) :
    0 < ((fineBin i).inc.getD k Q.zero).den ∧
    toRat ((fineBin i).inc.getD k Q.zero) = incline k i := by
  have hs : k < (fineBin i).inc.size := by simp [fineBin, hk]
  simp only [Array.getD_eq_getD_getElem?, hs, getElem?_pos, Option.getD_some]
  simp only [fineBin, Array.getElem_ofFn]
  exact ⟨ofRat_den_pos _, toRat_ofRat _⟩

private theorem fineScaleBounds_spec {b : Lower.NativeKernel.Bounds} {c : Q}
    (hb : ValidB b) (hc : 0 < c.den) :
    ValidB (TrigFast.fineScaleBounds b c) ∧
    toBounds (TrigFast.fineScaleBounds b c) = scaleBounds (toBounds b) (toRat c) := by
  have hp1 : 0 < (Q.mulRaw b.lo c).den := mulRaw_den_pos hb.1 hc
  have hp2 : 0 < (Q.mulRaw b.hi c).den := mulRaw_den_pos hb.2 hc
  refine ⟨⟨min_den_pos hp1 hp2, max_den_pos hp1 hp2⟩, ?_⟩
  unfold TrigFast.fineScaleBounds
  simp only [toBounds, toRat_min hp1 hp2, toRat_max hp1 hp2, toRat_mulRaw hb.1 hc, toRat_mulRaw hb.2 hc,
    scaleBounds, mulBounds, pointBounds, min_self, max_self]

private theorem fineEnclosure_spec (i : Bin) (k : ℕ) (hk : k < 8)
    {V : Lower.NativeKernel.Bounds} (hV : ValidB V) :
    ValidB (TrigFast.fineEnclosure (fineBin i) k V) ∧
    toBounds (TrigFast.fineEnclosure (fineBin i) k V) = enclosure k i (toBounds V) := by
  have hnD := fineBin_node_pos i
  have hnR := fineBin_node_rat i
  have ho := fineBin_ord_spec i k hk
  have hm := fineBin_inc_spec i k hk
  have hvsD : ValidB ⟨Q.sub V.lo (fineBin i).node, Q.sub V.hi (fineBin i).node⟩ :=
    ⟨sub_den_pos _ _, sub_den_pos _ _⟩
  have hvsR : toBounds ⟨Q.sub V.lo (fineBin i).node, Q.sub V.hi (fineBin i).node⟩ =
      subBounds (toBounds V) (pointBounds (node i.val)) := by
    simp only [toBounds, toRat_sub hV.1 hnD, toRat_sub hV.2 hnD, hnR,
      subBounds, addBounds, negBounds, pointBounds, sub_eq_add_neg]
  dsimp only [toBounds] at hvsR
  have hsc := fineScaleBounds_spec hvsD hm.1
  refine ⟨⟨addRaw_den_pos ho.1 hsc.1.1, addRaw_den_pos ho.1 hsc.1.2⟩, ?_⟩
  unfold TrigFast.fineEnclosure enclosure
  have hlo : toRat (TrigFast.fineScaleBounds ⟨Q.sub V.lo (fineBin i).node, Q.sub V.hi (fineBin i).node⟩ ((fineBin i).inc.getD k Q.zero)).lo =
      (scaleBounds (subBounds (toBounds V) (pointBounds (node i.val))) (incline k i)).lo := by
    have := congrArg Exact.Interval.Bounds.lo hsc.2
    simpa only [toBounds, hvsR, hm.2] using this
  have hhi : toRat (TrigFast.fineScaleBounds ⟨Q.sub V.lo (fineBin i).node, Q.sub V.hi (fineBin i).node⟩ ((fineBin i).inc.getD k Q.zero)).hi =
      (scaleBounds (subBounds (toBounds V) (pointBounds (node i.val))) (incline k i)).hi := by
    have := congrArg Exact.Interval.Bounds.hi hsc.2
    simpa only [toBounds, hvsR, hm.2] using this
  simp only [toBounds, toRat_addRaw ho.1 hsc.1.1, toRat_addRaw ho.1 hsc.1.2, ho.2,
    addBounds, pointBounds, hlo, hhi]

private def FineEncOk (i : Bin) (V : Lower.NativeKernel.Bounds) (e : TrigFast.FineEnc) : Prop :=
  (ValidB e.b0 ∧ toBounds e.b0 = enclosure 0 i (toBounds V)) ∧
  (ValidB e.b1 ∧ toBounds e.b1 = enclosure 1 i (toBounds V)) ∧
  (ValidB e.b2 ∧ toBounds e.b2 = enclosure 2 i (toBounds V)) ∧
  (ValidB e.b3 ∧ toBounds e.b3 = enclosure 3 i (toBounds V)) ∧
  (ValidB e.b4 ∧ toBounds e.b4 = enclosure 4 i (toBounds V)) ∧
  (ValidB e.b5 ∧ toBounds e.b5 = enclosure 5 i (toBounds V)) ∧
  (ValidB e.b6 ∧ toBounds e.b6 = enclosure 6 i (toBounds V)) ∧
  (ValidB e.b7 ∧ toBounds e.b7 = enclosure 7 i (toBounds V))

private theorem mkFineEnc_ok (i : Bin) {V : Lower.NativeKernel.Bounds} (hV : ValidB V) :
    FineEncOk i V (TrigFast.mkFineEnc (fineBin i) V) := by
  have e0 := fineEnclosure_spec i 0 (by decide) hV
  have e1 := fineEnclosure_spec i 1 (by decide) hV
  have e2 := fineEnclosure_spec i 2 (by decide) hV
  have e3 := fineEnclosure_spec i 3 (by decide) hV
  have e4 := fineEnclosure_spec i 4 (by decide) hV
  have e5 := fineEnclosure_spec i 5 (by decide) hV
  have e6 := fineEnclosure_spec i 6 (by decide) hV
  have e7 := fineEnclosure_spec i 7 (by decide) hV
  unfold FineEncOk TrigFast.mkFineEnc
  exact ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩

private theorem fineJumpFeeEnc_spec {minQ : Q} (hMinD : 0 < minQ.den) (hMinR : toRat minQ = minimum)
    {i j : Bin} {V W : Lower.NativeKernel.Bounds} {eI eJ : TrigFast.FineEnc}
    (heI : FineEncOk i V eI) (heJ : FineEncOk j W eJ) :
    0 < (TrigFast.fineJumpFeeEnc minQ eI eJ).den ∧
    toRat (TrigFast.fineJumpFeeEnc minQ eI eJ) = jumpFee i j (toBounds V) (toBounds W) := by
  have h1D : 0 < (Q.subRaw minQ eI.b7.lo).den := subRaw_den_pos hMinD heI.2.2.2.2.2.2.2.1.1
  refine ⟨subRaw_den_pos h1D heJ.2.2.2.2.2.2.2.1.1, ?_⟩
  unfold TrigFast.fineJumpFeeEnc jumpFee
  have hIlo : toRat eI.b7.lo = (enclosure 7 i (toBounds V)).lo :=
    congrArg Exact.Interval.Bounds.lo heI.2.2.2.2.2.2.2.2
  have hJlo : toRat eJ.b7.lo = (enclosure 7 j (toBounds W)).lo :=
    congrArg Exact.Interval.Bounds.lo heJ.2.2.2.2.2.2.2.2
  rw [toRat_subRaw h1D heJ.2.2.2.2.2.2.2.1.1, toRat_subRaw hMinD heI.2.2.2.2.2.2.2.1.1, hMinR, hIlo, hJlo]

private theorem fineDiffPair_spec {aLo aHi bLo bHi : Lower.NativeKernel.Bounds}
    {i j : Bin} {V W : Exact.Interval.Bounds} {k : ℕ}
    (ha0 : ValidB aLo ∧ toBounds aLo = enclosure k i V)
    (ha1 : ValidB aHi ∧ toBounds aHi = enclosure (k + 1) i V)
    (hb0 : ValidB bLo ∧ toBounds bLo = enclosure k j W)
    (hb1 : ValidB bHi ∧ toBounds bHi = enclosure (k + 1) j W) :
    0 < (TrigFast.fineDiffPair aLo aHi bLo bHi).den ∧
    toRat (TrigFast.fineDiffPair aLo aHi bLo bHi) = difference i j V W k := by
  have haD : 0 < (Q.subRaw aHi.hi bLo.lo).den := subRaw_den_pos ha1.1.2 hb0.1.1
  have hbD : 0 < (Q.subRaw bHi.hi aLo.lo).den := subRaw_den_pos hb1.1.2 ha0.1.1
  refine ⟨max_den_pos haD hbD, ?_⟩
  unfold TrigFast.fineDiffPair difference
  have ha1h : toRat aHi.hi = (enclosure (k + 1) i V).hi := congrArg Exact.Interval.Bounds.hi ha1.2
  have hb0l : toRat bLo.lo = (enclosure k j W).lo := congrArg Exact.Interval.Bounds.lo hb0.2
  have hb1h : toRat bHi.hi = (enclosure (k + 1) j W).hi := congrArg Exact.Interval.Bounds.hi hb1.2
  have ha0l : toRat aLo.lo = (enclosure k i V).lo := congrArg Exact.Interval.Bounds.lo ha0.2
  rw [toRat_max haD hbD, toRat_subRaw ha1.1.2 hb0.1.1, toRat_subRaw hb1.1.2 ha0.1.1,
      ha1h, hb0l, hb1h, ha0l]

private theorem fineOrdinaryFeeEnc_spec {i j : Bin} {V W : Lower.NativeKernel.Bounds}
    {eI eJ : TrigFast.FineEnc} (heI : FineEncOk i V eI) (heJ : FineEncOk j W eJ) :
    0 < (TrigFast.fineOrdinaryFeeEnc eI eJ).den ∧
    toRat (TrigFast.fineOrdinaryFeeEnc eI eJ) = ordinaryFee i j (toBounds V) (toBounds W) := by
  have hinitD : 0 < (⟨-200, 1⟩ : Q).den := by decide
  have hinitR : toRat ⟨-200, 1⟩ = -200 := by norm_num [toRat]
  have d0 := fineDiffPair_spec heI.1 heI.2.1 heJ.1 heJ.2.1
  have d1 := fineDiffPair_spec heI.2.1 heI.2.2.1 heJ.2.1 heJ.2.2.1
  have d2 := fineDiffPair_spec heI.2.2.1 heI.2.2.2.1 heJ.2.2.1 heJ.2.2.2.1
  have d3 := fineDiffPair_spec heI.2.2.2.1 heI.2.2.2.2.1 heJ.2.2.2.1 heJ.2.2.2.2.1
  have d4 := fineDiffPair_spec heI.2.2.2.2.1 heI.2.2.2.2.2.1 heJ.2.2.2.2.1 heJ.2.2.2.2.2.1
  have d5 := fineDiffPair_spec heI.2.2.2.2.2.1 heI.2.2.2.2.2.2.1 heJ.2.2.2.2.2.1 heJ.2.2.2.2.2.2.1
  have d6 := fineDiffPair_spec heI.2.2.2.2.2.2.1 heI.2.2.2.2.2.2.2 heJ.2.2.2.2.2.2.1 heJ.2.2.2.2.2.2.2
  have m0 := max_den_pos hinitD d0.1
  have m1 := max_den_pos m0 d1.1
  have m2 := max_den_pos m1 d2.1
  have m3 := max_den_pos m2 d3.1
  have m4 := max_den_pos m3 d4.1
  have m5 := max_den_pos m4 d5.1
  refine ⟨max_den_pos m5 d6.1, ?_⟩
  unfold TrigFast.fineOrdinaryFeeEnc ordinaryFee
  have hr7 : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
  rw [hr7]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [toRat_max m5 d6.1, toRat_max m4 d5.1, toRat_max m3 d4.1, toRat_max m2 d3.1,
      toRat_max m1 d2.1, toRat_max m0 d1.1, toRat_max hinitD d0.1,
      hinitR, d0.2, d1.2, d2.2, d3.2, d4.2, d5.2, d6.2]

private theorem fineFeeEnc_spec (jump : Bool) {minQ : Q} (hMinD : 0 < minQ.den) (hMinR : toRat minQ = minimum)
    {i j : Bin} {V W : Lower.NativeKernel.Bounds} {eI eJ : TrigFast.FineEnc}
    (heI : FineEncOk i V eI) (heJ : FineEncOk j W eJ) :
    0 < (TrigFast.fineFeeEnc jump minQ eI eJ).den ∧
    toRat (TrigFast.fineFeeEnc jump minQ eI eJ) =
      if jump then jumpFee i j (toBounds V) (toBounds W) else ordinaryFee i j (toBounds V) (toBounds W) := by
  unfold TrigFast.fineFeeEnc
  cases jump
  · simp only [Bool.false_eq_true, ite_false]; exact fineOrdinaryFeeEnc_spec heI heJ
  · simp only [ite_true]; exact fineJumpFeeEnc_spec hMinD hMinR heI heJ

private theorem fineRunFastAux_eq (jump : Bool)
    {minQ extQ rateQ slopeQ : Lower.NativeKernel.Q}
    (hMinR : toRat minQ = minimum)
    (hExt : toRat extQ = DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.extra false)
    (hRate : toRat rateQ = DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate false)
    (hSlope : toRat slopeQ = slope false)
    (hMinD : 0 < minQ.den) (heD : 0 < extQ.den) (hrD : 0 < rateQ.den) (hsD : 0 < slopeQ.den)
    (i j : Bin) (k : ℕ) {eI eJ : TrigFast.FineEnc} {feeQ : Lower.NativeKernel.Q}
    {V W T : Lower.NativeKernel.Bounds} {C : Interval.VWCached}
    (heI : FineEncOk i V eI) (heJ : FineEncOk j W eJ)
    (hfD : 0 < feeQ.den)
    (hfR : toRat feeQ = if jump then jumpFee i j (toBounds V) (toBounds W) else ordinaryFee i j (toBounds V) (toBounds W))
    (hV : ValidB V) (hW : ValidB W) (hT : ValidB T)
    (hTle : toRat T.lo ≤ toRat T.hi) (hC : VWCachedOk slopeQ V W C) :
    TrigFast.fineRunFastAuxScaled (vwScale i j) jump minQ extQ rateQ slopeQ (fineBin i) (fineBin j) eI eJ feeQ V W T C k =
      run jump i j (toBounds V) (toBounds W) (toBounds T) k := by
  induction k generalizing eI eJ feeQ V W T C with
  | zero =>
    unfold TrigFast.fineRunFastAuxScaled run test
    cases jump
    · simp only [Bool.false_eq_true, ite_false] at hfR ⊢
      have h0d : 0 < Q.zero.den := by decide
      have hleaf := (DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.matrixLeafFastCached_eq h0d hrD hsD hfD hV hW hT hTle hC).1
      simpa only [toRat_zero, hRate, hSlope, hfR, DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.rule] using hleaf
    · simp only [ite_true] at hfR ⊢
      have hmt := (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.marketTestFastCached_eq false hExt hRate hSlope heD hrD hsD hfD hV hW hT hTle hC).1
      simpa only [hfR] using hmt
  | succ k ih =>
    unfold TrigFast.fineRunFastAuxScaled run
    have hstep :
        (let res :=
          if jump then TrigFast.marketTestFastCached false extQ rateQ feeQ V W T C
          else TrigFast.matrixLeafFastCached Q.zero rateQ feeQ V W T C
         res.1 = test jump i j (toBounds V) (toBounds W) (toBounds T) ∧ VWCachedOk slopeQ V W res.2) := by
      unfold test
      cases jump
      · simp only [Bool.false_eq_true, ite_false] at hfR ⊢
        have h0d : 0 < Q.zero.den := by decide
        have hleaf := DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.matrixLeafFastCached_eq h0d hrD hsD hfD hV hW hT hTle hC
        simpa only [toRat_zero, hRate, hSlope, hfR, DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.rule] using hleaf
      · simp only [ite_true] at hfR ⊢
        have hmt := DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.marketTestFastCached_eq false hExt hRate hSlope heD hrD hsD hfD hV hW hT hTle hC
        simpa only [hfR] using hmt
    obtain ⟨hlfEq, hC1⟩ := hstep
    dsimp only
    rw [hlfEq]
    by_cases hlf : test jump i j (toBounds V) (toBounds W) (toBounds T) = true
    · simp [hlf]
    · simp only [hlf, Bool.false_eq_true, ite_false, Bool.false_or]
      have hmd : 0 < (⟨vwScale i j, 1⟩ : Lower.NativeKernel.Q).den := Nat.zero_lt_one
      have hmr : toRat ⟨vwScale i j, 1⟩ = (vwScale i j : ℚ) := by simp [toRat]
      have hdV : 0 < (Q.subRaw V.hi V.lo).den := subRaw_den_pos hV.2 hV.1
      have hdW : 0 < (Q.subRaw W.hi W.lo).den := subRaw_den_pos hW.2 hW.1
      have hdT : 0 < (Q.subRaw T.hi T.lo).den := subRaw_den_pos hT.2 hT.1
      have hrV : toRat (Q.subRaw V.hi V.lo) = (toBounds V).hi - (toBounds V).lo := toRat_subRaw hV.2 hV.1
      have hrW : toRat (Q.subRaw W.hi W.lo) = (toBounds W).hi - (toBounds W).lo := toRat_subRaw hW.2 hW.1
      have hrT : toRat (Q.subRaw T.hi T.lo) = (toBounds T).hi - (toBounds T).lo := toRat_subRaw hT.2 hT.1
      have hc1 : Q.le (Q.mulRaw ⟨vwScale i j, 1⟩ (Q.max (Q.subRaw V.hi V.lo) (Q.subRaw W.hi W.lo))) (Q.subRaw T.hi T.lo) = true ↔
          (vwScale i j : ℚ) * max ((toBounds V).hi - (toBounds V).lo) ((toBounds W).hi - (toBounds W).lo) ≤ ((toBounds T).hi - (toBounds T).lo) := by
        rw [q_le_iff (mulRaw_den_pos hmd (max_den_pos hdV hdW)) hdT,
            toRat_mulRaw hmd (max_den_pos hdV hdW), toRat_max hdV hdW, hmr, hrV, hrW, hrT]
      have hc2 : Q.le (Q.subRaw W.hi W.lo) (Q.subRaw V.hi V.lo) = true ↔
          (toBounds V).hi - (toBounds V).lo ≥ (toBounds W).hi - (toBounds W).lo := by
        rw [q_le_iff hdW hdV, hrW, hrV]
      by_cases h1 : Q.le (Q.mulRaw ⟨vwScale i j, 1⟩ (Q.max (Q.subRaw V.hi V.lo) (Q.subRaw W.hi W.lo))) (Q.subRaw T.hi T.lo) = true
      · rw [ite_eq_left h1, ite_eq_left (hc1.mp h1)]
        have hLle : toRat T.leftHalf.lo ≤ toRat T.leftHalf.hi := by
          change toRat T.lo ≤ toRat (Q.mid T.lo T.hi); rw [toRat_mid hT.1 hT.2]; linarith
        have hRle : toRat T.rightHalf.lo ≤ toRat T.rightHalf.hi := by
          change toRat (Q.mid T.lo T.hi) ≤ toRat T.hi; rw [toRat_mid hT.1 hT.2]; linarith
        have hL := ih heI heJ hfD hfR hV hW (leftHalf_valid hT) hLle hC1
        have hR := ih heI heJ hfD hfR hV hW (rightHalf_valid hT) hRle hC1
        dsimp only [Lower.NativeKernel.Bounds.leftHalf, Lower.NativeKernel.Bounds.rightHalf] at hL hR
        rw [hL, hR, ← Lower.NativeKernel.Bounds.leftHalf, ← Lower.NativeKernel.Bounds.rightHalf,
            toBounds_leftHalf hT, toBounds_rightHalf hT]
      · rw [ite_eq_right h1, ite_eq_right (mt hc1.mpr h1)]
        by_cases h2 : Q.le (Q.subRaw W.hi W.lo) (Q.subRaw V.hi V.lo) = true
        · rw [ite_eq_left h2, ite_eq_left (hc2.mp h2)]
          have heIl := mkFineEnc_ok i (leftHalf_valid hV)
          have heIr := mkFineEnc_ok i (rightHalf_valid hV)
          have hfL := fineFeeEnc_spec jump hMinD hMinR heIl heJ
          have hfR' := fineFeeEnc_spec jump hMinD hMinR heIr heJ
          have hL := ih heIl heJ hfL.1 hfL.2 (leftHalf_valid hV) hW hT hTle (mkVWCached_ok hsD (leftHalf_valid hV) hW)
          have hR := ih heIr heJ hfR'.1 hfR'.2 (rightHalf_valid hV) hW hT hTle (mkVWCached_ok hsD (rightHalf_valid hV) hW)
          dsimp only [Lower.NativeKernel.Bounds.leftHalf, Lower.NativeKernel.Bounds.rightHalf] at hL hR
          rw [hL, hR, ← Lower.NativeKernel.Bounds.leftHalf, ← Lower.NativeKernel.Bounds.rightHalf,
              toBounds_leftHalf hV, toBounds_rightHalf hV]
        · rw [ite_eq_right h2, ite_eq_right (mt hc2.mpr h2)]
          have heJl := mkFineEnc_ok j (leftHalf_valid hW)
          have heJr := mkFineEnc_ok j (rightHalf_valid hW)
          have hfL := fineFeeEnc_spec jump hMinD hMinR heI heJl
          have hfR' := fineFeeEnc_spec jump hMinD hMinR heI heJr
          have hL := ih heI heJl hfL.1 hfL.2 hV (leftHalf_valid hW) hT hTle (mkVWCached_ok hsD hV (leftHalf_valid hW))
          have hR := ih heI heJr hfR'.1 hfR'.2 hV (rightHalf_valid hW) hT hTle (mkVWCached_ok hsD hV (rightHalf_valid hW))
          dsimp only [Lower.NativeKernel.Bounds.leftHalf, Lower.NativeKernel.Bounds.rightHalf] at hL hR
          rw [hL, hR, ← Lower.NativeKernel.Bounds.leftHalf, ← Lower.NativeKernel.Bounds.rightHalf,
              toBounds_leftHalf hW, toBounds_rightHalf hW]

end TrigFastFine

@[no_expose] def runNative (jump : Bool) (i j : Bin) (V W T : Bounds) (k : ℕ) : Bool :=
  if T.lo ≤ T.hi then
    let minQ := Lower.Classification.NativeBridge.ofRat minimum
    let extQ := Lower.Classification.NativeBridge.ofRat (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.extra false)
    let rateQ := Lower.Classification.NativeBridge.ofRat (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate false)
    let slopeQ := Lower.Classification.NativeBridge.ofRat (slope false)
    let bi := fineBins.getD i.val ⟨Lower.NativeKernel.Q.zero, #[], #[]⟩
    let bj := fineBins.getD j.val ⟨Lower.NativeKernel.Q.zero, #[], #[]⟩
    let Vq := Lower.Classification.NativeIntervalBridge.ofBounds V
    let Wq := Lower.Classification.NativeIntervalBridge.ofBounds W
    let Tq := Lower.Classification.NativeIntervalBridge.ofBounds T
    Lower.NativeKernel.TrigFast.fineRunFastScaled (vwScale i j) jump minQ extQ rateQ slopeQ bi bj Vq Wq Tq k
  else run jump i j V W T k

@[csimp] theorem run_eq_native : run = runNative := by
  funext jump i j V W T k
  open Lower.Classification.NativeBridge Lower.Classification.NativeIntervalBridge in
  unfold runNative
  by_cases hT : T.lo ≤ T.hi
  · rw [ite_eq_left hT]
    simp only [fineBins_getD, Lower.NativeKernel.TrigFast.fineRunFastScaled]
    have heI := mkFineEnc_ok i (ofBounds_valid V)
    have heJ := mkFineEnc_ok j (ofBounds_valid W)
    have hfee := fineFeeEnc_spec jump (ofRat_den_pos minimum) (toRat_ofRat minimum) heI heJ
    have h := fineRunFastAux_eq jump
      (toRat_ofRat minimum)
      (toRat_ofRat (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.extra false))
      (toRat_ofRat (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate false))
      (toRat_ofRat (slope false))
      (ofRat_den_pos minimum)
      (ofRat_den_pos (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.extra false))
      (ofRat_den_pos (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate false))
      (ofRat_den_pos (slope false))
      i j k heI heJ hfee.1 hfee.2
      (ofBounds_valid V) (ofBounds_valid W) (ofBounds_valid T)
      (by simpa [ofBounds, toRat_ofRat] using hT)
      (mkVWCached_ok (ofRat_den_pos (slope false)) (ofBounds_valid V) (ofBounds_valid W))
    simpa only [toBounds_ofBounds] using h.symm
  · rw [ite_eq_right hT]
def check (jump:Bool) (i j:Bin) := run jump i j (box i) (box j) ⟨0,if jump then 3/2 else 1⟩ 54
theorem zeroth : ∀ i:Bin,ordinate 0 i.val=0 ∧ ordinate 0 (i.val+1)=0 := by native_decide
theorem arithmetic : 12*(13/10:ℚ)+10*DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.unit false<minimum+2*(slope false+DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate false)*(3141592/1000000) := by
  norm_num [minimum,rawMinimum,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.unit,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate,slope]

noncomputable section
def line (k:ℕ) (i:Bin) (x:ℝ) := (ordinate k i.val:ℝ)+(x-(node i.val:ℝ))*(incline k i:ℝ)
theorem contains {V:Bounds} {x:ℝ} (sv:Contains V x) (k:ℕ) (i:Bin) : Contains (enclosure k i V) (line k i x) := by
  apply addBounds_contains (show Contains (pointBounds (ordinate k i.val)) (ordinate k i.val:ℝ) from ⟨le_rfl,le_rfl⟩)
  exact scaleBounds_contains (subBounds_contains sv (show Contains (pointBounds (node i.val)) (node i.val:ℝ) from ⟨le_rfl,le_rfl⟩)) (incline k i)
theorem zero (i:Bin) (x:ℝ) : line 0 i x=0 := by simp [line,incline,(zeroth i).1,(zeroth i).2]
theorem jump_bound {V W:Bounds} {v w:ℝ} (sv:Contains V v) (sw:Contains W w) (i j:Bin) :
    (minimum:ℝ)-line 7 i v-line 7 j w≤(jumpFee i j V W:ℝ) := by
  have a:=(contains sv 7 i).1;have b:=(contains sw 7 j).1;dsimp [jumpFee];push_cast;linarith only [a,b]
theorem edge_bounds {V W:Bounds} {v w:ℝ} (sv:Contains V v) (sw:Contains W w) (i j:Bin) (k:Fin 7) :
    line (k.val+1) i v-line k.val j w≤(ordinaryFee i j V W:ℝ) ∧ line (k.val+1) j w-line k.val i v≤(ordinaryFee i j V W:ℝ) := by
  let f:=difference i j V W
  have above (l:List ℕ) (a:ℚ) : a≤l.foldl (fun n t=>max n (f t)) a := by
    induction l generalizing a with
    | nil=>exact le_rfl
    | cons u r ih=>exact (le_max_left _ _).trans (ih _)
  have present (l:List ℕ) (a:ℚ) (m:k.val∈l) : f k.val≤l.foldl (fun n t=>max n (f t)) a := by
    induction l generalizing a with
    | nil=>simp at m
    | cons u r ih=>
      rcases List.mem_cons.mp m with h|h
      · rw [h];exact (le_max_right _ _).trans (above r _)
      · exact ih _ h
  have cap : (f k.val:ℝ)≤(ordinaryFee i j V W:ℝ) := by exact_mod_cast present (List.range 7) (-200) (List.mem_range.mpr k.isLt)
  have upper : ((enclosure (k.val+1) i V).hi:ℝ)-(enclosure k.val j W).lo≤(f k.val:ℝ) := by exact_mod_cast (le_max_left _ _ : _≤difference i j V W k.val)
  have lower : ((enclosure (k.val+1) j W).hi:ℝ)-(enclosure k.val i V).lo≤(f k.val:ℝ) := by exact_mod_cast (le_max_right _ _ : _≤difference i j V W k.val)
  constructor
  · linarith only [cap,upper,(contains sv (k.val+1) i).2,(contains sw k.val j).1]
  · linarith only [cap,lower,(contains sw (k.val+1) j).2,(contains sv k.val i).1]

theorem cover {x : ℝ} (h : Contains ownerRange x) : ∃ i : Bin,Contains (box i) x := by
  by_contra absent
  have no (i : Bin) : ¬Contains (box i) x := fun h'=>absent ⟨i,h'⟩
  have base : (node 0:ℝ)≤x := by simpa [node,ownerRange] using h.1
  have stop : x≤(node 256:ℝ) := h.2.trans (by norm_num [node,ownerRange,far,B18.Classification.Eighteen.Chord.q])
  have pass (k : ℕ) : k<256 → (node (k+1):ℝ)<x := by
    induction k with
    | zero => intro _;by_contra! bad;exact no 0 ⟨base,bad⟩
    | succ k ih => intro hk;by_contra! bad;exact no ⟨k+1,hk⟩ ⟨(ih (by omega)).le,bad⟩
  exact (pass 255 (by decide)).not_ge stop
end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Fine
