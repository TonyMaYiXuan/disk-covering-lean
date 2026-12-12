module

public import DiskCovering.N29.Lower.Classification.NativeBridge
public import DiskCovering.N29.Lower.Classification.AnnularRimLeaf
public import DiskCovering.N29.Lower.B17.Bridge.EndpointTerms
public import DiskCovering.N29.Lower.Classification.NativeTrigBridge
public import DiskCovering.N29.Lower.Classification.NativeBoundsBridge
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Classification.NativeBridge
meta import DiskCovering.N29.Lower.Classification.NativeTrigBridge
meta import DiskCovering.N29.Lower.Classification.NativeBoundsBridge

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.NativeIntervalBridge

open DiskCovering.N29.Lower.NativeKernel
open DiskCovering.N29.Lower.Classification.NativeBridge
open DiskCovering.N29.Lower.Classification.NativeTrigBridge
open DiskCovering.N29.Lower.Classification.NativeBoundsBridge

export DiskCovering.N29.Lower.Classification.NativeTrigBridge (
  div_den_pos toRat_div sq_den_pos toRat_sq
  q_lt_iff min_den_pos max_den_pos toRat_min
  toRat_max abs_den_pos toRat_abs half_den_pos
  toRat_half mid_den_pos toRat_mid q_num_nonneg_iff
  q_num_eq_zero_iff ofBounds toBounds ValidB
  ofBounds_valid toBounds_ofBounds leftHalf_valid rightHalf_valid
  toBounds_leftHalf toBounds_rightHalf toRat_width scaleLo_den_pos
  addRaw_den_pos toRat_addRaw subRaw_den_pos toRat_subRaw
  mulRaw_den_pos toRat_mulRaw sqRaw_den_pos toRat_sqRaw
  div4Raw_den_pos toRat_div4Raw scaleLoRaw_den_pos toRat_scaleLoRaw
  toRat_scaleLo sinRadianBounds_valid cosRadianBounds_valid toRat_sinRadianBounds
  toRat_cosRadianBounds sinLoRaw_den_pos sinHiRaw_den_pos toRat_sinLoRaw
  toRat_sinHiRaw cosLoGe_iff cosHiLe_iff checkCosRadian_eq
  acosCheck_eq bisectAngle_eq proposeAngle_den_pos toRat_proposeAngle
  approxAngle_den_pos toRat_approxAngle lowerRoot_den_pos lowerRootNat_eq
  toRat_lowerRoot angleRow_valid angleRow_eq angleRowCheck_eq
  proposeAngle_nonneg dl_den_pos du_den_pos zl_den_pos
  zu_den_pos toRat_dl toRat_du toRat_zl
  toRat_zu basePrice_den_pos toRat_basePrice toBand
  ValidBand proposeBand_valid toBand_proposeBand validBand_eq
  costBand_den_pos toRat_costBand turnStop_eq bridgePriceCeiling_den_pos
  toRat_bridgePriceCeiling bridgePriceCheck_eq VWCachedOk mkVWCached_ok
  zlCached_den_pos zuCached_den_pos basePriceCached_den_pos toRat_zlCached
  toRat_zuCached toRat_basePriceCached turnStopCached_eq cosProposalFast_eq
  cosProposalFast_antitone bisectAngleFast_eq proposeAngleFast_eq angleRowFast_eq
  cosLoGeFast_eq cosHiLeFast_eq acosCheckFast_eq angleRowCheckFast_eq
  validBandFast_eq sinLoCached_spec sinSqLoCached_spec sinSqHiCached_spec
  proposeBandFast_spec
)

export DiskCovering.N29.Lower.Classification.NativeBoundsBridge (
  turnStopFastCached_spec zlFastCached_spec zuFastCached_spec basePriceFastCached_spec
  sinLoBracketCore_spec sinHiBracketCore_spec sinSqBracketCore_spec sinSqHiBracketCore_spec
  sinLoBracket_spec sinSqLoBracket_spec sinSqHiBracket_spec lowerRootNat_mono
  validBandFast_mono
)

section TrigFastBridges

private theorem zl27Bounds_sound {dlLo dlHi vlLo vlHi tLo1 tLo2 : Nat}
    {slope : Q} {V W T : Bounds} {C1 : Interval.VWCached}
    (hC1 : VWCachedOk slope V W C1) (hT : ValidB T)
    (ht0 : 0 ≤ T.lo.num) (ht2 : tLo2 ≤ (3 * TrigFast.S27N) / 2 + 1)
    (hdl : (dlLo : ℚ) ≤ toRat C1.dlSq * (TrigFast.S27N : ℚ) ∧ toRat C1.dlSq * (TrigFast.S27N : ℚ) < (dlHi : ℚ))
    (hvl : (vlLo : ℚ) ≤ toRat C1.vwLo4 * (TrigFast.S27N : ℚ) ∧ toRat C1.vwLo4 * (TrigFast.S27N : ℚ) < (vlHi : ℚ))
    (htl : (tLo1 : ℚ) ≤ toRat T.lo * (TrigFast.S27N : ℚ) ∧ toRat T.lo * (TrigFast.S27N : ℚ) < (tLo2 : ℚ))
    (hvw0 : 0 ≤ C1.vwLo4.num) :
    let p := TrigFast.zl27Bounds dlLo dlHi vlLo vlHi tLo1 tLo2
    (p.1 : ℚ) ≤ toRat (TrigFast.zlFastCached C1 T) * (TrigFast.S27N : ℚ) ∧
      toRat (TrigFast.zlFastCached C1 T) * (TrigFast.S27N : ℚ) < (p.2 : ℚ) := by
  simpa [TrigFast.zl27Bounds] using zl_27_bounds hC1 hT ht0 ht2 hdl hvl htl hvw0

private theorem zu27Bounds_sound {duLo duHi vhLo vhHi tHi1 tHi2 : Nat}
    {slope : Q} {V W T : Bounds} {C1 : Interval.VWCached}
    (hC1 : VWCachedOk slope V W C1) (hT : ValidB T)
    (ht0 : 0 ≤ T.hi.num) (ht2 : tHi2 ≤ (3 * TrigFast.S27N) / 2 + 1)
    (hdu : (duLo : ℚ) ≤ toRat C1.duSq * (TrigFast.S27N : ℚ) ∧ toRat C1.duSq * (TrigFast.S27N : ℚ) < (duHi : ℚ))
    (hvh : (vhLo : ℚ) ≤ toRat C1.vwHi4 * (TrigFast.S27N : ℚ) ∧ toRat C1.vwHi4 * (TrigFast.S27N : ℚ) < (vhHi : ℚ))
    (hth : (tHi1 : ℚ) ≤ toRat T.hi * (TrigFast.S27N : ℚ) ∧ toRat T.hi * (TrigFast.S27N : ℚ) < (tHi2 : ℚ))
    (hvw0 : 0 ≤ C1.vwHi4.num) :
    let p := TrigFast.zu27Bounds duLo duHi vhLo vhHi tHi1 tHi2
    (p.1 : ℚ) ≤ toRat (TrigFast.zuFastCached C1 T) * (TrigFast.S27N : ℚ) ∧
      toRat (TrigFast.zuFastCached C1 T) * (TrigFast.S27N : ℚ) < (p.2 : ℚ) := by
  simpa [TrigFast.zu27Bounds] using zu_27_bounds hC1 hT ht0 ht2 hdu hvh hth hvw0

private theorem basePrice27Bounds_sound {tHi1 tHi2 : Nat}
    {slope : Q} {V W T : Bounds} {C1 : Interval.VWCached}
    (hC1 : VWCachedOk slope V W C1) (hT : ValidB T) (hTle : toRat T.lo ≤ toRat T.hi)
    (ht0 : 0 ≤ T.hi.num) (ht2 : tHi2 ≤ (3 * TrigFast.S27N) / 2 + 1)
    (hth : (tHi1 : ℚ) ≤ toRat T.hi * (TrigFast.S27N : ℚ) ∧ toRat T.hi * (TrigFast.S27N : ℚ) < (tHi2 : ℚ))
    (hvhalf0 : 0 ≤ C1.vwLoHalf.num) :
    let p := TrigFast.basePrice27Bounds T C1 tHi1 tHi2
    (p.1 : ℚ) ≤ toRat (TrigFast.basePriceFastCached C1 T) * (TrigFast.S27N : ℚ) ∧
      toRat (TrigFast.basePriceFastCached C1 T) * (TrigFast.S27N : ℚ) ≤ (p.2 : ℚ) := by
  simpa [TrigFast.basePrice27Bounds] using basePrice_27_bounds hC1 hT hTle ht0 ht2 hth hvhalf0

private theorem computeBandAngles27_sound {lLo lHi hLo hHi : Nat} {L H : Q} {ba : TrigFast.BandAngles27}
    (hL : 0 < L.den) (hH : 0 < H.den)
    (hl0 : 0 ≤ toRat L) (hl4 : toRat L ≤ 4) (hh0 : 0 ≤ toRat H)
    (hlL : (lLo : ℚ) ≤ toRat L * (TrigFast.S27N : ℚ))
    (hlH : toRat L * (TrigFast.S27N : ℚ) ≤ (lHi : ℚ)) (hl4N : lHi ≤ 4 * TrigFast.S27N) (hlle : lLo ≤ lHi)
    (hhL : (hLo : ℚ) ≤ toRat (Q.min ⟨4, 1⟩ H) * (TrigFast.S27N : ℚ))
    (hhH : toRat (Q.min ⟨4, 1⟩ H) * (TrigFast.S27N : ℚ) ≤ (hHi : ℚ)) (hh4N : hHi ≤ 4 * TrigFast.S27N) (hhle : hLo ≤ hHi)
    (hcomp : TrigFast.computeBandAngles27 lLo lHi hLo hHi = some ba) :
    let b := TrigFast.proposeBandFast L H
    ((ba.cLo1 : ℚ) ≤ toRat b.cLo * (TrigFast.S27N : ℚ) ∧ toRat b.cLo * (TrigFast.S27N : ℚ) < (ba.cLo2 : ℚ) ∧
      ba.cLo1 ≤ TrigFast.S27N ∧ toRat b.cLo ≤ 1) ∧
    ((ba.cHi1 : ℚ) ≤ toRat b.cHi * (TrigFast.S27N : ℚ) ∧ toRat b.cHi * (TrigFast.S27N : ℚ) < (ba.cHi2 : ℚ)) ∧
    ((ba.cu1 : ℚ) ≤ toRat b.cu * (TrigFast.S27N : ℚ) ∧ toRat b.cu * (TrigFast.S27N : ℚ) < (ba.cu2 : ℚ)) ∧
    ((ba.aLo1 : ℚ) ≤ toRat b.aLo * (TrigFast.S27N : ℚ) ∧ toRat b.aLo * (TrigFast.S27N : ℚ) ≤ (ba.aLo2 : ℚ)) ∧
    ((ba.aHi1 : ℚ) ≤ toRat b.aHi * (TrigFast.S27N : ℚ) ∧ toRat b.aHi * (TrigFast.S27N : ℚ) ≤ (ba.aHi2 : ℚ)) := by
  unfold TrigFast.computeBandAngles27 at hcomp
  rcases h_cLo : TrigFast.sqrt27Nat (TrigFast.S27N - (hHi + 3) / 4) (TrigFast.S27N - hLo / 4) with ⟨cLo1, cLo2⟩
  rcases h_cHi : TrigFast.sqrt27Nat (TrigFast.S27N - (lHi + 3) / 4) (TrigFast.S27N - lLo / 4) with ⟨cHi1, cHi2raw⟩
  rcases h_cu : TrigFast.sqrt27Nat hLo hHi with ⟨cu1, cu2raw⟩
  rw [h_cLo, h_cHi, h_cu] at hcomp
  dsimp only at hcomp
  unfold TrigFast.approxBandAngles27 at hcomp
  rcases h_ALo : TrigFast.approxAngleBracket27 cHi1 (cHi2raw + 1) with ⟨okALo, uALo1, uALo2⟩
  rcases h_AHi : TrigFast.approxAngleBracket27 cLo1 cLo2 with ⟨okAHi, uAHi1, uAHi2⟩
  rw [h_ALo, h_AHi] at hcomp
  dsimp only at hcomp
  by_cases hok1 : okALo = true
  · by_cases hok2 : okAHi = true
    · rw [hok1] at hcomp h_ALo
      rw [hok2] at hcomp h_AHi
      have hcondF : (!true || !true) ≠ true := by decide
      rw [ite_eq_right hcondF] at hcomp
      cases hcomp
      have hc1 : TrigFast.sqrt27Nat (TrigFast.S27N - (hHi + 3) / 4) (TrigFast.S27N - hLo / 4) =
          ((TrigFast.sqrt27Nat (TrigFast.S27N - (hHi + 3) / 4) (TrigFast.S27N - hLo / 4)).1,
           (TrigFast.sqrt27Nat (TrigFast.S27N - (hHi + 3) / 4) (TrigFast.S27N - hLo / 4)).2) := rfl
      have hALo' : TrigFast.approxAngleBracket27
          (TrigFast.sqrt27Nat (TrigFast.S27N - (lHi + 3) / 4) (TrigFast.S27N - lLo / 4)).1
          ((TrigFast.sqrt27Nat (TrigFast.S27N - (lHi + 3) / 4) (TrigFast.S27N - lLo / 4)).2 + 1) =
          (true, uALo1, uALo2) := by
        rw [h_cHi]; exact h_ALo
      have hAHi' : TrigFast.approxAngleBracket27
          (TrigFast.sqrt27Nat (TrigFast.S27N - (hHi + 3) / 4) (TrigFast.S27N - hLo / 4)).1
          (TrigFast.sqrt27Nat (TrigFast.S27N - (hHi + 3) / 4) (TrigFast.S27N - hLo / 4)).2 =
          (true, uAHi1, uAHi2) := by
        rw [h_cLo]; exact h_AHi
      have hb := band_27_bounds hL hH hl0 hl4 hh0 hlL hlH hl4N hlle hhL hhH hh4N hhle hc1 hALo' hAHi'
      rw [h_cLo, h_cHi, h_cu] at hb
      exact hb
    · have hok2F : okAHi = false := Bool.eq_false_iff.mpr hok2
      have hcondT : (!okALo || !okAHi) = true := by rw [hok2F]; simp only [Bool.not_false, Bool.or_true]
      rw [ite_eq_left hcondT] at hcomp; cases hcomp
  · have hok1F : okALo = false := Bool.eq_false_iff.mpr hok1
    have hcondT : (!okALo || !okAHi) = true := by rw [hok1F]; simp only [Bool.not_false, Bool.true_or]
    rw [ite_eq_left hcondT] at hcomp; cases hcomp

private theorem leafPriceCosCheck27_sound {L H costQ priceQ : Q}
    (hL : 0 < L.den) (hH : 0 < H.den) (hcD : 0 < costQ.den) (hpD : 0 < priceQ.den)
    (hL0 : 0 ≤ toRat L) (hL4 : toRat L ≤ 4) (hH0 : 0 ≤ toRat H)
    {ba : TrigFast.BandAngles27} {costLo costHi priceLo priceHi : Int} {res : Bool}
    (hcLo : (ba.cLo1 : ℚ) ≤ toRat (TrigFast.proposeBandFast L H).cLo * (TrigFast.S27N : ℚ))
    (hcHi : toRat (TrigFast.proposeBandFast L H).cHi * (TrigFast.S27N : ℚ) < (ba.cHi2 : ℚ))
    (haLoL : (ba.aLo1 : ℚ) ≤ toRat (TrigFast.proposeBandFast L H).aLo * (TrigFast.S27N : ℚ))
    (haLoH : toRat (TrigFast.proposeBandFast L H).aLo * (TrigFast.S27N : ℚ) ≤ (ba.aLo2 : ℚ))
    (haHiL : (ba.aHi1 : ℚ) ≤ toRat (TrigFast.proposeBandFast L H).aHi * (TrigFast.S27N : ℚ))
    (haHiH : toRat (TrigFast.proposeBandFast L H).aHi * (TrigFast.S27N : ℚ) ≤ (ba.aHi2 : ℚ))
    (hcost : (costLo : ℚ) ≤ toRat costQ * (TrigFast.S27N : ℚ) ∧ toRat costQ * (TrigFast.S27N : ℚ) ≤ (costHi : ℚ))
    (hprice : (priceLo : ℚ) ≤ toRat priceQ * (TrigFast.S27N : ℚ) ∧ toRat priceQ * (TrigFast.S27N : ℚ) ≤ (priceHi : ℚ))
    (hchk : TrigFast.leafPriceCosCheck27 ba.cLo1 ba.cHi2 ba.aLo1 ba.aLo2 ba.aHi1 ba.aHi2 costLo costHi priceLo priceHi = some res) :
    res = (Q.le costQ priceQ && TrigFast.validBandFast (TrigFast.proposeBandFast L H)) := by
  have hS27pos : 0 < TrigFast.S27N := by decide
  have hS27q : (0 : ℚ) < (TrigFast.S27N : ℚ) := by exact_mod_cast hS27pos
  unfold TrigFast.leafPriceCosCheck27 at hchk
  by_cases hltBp : priceHi < costLo
  · rw [ite_eq_left hltBp] at hchk; cases hchk
    have hltQ : toRat priceQ < toRat costQ :=
      lt_of_mul_lt_mul_right (lt_of_le_of_lt hprice.2 (lt_of_lt_of_le (by exact_mod_cast hltBp) hcost.1)) (le_of_lt hS27q)
    have hqF : Q.le costQ priceQ = false := by
      apply Bool.eq_false_iff.mpr; intro ht
      have := (q_le_iff hcD hpD).mp ht; linarith only [this, hltQ]
    rw [hqF]; rfl
  · rw [ite_eq_right hltBp] at hchk
    by_cases hleBp : costHi ≤ priceLo
    · rw [ite_eq_left hleBp] at hchk
      have hleQ : toRat costQ ≤ toRat priceQ :=
        le_of_mul_le_mul_right (le_trans hcost.2 (le_trans (by exact_mod_cast hleBp) hprice.1)) hS27q
      have hqT : Q.le costQ priceQ = true := (q_le_iff hcD hpD).mpr hleQ
      by_cases ha3 : (decide (ba.aLo2 ≤ 3 * TrigFast.S27N) && decide (ba.aHi2 ≤ 3 * TrigFast.S27N)) = true
      · rw [ite_eq_left ha3] at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ha3
        rcases h_cvLo : TrigFast.cos24Int27 ba.aLo1 ba.aLo2 with ⟨cvLo1, cvLo2⟩
        rcases h_cvHi : TrigFast.cos24Int27 ba.aHi1 ba.aHi2 with ⟨cvHi1, cvHi2⟩
        rw [h_cvLo, h_cvHi] at hchk
        dsimp only at hchk
        by_cases hcv : ((ba.aLo2 == 0 || (ba.cHi2 : Int) + 1 ≤ cvLo1) && decide (cvHi2 + 1 ≤ (ba.cLo1 : Int))) = true
        · rw [ite_eq_left hcv] at hchk; cases hchk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcv
          have hok1 : (ba.aLo2 == 0 || (ba.cHi2 : Int) + 1 ≤ (TrigFast.cos24Int27 ba.aLo1 ba.aLo2).1) = true := by
            rw [h_cvLo]; exact hcv.1
          have hok2 : (TrigFast.cos24Int27 ba.aHi1 ba.aHi2).2 + 1 ≤ (ba.cLo1 : Int) := by
            rw [h_cvHi]; exact hcv.2
          have hvalT := validBandFast_of_27 hL hH hL0 hL4 hH0 hcLo hcHi haLoL haLoH haHiL haHiH
            ha3.1 ha3.2 hok1 hok2
          rw [hqT, hvalT]; rfl
        · rw [ite_eq_right hcv] at hchk; cases hchk
      · rw [ite_eq_right ha3] at hchk; cases hchk
    · rw [ite_eq_right hleBp] at hchk; cases hchk

private theorem matrixLeafFast27Cost_sound {slope rate intercept : Q} {V W T : Bounds} {C1 : Interval.VWCached}
    {low high : Q} {tHi1 tHi2 : Nat} {ba : TrigFast.BandAngles27} {res : Bool}
    (hr : 0 < rate.den) (hr0 : 0 ≤ rate.num) (hi : 0 < intercept.den)
    (hT : ValidB T) (hTle : toRat T.lo ≤ toRat T.hi) (htHi0 : 0 ≤ T.hi.num)
    (htHi_le : tHi2 ≤ (3 * TrigFast.S27N) / 2 + 1)
    (hth : (tHi1 : ℚ) ≤ toRat T.hi * (TrigFast.S27N : ℚ) ∧ toRat T.hi * (TrigFast.S27N : ℚ) < (tHi2 : ℚ))
    (hvhalf0 : 0 ≤ C1.vwLoHalf.num) (hC1 : VWCachedOk slope V W C1)
    (hlowD : 0 < low.den) (hhighD : 0 < high.den)
    (hlow_nn : 0 ≤ toRat low) (hlow_le4 : toRat low ≤ 4) (hhigh_nn : 0 ≤ toRat high)
    (hcLoL : (ba.cLo1 : ℚ) ≤ toRat (TrigFast.proposeBandFast low high).cLo * (TrigFast.S27N : ℚ))
    (hcLo1 : ba.cLo1 ≤ TrigFast.S27N) (hcLo_le1 : toRat (TrigFast.proposeBandFast low high).cLo ≤ 1)
    (hcLoH : toRat (TrigFast.proposeBandFast low high).cLo * (TrigFast.S27N : ℚ) < (ba.cLo2 : ℚ))
    (hcHiL : (ba.cHi1 : ℚ) ≤ toRat (TrigFast.proposeBandFast low high).cHi * (TrigFast.S27N : ℚ))
    (hcHiH : toRat (TrigFast.proposeBandFast low high).cHi * (TrigFast.S27N : ℚ) < (ba.cHi2 : ℚ))
    (hcuL : (ba.cu1 : ℚ) ≤ toRat (TrigFast.proposeBandFast low high).cu * (TrigFast.S27N : ℚ))
    (hcuH : toRat (TrigFast.proposeBandFast low high).cu * (TrigFast.S27N : ℚ) < (ba.cu2 : ℚ))
    (haLoL : (ba.aLo1 : ℚ) ≤ toRat (TrigFast.proposeBandFast low high).aLo * (TrigFast.S27N : ℚ))
    (haLoH : toRat (TrigFast.proposeBandFast low high).aLo * (TrigFast.S27N : ℚ) ≤ (ba.aLo2 : ℚ))
    (haHiL : (ba.aHi1 : ℚ) ≤ toRat (TrigFast.proposeBandFast low high).aHi * (TrigFast.S27N : ℚ))
    (haHiH : toRat (TrigFast.proposeBandFast low high).aHi * (TrigFast.S27N : ℚ) ≤ (ba.aHi2 : ℚ))
    (hpi : ¬(TrigFast.pi27LoN < ba.aLo2))
    (hcost : TrigFast.matrixLeafFast27Cost rate intercept T C1 tHi1 tHi2 ba = some res) :
    res = (Q.le (Q.addRaw (Interval.costBand rate (TrigFast.proposeBandFast low high)) intercept)
        (TrigFast.basePriceFastCached C1 T) &&
      TrigFast.validBandFast (TrigFast.proposeBandFast low high)) := by
  have hS27pos : 0 < TrigFast.S27N := by decide
  have hS27q : (0 : ℚ) < (TrigFast.S27N : ℚ) := by exact_mod_cast hS27pos
  have h2S : (0 : ℚ) < 2 * (TrigFast.S27N : ℚ) := by positivity
  set b := TrigFast.proposeBandFast low high
  obtain ⟨hbV, _⟩ := proposeBandFast_spec hlowD hhighD
  have hpi_bnd : (TrigFast.pi27LoN : ℚ) ≤ toRat Interval.piHi * (TrigFast.S27N : ℚ) ∧
      toRat Interval.piHi * (TrigFast.S27N : ℚ) < (TrigFast.pi27HiN : ℚ) := by
    norm_num [toRat, Interval.piHi, TrigFast.pi27LoN, TrigFast.pi27HiN, TrigFast.S27N, TrigFast.S27]
  have hcu_nn : 0 ≤ toRat b.cu * (TrigFast.S27N : ℚ) := le_trans (by positivity) hcuL
  unfold TrigFast.matrixLeafFast27Cost at hcost
  rcases h_r : TrigFast.qTo27Nat rate with ⟨rate1, rate2⟩
  rcases h_f : TrigFast.qTo27 intercept with ⟨fee1, fee2⟩
  rcases h_bp : TrigFast.basePrice27Bounds T C1 tHi1 tHi2 with ⟨bpLo, bpHi⟩
  rw [h_r, h_f, h_bp] at hcost
  dsimp only at hcost
  have hr_bnd := qTo27Nat_spec hr hr0
  rw [h_r] at hr_bnd
  have hfee_bnd := qTo27_spec hi
  rw [h_f] at hfee_bnd
  have hbp_bnd := basePrice27Bounds_sound hC1 hT hTle htHi0 htHi_le hth hvhalf0
  rw [h_bp] at hbp_bnd
  have hcost_eq : toRat (Interval.costBand rate b) =
      max ((toRat b.cu * (1 + toRat b.cHi)) / 2 + toRat rate * toRat b.aHi)
          ((toRat b.cu * (1 - toRat b.cLo)) / 2 + toRat rate * (toRat Interval.piHi - toRat b.aLo)) := by
    unfold Interval.costBand
    have h1d : 0 < Q.one.den := by decide
    have hpid : 0 < Interval.piHi.den := by decide
    rw [toRat_max
          (addRaw_den_pos (half_den_pos (mulRaw_den_pos hbV.2.2.1 (addRaw_den_pos h1d hbV.2.2.2.2.1))) (mulRaw_den_pos hr hbV.2.2.2.2.2.2))
          (addRaw_den_pos (half_den_pos (mulRaw_den_pos hbV.2.2.1 (subRaw_den_pos h1d hbV.2.2.2.1))) (mulRaw_den_pos hr (subRaw_den_pos hpid hbV.2.2.2.2.2.1))),
        toRat_addRaw (half_den_pos (mulRaw_den_pos hbV.2.2.1 (addRaw_den_pos h1d hbV.2.2.2.2.1))) (mulRaw_den_pos hr hbV.2.2.2.2.2.2),
        toRat_addRaw (half_den_pos (mulRaw_den_pos hbV.2.2.1 (subRaw_den_pos h1d hbV.2.2.2.1))) (mulRaw_den_pos hr (subRaw_den_pos hpid hbV.2.2.2.2.2.1)),
        toRat_half (mulRaw_den_pos hbV.2.2.1 (addRaw_den_pos h1d hbV.2.2.2.2.1)),
        toRat_half (mulRaw_den_pos hbV.2.2.1 (subRaw_den_pos h1d hbV.2.2.2.1)),
        toRat_mulRaw hbV.2.2.1 (addRaw_den_pos h1d hbV.2.2.2.2.1),
        toRat_mulRaw hbV.2.2.1 (subRaw_den_pos h1d hbV.2.2.2.1),
        toRat_addRaw h1d hbV.2.2.2.2.1, toRat_subRaw h1d hbV.2.2.2.1, toRat_one,
        toRat_mulRaw hr hbV.2.2.2.2.2.2, toRat_mulRaw hr (subRaw_den_pos hpid hbV.2.2.2.2.2.1),
        toRat_subRaw hpid hbV.2.2.2.2.2.1]
  have hac1 : ((ba.cu1 * (TrigFast.S27N + ba.cHi1) / (2 * TrigFast.S27N) : Nat) : ℚ) ≤
      (toRat b.cu * (1 + toRat b.cHi)) / 2 * (TrigFast.S27N : ℚ) := by
    have hd : ((ba.cu1 * (TrigFast.S27N + ba.cHi1) / (2 * TrigFast.S27N) : Nat) : ℚ) * (2 * (TrigFast.S27N : ℚ)) ≤
        (ba.cu1 : ℚ) * ((TrigFast.S27N : ℚ) + (ba.cHi1 : ℚ)) := by
      exact_mod_cast Nat.div_mul_le_self (ba.cu1 * (TrigFast.S27N + ba.cHi1)) (2 * TrigFast.S27N)
    have h1c : (TrigFast.S27N : ℚ) + (ba.cHi1 : ℚ) ≤ (1 + toRat b.cHi) * (TrigFast.S27N : ℚ) := by
      linarith only [hcHiL]
    have hm : (ba.cu1 : ℚ) * ((TrigFast.S27N : ℚ) + (ba.cHi1 : ℚ)) ≤
        (toRat b.cu * (TrigFast.S27N : ℚ)) * ((1 + toRat b.cHi) * (TrigFast.S27N : ℚ)) :=
      mul_le_mul hcuL h1c (by positivity) hcu_nn
    have hm_eq : (toRat b.cu * (TrigFast.S27N : ℚ)) * ((1 + toRat b.cHi) * (TrigFast.S27N : ℚ)) =
        ((toRat b.cu * (1 + toRat b.cHi)) / 2 * (TrigFast.S27N : ℚ)) * (2 * (TrigFast.S27N : ℚ)) := by ring
    exact le_of_mul_le_mul_right (le_trans hd (le_trans hm hm_eq.le)) h2S
  have hac2 : (toRat b.cu * (1 + toRat b.cHi)) / 2 * (TrigFast.S27N : ℚ) <
      ((ba.cu2 * (TrigFast.S27N + ba.cHi2) / (2 * TrigFast.S27N) + 1 : Nat) : ℚ) := by
    have hd : (ba.cu2 : ℚ) * ((TrigFast.S27N : ℚ) + (ba.cHi2 : ℚ)) <
        ((ba.cu2 * (TrigFast.S27N + ba.cHi2) / (2 * TrigFast.S27N) + 1 : Nat) : ℚ) * (2 * (TrigFast.S27N : ℚ)) := by
      exact_mod_cast nat_lt_div_add_one_mul (ba.cu2 * (TrigFast.S27N + ba.cHi2)) (by decide : 0 < 2 * TrigFast.S27N)
    have h1c : (1 + toRat b.cHi) * (TrigFast.S27N : ℚ) ≤ (TrigFast.S27N : ℚ) + (ba.cHi2 : ℚ) := by
      linarith only [hcHiH]
    have hcHi0 : 0 ≤ toRat b.cHi :=
      nonneg_of_mul_nonneg_left (le_trans (by positivity) hcHiL) hS27q
    have hm : (toRat b.cu * (TrigFast.S27N : ℚ)) * ((1 + toRat b.cHi) * (TrigFast.S27N : ℚ)) ≤
        (ba.cu2 : ℚ) * ((TrigFast.S27N : ℚ) + (ba.cHi2 : ℚ)) :=
      mul_le_mul (le_of_lt hcuH) h1c (mul_nonneg (by linarith only [hcHi0]) (le_of_lt hS27q)) (by positivity)
    have hm_eq : (toRat b.cu * (TrigFast.S27N : ℚ)) * ((1 + toRat b.cHi) * (TrigFast.S27N : ℚ)) =
        ((toRat b.cu * (1 + toRat b.cHi)) / 2 * (TrigFast.S27N : ℚ)) * (2 * (TrigFast.S27N : ℚ)) := by ring
    exact lt_of_mul_lt_mul_right (lt_of_le_of_lt (le_trans hm_eq.symm.le hm) hd) (le_of_lt h2S)
  have hra := mul_div27_bounds hr_bnd.1 (le_of_lt hr_bnd.2) haHiL haHiH
  have hob1 : ((ba.cu1 * (TrigFast.S27N - min TrigFast.S27N ba.cLo2) / (2 * TrigFast.S27N) : Nat) : ℚ) ≤
      (toRat b.cu * (1 - toRat b.cLo)) / 2 * (TrigFast.S27N : ℚ) := by
    have hd : ((ba.cu1 * (TrigFast.S27N - min TrigFast.S27N ba.cLo2) / (2 * TrigFast.S27N) : Nat) : ℚ) * (2 * (TrigFast.S27N : ℚ)) ≤
        (ba.cu1 : ℚ) * ((TrigFast.S27N - min TrigFast.S27N ba.cLo2 : Nat) : ℚ) := by
      exact_mod_cast Nat.div_mul_le_self _ (2 * TrigFast.S27N)
    have hsub : ((TrigFast.S27N - min TrigFast.S27N ba.cLo2 : Nat) : ℚ) ≤ (1 - toRat b.cLo) * (TrigFast.S27N : ℚ) := by
      rw [Nat.cast_sub (Nat.min_le_left _ _), Nat.cast_min]
      have h1c : (1 - toRat b.cLo) * (TrigFast.S27N : ℚ) = (TrigFast.S27N : ℚ) - toRat b.cLo * (TrigFast.S27N : ℚ) := by ring
      have hle_min : toRat b.cLo * (TrigFast.S27N : ℚ) ≤ min (TrigFast.S27N : ℚ) (ba.cLo2 : ℚ) :=
        le_min (mul_le_of_le_one_left (le_of_lt hS27q) hcLo_le1) (le_of_lt hcLoH)
      linarith only [h1c, hle_min]
    have hsub_nn : 0 ≤ ((TrigFast.S27N - min TrigFast.S27N ba.cLo2 : Nat) : ℚ) := by positivity
    have hm : (ba.cu1 : ℚ) * ((TrigFast.S27N - min TrigFast.S27N ba.cLo2 : Nat) : ℚ) ≤
        (toRat b.cu * (TrigFast.S27N : ℚ)) * ((1 - toRat b.cLo) * (TrigFast.S27N : ℚ)) :=
      mul_le_mul hcuL hsub hsub_nn hcu_nn
    have hm_eq : (toRat b.cu * (TrigFast.S27N : ℚ)) * ((1 - toRat b.cLo) * (TrigFast.S27N : ℚ)) =
        ((toRat b.cu * (1 - toRat b.cLo)) / 2 * (TrigFast.S27N : ℚ)) * (2 * (TrigFast.S27N : ℚ)) := by ring
    exact le_of_mul_le_mul_right (le_trans hd (le_trans hm hm_eq.le)) h2S
  have hob2 : (toRat b.cu * (1 - toRat b.cLo)) / 2 * (TrigFast.S27N : ℚ) <
      ((ba.cu2 * (TrigFast.S27N - min TrigFast.S27N ba.cLo1) / (2 * TrigFast.S27N) + 1 : Nat) : ℚ) := by
    have hd : (ba.cu2 : ℚ) * ((TrigFast.S27N - min TrigFast.S27N ba.cLo1 : Nat) : ℚ) <
        ((ba.cu2 * (TrigFast.S27N - min TrigFast.S27N ba.cLo1) / (2 * TrigFast.S27N) + 1 : Nat) : ℚ) * (2 * (TrigFast.S27N : ℚ)) := by
      exact_mod_cast nat_lt_div_add_one_mul (ba.cu2 * (TrigFast.S27N - min TrigFast.S27N ba.cLo1)) (by decide : 0 < 2 * TrigFast.S27N)
    have hsub : (1 - toRat b.cLo) * (TrigFast.S27N : ℚ) ≤ ((TrigFast.S27N - min TrigFast.S27N ba.cLo1 : Nat) : ℚ) := by
      rw [Nat.cast_sub (Nat.min_le_left _ _), min_eq_right hcLo1]
      have h1c : (1 - toRat b.cLo) * (TrigFast.S27N : ℚ) = (TrigFast.S27N : ℚ) - toRat b.cLo * (TrigFast.S27N : ℚ) := by ring
      linarith only [h1c, hcLoL]
    have h1c_nn : 0 ≤ (1 - toRat b.cLo) * (TrigFast.S27N : ℚ) :=
      mul_nonneg (sub_nonneg.mpr hcLo_le1) (le_of_lt hS27q)
    have hm : (toRat b.cu * (TrigFast.S27N : ℚ)) * ((1 - toRat b.cLo) * (TrigFast.S27N : ℚ)) ≤
        (ba.cu2 : ℚ) * ((TrigFast.S27N - min TrigFast.S27N ba.cLo1 : Nat) : ℚ) :=
      mul_le_mul (le_of_lt hcuH) hsub h1c_nn (by positivity)
    have hm_eq : (toRat b.cu * (TrigFast.S27N : ℚ)) * ((1 - toRat b.cLo) * (TrigFast.S27N : ℚ)) =
        ((toRat b.cu * (1 - toRat b.cLo)) / 2 * (TrigFast.S27N : ℚ)) * (2 * (TrigFast.S27N : ℚ)) := by ring
    exact lt_of_mul_lt_mul_right (lt_of_le_of_lt (le_trans hm_eq.symm.le hm) hd) (le_of_lt h2S)
  have hpiLo : ((TrigFast.pi27LoN - ba.aLo2 : Nat) : ℚ) ≤ (toRat Interval.piHi - toRat b.aLo) * (TrigFast.S27N : ℚ) := by
    rw [Nat.cast_sub (by omega : ba.aLo2 ≤ TrigFast.pi27LoN), sub_mul]; linarith only [hpi_bnd.1, haLoH]
  have hpiHi : (toRat Interval.piHi - toRat b.aLo) * (TrigFast.S27N : ℚ) ≤
      ((TrigFast.pi27HiN - min TrigFast.pi27HiN ba.aLo1 : Nat) : ℚ) := by
    rw [Nat.cast_sub (Nat.min_le_left _ _), Nat.cast_min, sub_mul]
    have ha1_le : ba.aLo1 ≤ TrigFast.pi27HiN := by
      have : (ba.aLo1 : ℚ) ≤ (TrigFast.pi27LoN : ℚ) := by
        have h2p : (ba.aLo2 : ℚ) ≤ (TrigFast.pi27LoN : ℚ) := by exact_mod_cast (by omega : ba.aLo2 ≤ TrigFast.pi27LoN)
        linarith only [haLoL, haLoH, h2p]
      have : ba.aLo1 ≤ TrigFast.pi27LoN := by exact_mod_cast this
      have : TrigFast.pi27LoN ≤ TrigFast.pi27HiN := by decide
      omega
    rw [min_eq_right (by exact_mod_cast ha1_le)]; linarith only [hpi_bnd.2, haLoL]
  have hrb := mul_div27_bounds hr_bnd.1 (le_of_lt hr_bnd.2) hpiLo hpiHi
  set lhs := Q.addRaw (Interval.costBand rate b) intercept
  have hlhs_eq : toRat lhs = toRat (Interval.costBand rate b) + toRat intercept :=
    toRat_addRaw (costBand_den_pos hr hbV) hi
  set acLo := (ba.cu1 * (TrigFast.S27N + ba.cHi1)) / (2 * TrigFast.S27N) + (rate1 * ba.aHi1) / TrigFast.S27N
  set acHi := (ba.cu2 * (TrigFast.S27N + ba.cHi2)) / (2 * TrigFast.S27N) + (rate2 * ba.aHi2) / TrigFast.S27N + 2
  set obLo := (ba.cu1 * (TrigFast.S27N - min TrigFast.S27N ba.cLo2)) / (2 * TrigFast.S27N) +
    (rate1 * (TrigFast.pi27LoN - ba.aLo2)) / TrigFast.S27N
  set obHi := (ba.cu2 * (TrigFast.S27N - min TrigFast.S27N ba.cLo1)) / (2 * TrigFast.S27N) +
    (rate2 * (TrigFast.pi27HiN - min TrigFast.pi27HiN ba.aLo1)) / TrigFast.S27N + 2
  set lhsLo : Int := (max acLo obLo : Int) + fee1
  set lhsHi : Int := (max acHi obHi : Int) + fee2
  have hlhs_bnd : (lhsLo : ℚ) ≤ toRat lhs * (TrigFast.S27N : ℚ) ∧
      toRat lhs * (TrigFast.S27N : ℚ) ≤ (lhsHi : ℚ) := by
    rw [hlhs_eq, add_mul, hcost_eq, max_mul_of_nonneg _ _ (le_of_lt hS27q)]
    simp only [add_mul]
    have hmax1 : max (acLo : ℚ) (obLo : ℚ) ≤ max ((toRat b.cu * (1 + toRat b.cHi)) / 2 * (TrigFast.S27N : ℚ) + toRat rate * toRat b.aHi * (TrigFast.S27N : ℚ))
        ((toRat b.cu * (1 - toRat b.cLo)) / 2 * (TrigFast.S27N : ℚ) + toRat rate * (toRat Interval.piHi - toRat b.aLo) * (TrigFast.S27N : ℚ)) :=
      max_le_max (by dsimp [acLo]; push_cast; linarith only [hac1, hra.1])
        (by dsimp [obLo]; push_cast; linarith only [hob1, hrb.1])
    have hmax2 : max ((toRat b.cu * (1 + toRat b.cHi)) / 2 * (TrigFast.S27N : ℚ) + toRat rate * toRat b.aHi * (TrigFast.S27N : ℚ))
        ((toRat b.cu * (1 - toRat b.cLo)) / 2 * (TrigFast.S27N : ℚ) + toRat rate * (toRat Interval.piHi - toRat b.aLo) * (TrigFast.S27N : ℚ)) ≤
        max (acHi : ℚ) (obHi : ℚ) :=
      max_le_max
        (by dsimp [acHi]; have h1 := hac2; have h2 := hra.2; push_cast at h1 h2 ⊢; linarith only [h1, h2])
        (by dsimp [obHi]; have h1 := hob2; have h2 := hrb.2; push_cast at h1 h2 ⊢; linarith only [h1, h2])
    dsimp [lhsLo, lhsHi]
    rw [Int.cast_add, Int.cast_max, Int.cast_natCast, Int.cast_natCast,
        Int.cast_add, Int.cast_max, Int.cast_natCast, Int.cast_natCast]
    exact ⟨by linarith only [hmax1, hfee_bnd.1], by linarith only [hmax2, hfee_bnd.2]⟩
  exact leafPriceCosCheck27_sound hlowD hhighD (addRaw_den_pos (costBand_den_pos hr hbV) hi)
    (basePriceFastCached_spec hC1 hT hTle 0 0).1 hlow_nn hlow_le4 hhigh_nn
    hcLoL hcHiH haLoL haLoH haHiL haHiH hlhs_bnd hbp_bnd hcost

private theorem matrixLeafFast27Tail_sound {slope rate intercept : Q} {V W T : Bounds} {C1 : Interval.VWCached}
    {low high : Q} {tHi1 tHi2 lLo lHi hLo hHi : Nat} {res : Bool}
    (hr : 0 < rate.den) (hr0 : 0 ≤ rate.num) (hi : 0 < intercept.den)
    (hT : ValidB T) (hTle : toRat T.lo ≤ toRat T.hi) (htHi0 : 0 ≤ T.hi.num)
    (htHi_le : tHi2 ≤ (3 * TrigFast.S27N) / 2 + 1)
    (hth : (tHi1 : ℚ) ≤ toRat T.hi * (TrigFast.S27N : ℚ) ∧ toRat T.hi * (TrigFast.S27N : ℚ) < (tHi2 : ℚ))
    (hvhalf0 : 0 ≤ C1.vwLoHalf.num) (hC1 : VWCachedOk slope V W C1)
    (hlowD : 0 < low.den) (hhighD : 0 < high.den)
    (hlow_nn : 0 ≤ toRat low) (hlow_le4 : toRat low ≤ 4) (hhigh_nn : 0 ≤ toRat high)
    (hlL : (lLo : ℚ) ≤ toRat low * (TrigFast.S27N : ℚ))
    (hlH : toRat low * (TrigFast.S27N : ℚ) ≤ (lHi : ℚ)) (hl4N : lHi ≤ 4 * TrigFast.S27N) (hlle : lLo ≤ lHi)
    (hhL : (hLo : ℚ) ≤ toRat (Q.min ⟨4, 1⟩ high) * (TrigFast.S27N : ℚ))
    (hhH : toRat (Q.min ⟨4, 1⟩ high) * (TrigFast.S27N : ℚ) ≤ (hHi : ℚ)) (hh4N : hHi ≤ 4 * TrigFast.S27N) (hhle : hLo ≤ hHi)
    (htail : TrigFast.matrixLeafFast27Tail rate intercept T C1 tHi1 tHi2 lLo lHi hLo hHi = some res) :
    res = (Q.le (Q.addRaw (Interval.costBand rate (TrigFast.proposeBandFast low high)) intercept)
        (TrigFast.basePriceFastCached C1 T) &&
      TrigFast.validBandFast (TrigFast.proposeBandFast low high)) := by
  unfold TrigFast.matrixLeafFast27Tail at htail
  rcases h_ba : TrigFast.computeBandAngles27 lLo lHi hLo hHi with _ | ba
  · rw [h_ba, Option.bind_none] at htail; cases htail
  · rw [h_ba, Option.bind_some] at htail
    have hb27 := computeBandAngles27_sound hlowD hhighD hlow_nn hlow_le4 hhigh_nn
      hlL hlH hl4N hlle hhL hhH hh4N hhle h_ba
    obtain ⟨⟨hcLoL, hcLoH, hcLo1, hcLo_le1⟩, ⟨hcHiL, hcHiH⟩, ⟨hcuL, hcuH⟩, ⟨haLoL, haLoH⟩, ⟨haHiL, haHiH⟩⟩ := hb27
    by_cases hpi : TrigFast.pi27LoN < ba.aLo2
    · rw [ite_eq_left hpi] at htail; cases htail
    · rw [ite_eq_right hpi] at htail
      exact matrixLeafFast27Cost_sound hr hr0 hi hT hTle htHi0 htHi_le hth hvhalf0 hC1
        hlowD hhighD hlow_nn hlow_le4 hhigh_nn hcLoL hcLo1 hcLo_le1 hcLoH hcHiL hcHiH
        hcuL hcuH haLoL haLoH haHiL haHiH hpi htail

theorem matrixLeafFast27_sound {slope rate intercept : Q} {V W T : Bounds} {C1 : Interval.VWCached} {res : Bool}
    (hr : 0 < rate.den) (hi : 0 < intercept.den) (hT : ValidB T) (hTle : toRat T.lo ≤ toRat T.hi)
    (hC1 : VWCachedOk slope V W C1)
    (h27 : TrigFast.matrixLeafFast27 rate intercept T C1 = some res) :
    res = TrigFast.matrixLeafFastExact rate intercept V T C1 := by
  have hS27pos : 0 < TrigFast.S27N := by decide
  have hS27q : (0 : ℚ) < (TrigFast.S27N : ℚ) := by exact_mod_cast hS27pos
  have h4d : 0 < (⟨4, 1⟩ : Q).den := by decide
  unfold TrigFast.matrixLeafFast27 at h27
  by_cases hg1 : (rate.den == 0 || intercept.den == 0 || T.lo.den == 0 || T.hi.den == 0 ||
      C1.dlSq.den == 0 || C1.duSq.den == 0 || C1.vwLo4.den == 0 || C1.vwHi4.den == 0 ||
      C1.vwLoHalf.den == 0 || C1.cSlope.den == 0) = true
  · rw [ite_eq_left hg1] at h27; cases h27
  · rw [ite_eq_right hg1] at h27
    by_cases hg2 : (decide (C1.dlSq.num < 0) || decide (C1.duSq.num < 0) || decide (C1.vwLo4.num < 0) ||
        decide (C1.vwHi4.num < 0) || decide (C1.vwLoHalf.num < 0) || decide (T.lo.num < 0) ||
        decide (T.hi.num < 0) || decide (rate.num < 0)) = true
    · rw [ite_eq_left hg2] at h27; cases h27
    · rw [ite_eq_right hg2] at h27
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hg2
      obtain ⟨⟨⟨⟨⟨⟨⟨hdl0, hdu0⟩, hvl0⟩, hvh0⟩, hvhalf0⟩, htLo0⟩, htHi0⟩, hr0⟩ := hg2
      rcases h_dl : TrigFast.qTo27Nat C1.dlSq with ⟨dlLo, dlHi⟩
      rcases h_du : TrigFast.qTo27Nat C1.duSq with ⟨duLo, duHi⟩
      rcases h_vl : TrigFast.qTo27Nat C1.vwLo4 with ⟨vlLo, vlHi⟩
      rcases h_vh : TrigFast.qTo27Nat C1.vwHi4 with ⟨vhLo, vhHi⟩
      rcases h_tl : TrigFast.qTo27Nat T.lo with ⟨tLo1, tLo2⟩
      rcases h_th : TrigFast.qTo27Nat T.hi with ⟨tHi1, tHi2⟩
      rw [h_dl, h_du, h_vl, h_vh, h_tl, h_th] at h27
      dsimp only at h27
      have hdl := qTo27Nat_spec hC1.dlSq_den hdl0; rw [h_dl] at hdl
      have hdu := qTo27Nat_spec hC1.duSq_den hdu0; rw [h_du] at hdu
      have hvl := qTo27Nat_spec hC1.vwLo4_den hvl0; rw [h_vl] at hvl
      have hvh := qTo27Nat_spec hC1.vwHi4_den hvh0; rw [h_vh] at hvh
      have htl := qTo27Nat_spec hT.1 htLo0; rw [h_tl] at htl
      have hth := qTo27Nat_spec hT.2 htHi0; rw [h_th] at hth
      by_cases hg3 : (decide (TrigFast.S27N + 1 < tHi2) || decide (TrigFast.S27N + 1 < tLo2)) = true
      · rw [ite_eq_left hg3] at h27; cases h27
      · rw [ite_eq_right hg3] at h27
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hg3
        have htHi_le : tHi2 ≤ (3 * TrigFast.S27N) / 2 + 1 := by omega
        have htLo_le : tLo2 ≤ (3 * TrigFast.S27N) / 2 + 1 := by omega
        unfold TrigFast.matrixLeafFast27Body at h27
        rcases h_zl : TrigFast.zl27Bounds dlLo dlHi vlLo vlHi tLo1 tLo2 with ⟨lowLo, lowHi⟩
        rw [h_zl] at h27
        dsimp only at h27
        have hzl := zl27Bounds_sound hC1 hT htLo0 htLo_le hdl hvl htl hvl0
        rw [h_zl] at hzl
        set low := TrigFast.zlFastCached C1 T
        set high := TrigFast.zuFastCached C1 T
        have hlowD : 0 < low.den := (zlFastCached_spec hC1 hT).1
        have hhighD : 0 < high.den := (zuFastCached_spec hC1 hT).1
        by_cases h4l : 4 * TrigFast.S27N < lowLo
        · rw [ite_eq_left h4l] at h27
          have hlt4 : 4 < toRat low := by
            have h1 : 4 * (TrigFast.S27N : ℚ) < (lowLo : ℚ) := by exact_mod_cast h4l
            exact lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 hzl.1) (le_of_lt hS27q)
          have hq4 : Q.lt ⟨4, 1⟩ low = true := (q_lt_iff h4d hlowD).mpr (by simpa [toRat] using hlt4)
          cases h27
          have hq4' : Q.lt ⟨4, 1⟩ (Q.addRaw C1.dlSq (Q.mulRaw C1.vwLo4 (TrigFast.sinSqLoCached (Q.half T.lo)))) = true := by
            dsimp [low, TrigFast.zlFastCached] at hq4; exact hq4
          unfold TrigFast.matrixLeafFastExact
          rw [ite_eq_left hq4']
        · rw [ite_eq_right h4l] at h27
          by_cases h4h : 4 * TrigFast.S27N < lowHi
          · rw [ite_eq_left h4h] at h27; cases h27
          · rw [ite_eq_right h4h] at h27
            have hlow_le4 : toRat low ≤ 4 := by
              have h1 : (lowHi : ℚ) ≤ 4 * (TrigFast.S27N : ℚ) := by exact_mod_cast (by omega : lowHi ≤ 4 * TrigFast.S27N)
              exact le_of_mul_le_mul_right (le_trans (le_of_lt hzl.2) h1) hS27q
            have hlow_nn : 0 ≤ toRat low := by
              have : (0 : ℚ) ≤ (lowLo : ℚ) := by exact_mod_cast Nat.zero_le lowLo
              exact nonneg_of_mul_nonneg_left (le_trans this hzl.1) hS27q
            have hq4F : Q.lt ⟨4, 1⟩ low = false := by
              apply Bool.eq_false_iff.mpr; intro ht
              have hlt := (q_lt_iff h4d hlowD).mp ht
              have hlt' : 4 < toRat low := by simpa [toRat] using hlt
              linarith only [hlt', hlow_le4]
            rcases h_zu : TrigFast.zu27Bounds duLo duHi vhLo vhHi tHi1 tHi2 with ⟨hiLo, hiHi⟩
            rw [h_zu] at h27
            dsimp only at h27
            have hzu := zu27Bounds_sound hC1 hT htHi0 htHi_le hdu hvh hth hvh0
            rw [h_zu] at hzu
            set lHi := min (4 * TrigFast.S27N) lowHi
            set hLo := min (4 * TrigFast.S27N) hiLo
            set hHi := min (4 * TrigFast.S27N) hiHi
            by_cases hbad : (decide (hHi < hLo) || decide (lHi < lowLo)) = true
            · rw [ite_eq_left hbad] at h27; cases h27
            · rw [ite_eq_right hbad] at h27
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hbad
              have hhigh_nn : 0 ≤ toRat high := by
                have : (0 : ℚ) ≤ (hiLo : ℚ) := by exact_mod_cast Nat.zero_le hiLo
                exact nonneg_of_mul_nonneg_left (le_trans this hzu.1) hS27q
              have hlH' : toRat low * (TrigFast.S27N : ℚ) ≤ (lHi : ℚ) := by
                dsimp [lHi]; rw [Nat.cast_min]
                have h4eq : toRat low * (TrigFast.S27N : ℚ) ≤ ((4 * TrigFast.S27N : Nat) : ℚ) := by
                  have hq := mul_le_mul_of_nonneg_right hlow_le4 (le_of_lt hS27q)
                  rw [Nat.cast_mul]; norm_num; exact hq
                exact le_min h4eq (le_of_lt hzl.2)
              have hhL' : (hLo : ℚ) ≤ toRat (Q.min ⟨4, 1⟩ high) * (TrigFast.S27N : ℚ) := by
                rw [toRat_min h4d hhighD, min_mul_of_nonneg _ _ (le_of_lt hS27q)]
                dsimp [hLo]; rw [Nat.cast_min]; exact min_le_min (by norm_num [toRat]) hzu.1
              have hhH' : toRat (Q.min ⟨4, 1⟩ high) * (TrigFast.S27N : ℚ) ≤ (hHi : ℚ) := by
                rw [toRat_min h4d hhighD, min_mul_of_nonneg _ _ (le_of_lt hS27q)]
                dsimp [hHi]; rw [Nat.cast_min]; exact min_le_min (by norm_num [toRat]) (le_of_lt hzu.2)
              have hres := matrixLeafFast27Tail_sound hr hr0 hi hT hTle htHi0 htHi_le hth hvhalf0 hC1
                hlowD hhighD hlow_nn hlow_le4 hhigh_nn hzl.1 hlH' (Nat.min_le_left _ _) hbad.2
                hhL' hhH' (Nat.min_le_left _ _) hbad.1 h27
              have hq4F' : Q.lt ⟨4, 1⟩ (Q.addRaw C1.dlSq (Q.mulRaw C1.vwLo4 (TrigFast.sinSqLoCached (Q.half T.lo)))) ≠ true := by
                intro ht
                have : Q.lt ⟨4, 1⟩ low = true := ht
                rw [hq4F] at this; exact Bool.false_ne_true this
              unfold TrigFast.matrixLeafFastExact
              rw [ite_eq_right hq4F']
              exact hres

private theorem marketTestFast27Fc_sound {L H rateQ topQ : Q}
    (hL : 0 < L.den) (hH : 0 < H.den) (hr : 0 < rateQ.den) (htopD : 0 < topQ.den)
    (_hr0 : 0 ≤ rateQ.num)
    (hL0 : 0 ≤ toRat L) (hL4 : toRat L ≤ 4) (hH0 : 0 ≤ toRat H)
    {rate1 rate2 : Nat} {topLo topHi : Int} {ba : TrigFast.BandAngles27} {res : Bool}
    (hr_bnd : (rate1 : ℚ) ≤ toRat rateQ * (TrigFast.S27N : ℚ) ∧ toRat rateQ * (TrigFast.S27N : ℚ) < (rate2 : ℚ))
    (htop_bnd : (topLo : ℚ) ≤ toRat topQ * (TrigFast.S27N : ℚ) ∧ toRat topQ * (TrigFast.S27N : ℚ) ≤ (topHi : ℚ))
    (hcLoL : (ba.cLo1 : ℚ) ≤ toRat (TrigFast.proposeBandFast L H).cLo * (TrigFast.S27N : ℚ))
    (hcHiL : (ba.cHi1 : ℚ) ≤ toRat (TrigFast.proposeBandFast L H).cHi * (TrigFast.S27N : ℚ))
    (hcHiH : toRat (TrigFast.proposeBandFast L H).cHi * (TrigFast.S27N : ℚ) < (ba.cHi2 : ℚ))
    (hcuL : (ba.cu1 : ℚ) ≤ toRat (TrigFast.proposeBandFast L H).cu * (TrigFast.S27N : ℚ))
    (hcuH : toRat (TrigFast.proposeBandFast L H).cu * (TrigFast.S27N : ℚ) < (ba.cu2 : ℚ))
    (haLoL : (ba.aLo1 : ℚ) ≤ toRat (TrigFast.proposeBandFast L H).aLo * (TrigFast.S27N : ℚ))
    (haLoH : toRat (TrigFast.proposeBandFast L H).aLo * (TrigFast.S27N : ℚ) ≤ (ba.aLo2 : ℚ))
    (haHiL : (ba.aHi1 : ℚ) ≤ toRat (TrigFast.proposeBandFast L H).aHi * (TrigFast.S27N : ℚ))
    (haHiH : toRat (TrigFast.proposeBandFast L H).aHi * (TrigFast.S27N : ℚ) ≤ (ba.aHi2 : ℚ))
    (hfc : TrigFast.marketTestFast27Fc rate1 rate2 topLo topHi ba = some res) :
    let b := TrigFast.proposeBandFast L H
    let fc := Q.max (Q.addRaw (Q.mulRaw ⟨2, 1⟩ (Q.mulRaw b.cu b.cHi)) (Q.mulRaw rateQ (Q.mulRaw ⟨2, 1⟩ b.aHi)))
      (Q.mulRaw rateQ ⟨3927, 1250⟩)
    res = (Q.le fc topQ && TrigFast.validBandFast b) := by
  have hS27pos : 0 < TrigFast.S27N := by decide
  have hS27q : (0 : ℚ) < (TrigFast.S27N : ℚ) := by exact_mod_cast hS27pos
  have h2d : 0 < (⟨2, 1⟩ : Q).den := by decide
  have hpid : 0 < (⟨3927, 1250⟩ : Q).den := by decide
  set b := TrigFast.proposeBandFast L H
  obtain ⟨hbV, _⟩ := proposeBandFast_spec hL hH
  have hsp_eq : toRat ⟨3927, 1250⟩ = (3927 / 1250 : ℚ) := by norm_num [toRat]
  have hsp_bnd : (TrigFast.shortPi27LoN : ℚ) ≤ (3927 / 1250 : ℚ) * (TrigFast.S27N : ℚ) ∧
      (3927 / 1250 : ℚ) * (TrigFast.S27N : ℚ) ≤ (TrigFast.shortPi27HiN : ℚ) := by
    norm_num [TrigFast.shortPi27LoN, TrigFast.shortPi27HiN, TrigFast.S27N]
  set fc := Q.max (Q.addRaw (Q.mulRaw ⟨2, 1⟩ (Q.mulRaw b.cu b.cHi)) (Q.mulRaw rateQ (Q.mulRaw ⟨2, 1⟩ b.aHi)))
    (Q.mulRaw rateQ ⟨3927, 1250⟩)
  have hfcD : 0 < fc.den := max_den_pos
    (addRaw_den_pos (mulRaw_den_pos h2d (mulRaw_den_pos hbV.2.2.1 hbV.2.2.2.2.1))
      (mulRaw_den_pos hr (mulRaw_den_pos h2d hbV.2.2.2.2.2.2)))
    (mulRaw_den_pos hr hpid)
  have hfc_eq : toRat fc = max (2 * (toRat b.cu * toRat b.cHi) + toRat rateQ * (2 * toRat b.aHi))
      (toRat rateQ * (3927 / 1250 : ℚ)) := by
    dsimp [fc]
    rw [toRat_max
          (addRaw_den_pos (mulRaw_den_pos h2d (mulRaw_den_pos hbV.2.2.1 hbV.2.2.2.2.1))
            (mulRaw_den_pos hr (mulRaw_den_pos h2d hbV.2.2.2.2.2.2)))
          (mulRaw_den_pos hr hpid),
        toRat_addRaw (mulRaw_den_pos h2d (mulRaw_den_pos hbV.2.2.1 hbV.2.2.2.2.1))
          (mulRaw_den_pos hr (mulRaw_den_pos h2d hbV.2.2.2.2.2.2)),
        toRat_mulRaw h2d (mulRaw_den_pos hbV.2.2.1 hbV.2.2.2.2.1),
        toRat_mulRaw hbV.2.2.1 hbV.2.2.2.2.1,
        toRat_mulRaw hr (mulRaw_den_pos h2d hbV.2.2.2.2.2.2),
        toRat_mulRaw h2d hbV.2.2.2.2.2.2,
        toRat_mulRaw hr hpid, hsp_eq]
    norm_num [toRat]
    dsimp only [b]
  have hcc := mul_div27_bounds (a := 2 * toRat b.cu) (a1 := 2 * ba.cu1) (a2 := 2 * ba.cu2) (b1 := ba.cHi1) (b2 := ba.cHi2)
    (by push_cast; linarith only [hcuL]) (by push_cast; linarith only [hcuH]) hcHiL (le_of_lt hcHiH)
  have hra := mul_div27_bounds (a := 2 * toRat rateQ) (a1 := 2 * rate1) (a2 := 2 * rate2) (b1 := ba.aHi1) (b2 := ba.aHi2)
    (by push_cast; linarith only [hr_bnd.1]) (by push_cast; linarith only [hr_bnd.2]) haHiL haHiH
  have hrp := mul_div27_bounds hr_bnd.1 (le_of_lt hr_bnd.2) hsp_bnd.1 hsp_bnd.2
  have hassoc1 : 2 * (toRat b.cu * toRat b.cHi) * (TrigFast.S27N : ℚ) =
      2 * toRat b.cu * toRat b.cHi * (TrigFast.S27N : ℚ) := by ring
  have hassoc2 : toRat rateQ * (2 * toRat b.aHi) * (TrigFast.S27N : ℚ) =
      2 * toRat rateQ * toRat b.aHi * (TrigFast.S27N : ℚ) := by ring
  have hed2 (a b d : Nat) : ((((2 : Int) * (a : Int) * (b : Int) / (d : Int) : Int)) : ℚ) =
      ((2 * a * b / d : Nat) : ℚ) := by
    have h0 : ((2 : Int) * (a : Int) * (b : Int)) = ((2 * a * b : Nat) : Int) := by push_cast; rfl
    rw [h0, ← Int.natCast_ediv, Int.cast_natCast]
  have hed1 (a b d : Nat) : ((((a : Int) * (b : Int) / (d : Int) : Int)) : ℚ) =
      ((a * b / d : Nat) : ℚ) := by
    have h0 : ((a : Int) * (b : Int)) = ((a * b : Nat) : Int) := by push_cast; rfl
    rw [h0, ← Int.natCast_ediv, Int.cast_natCast]
  unfold TrigFast.marketTestFast27Fc at hfc
  set fcLo : Int := ((max ((2 * ba.cu1 * ba.cHi1) / TrigFast.S27N + (2 * rate1 * ba.aHi1) / TrigFast.S27N)
    ((rate1 * TrigFast.shortPi27LoN) / TrigFast.S27N)) : Int)
  set fcHi : Int := ((max ((2 * ba.cu2 * ba.cHi2) / TrigFast.S27N + 1 + (2 * rate2 * ba.aHi2) / TrigFast.S27N + 1)
    ((rate2 * TrigFast.shortPi27HiN) / TrigFast.S27N + 1)) : Int)
  have hfc_bnd : (fcLo : ℚ) ≤ toRat fc * (TrigFast.S27N : ℚ) ∧
      toRat fc * (TrigFast.S27N : ℚ) ≤ (fcHi : ℚ) := by
    rw [hfc_eq, max_mul_of_nonneg _ _ (le_of_lt hS27q)]
    simp only [add_mul]
    dsimp [fcLo, fcHi]; push_cast; simp only [hed2, hed1]
    constructor
    · exact max_le_max (by linarith only [hcc.1, hra.1, hassoc1, hassoc2]) (by linarith only [hrp.1])
    · exact max_le_max
        (by have h1 := hcc.2; have h2 := hra.2; push_cast at h1 h2; linarith only [h1, h2, hassoc1, hassoc2])
        (by have h3 := hrp.2; push_cast at h3; linarith only [h3])
  exact leafPriceCosCheck27_sound hL hH hfcD htopD hL0 hL4 hH0
    hcLoL hcHiH haLoL haLoH haHiL haHiH hfc_bnd htop_bnd hfc

private theorem marketTestFast27Ceil_sound {L H rateQ topQ lowSq : Q}
    (hL : 0 < L.den) (hH : 0 < H.den) (hr : 0 < rateQ.den) (htopD : 0 < topQ.den)
    (hlowSqD : 0 < lowSq.den) (hr0 : 0 ≤ rateQ.num)
    (hL0 : 0 ≤ toRat L) (hL4 : toRat L ≤ 4) (hH0 : 0 ≤ toRat H)
    (hblo_eq : toRat (TrigFast.proposeBandFast L H).loSq = toRat lowSq / 4)
    {lowSqLo lowSqHi rate1 rate2 : Nat} {topLo topHi : Int} {ba : TrigFast.BandAngles27} {res : Bool}
    (hlowSq_bnd : (lowSqLo : ℚ) ≤ toRat lowSq * (TrigFast.S27N : ℚ) ∧
      toRat lowSq * (TrigFast.S27N : ℚ) ≤ (lowSqHi : ℚ) ∧ 0 ≤ toRat lowSq ∧ lowSqHi ≤ 16 * TrigFast.S27N)
    (hr_bnd : (rate1 : ℚ) ≤ toRat rateQ * (TrigFast.S27N : ℚ) ∧ toRat rateQ * (TrigFast.S27N : ℚ) < (rate2 : ℚ))
    (htop_bnd : (topLo : ℚ) ≤ toRat topQ * (TrigFast.S27N : ℚ) ∧ toRat topQ * (TrigFast.S27N : ℚ) ≤ (topHi : ℚ))
    (hcLoL : (ba.cLo1 : ℚ) ≤ toRat (TrigFast.proposeBandFast L H).cLo * (TrigFast.S27N : ℚ))
    (_hcLo1 : ba.cLo1 ≤ TrigFast.S27N)
    (hcLoH : toRat (TrigFast.proposeBandFast L H).cLo * (TrigFast.S27N : ℚ) < (ba.cLo2 : ℚ))
    (hcHiL : (ba.cHi1 : ℚ) ≤ toRat (TrigFast.proposeBandFast L H).cHi * (TrigFast.S27N : ℚ))
    (hcHiH : toRat (TrigFast.proposeBandFast L H).cHi * (TrigFast.S27N : ℚ) < (ba.cHi2 : ℚ))
    (hcuL : (ba.cu1 : ℚ) ≤ toRat (TrigFast.proposeBandFast L H).cu * (TrigFast.S27N : ℚ))
    (hcuH : toRat (TrigFast.proposeBandFast L H).cu * (TrigFast.S27N : ℚ) < (ba.cu2 : ℚ))
    (haLoL : (ba.aLo1 : ℚ) ≤ toRat (TrigFast.proposeBandFast L H).aLo * (TrigFast.S27N : ℚ))
    (haLoH : toRat (TrigFast.proposeBandFast L H).aLo * (TrigFast.S27N : ℚ) ≤ (ba.aLo2 : ℚ))
    (haHiL : (ba.aHi1 : ℚ) ≤ toRat (TrigFast.proposeBandFast L H).aHi * (TrigFast.S27N : ℚ))
    (haHiH : toRat (TrigFast.proposeBandFast L H).aHi * (TrigFast.S27N : ℚ) ≤ (ba.aHi2 : ℚ))
    (hceil : TrigFast.marketTestFast27Ceil lowSqLo lowSqHi rate1 rate2 topLo topHi ba = some res) :
    res = Interval.bridgePriceCheck rateQ (Trig.lowerRoot (Q.max Q.zero lowSq)) topQ
      (TrigFast.proposeBandFast L H) := by
  have hS27pos : 0 < TrigFast.S27N := by decide
  have hS27q : (0 : ℚ) < (TrigFast.S27N : ℚ) := by exact_mod_cast hS27pos
  have h0d : 0 < Q.zero.den := by decide
  have h4d : 0 < (⟨4, 1⟩ : Q).den := by decide
  set b := TrigFast.proposeBandFast L H
  obtain ⟨hbV, hbR⟩ := proposeBandFast_spec hL hH
  have hsp_bnd : (TrigFast.shortPi27LoN : ℚ) ≤ (3927 / 1250 : ℚ) * (TrigFast.S27N : ℚ) ∧
      (3927 / 1250 : ℚ) * (TrigFast.S27N : ℚ) ≤ (TrigFast.shortPi27HiN : ℚ) := by
    norm_num [TrigFast.shortPi27LoN, TrigFast.shortPi27HiN, TrigFast.S27N]
  set dPos := Q.max Q.zero lowSq
  have hdPosD : 0 < dPos.den := max_den_pos h0d hlowSqD
  have hdPos_eq : toRat dPos = toRat lowSq := by
    rw [toRat_max h0d hlowSqD, toRat_zero, max_eq_right hlowSq_bnd.2.2.1]
  set dlVal := Trig.lowerRoot dPos
  have hdlD : 0 < dlVal.den := lowerRoot_den_pos dPos
  have hdl_bnd := sqrt27_lowerRoot_spec hdPosD (hdPos_eq ▸ hlowSq_bnd.2.2.1)
    hlowSq_bnd.2.2.2 (hdPos_eq ▸ hlowSq_bnd.1) (hdPos_eq ▸ hlowSq_bnd.2.1)
  unfold TrigFast.marketTestFast27Ceil at hceil
  rcases h_dl : TrigFast.sqrt27Nat lowSqLo lowSqHi with ⟨dl1, dl2⟩
  rw [h_dl] at hceil hdl_bnd
  dsimp only at hceil hdl_bnd
  have hdl_nn : 0 ≤ toRat dlVal := by
    have : (0 : ℚ) ≤ (dl1 : ℚ) := by exact_mod_cast Nat.zero_le dl1
    exact nonneg_of_mul_nonneg_left (le_trans this hdl_bnd.1) hS27q
  have hdl_sq_le : toRat dlVal ^ 2 ≤ 4 * toRat b.loSq := by
    have hdl_root : toRat dlVal ^ 2 ≤ toRat dPos := by
      rw [toRat_lowerRoot hdPosD]
      unfold DiskCovering.N29.Lower.Classification.TenInnerRadial.lowerRoot Trig.lowerRootNat
      dsimp only
      have hhrs : (0 : ℚ) < (DiskCovering.N29.Lower.Classification.TenInnerRadial.rootScale : ℚ) := by
        norm_num [DiskCovering.N29.Lower.Classification.TenInnerRadial.rootScale]
      set q := toRat dPos
      set rsI : Int := (Trig.rootScale : Int)
      set W := ((q.num * (rsI * rsI)) / (q.den : Int)).toNat
      have hxdI : (0 : Int) < (q.den : Int) := Int.natCast_pos.mpr q.den_pos
      have hxdQ : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
      have hq_nn : 0 ≤ q := hdPos_eq ▸ hlowSq_bnd.2.2.1
      have hxn : 0 ≤ q.num := Rat.num_nonneg.mpr hq_nn
      have hW_nn : 0 ≤ (q.num * (rsI * rsI)) / (q.den : Int) :=
        Int.ediv_nonneg (mul_nonneg hxn (by positivity)) (le_of_lt hxdI)
      have hW_int : (W : Int) = (q.num * (rsI * rsI)) / (q.den : Int) :=
        Int.toNat_of_nonneg hW_nn
      have hW_le : (W : ℚ) ≤ q * ((DiskCovering.N29.Lower.Classification.TenInnerRadial.rootScale : ℚ) * (DiskCovering.N29.Lower.Classification.TenInnerRadial.rootScale : ℚ)) := by
        have h1 := Int.ediv_mul_le (q.num * (rsI * rsI)) (ne_of_gt hxdI)
        rw [← hW_int] at h1
        have hrs_eq : (rsI : ℚ) = (DiskCovering.N29.Lower.Classification.TenInnerRadial.rootScale : ℚ) := by
          norm_num [rsI, Trig.rootScale, DiskCovering.N29.Lower.Classification.TenInnerRadial.rootScale]
        have h1q : (W : ℚ) * (q.den : ℚ) ≤ (q.num : ℚ) * ((rsI : ℚ) * (rsI : ℚ)) := by exact_mod_cast h1
        rw [hrs_eq] at h1q
        have hqd : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
        rw [hqd, div_mul_eq_mul_div, le_div_iff₀ hxdQ]; exact h1q
      have hsq : Nat.sqrt W ^ 2 ≤ W := by
        have h := Nat.sqrt_le W; rw [← sq] at h; exact h
      have hsqW : (Nat.sqrt W : ℚ) ^ 2 ≤ (W : ℚ) := by exact_mod_cast hsq
      change ((Nat.sqrt W : ℚ) / (DiskCovering.N29.Lower.Classification.TenInnerRadial.rootScale : ℚ)) ^ 2 ≤ q
      have hrs_sq : (DiskCovering.N29.Lower.Classification.TenInnerRadial.rootScale : ℚ) ^ 2 =
          (DiskCovering.N29.Lower.Classification.TenInnerRadial.rootScale : ℚ) * (DiskCovering.N29.Lower.Classification.TenInnerRadial.rootScale : ℚ) := sq _
      rw [div_pow, div_le_iff₀ (pow_pos hhrs 2), hrs_sq]; linarith only [hsqW, hW_le]
    rw [hblo_eq, ← hdPos_eq]; linarith only [hdl_root]
  set ceilQ := Interval.bridgePriceCeiling rateQ b dlVal
  have hceilD : 0 < ceilQ.den := bridgePriceCeiling_den_pos hr hbV hdlD
  have hceil_eq : toRat ceilQ = max (2 * (toRat b.cu * toRat b.cHi) + toRat rateQ * (2 * toRat b.aHi))
      (max (toRat rateQ * (3927 / 1250 : ℚ))
        (if 2 < toRat dlVal then
          toRat rateQ * (2 * (3927 / 1250 : ℚ) - 2 * toRat b.aLo) -
            (toRat dlVal - 2) * toRat dlVal * toRat b.cLo / 2
         else toRat rateQ * (2 * (3927 / 1250 : ℚ)))) := by
    rw [toRat_bridgePriceCeiling hr hbV hdlD]
    unfold B17.Bridge.Classification.SeventeenBridgeCorner.Price.ceiling toBand
    dsimp only; congr 1; ring
  have hcc := mul_div27_bounds (a := 2 * toRat b.cu) (a1 := 2 * ba.cu1) (a2 := 2 * ba.cu2) (b1 := ba.cHi1) (b2 := ba.cHi2)
    (by push_cast; linarith only [hcuL]) (by push_cast; linarith only [hcuH]) hcHiL (le_of_lt hcHiH)
  have hra := mul_div27_bounds (a := 2 * toRat rateQ) (a1 := 2 * rate1) (a2 := 2 * rate2) (b1 := ba.aHi1) (b2 := ba.aHi2)
    (by push_cast; linarith only [hr_bnd.1]) (by push_cast; linarith only [hr_bnd.2]) haHiL haHiH
  have hrp := mul_div27_bounds hr_bnd.1 (le_of_lt hr_bnd.2) hsp_bnd.1 hsp_bnd.2
  have hr2p := mul_div27_bounds hr_bnd.1 (le_of_lt hr_bnd.2)
    (b := 2 * (3927 / 1250 : ℚ)) (b1 := 2 * TrigFast.shortPi27LoN) (b2 := 2 * TrigFast.shortPi27HiN)
    (by push_cast; linarith only [hsp_bnd.1]) (by push_cast; linarith only [hsp_bnd.2])
  set frontLo : Int := (((2 * ba.cu1 * ba.cHi1) / TrigFast.S27N + (2 * rate1 * ba.aHi1) / TrigFast.S27N : Nat) : Int)
  set frontHi : Int := (((2 * ba.cu2 * ba.cHi2) / TrigFast.S27N + 1 + (2 * rate2 * ba.aHi2) / TrigFast.S27N + 1 : Nat) : Int)
  set midLo : Int := (((rate1 * TrigFast.shortPi27LoN) / TrigFast.S27N : Nat) : Int)
  set midHi : Int := (((rate2 * TrigFast.shortPi27HiN) / TrigFast.S27N + 1 : Nat) : Int)
  set tailSpan1 : Int := (2 * (TrigFast.shortPi27LoN : Int)) - 2 * (ba.aLo2 : Int)
  set tailSpan2 : Int := (2 * (TrigFast.shortPi27HiN : Int)) - 2 * (ba.aLo1 : Int)
  have htailLo : (tailSpan1 : ℚ) ≤ (2 * (3927 / 1250 : ℚ) - 2 * toRat b.aLo) * (TrigFast.S27N : ℚ) := by
    dsimp [tailSpan1]; push_cast; linarith only [hsp_bnd.1, haLoH]
  have htailHi : (2 * (3927 / 1250 : ℚ) - 2 * toRat b.aLo) * (TrigFast.S27N : ℚ) ≤ (tailSpan2 : ℚ) := by
    dsimp [tailSpan2]; push_cast; linarith only [hsp_bnd.2, haLoL]
  have hrateQ0 : 0 ≤ toRat rateQ := (q_num_nonneg_iff hr).mp hr0
  have hrmulLo := mul27NNLo_le hrateQ0 hr_bnd.1 (le_of_lt hr_bnd.2) htailLo htailHi
  have hrmulHi := mul27NNHi_ge hrateQ0 hr_bnd.1 (le_of_lt hr_bnd.2) htailLo htailHi
  set backVal := if 2 < toRat dlVal then
    toRat rateQ * (2 * (3927 / 1250 : ℚ) - 2 * toRat b.aLo) - (toRat dlVal - 2) * toRat dlVal * toRat b.cLo / 2
    else toRat rateQ * (2 * (3927 / 1250 : ℚ))
  set backLo : Int :=
    if dl2 ≤ 2 * TrigFast.S27N then (((rate1 * (2 * TrigFast.shortPi27LoN)) / TrigFast.S27N : Nat) : Int)
    else
      let subTerm : Int := ((((((dl2 - 2 * TrigFast.S27N) * dl2) / TrigFast.S27N + 1) * ba.cLo2) / (2 * TrigFast.S27N) + 1 : Nat) : Int)
      min (((rate1 * (2 * TrigFast.shortPi27LoN)) / TrigFast.S27N : Nat) : Int)
        (TrigFast.mul27NNLo rate1 rate2 tailSpan1 tailSpan2 - subTerm)
  set backHi : Int :=
    if 2 * TrigFast.S27N < dl1 then
      let subTerm : Int := ((((((dl1 - 2 * TrigFast.S27N) * dl1) / TrigFast.S27N) * ba.cLo1) / (2 * TrigFast.S27N) : Nat) : Int)
      TrigFast.mul27NNHi rate1 rate2 tailSpan1 tailSpan2 - subTerm
    else (((rate2 * (2 * TrigFast.shortPi27HiN)) / TrigFast.S27N + 1 : Nat) : Int)
  have hbackLo_le : (backLo : ℚ) ≤ backVal * (TrigFast.S27N : ℚ) := by
    have hlo_div_eq :
        ((((rate1 : Int) * (2 * (TrigFast.shortPi27LoN : Int))) / (TrigFast.S27N : Int) : Int) : ℚ) =
          ((rate1 * (2 * TrigFast.shortPi27LoN) / TrigFast.S27N : Nat) : ℚ) := by
      have h0 : (rate1 : Int) * (2 * (TrigFast.shortPi27LoN : Int)) = ((rate1 * (2 * TrigFast.shortPi27LoN) : Nat) : Int) := by
        push_cast; rfl
      rw [h0, ← Int.natCast_ediv, Int.cast_natCast]
    have hsub2_eq :
        (((((↑(dl2 - 2 * TrigFast.S27N) * (dl2 : Int)) / (TrigFast.S27N : Int) + 1) * (ba.cLo2 : Int)) /
            (2 * (TrigFast.S27N : Int)) + 1 : Int) : ℚ) =
          ((((((dl2 - 2 * TrigFast.S27N) * dl2) / TrigFast.S27N + 1) * ba.cLo2) / (2 * TrigFast.S27N) + 1 : Nat) : ℚ) := by
      have h_add1 (n : Nat) : (n : Int) + 1 = ((n + 1 : Nat) : Int) := by push_cast; rfl
      have h1 : (↑(dl2 - 2 * TrigFast.S27N) : Int) * (dl2 : Int) = (((dl2 - 2 * TrigFast.S27N) * dl2 : Nat) : Int) := by
        push_cast; rfl
      have h2 : (2 : Int) * (TrigFast.S27N : Int) = ((2 * TrigFast.S27N : Nat) : Int) := by push_cast; rfl
      rw [h1, h2, ← Int.natCast_ediv, h_add1, ← Int.natCast_mul, ← Int.natCast_ediv, h_add1, Int.cast_natCast]
    dsimp [backLo, backVal]
    by_cases hdl2 : dl2 ≤ 2 * TrigFast.S27N
    · rw [ite_eq_left hdl2]
      have hle2 : toRat dlVal ≤ 2 :=
        le_of_mul_le_mul_right (le_trans (le_of_lt hdl_bnd.2.1) (by exact_mod_cast hdl2)) hS27q
      rw [ite_eq_right (not_lt.mpr hle2), hlo_div_eq]
      exact hr2p.1
    · rw [ite_eq_right hdl2]
      by_cases hgt2 : 2 < toRat dlVal
      · rw [ite_eq_left hgt2, sub_mul]
        refine le_trans (Int.cast_le.mpr (Int.min_le_right _ _)) ?_
        have h2S : (0 : ℚ) < 2 * (TrigFast.S27N : ℚ) := by positivity
        have hsub_ge : ((toRat dlVal - 2) * toRat dlVal * toRat b.cLo / 2) * (TrigFast.S27N : ℚ) ≤
            ((((((dl2 - 2 * TrigFast.S27N) * dl2) / TrigFast.S27N + 1) * ba.cLo2) / (2 * TrigFast.S27N) + 1 : Nat) : ℚ) := by
          have hlt1 : (toRat dlVal - 2) * toRat dlVal * (TrigFast.S27N : ℚ) <
              (((dl2 - 2 * TrigFast.S27N) * dl2 / TrigFast.S27N + 1 : Nat) : ℚ) := by
            have hdv := nat_lt_div_add_one_mul ((dl2 - 2 * TrigFast.S27N) * dl2) hS27pos
            have hdvQ : ((dl2 - 2 * TrigFast.S27N : Nat) : ℚ) * (dl2 : ℚ) <
                (((dl2 - 2 * TrigFast.S27N) * dl2 / TrigFast.S27N + 1 : Nat) : ℚ) * (TrigFast.S27N : ℚ) := by
              exact_mod_cast hdv
            have hsub_eq : ((dl2 - 2 * TrigFast.S27N : Nat) : ℚ) = (dl2 : ℚ) - 2 * (TrigFast.S27N : ℚ) := by
              rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
            rw [hsub_eq] at hdvQ
            have hm1 : ((toRat dlVal - 2) * (TrigFast.S27N : ℚ)) * (toRat dlVal * (TrigFast.S27N : ℚ)) <
                ((dl2 : ℚ) - 2 * (TrigFast.S27N : ℚ)) * (dl2 : ℚ) := by
              have hdl2_gt : 2 * (TrigFast.S27N : ℚ) < (dl2 : ℚ) := by
                exact_mod_cast (by omega : 2 * TrigFast.S27N < dl2)
              apply mul_lt_mul'
              · linarith only [hdl_bnd.2.1]
              · exact hdl_bnd.2.1
              · exact mul_nonneg hdl_nn (le_of_lt hS27q)
              · linarith only [hdl2_gt]
            have hm_eq1 : ((toRat dlVal - 2) * (TrigFast.S27N : ℚ)) * (toRat dlVal * (TrigFast.S27N : ℚ)) =
                ((toRat dlVal - 2) * toRat dlVal * (TrigFast.S27N : ℚ)) * (TrigFast.S27N : ℚ) := by ring
            exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hm_eq1.symm.le (lt_trans hm1 hdvQ)) (le_of_lt hS27q)
          have hm2 : (((toRat dlVal - 2) * toRat dlVal) * (TrigFast.S27N : ℚ)) * (toRat b.cLo * (TrigFast.S27N : ℚ)) ≤
              (((dl2 - 2 * TrigFast.S27N) * dl2 / TrigFast.S27N + 1 : Nat) : ℚ) * (ba.cLo2 : ℚ) :=
            mul_le_mul (le_of_lt hlt1) (le_of_lt hcLoH) (le_trans (by exact_mod_cast Nat.zero_le _) hcLoL) (by positivity)
          have hdv2 : ((((dl2 - 2 * TrigFast.S27N) * dl2 / TrigFast.S27N + 1) * ba.cLo2 : Nat) : ℚ) <
              (((((dl2 - 2 * TrigFast.S27N) * dl2 / TrigFast.S27N + 1) * ba.cLo2 / (2 * TrigFast.S27N) + 1 : Nat) : ℚ)) * (2 * (TrigFast.S27N : ℚ)) := by
            exact_mod_cast nat_lt_div_add_one_mul _ (by decide : 0 < 2 * TrigFast.S27N)
          rw [Nat.cast_mul] at hdv2
          have hm_eq2 : (((toRat dlVal - 2) * toRat dlVal) * (TrigFast.S27N : ℚ)) * (toRat b.cLo * (TrigFast.S27N : ℚ)) =
              (((toRat dlVal - 2) * toRat dlVal * toRat b.cLo / 2) * (TrigFast.S27N : ℚ)) * (2 * (TrigFast.S27N : ℚ)) := by ring
          exact le_of_lt (lt_of_mul_lt_mul_right (lt_of_le_of_lt (le_trans hm_eq2.symm.le hm2) hdv2) (le_of_lt h2S))
        rw [Int.cast_sub, hsub2_eq]
        linarith only [hrmulLo, hsub_ge]
      · rw [ite_eq_right hgt2]
        refine le_trans (Int.cast_le.mpr (Int.min_le_left _ _)) ?_
        rw [hlo_div_eq]
        exact hr2p.1
  have hbackHi_ge : backVal * (TrigFast.S27N : ℚ) ≤ (backHi : ℚ) := by
    have hhi_div_eq :
        ((((rate2 : Int) * (2 * (TrigFast.shortPi27HiN : Int))) / (TrigFast.S27N : Int) + 1 : Int) : ℚ) =
          ((rate2 * (2 * TrigFast.shortPi27HiN) / TrigFast.S27N + 1 : Nat) : ℚ) := by
      have h_add1 (n : Nat) : (n : Int) + 1 = ((n + 1 : Nat) : Int) := by push_cast; rfl
      have h0 : (rate2 : Int) * (2 * (TrigFast.shortPi27HiN : Int)) = ((rate2 * (2 * TrigFast.shortPi27HiN) : Nat) : Int) := by
        push_cast; rfl
      rw [h0, ← Int.natCast_ediv, h_add1, Int.cast_natCast]
    have hsub1_eq :
        (((((↑(dl1 - 2 * TrigFast.S27N) * (dl1 : Int)) / (TrigFast.S27N : Int)) * (ba.cLo1 : Int)) /
            (2 * (TrigFast.S27N : Int)) : Int) : ℚ) =
          ((((((dl1 - 2 * TrigFast.S27N) * dl1) / TrigFast.S27N) * ba.cLo1) / (2 * TrigFast.S27N) : Nat) : ℚ) := by
      have h1 : (↑(dl1 - 2 * TrigFast.S27N) : Int) * (dl1 : Int) = (((dl1 - 2 * TrigFast.S27N) * dl1 : Nat) : Int) := by
        push_cast; rfl
      have h2 : (2 : Int) * (TrigFast.S27N : Int) = ((2 * TrigFast.S27N : Nat) : Int) := by push_cast; rfl
      rw [h1, h2, ← Int.natCast_ediv, ← Int.natCast_mul, ← Int.natCast_ediv, Int.cast_natCast]
    dsimp [backHi, backVal]
    by_cases hdl1 : 2 * TrigFast.S27N < dl1
    · rw [ite_eq_left hdl1]
      have hgt2 : 2 < toRat dlVal :=
        lt_of_mul_lt_mul_right (lt_of_lt_of_le (by exact_mod_cast hdl1) hdl_bnd.1) (le_of_lt hS27q)
      rw [ite_eq_left hgt2, sub_mul]
      have h2S : (0 : ℚ) < 2 * (TrigFast.S27N : ℚ) := by positivity
      have hsub_le : (((((dl1 - 2 * TrigFast.S27N) * dl1 / TrigFast.S27N) * ba.cLo1) / (2 * TrigFast.S27N) : Nat) : ℚ) ≤
          ((toRat dlVal - 2) * toRat dlVal * toRat b.cLo / 2) * (TrigFast.S27N : ℚ) := by
        have hdv1 : (((dl1 - 2 * TrigFast.S27N) * dl1 / TrigFast.S27N : Nat) : ℚ) * (TrigFast.S27N : ℚ) ≤
            ((dl1 - 2 * TrigFast.S27N : Nat) : ℚ) * (dl1 : ℚ) := by
          exact_mod_cast Nat.div_mul_le_self _ TrigFast.S27N
        have hsub_eq : ((dl1 - 2 * TrigFast.S27N : Nat) : ℚ) = (dl1 : ℚ) - 2 * (TrigFast.S27N : ℚ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
        rw [hsub_eq] at hdv1
        have hm1 : ((dl1 : ℚ) - 2 * (TrigFast.S27N : ℚ)) * (dl1 : ℚ) ≤
            ((toRat dlVal - 2) * (TrigFast.S27N : ℚ)) * (toRat dlVal * (TrigFast.S27N : ℚ)) :=
          mul_le_mul (by linarith only [hdl_bnd.1]) hdl_bnd.1 (by positivity)
            (mul_nonneg (by linarith only [hgt2]) (le_of_lt hS27q))
        have hle1 : (((dl1 - 2 * TrigFast.S27N) * dl1 / TrigFast.S27N : Nat) : ℚ) ≤
            (toRat dlVal - 2) * toRat dlVal * (TrigFast.S27N : ℚ) := by
          have hm_eq1 : ((toRat dlVal - 2) * (TrigFast.S27N : ℚ)) * (toRat dlVal * (TrigFast.S27N : ℚ)) =
              ((toRat dlVal - 2) * toRat dlVal * (TrigFast.S27N : ℚ)) * (TrigFast.S27N : ℚ) := by ring
          exact le_of_mul_le_mul_right (le_trans hdv1 (le_trans hm1 hm_eq1.le)) hS27q
        have hdv2 : (((((dl1 - 2 * TrigFast.S27N) * dl1 / TrigFast.S27N) * ba.cLo1) / (2 * TrigFast.S27N) : Nat) : ℚ) * (2 * (TrigFast.S27N : ℚ)) ≤
            (((dl1 - 2 * TrigFast.S27N) * dl1 / TrigFast.S27N : Nat) : ℚ) * (ba.cLo1 : ℚ) := by
          exact_mod_cast Nat.div_mul_le_self _ (2 * TrigFast.S27N)
        have hm2 : (((dl1 - 2 * TrigFast.S27N) * dl1 / TrigFast.S27N : Nat) : ℚ) * (ba.cLo1 : ℚ) ≤
            ((toRat dlVal - 2) * toRat dlVal * (TrigFast.S27N : ℚ)) * (toRat b.cLo * (TrigFast.S27N : ℚ)) :=
          mul_le_mul hle1 hcLoL (by positivity) (by positivity)
        have hm_eq2 : ((toRat dlVal - 2) * toRat dlVal * (TrigFast.S27N : ℚ)) * (toRat b.cLo * (TrigFast.S27N : ℚ)) =
            (((toRat dlVal - 2) * toRat dlVal * toRat b.cLo / 2) * (TrigFast.S27N : ℚ)) * (2 * (TrigFast.S27N : ℚ)) := by ring
        exact le_of_mul_le_mul_right (le_trans hdv2 (le_trans hm2 hm_eq2.le)) h2S
      rw [Int.cast_sub, hsub1_eq]
      linarith only [hrmulHi, hsub_le]
    · rw [ite_eq_right hdl1]
      by_cases hgt2 : 2 < toRat dlVal
      · rw [ite_eq_left hgt2]
        have haLo_nn : 0 ≤ toRat b.aLo := by
          have : (0 : ℚ) ≤ (ba.aLo1 : ℚ) := by exact_mod_cast Nat.zero_le ba.aLo1
          exact nonneg_of_mul_nonneg_left (le_trans this haLoL) hS27q
        have hcLo_nn : 0 ≤ toRat b.cLo :=
          nonneg_of_mul_nonneg_left (le_trans (by positivity) hcLoL) hS27q
        have hsub_nn : 0 ≤ (toRat dlVal - 2) * toRat dlVal * toRat b.cLo / 2 := by positivity
        have hback_le : backVal ≤ toRat rateQ * (2 * (3927 / 1250 : ℚ)) := by
          dsimp [backVal]; rw [ite_eq_left hgt2]
          have hrm_nn : 0 ≤ toRat rateQ * toRat b.aLo := mul_nonneg hrateQ0 haLo_nn
          have hexp : toRat rateQ * (2 * (3927 / 1250 : ℚ) - 2 * toRat b.aLo) =
              toRat rateQ * (2 * (3927 / 1250 : ℚ)) - 2 * (toRat rateQ * toRat b.aLo) := by ring
          linarith only [hexp, hrm_nn, hsub_nn]
        have hmul_back : backVal * (TrigFast.S27N : ℚ) ≤ toRat rateQ * (2 * (3927 / 1250 : ℚ)) * (TrigFast.S27N : ℚ) :=
          mul_le_mul_of_nonneg_right hback_le (le_of_lt hS27q)
        dsimp [backVal] at hmul_back
        rw [ite_eq_left hgt2] at hmul_back
        rw [hhi_div_eq]
        linarith only [hmul_back, hr2p.2]
      · rw [ite_eq_right hgt2, hhi_div_eq]
        exact le_of_lt hr2p.2
  set ceilLo := max frontLo (max midLo backLo)
  set ceilHi := max frontHi (max midHi backHi)
  have hed2 (a b d : Nat) : ((((2 : Int) * (a : Int) * (b : Int) / (d : Int) : Int)) : ℚ) =
      ((2 * a * b / d : Nat) : ℚ) := by
    have h0 : ((2 : Int) * (a : Int) * (b : Int)) = ((2 * a * b : Nat) : Int) := by push_cast; rfl
    rw [h0, ← Int.natCast_ediv, Int.cast_natCast]
  have hed1 (a b d : Nat) : ((((a : Int) * (b : Int) / (d : Int) : Int)) : ℚ) =
      ((a * b / d : Nat) : ℚ) := by
    have h0 : ((a : Int) * (b : Int)) = ((a * b : Nat) : Int) := by push_cast; rfl
    rw [h0, ← Int.natCast_ediv, Int.cast_natCast]
  have hceil_bnd : (ceilLo : ℚ) ≤ toRat ceilQ * (TrigFast.S27N : ℚ) ∧
      toRat ceilQ * (TrigFast.S27N : ℚ) ≤ (ceilHi : ℚ) := by
    rw [hceil_eq, max_mul_of_nonneg _ _ (le_of_lt hS27q), max_mul_of_nonneg _ _ (le_of_lt hS27q)]
    simp only [add_mul]
    dsimp [ceilLo, ceilHi]; push_cast
    have hassoc1 : 2 * (toRat b.cu * toRat b.cHi) * (TrigFast.S27N : ℚ) =
        2 * toRat b.cu * toRat b.cHi * (TrigFast.S27N : ℚ) := by ring
    have hassoc2 : toRat rateQ * (2 * toRat b.aHi) * (TrigFast.S27N : ℚ) =
        2 * toRat rateQ * toRat b.aHi * (TrigFast.S27N : ℚ) := by ring
    constructor
    · refine max_le_max
        (by dsimp [frontLo]; push_cast; simp only [hed2]; linarith only [hcc.1, hra.1, hassoc1, hassoc2])
        (max_le_max (by dsimp [midLo]; simp only [hed1]; linarith only [hrp.1]) hbackLo_le)
    · refine max_le_max
        (by
          dsimp [frontHi]
          have h1 := hcc.2; have h2 := hra.2
          push_cast at h1 h2 ⊢; simp only [hed2]
          linarith only [h1, h2, hassoc1, hassoc2])
        (max_le_max
          (by
            dsimp [midHi]
            have h1 := hrp.2
            push_cast at h1 ⊢; simp only [hed1]
            linarith only [h1])
          hbackHi_ge)
  have hres := leafPriceCosCheck27_sound hL hH hceilD htopD hL0 hL4 hH0
    hcLoL hcHiH haLoL haLoH haHiL haHiH hceil_bnd htop_bnd hceil
  have hqr0 : Q.le Q.zero rateQ = true := (q_le_iff h0d hr).mpr (by simpa [toRat_zero] using hrateQ0)
  have hqdl0 : Q.le Q.zero dlVal = true := (q_le_iff h0d hdlD).mpr (by simpa [toRat_zero] using hdl_nn)
  have hqsq : Q.le (Q.sqRaw dlVal) (Q.mulRaw ⟨4, 1⟩ b.loSq) = true := by
    rw [q_le_iff (sqRaw_den_pos hdlD) (mulRaw_den_pos h4d hbV.1), toRat_sqRaw hdlD, toRat_mulRaw h4d hbV.1]
    norm_num [toRat]; exact hdl_sq_le
  have hb_eq : TrigFast.proposeBandFast L H = b := rfl
  rw [hres, hb_eq]
  unfold Interval.bridgePriceCheck
  change (Q.le ceilQ topQ && TrigFast.validBandFast b) =
    if !(Q.le Q.zero rateQ && Q.le Q.zero dlVal && Q.le (Q.sqRaw dlVal) (Q.mulRaw ⟨4, 1⟩ b.loSq) &&
         Q.le ceilQ topQ) then false else Interval.validBand b
  by_cases hct : Q.le ceilQ topQ = true
  · have hcondF : (!((Q.le Q.zero rateQ && Q.le Q.zero dlVal && Q.le (Q.sqRaw dlVal) (Q.mulRaw ⟨4, 1⟩ b.loSq) && Q.le ceilQ topQ))) = false := by
      rw [hqr0, hqdl0, hqsq, hct]; rfl
    rw [ite_eq_right (Bool.eq_false_iff.mp hcondF), hct, Bool.true_and, validBandFast_eq hbV]
  · have hctF : Q.le ceilQ topQ = false := Bool.eq_false_iff.mpr hct
    have hcondT : (!((Q.le Q.zero rateQ && Q.le Q.zero dlVal && Q.le (Q.sqRaw dlVal) (Q.mulRaw ⟨4, 1⟩ b.loSq) && Q.le ceilQ topQ))) = true := by
      rw [hctF]; simp only [Bool.and_false, Bool.not_false]
    rw [ite_eq_left hcondT, hctF, Bool.false_and]

private theorem marketTestFast27Tail_sound (g : Bool) {slopeQ rateQ feeQ : Q} {V W T : Bounds}
    {C1 : Interval.VWCached} {L H lowSq divL divH : Q}
    {tHi1 tHi2 lowSqLo lowSqHi Hlo Hhi lLo lHi hLo hHi : Nat} {res : Bool}
    (hr : 0 < rateQ.den) (hf : 0 < feeQ.den) (hr0 : 0 ≤ rateQ.num)
    (hT : ValidB T) (hTle : toRat T.lo ≤ toRat T.hi) (htHi0 : 0 ≤ T.hi.num)
    (hg3_1 : tHi2 ≤ (3 * TrigFast.S27N) / 2 + 1)
    (hth : (tHi1 : ℚ) ≤ toRat T.hi * (TrigFast.S27N : ℚ) ∧ toRat T.hi * (TrigFast.S27N : ℚ) < (tHi2 : ℚ))
    (hvhalf0 : 0 ≤ C1.vwLoHalf.num) (hC1 : VWCachedOk slopeQ V W C1)
    (_hLD : 0 < L.den) (hHD : 0 < H.den) (hlowSqD : 0 < lowSq.den)
    (hdivLD : 0 < divL.den) (hdivHD : 0 < divH.den)
    (hH_eq : H = TrigFast.zuFastCached C1 T)
    (hL_eq : L = TrigFast.zlFastCached C1 T)
    (hlowSq_eq : lowSq = Q.max (if g then (⟨9, 1⟩ : Q) else Q.zero) L)
    (hdivL_eq : divL = Q.div4Raw lowSq) (hdivH_eq : divH = Q.div4Raw H)
    (hzu : (Hlo : ℚ) ≤ toRat H * (TrigFast.S27N : ℚ) ∧ toRat H * (TrigFast.S27N : ℚ) < (Hhi : ℚ))
    (hlowSq_bnd : (lowSqLo : ℚ) ≤ toRat lowSq * (TrigFast.S27N : ℚ) ∧
      toRat lowSq * (TrigFast.S27N : ℚ) ≤ (lowSqHi : ℚ) ∧ 0 ≤ toRat lowSq ∧ lowSqHi ≤ 16 * TrigFast.S27N)
    (hdivL_nn : 0 ≤ toRat divL) (hdivL_le4 : toRat divL ≤ 4) (hdivH_nn : 0 ≤ toRat divH)
    (hlL' : (lLo : ℚ) ≤ toRat divL * (TrigFast.S27N : ℚ))
    (hlH' : toRat divL * (TrigFast.S27N : ℚ) ≤ (lHi : ℚ)) (hl4N : lHi ≤ 4 * TrigFast.S27N) (hlle : lLo ≤ lHi)
    (hhL' : (hLo : ℚ) ≤ toRat (Q.min ⟨4, 1⟩ divH) * (TrigFast.S27N : ℚ))
    (hhH' : toRat (Q.min ⟨4, 1⟩ divH) * (TrigFast.S27N : ℚ) ≤ (hHi : ℚ)) (hh4N : hHi ≤ 4 * TrigFast.S27N) (hhle : hLo ≤ hHi)
    (hq16F : Q.lt ⟨16, 1⟩ L = false) (hg9F : (g && Q.le H ⟨9, 1⟩) = false)
    (htail : TrigFast.marketTestFast27Tail g rateQ feeQ T C1 tHi1 tHi2 lowSqLo lowSqHi Hlo Hhi lLo lHi hLo hHi = some res) :
    res = TrigFast.marketTestFastExact g rateQ feeQ T C1 := by
  have hS27pos : 0 < TrigFast.S27N := by decide
  have hS27q : (0 : ℚ) < (TrigFast.S27N : ℚ) := by exact_mod_cast hS27pos
  have h254d : 0 < (⟨25, 4⟩ : Q).den := by decide
  unfold TrigFast.marketTestFast27Tail at htail
  rcases h_ba : TrigFast.computeBandAngles27 lLo lHi hLo hHi with _ | ba
  · rw [h_ba, Option.bind_none] at htail; cases htail
  · rw [h_ba, Option.bind_some] at htail
    dsimp only at htail
    have hb27 := computeBandAngles27_sound hdivLD hdivHD hdivL_nn hdivL_le4 hdivH_nn
      hlL' hlH' hl4N hlle hhL' hhH' hh4N hhle h_ba
    obtain ⟨⟨hcLoL, hcLoH, hcLo1, _⟩, ⟨hcHiL, hcHiH⟩, ⟨hcuL, hcuH⟩, ⟨haLoL, haLoH⟩, ⟨haHiL, haHiH⟩⟩ := hb27
    rcases h_r : TrigFast.qTo27Nat rateQ with ⟨rate1, rate2⟩
    rcases h_f : TrigFast.qTo27 feeQ with ⟨fee1, fee2⟩
    rcases h_bp : TrigFast.basePrice27Bounds T C1 tHi1 tHi2 with ⟨bpLo, bpHi⟩
    rw [h_r, h_f, h_bp] at htail
    dsimp only at htail
    have hr_bnd := qTo27Nat_spec hr hr0; rw [h_r] at hr_bnd
    have hfee_bnd := qTo27_spec hf; rw [h_f] at hfee_bnd
    have hbp_bnd := basePrice27Bounds_sound hC1 hT hTle htHi0 hg3_1 hth hvhalf0; rw [h_bp] at hbp_bnd
    set b := TrigFast.proposeBandFast divL divH
    obtain ⟨hbV, hbR⟩ := proposeBandFast_spec hdivLD hdivHD
    set top := Q.subRaw (TrigFast.basePriceFastCached C1 T) feeQ
    have hbpD : 0 < (TrigFast.basePriceFastCached C1 T).den :=
      (basePriceFastCached_spec hC1 hT hTle 0 0).1
    have htopD : 0 < top.den := subRaw_den_pos hbpD hf
    have htop_eq : toRat top = toRat (TrigFast.basePriceFastCached C1 T) - toRat feeQ :=
      toRat_subRaw hbpD hf
    have htop_bnd : ((bpLo - fee2 : Int) : ℚ) ≤ toRat top * (TrigFast.S27N : ℚ) ∧
        toRat top * (TrigFast.S27N : ℚ) ≤ ((bpHi - fee1 : Int) : ℚ) := by
      rw [htop_eq, sub_mul]; push_cast
      exact ⟨by linarith only [hbp_bnd.1, hfee_bnd.2], by linarith only [hbp_bnd.2, hfee_bnd.1]⟩
    set q25 : Nat := (25 * TrigFast.S27N) / 4
    have hq25_eq : (q25 : ℚ) = (25 / 4 : ℚ) * (TrigFast.S27N : ℚ) := by
      norm_num [q25, TrigFast.S27N]
    unfold TrigFast.marketTestFastExact
    rw [← hL_eq, ite_eq_right (Bool.eq_false_iff.mp hq16F), ← hH_eq, ite_eq_right (Bool.eq_false_iff.mp hg9F),
      ← hlowSq_eq]
    dsimp only
    rw [← hdivL_eq, ← hdivH_eq]
    by_cases h25h : (!g && decide (Hhi ≤ q25)) = true
    · rw [ite_eq_left h25h] at htail
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h25h
      have hle25 : toRat H ≤ 25 / 4 := by
        have h1 : (Hhi : ℚ) ≤ (q25 : ℚ) := by exact_mod_cast h25h.2
        rw [hq25_eq] at h1
        exact le_of_mul_le_mul_right (le_trans (le_of_lt hzu.2) h1) hS27q
      have hq25 : Q.le H ⟨25, 4⟩ = true := (q_le_iff hHD h254d).mpr (by simpa [toRat] using hle25)
      have hcond25 : (!g && Q.le H ⟨25, 4⟩) = true := by rw [h25h.1, hq25]; rfl
      rw [ite_eq_left hcond25]
      exact marketTestFast27Fc_sound hdivLD hdivHD hr htopD hr0 hdivL_nn hdivL_le4 hdivH_nn
        hr_bnd htop_bnd hcLoL hcHiL hcHiH hcuL hcuH haLoL haLoH haHiL haHiH htail
    · rw [ite_eq_right h25h] at htail
      by_cases h25l : (!g && decide (Hlo ≤ q25)) = true
      · rw [ite_eq_left h25l] at htail; cases htail
      · rw [ite_eq_right h25l] at htail
        have hg25F : (!g && Q.le H ⟨25, 4⟩) = false := by
          cases g
          · simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq] at h25l ⊢
            apply Bool.eq_false_iff.mpr; intro ht
            have h1 := (q_le_iff hHD h254d).mp ht
            have h1' : toRat H ≤ 25 / 4 := by simpa [toRat] using h1
            have h2 : (q25 : ℚ) < (Hlo : ℚ) := by exact_mod_cast (by omega : q25 < Hlo)
            have h3 := mul_le_mul_of_nonneg_right h1' (le_of_lt hS27q)
            linarith only [h2, h3, hzu.1, hq25_eq]
          · rfl
        rw [ite_eq_right (Bool.eq_false_iff.mp hg25F)]
        have hblo_eq : toRat b.loSq = toRat lowSq / 4 := by
          have : toRat b.loSq = (toBand b).loSq := rfl
          rw [this, hbR]; dsimp [DiskCovering.N29.Lower.Classification.AnnularPrice.propose]
          rw [max_eq_right hdivL_nn, hdivL_eq, toRat_div4Raw hlowSqD]
        exact marketTestFast27Ceil_sound hdivLD hdivHD hr htopD hlowSqD hr0 hdivL_nn hdivL_le4
          hdivH_nn hblo_eq hlowSq_bnd hr_bnd htop_bnd hcLoL hcLo1 hcLoH hcHiL hcHiH
          hcuL hcuH haLoL haLoH haHiL haHiH htail

private theorem marketTestFast27Body_sound (g : Bool) {slopeQ rateQ feeQ : Q} {V W T : Bounds}
    {C1 : Interval.VWCached} {dlLo dlHi duLo duHi vlLo vlHi vhLo vhHi tLo1 tLo2 tHi1 tHi2 : Nat} {res : Bool}
    (hr : 0 < rateQ.den) (hf : 0 < feeQ.den) (hr0 : 0 ≤ rateQ.num)
    (hT : ValidB T) (hTle : toRat T.lo ≤ toRat T.hi)
    (htLo0 : 0 ≤ T.lo.num) (htHi0 : 0 ≤ T.hi.num)
    (hvl0 : 0 ≤ C1.vwLo4.num) (hvh0 : 0 ≤ C1.vwHi4.num) (hvhalf0 : 0 ≤ C1.vwLoHalf.num)
    (hC1 : VWCachedOk slopeQ V W C1)
    (hdl : (dlLo : ℚ) ≤ toRat C1.dlSq * (TrigFast.S27N : ℚ) ∧ toRat C1.dlSq * (TrigFast.S27N : ℚ) < (dlHi : ℚ))
    (hdu : (duLo : ℚ) ≤ toRat C1.duSq * (TrigFast.S27N : ℚ) ∧ toRat C1.duSq * (TrigFast.S27N : ℚ) < (duHi : ℚ))
    (hvl : (vlLo : ℚ) ≤ toRat C1.vwLo4 * (TrigFast.S27N : ℚ) ∧ toRat C1.vwLo4 * (TrigFast.S27N : ℚ) < (vlHi : ℚ))
    (hvh : (vhLo : ℚ) ≤ toRat C1.vwHi4 * (TrigFast.S27N : ℚ) ∧ toRat C1.vwHi4 * (TrigFast.S27N : ℚ) < (vhHi : ℚ))
    (htl : (tLo1 : ℚ) ≤ toRat T.lo * (TrigFast.S27N : ℚ) ∧ toRat T.lo * (TrigFast.S27N : ℚ) < (tLo2 : ℚ))
    (hth : (tHi1 : ℚ) ≤ toRat T.hi * (TrigFast.S27N : ℚ) ∧ toRat T.hi * (TrigFast.S27N : ℚ) < (tHi2 : ℚ))
    (hg3_1 : tHi2 ≤ (3 * TrigFast.S27N) / 2 + 1) (hg3_2 : tLo2 ≤ (3 * TrigFast.S27N) / 2 + 1)
    (hbody : TrigFast.marketTestFast27Body g rateQ feeQ T C1 dlLo dlHi duLo duHi vlLo vlHi vhLo vhHi tLo1 tLo2 tHi1 tHi2 = some res) :
    res = TrigFast.marketTestFastExact g rateQ feeQ T C1 := by
  have hS27pos : 0 < TrigFast.S27N := by decide
  have hS27q : (0 : ℚ) < (TrigFast.S27N : ℚ) := by exact_mod_cast hS27pos
  have h4d : 0 < (⟨4, 1⟩ : Q).den := by decide
  have h9d : 0 < (⟨9, 1⟩ : Q).den := by decide
  have h16d : 0 < (⟨16, 1⟩ : Q).den := by decide
  unfold TrigFast.marketTestFast27Body at hbody
  rcases h_zl : TrigFast.zl27Bounds dlLo dlHi vlLo vlHi tLo1 tLo2 with ⟨Llo, Lhi⟩
  rw [h_zl] at hbody
  dsimp only at hbody
  have hzl := zl27Bounds_sound hC1 hT htLo0 hg3_2 hdl hvl htl hvl0
  rw [h_zl] at hzl
  set L := TrigFast.zlFastCached C1 T
  set H := TrigFast.zuFastCached C1 T
  have hLD : 0 < L.den := (zlFastCached_spec hC1 hT).1
  have hHD : 0 < H.den := (zuFastCached_spec hC1 hT).1
  by_cases h16l : 16 * TrigFast.S27N < Llo
  · rw [ite_eq_left h16l] at hbody; cases hbody
    have hlt16 : 16 < toRat L :=
      lt_of_mul_lt_mul_right (lt_of_lt_of_le (by exact_mod_cast h16l) hzl.1) (le_of_lt hS27q)
    have hq16 : Q.lt ⟨16, 1⟩ L = true := (q_lt_iff h16d hLD).mpr (by simpa [toRat] using hlt16)
    unfold TrigFast.marketTestFastExact; rw [ite_eq_left hq16]
  · rw [ite_eq_right h16l] at hbody
    by_cases h16h : 16 * TrigFast.S27N < Lhi
    · rw [ite_eq_left h16h] at hbody; cases hbody
    · rw [ite_eq_right h16h] at hbody
      have hL_le16 : toRat L ≤ 16 :=
        le_of_mul_le_mul_right (le_trans (le_of_lt hzl.2) (by exact_mod_cast (by omega : Lhi ≤ 16 * TrigFast.S27N))) hS27q
      have hL_nn : 0 ≤ toRat L := by
        have : (0 : ℚ) ≤ (Llo : ℚ) := by exact_mod_cast Nat.zero_le Llo
        exact nonneg_of_mul_nonneg_left (le_trans this hzl.1) hS27q
      have hq16F : Q.lt ⟨16, 1⟩ L = false := by
        apply Bool.eq_false_iff.mpr; intro ht
        have hlt := (q_lt_iff h16d hLD).mp ht
        have hlt' : 16 < toRat L := by simpa [toRat] using hlt
        linarith only [hlt', hL_le16]
      rcases h_zu : TrigFast.zu27Bounds duLo duHi vhLo vhHi tHi1 tHi2 with ⟨Hlo, Hhi⟩
      rw [h_zu] at hbody
      dsimp only at hbody
      have hzu := zu27Bounds_sound hC1 hT htHi0 hg3_1 hdu hvh hth hvh0
      rw [h_zu] at hzu
      by_cases hg9h : (g && decide (Hhi ≤ 9 * TrigFast.S27N)) = true
      · rw [ite_eq_left hg9h] at hbody; cases hbody
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg9h
        have hle9 : toRat H ≤ 9 :=
          le_of_mul_le_mul_right (le_trans (le_of_lt hzu.2) (by exact_mod_cast hg9h.2)) hS27q
        have hq9 : Q.le H ⟨9, 1⟩ = true := (q_le_iff hHD h9d).mpr (by simpa [toRat] using hle9)
        have heq9 : (g && Q.le H ⟨9, 1⟩) = true := by rw [hg9h.1, hq9]; rfl
        unfold TrigFast.marketTestFastExact; rw [ite_eq_right (Bool.eq_false_iff.mp hq16F), ite_eq_left heq9]
      · rw [ite_eq_right hg9h] at hbody
        by_cases hg9l : (g && decide (Hlo ≤ 9 * TrigFast.S27N)) = true
        · rw [ite_eq_left hg9l] at hbody; cases hbody
        · rw [ite_eq_right hg9l] at hbody
          have hg9F : (g && Q.le H ⟨9, 1⟩) = false := by
            cases g
            · rfl
            · simp only [Bool.true_and, decide_eq_true_eq] at hg9l ⊢
              apply Bool.eq_false_iff.mpr; intro ht
              have h1 := (q_le_iff hHD h9d).mp ht
              have h1' : toRat H ≤ 9 := by simpa [toRat] using h1
              have h2 : 9 * (TrigFast.S27N : ℚ) < (Hlo : ℚ) := by exact_mod_cast (by omega : 9 * TrigFast.S27N < Hlo)
              have h3 := mul_le_mul_of_nonneg_right h1' (le_of_lt hS27q)
              linarith only [h2, h3, hzu.1]
          set lowSqLo := max (if g then 9 * TrigFast.S27N else 0) Llo
          set lowSqHi := max (if g then 9 * TrigFast.S27N else 0) Lhi
          set lLo := lowSqLo / 4
          set lHi := min (4 * TrigFast.S27N) ((lowSqHi + 3) / 4)
          set hLo := min (4 * TrigFast.S27N) (Hlo / 4)
          set hHi := min (4 * TrigFast.S27N) ((Hhi + 3) / 4)
          by_cases hbad : (decide (hHi < hLo) || decide (lHi < lLo)) = true
          · rw [ite_eq_left hbad] at hbody; cases hbody
          · rw [ite_eq_right hbad] at hbody
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hbad
            set base9 := if g then (⟨9, 1⟩ : Q) else Q.zero
            have hb9D : 0 < base9.den := by cases g <;> decide
            set lowSq := Q.max base9 L
            have hlowSqD : 0 < lowSq.den := max_den_pos hb9D hLD
            set divL := Q.div4Raw lowSq
            set divH := Q.div4Raw H
            have hdivLD : 0 < divL.den := div4Raw_den_pos hlowSqD
            have hdivHD : 0 < divH.den := div4Raw_den_pos hHD
            have hlowSq_bnd : (lowSqLo : ℚ) ≤ toRat lowSq * (TrigFast.S27N : ℚ) ∧
                toRat lowSq * (TrigFast.S27N : ℚ) ≤ (lowSqHi : ℚ) ∧ 0 ≤ toRat lowSq ∧ lowSqHi ≤ 16 * TrigFast.S27N := by
              have hbaseEq : toRat base9 * (TrigFast.S27N : ℚ) = ((if g then 9 * TrigFast.S27N else 0 : Nat) : ℚ) := by
                cases g
                · simp [base9, toRat_zero]
                · norm_num [base9, toRat]
              have hhi16 : lowSqHi ≤ 16 * TrigFast.S27N := by
                cases g <;> dsimp [lowSqHi] <;> omega
              refine ⟨?_, ?_, ?_, hhi16⟩
              · rw [toRat_max hb9D hLD, max_mul_of_nonneg _ _ (le_of_lt hS27q), hbaseEq]
                dsimp [lowSqLo]; rw [Nat.cast_max]; exact max_le_max le_rfl hzl.1
              · rw [toRat_max hb9D hLD, max_mul_of_nonneg _ _ (le_of_lt hS27q), hbaseEq]
                dsimp [lowSqHi]; rw [Nat.cast_max]; exact max_le_max le_rfl (le_of_lt hzl.2)
              · rw [toRat_max hb9D hLD]; exact le_max_of_le_right hL_nn
            have hdivL_nn : 0 ≤ toRat divL := by rw [toRat_div4Raw hlowSqD]; linarith only [hlowSq_bnd.2.2.1]
            have hdivL_le4 : toRat divL ≤ 4 := by
              rw [toRat_div4Raw hlowSqD]
              have h1 : (lowSqHi : ℚ) ≤ 16 * (TrigFast.S27N : ℚ) := by exact_mod_cast hlowSq_bnd.2.2.2
              have h2 := le_of_mul_le_mul_right (le_trans hlowSq_bnd.2.1 h1) hS27q
              linarith only [h2]
            have hdivH_nn : 0 ≤ toRat divH := by
              have : (0 : ℚ) ≤ (Hlo : ℚ) := by exact_mod_cast Nat.zero_le Hlo
              have hH0 : 0 ≤ toRat H := nonneg_of_mul_nonneg_left (le_trans this hzu.1) hS27q
              rw [toRat_div4Raw hHD]; linarith only [hH0]
            have hlL' : (lLo : ℚ) ≤ toRat divL * (TrigFast.S27N : ℚ) := by
              rw [toRat_div4Raw hlowSqD]
              have h1 : 4 * ((lowSqLo / 4 : Nat) : ℚ) ≤ (lowSqLo : ℚ) := by exact_mod_cast Nat.mul_div_le lowSqLo 4
              dsimp [lLo]; linarith only [h1, hlowSq_bnd.1]
            have hlH' : toRat divL * (TrigFast.S27N : ℚ) ≤ (lHi : ℚ) := by
              rw [toRat_div4Raw hlowSqD]; dsimp [lHi]; rw [Nat.cast_min]
              have h1 : (lowSqHi : ℚ) ≤ 4 * (((lowSqHi + 3) / 4 : Nat) : ℚ) := by
                have h := nat_div_ceil_ge lowSqHi (by decide : 0 < 4)
                rw [Nat.mul_comm] at h; exact_mod_cast h
              have h4eq : toRat divL * (TrigFast.S27N : ℚ) ≤ ((4 * TrigFast.S27N : Nat) : ℚ) := by
                have hq := mul_le_mul_of_nonneg_right hdivL_le4 (le_of_lt hS27q)
                rw [Nat.cast_mul]; norm_num; exact hq
              rw [toRat_div4Raw hlowSqD] at h4eq
              exact le_min h4eq (by linarith only [h1, hlowSq_bnd.2.1])
            have hhL' : (hLo : ℚ) ≤ toRat (Q.min ⟨4, 1⟩ divH) * (TrigFast.S27N : ℚ) := by
              rw [toRat_min h4d hdivHD, min_mul_of_nonneg _ _ (le_of_lt hS27q), toRat_div4Raw hHD]
              dsimp [hLo]; rw [Nat.cast_min]
              have h1 : 4 * ((Hlo / 4 : Nat) : ℚ) ≤ (Hlo : ℚ) := by exact_mod_cast Nat.mul_div_le Hlo 4
              exact min_le_min (by norm_num [toRat]) (by linarith only [h1, hzu.1])
            have hhH' : toRat (Q.min ⟨4, 1⟩ divH) * (TrigFast.S27N : ℚ) ≤ (hHi : ℚ) := by
              rw [toRat_min h4d hdivHD, min_mul_of_nonneg _ _ (le_of_lt hS27q), toRat_div4Raw hHD]
              dsimp [hHi]; rw [Nat.cast_min]
              have h1 : (Hhi : ℚ) ≤ 4 * (((Hhi + 3) / 4 : Nat) : ℚ) := by
                have h := nat_div_ceil_ge Hhi (by decide : 0 < 4)
                rw [Nat.mul_comm] at h; exact_mod_cast h
              exact min_le_min (by norm_num [toRat]) (by linarith only [h1, hzu.2])
            exact marketTestFast27Tail_sound g hr hf hr0 hT hTle htHi0 hg3_1 hth hvhalf0 hC1
              hLD hHD hlowSqD hdivLD hdivHD rfl rfl rfl rfl rfl hzu hlowSq_bnd hdivL_nn hdivL_le4 hdivH_nn
              hlL' hlH' (Nat.min_le_left _ _) hbad.2 hhL' hhH' (Nat.min_le_left _ _) hbad.1
              hq16F hg9F hbody

theorem marketTestFast27_sound (g : Bool) {slopeQ rateQ feeQ : Q} {V W T : Bounds}
    {C1 : Interval.VWCached} {res : Bool}
    (hr : 0 < rateQ.den) (hf : 0 < feeQ.den) (hT : ValidB T) (hTle : toRat T.lo ≤ toRat T.hi)
    (hC1 : VWCachedOk slopeQ V W C1)
    (h27 : TrigFast.marketTestFast27 g rateQ feeQ T C1 = some res) :
    res = TrigFast.marketTestFastExact g rateQ feeQ T C1 := by
  unfold TrigFast.marketTestFast27 at h27
  by_cases hg1 : (rateQ.den == 0 || feeQ.den == 0 || T.lo.den == 0 || T.hi.den == 0 ||
      C1.dlSq.den == 0 || C1.duSq.den == 0 || C1.vwLo4.den == 0 || C1.vwHi4.den == 0 ||
      C1.vwLoHalf.den == 0 || C1.cSlope.den == 0) = true
  · rw [ite_eq_left hg1] at h27; cases h27
  · rw [ite_eq_right hg1] at h27
    by_cases hg2 : (decide (C1.dlSq.num < 0) || decide (C1.duSq.num < 0) || decide (C1.vwLo4.num < 0) ||
        decide (C1.vwHi4.num < 0) || decide (C1.vwLoHalf.num < 0) || decide (T.lo.num < 0) ||
        decide (T.hi.num < 0) || decide (rateQ.num < 0)) = true
    · rw [ite_eq_left hg2] at h27; cases h27
    · rw [ite_eq_right hg2] at h27
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hg2
      obtain ⟨⟨⟨⟨⟨⟨⟨hdl0, hdu0⟩, hvl0⟩, hvh0⟩, hvhalf0⟩, htLo0⟩, htHi0⟩, hr0⟩ := hg2
      rcases h_dl : TrigFast.qTo27Nat C1.dlSq with ⟨dlLo, dlHi⟩
      rcases h_du : TrigFast.qTo27Nat C1.duSq with ⟨duLo, duHi⟩
      rcases h_vl : TrigFast.qTo27Nat C1.vwLo4 with ⟨vlLo, vlHi⟩
      rcases h_vh : TrigFast.qTo27Nat C1.vwHi4 with ⟨vhLo, vhHi⟩
      rcases h_tl : TrigFast.qTo27Nat T.lo with ⟨tLo1, tLo2⟩
      rcases h_th : TrigFast.qTo27Nat T.hi with ⟨tHi1, tHi2⟩
      rw [h_dl, h_du, h_vl, h_vh, h_tl, h_th] at h27
      dsimp only at h27
      have hdl := qTo27Nat_spec hC1.dlSq_den hdl0; rw [h_dl] at hdl
      have hdu := qTo27Nat_spec hC1.duSq_den hdu0; rw [h_du] at hdu
      have hvl := qTo27Nat_spec hC1.vwLo4_den hvl0; rw [h_vl] at hvl
      have hvh := qTo27Nat_spec hC1.vwHi4_den hvh0; rw [h_vh] at hvh
      have htl := qTo27Nat_spec hT.1 htLo0; rw [h_tl] at htl
      have hth := qTo27Nat_spec hT.2 htHi0; rw [h_th] at hth
      by_cases hg3 : (decide ((3 * TrigFast.S27N) / 2 + 1 < tHi2) || decide ((3 * TrigFast.S27N) / 2 + 1 < tLo2)) = true
      · rw [ite_eq_left hg3] at h27; cases h27
      · rw [ite_eq_right hg3] at h27
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hg3
        exact marketTestFast27Body_sound g hr hf hr0 hT hTle htLo0 htHi0 hvl0 hvh0 hvhalf0 hC1
          hdl hdu hvl hvh htl hth hg3.1 hg3.2 h27

end TrigFastBridges

end DiskCovering.N29.Lower.Classification.NativeIntervalBridge
