module

public import DiskCovering.N16.Lower.Candidate.QuinticScalarFastBinding
meta import DiskCovering.N16.Lower.Candidate.QuinticScalarFastBinding
import DiskCovering.N16.Lower.NativeKernel
meta import DiskCovering.N16.Lower.NativeKernel

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N16.Lower.Candidate.QuinticScalarFastBinding

open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticMatrixFastBinding
open DiskCovering.N16.Lower.NativeKernel

private theorem array_ofFn_get! {α : Type} [Inhabited α] {n : Nat}
    (f : Fin n → α) (i : Fin n) :
    (Array.ofFn f)[i.val]! = f i := by
  have hi : i.val < (Array.ofFn f).size := by
    rw [Array.size_ofFn]
    exact i.isLt
  rw [getElem!_pos (Array.ofFn f) i.val hi]
  exact Array.getElem_ofFn hi

private theorem bit_eq (mask k : Nat) :
    ((mask >>> k) &&& 1) = if (mask / 2 ^ k) % 2 = 1 then 1 else 0 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  have hlt := Nat.mod_lt (mask / 2 ^ k) (by decide : 0 < 2)
  split_ifs <;> omega

private theorem fastMaskCount_loop_step (mask b k total : Nat) (hk : k < 5) :
    fastMaskCount.loop mask b k total =
      fastMaskCount.loop mask b (k + 1)
        (total + if (mask / 2 ^ fastIndex b k) % 2 = 1 then 1 else 0) := by
  rw [fastMaskCount.loop, dite_eq_left hk]

private theorem fastMaskCount_loop_done (mask b total : Nat) :
    fastMaskCount.loop mask b 5 total = total := by
  rw [fastMaskCount.loop, dite_eq_right (by omega)]

private theorem maskCount5_eq_fastMaskCount (mask b : Nat) :
    maskCount5 mask (fastIndex b 0) (fastIndex b 1) (fastIndex b 2)
      (fastIndex b 3) (fastIndex b 4) = fastMaskCount mask b := by
  unfold maskCount5 fastMaskCount
  rw [fastMaskCount_loop_step _ _ 0 _ (by omega),
      fastMaskCount_loop_step _ _ 1 _ (by omega),
      fastMaskCount_loop_step _ _ 2 _ (by omega),
      fastMaskCount_loop_step _ _ 3 _ (by omega),
      fastMaskCount_loop_step _ _ 4 _ (by omega),
      fastMaskCount_loop_done]
  simp only [bit_eq]
  omega

private theorem scalarUpperLoop_eq (b e m : Nat) (acc : Int)
    (he : e < 54) (hm : m ≤ 67) :
    scalarUpperLoop
      (buildScalarU DiskCovering.N16.Lower.Candidate.QuinticData.words)
      (buildScalarV DiskCovering.N16.Lower.Candidate.QuinticData.words)
      (buildScalarRem DiskCovering.N16.Lower.Candidate.QuinticData.words)
      (buildBlockTc DiskCovering.N16.Lower.Candidate.QuinticData.words (buildScalarMeta DiskCovering.N16.Lower.Candidate.QuinticData.words)
        (fastIndex b 0) (fastIndex b 1) (fastIndex b 2) (fastIndex b 3) (fastIndex b 4))
      (buildBlockTs DiskCovering.N16.Lower.Candidate.QuinticData.words (buildScalarMeta DiskCovering.N16.Lower.Candidate.QuinticData.words)
        (fastIndex b 0) (fastIndex b 1) (fastIndex b 2) (fastIndex b 3) (fastIndex b 4))
      (e * 67) m acc = scalarUpperFast.loop b e m acc := by
  have aux : ∀ r, m + r = 67 →
      scalarUpperLoop
        (buildScalarU DiskCovering.N16.Lower.Candidate.QuinticData.words)
        (buildScalarV DiskCovering.N16.Lower.Candidate.QuinticData.words)
        (buildScalarRem DiskCovering.N16.Lower.Candidate.QuinticData.words)
        (buildBlockTc DiskCovering.N16.Lower.Candidate.QuinticData.words (buildScalarMeta DiskCovering.N16.Lower.Candidate.QuinticData.words)
          (fastIndex b 0) (fastIndex b 1) (fastIndex b 2) (fastIndex b 3) (fastIndex b 4))
        (buildBlockTs DiskCovering.N16.Lower.Candidate.QuinticData.words (buildScalarMeta DiskCovering.N16.Lower.Candidate.QuinticData.words)
          (fastIndex b 0) (fastIndex b 1) (fastIndex b 2) (fastIndex b 3) (fastIndex b 4))
        (e * 67) m acc = scalarUpperFast.loop b e m acc := by
    intro r
    induction r generalizing m acc with
    | zero =>
        intro hr
        have hm' : m = 67 := by omega
        subst m
        rw [scalarUpperLoop.eq_def, ite_eq_right (by omega), scalarUpperFast.loop, dite_eq_right (by omega)]
    | succ r ih =>
        intro hr
        have hlt : m < 67 := by omega
        rw [scalarUpperLoop.eq_def, ite_eq_left hlt, scalarUpperFast.loop, dite_eq_left hlt]
        have hidx : e * 67 + m < 54 * 67 := by omega
        have hdiv : (e * 67 + m) / 67 = e := by omega
        have hmod : (e * 67 + m) % 67 = m := by omega
        have hu : (buildScalarU DiskCovering.N16.Lower.Candidate.QuinticData.words)[e * 67 + m]! =
            intAt (scalarOffset + 165 * m + 3 + 3 * e) := by
          rw [buildScalarU]
          have h := array_ofFn_get! (n := 54 * 67)
            (fun idx => wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (scalarOff + 165 * (idx.val % 67) + 3 + 3 * (idx.val / 67)))
            ⟨e * 67 + m, hidx⟩
          rw [h]
          dsimp only
          rw [hdiv, hmod]
          rfl
        have hv : (buildScalarV DiskCovering.N16.Lower.Candidate.QuinticData.words)[e * 67 + m]! =
            intAt (scalarOffset + 165 * m + 4 + 3 * e) := by
          rw [buildScalarV]
          have h := array_ofFn_get! (n := 54 * 67)
            (fun idx => wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (scalarOff + 165 * (idx.val % 67) + 4 + 3 * (idx.val / 67)))
            ⟨e * 67 + m, hidx⟩
          rw [h]
          dsimp only
          rw [hdiv, hmod]
          rfl
        have hrem : (buildScalarRem DiskCovering.N16.Lower.Candidate.QuinticData.words)[e * 67 + m]! =
            intAt (scalarOffset + 165 * m + 5 + 3 * e) * 100000000 := by
          rw [buildScalarRem]
          have h := array_ofFn_get! (n := 54 * 67)
            (fun idx => wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (scalarOff + 165 * (idx.val % 67) + 5 + 3 * (idx.val / 67)) * 100000000)
            ⟨e * 67 + m, hidx⟩
          rw [h]
          dsimp only
          rw [hdiv, hmod]
          rfl
        have hmeta : (buildScalarMeta DiskCovering.N16.Lower.Candidate.QuinticData.words)[m]! =
            { r36 := (intAt (scalarOffset + 165 * m)).toNat * 36
              posMask := (intAt (scalarOffset + 165 * m + 1)).toNat
              negMask := (intAt (scalarOffset + 165 * m + 2)).toNat } := by
          rw [buildScalarMeta]
          exact array_ofFn_get! _ ⟨m, hlt⟩
        have htc : (buildBlockTc DiskCovering.N16.Lower.Candidate.QuinticData.words (buildScalarMeta DiskCovering.N16.Lower.Candidate.QuinticData.words)
              (fastIndex b 0) (fastIndex b 1) (fastIndex b 2) (fastIndex b 3) (fastIndex b 4))[m]! =
            intAt (2 * ((intAt (scalarOffset + 165 * m)).toNat * 36 +
              fastMaskCount (intAt (scalarOffset + 165 * m + 1)).toNat b * 6 +
              fastMaskCount (intAt (scalarOffset + 165 * m + 2)).toNat b)) := by
          rw [buildBlockTc]
          have h := array_ofFn_get! (n := 67) (fun k : Fin 67 =>
            let sm := (buildScalarMeta DiskCovering.N16.Lower.Candidate.QuinticData.words)[k.val]!
            let p := maskCount5 sm.posMask (fastIndex b 0) (fastIndex b 1) (fastIndex b 2) (fastIndex b 3) (fastIndex b 4)
            let q := maskCount5 sm.negMask (fastIndex b 0) (fastIndex b 1) (fastIndex b 2) (fastIndex b 3) (fastIndex b 4)
            wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (2 * (sm.r36 + p * 6 + q))) ⟨m, hlt⟩
          rw [h]
          dsimp only
          rw [hmeta]
          dsimp only
          rw [maskCount5_eq_fastMaskCount, maskCount5_eq_fastMaskCount]
          rfl
        have hts : (buildBlockTs DiskCovering.N16.Lower.Candidate.QuinticData.words (buildScalarMeta DiskCovering.N16.Lower.Candidate.QuinticData.words)
              (fastIndex b 0) (fastIndex b 1) (fastIndex b 2) (fastIndex b 3) (fastIndex b 4))[m]! =
            intAt (2 * ((intAt (scalarOffset + 165 * m)).toNat * 36 +
              fastMaskCount (intAt (scalarOffset + 165 * m + 1)).toNat b * 6 +
              fastMaskCount (intAt (scalarOffset + 165 * m + 2)).toNat b) + 1) := by
          rw [buildBlockTs]
          have h := array_ofFn_get! (n := 67) (fun k : Fin 67 =>
            let sm := (buildScalarMeta DiskCovering.N16.Lower.Candidate.QuinticData.words)[k.val]!
            let p := maskCount5 sm.posMask (fastIndex b 0) (fastIndex b 1) (fastIndex b 2) (fastIndex b 3) (fastIndex b 4)
            let q := maskCount5 sm.negMask (fastIndex b 0) (fastIndex b 1) (fastIndex b 2) (fastIndex b 3) (fastIndex b 4)
            wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (2 * (sm.r36 + p * 6 + q) + 1)) ⟨m, hlt⟩
          rw [h]
          dsimp only
          rw [hmeta]
          dsimp only
          rw [maskCount5_eq_fastMaskCount, maskCount5_eq_fastMaskCount]
          rfl
        have hterm :
            (buildScalarU DiskCovering.N16.Lower.Candidate.QuinticData.words)[e * 67 + m]! *
              (buildBlockTc DiskCovering.N16.Lower.Candidate.QuinticData.words (buildScalarMeta DiskCovering.N16.Lower.Candidate.QuinticData.words)
                (fastIndex b 0) (fastIndex b 1) (fastIndex b 2) (fastIndex b 3) (fastIndex b 4))[m]! +
            (buildScalarV DiskCovering.N16.Lower.Candidate.QuinticData.words)[e * 67 + m]! *
              (buildBlockTs DiskCovering.N16.Lower.Candidate.QuinticData.words (buildScalarMeta DiskCovering.N16.Lower.Candidate.QuinticData.words)
                (fastIndex b 0) (fastIndex b 1) (fastIndex b 2) (fastIndex b 3) (fastIndex b 4))[m]! +
            (buildScalarRem DiskCovering.N16.Lower.Candidate.QuinticData.words)[e * 67 + m]! = scalarCoefficientFast b m e := by
          rw [hu, hv, hrem, htc, hts]
          rfl
        dsimp only
        rw [hterm]
        exact ih (m + 1) (acc + scalarCoefficientFast b m e) (by omega) (by omega)
  exact aux (67 - m) (by omega)

private theorem scalarLoopE_eq (b e : Nat) (he : e ≤ 54) :
    scalarLoopE
      (buildScalarU DiskCovering.N16.Lower.Candidate.QuinticData.words)
      (buildScalarV DiskCovering.N16.Lower.Candidate.QuinticData.words)
      (buildScalarRem DiskCovering.N16.Lower.Candidate.QuinticData.words)
      (buildScalarBounds DiskCovering.N16.Lower.Candidate.QuinticData.words)
      (buildBlockTc DiskCovering.N16.Lower.Candidate.QuinticData.words (buildScalarMeta DiskCovering.N16.Lower.Candidate.QuinticData.words)
        (fastIndex b 0) (fastIndex b 1) (fastIndex b 2) (fastIndex b 3) (fastIndex b 4))
      (buildBlockTs DiskCovering.N16.Lower.Candidate.QuinticData.words (buildScalarMeta DiskCovering.N16.Lower.Candidate.QuinticData.words)
        (fastIndex b 0) (fastIndex b 1) (fastIndex b 2) (fastIndex b 3) (fastIndex b 4))
      e = allScalarBoundsCheckFast.loopB.loopE b e := by
  have aux : ∀ r, e + r = 54 →
      scalarLoopE
        (buildScalarU DiskCovering.N16.Lower.Candidate.QuinticData.words)
        (buildScalarV DiskCovering.N16.Lower.Candidate.QuinticData.words)
        (buildScalarRem DiskCovering.N16.Lower.Candidate.QuinticData.words)
        (buildScalarBounds DiskCovering.N16.Lower.Candidate.QuinticData.words)
        (buildBlockTc DiskCovering.N16.Lower.Candidate.QuinticData.words (buildScalarMeta DiskCovering.N16.Lower.Candidate.QuinticData.words)
          (fastIndex b 0) (fastIndex b 1) (fastIndex b 2) (fastIndex b 3) (fastIndex b 4))
        (buildBlockTs DiskCovering.N16.Lower.Candidate.QuinticData.words (buildScalarMeta DiskCovering.N16.Lower.Candidate.QuinticData.words)
          (fastIndex b 0) (fastIndex b 1) (fastIndex b 2) (fastIndex b 3) (fastIndex b 4))
        e = allScalarBoundsCheckFast.loopB.loopE b e := by
    intro r
    induction r generalizing e with
    | zero =>
        intro hr
        have he' : e = 54 := by omega
        subst e
        rw [scalarLoopE.eq_def, ite_eq_right (by omega), allScalarBoundsCheckFast.loopB.loopE,
            dite_eq_right (by omega)]
    | succ r ih =>
        intro hr
        have hlt : e < 54 := by omega
        rw [scalarLoopE.eq_def, ite_eq_left hlt, allScalarBoundsCheckFast.loopB.loopE, dite_eq_left hlt]
        have hbnd : (buildScalarBounds DiskCovering.N16.Lower.Candidate.QuinticData.words)[e]! = scalarBoundFast e := by
          rw [buildScalarBounds]
          exact array_ofFn_get! _ ⟨e, hlt⟩
        have hup := scalarUpperLoop_eq b e 0 0 hlt (by omega)
        rw [hbnd, hup, ih (e + 1) (by omega) (by omega)]
        unfold scalarBoundCheckFast scalarUpperFast
        cases decide (scalarUpperFast.loop b e 0 0 ≤ scalarBoundFast e) <;> simp
  exact aux (54 - e) (by omega)

private theorem scalarLoopB_eq (b : Nat) (hb : b ≤ 4368) :
    scalarLoopB DiskCovering.N16.Lower.Candidate.QuinticData.words
      (buildScalarMeta DiskCovering.N16.Lower.Candidate.QuinticData.words)
      (buildScalarU DiskCovering.N16.Lower.Candidate.QuinticData.words)
      (buildScalarV DiskCovering.N16.Lower.Candidate.QuinticData.words)
      (buildScalarRem DiskCovering.N16.Lower.Candidate.QuinticData.words)
      (buildScalarBounds DiskCovering.N16.Lower.Candidate.QuinticData.words) b =
      allScalarBoundsCheckFast.loopB b := by
  have aux : ∀ r, b + r = 4368 →
      scalarLoopB DiskCovering.N16.Lower.Candidate.QuinticData.words
        (buildScalarMeta DiskCovering.N16.Lower.Candidate.QuinticData.words)
        (buildScalarU DiskCovering.N16.Lower.Candidate.QuinticData.words)
        (buildScalarV DiskCovering.N16.Lower.Candidate.QuinticData.words)
        (buildScalarRem DiskCovering.N16.Lower.Candidate.QuinticData.words)
        (buildScalarBounds DiskCovering.N16.Lower.Candidate.QuinticData.words) b =
        allScalarBoundsCheckFast.loopB b := by
    intro r
    induction r generalizing b with
    | zero =>
        intro hr
        have hb' : b = 4368 := by omega
        subst b
        rw [scalarLoopB.eq_def, ite_eq_right (by omega), allScalarBoundsCheckFast.loopB,
            dite_eq_right (by omega)]
    | succ r ih =>
        intro hr
        have hlt : b < 4368 := by omega
        rw [scalarLoopB.eq_def, ite_eq_left hlt, allScalarBoundsCheckFast.loopB, dite_eq_left hlt]
        have hi0 : (wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (indexOff + 5 * b)).toNat = fastIndex b 0 := rfl
        have hi1 : (wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (indexOff + 5 * b + 1)).toNat = fastIndex b 1 := rfl
        have hi2 : (wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (indexOff + 5 * b + 2)).toNat = fastIndex b 2 := rfl
        have hi3 : (wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (indexOff + 5 * b + 3)).toNat = fastIndex b 3 := rfl
        have hi4 : (wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (indexOff + 5 * b + 4)).toNat = fastIndex b 4 := rfl
        dsimp only
        rw [hi0, hi1, hi2, hi3, hi4, scalarLoopE_eq b 0 (by omega), ih (b + 1) (by omega) (by omega)]
        cases allScalarBoundsCheckFast.loopB.loopE b 0 <;> rfl
  exact aux (4368 - b) (by omega)

private theorem allScalarBoundsCheckNative_eq :
    allScalarBoundsCheckNative DiskCovering.N16.Lower.Candidate.QuinticData.words = allScalarBoundsCheckFast := by
  unfold allScalarBoundsCheckNative allScalarBoundsCheckFast
  exact scalarLoopB_eq 0 (by omega)

private theorem allScalarBoundsCheckNative_true :
    allScalarBoundsCheckNative DiskCovering.N16.Lower.Candidate.QuinticData.words = true := by
  native_decide

theorem allScalarBoundsCheckFast_true : allScalarBoundsCheckFast = true :=
  allScalarBoundsCheckNative_eq.symm.trans allScalarBoundsCheckNative_true

end DiskCovering.N16.Lower.Candidate.QuinticScalarFastBinding
