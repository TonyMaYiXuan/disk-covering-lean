module

public import DiskCovering.N16.Lower.Candidate.QuinticMatrixFastBinding
meta import DiskCovering.N16.Lower.Candidate.QuinticMatrixFastBinding
public import DiskCovering.N16.Lower.NativeKernel
meta import DiskCovering.N16.Lower.NativeKernel

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N16.Lower.Candidate.QuinticMatrixFastBinding

open DiskCovering.N16.Lower.Candidate.QuinticData
open Exact.Matrix.FiniteMatrixCertificate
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

private theorem collectNz_toList (mb d : Nat) (acc : Array (Nat × Int)) (hd : d ≤ 11) :
    (collectNz DiskCovering.N16.Lower.Candidate.QuinticData.words mb d acc).toList =
      acc.toList ++
        (List.range' d (11 - d)).filterMap (fun x =>
          let f := wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (mb + 7 + x)
          if f == 0 then none else some (x, f)) := by
  have aux : ∀ r, d + r = 11 →
      (collectNz DiskCovering.N16.Lower.Candidate.QuinticData.words mb d acc).toList =
        acc.toList ++
          (List.range' d r).filterMap (fun x =>
            let f := wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (mb + 7 + x)
            if f == 0 then none else some (x, f)) := by
    intro r
    induction r generalizing d acc with
    | zero =>
        intro hdr
        have hd' : d = 11 := by omega
        subst d
        rw [collectNz.eq_def, ite_eq_right (by omega)]
        simp
    | succ r ih =>
        intro hdr
        have hdlt : d < 11 := by omega
        rw [collectNz.eq_def, ite_eq_left hdlt]
        have hrec := ih (d + 1)
          (if wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (mb + 7 + d) == 0 then acc
           else acc.push (d, wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (mb + 7 + d)))
          (by omega) (by omega)
        rw [hrec, List.range'_succ]
        by_cases hz : wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (mb + 7 + d) = 0
        · simp [hz]
        · simp [hz, List.append_assoc]
  exact aux (11 - d) (by omega)

private theorem addModeRecJ_eq_foldl (acc : Array Int) (cfi : Int) (rowOff : Nat)
    (nz : Array (Nat × Int)) (pj : Nat) (hpj : pj ≤ nz.size) :
    addModeRecJ acc cfi rowOff nz pj =
      (nz.toList.drop pj).foldl
        (fun a p => a.set! (rowOff + p.1) (a[rowOff + p.1]! + cfi * p.2)) acc := by
  have aux : ∀ r, pj + r = nz.size →
      addModeRecJ acc cfi rowOff nz pj =
        (nz.toList.drop pj).foldl
          (fun a p => a.set! (rowOff + p.1) (a[rowOff + p.1]! + cfi * p.2)) acc := by
    intro r
    induction r generalizing pj acc with
    | zero =>
        intro hr
        have hpj' : pj = nz.size := by omega
        subst pj
        rw [addModeRecJ.eq_def, dite_eq_right (by omega)]
        have hdrop : nz.toList.drop nz.size = [] := by
          rw [List.drop_eq_nil_iff]
          simp
        rw [hdrop, List.foldl_nil]
    | succ r ih =>
        intro hr
        have hlt : pj < nz.size := by omega
        rw [addModeRecJ.eq_def, dite_eq_left hlt]
        have hdrop : nz.toList.drop pj = nz[pj] :: nz.toList.drop (pj + 1) := by
          have hlt' : pj < nz.toList.length := by simpa using hlt
          rw [← List.cons_getElem_drop_succ (h := hlt')]
          rfl
        rw [hdrop, List.foldl_cons]
        exact ih (acc.set! (rowOff + (nz[pj]).1)
          (acc[rowOff + (nz[pj]).1]! + cfi * (nz[pj]).2)) (pj + 1) (by omega) (by omega)
  exact aux (nz.size - pj) (by omega)

private theorem addModeLoopJ_zero (m : Nat) (coeff : Int) (i j : Nat) (acc : Array Int)
    (hj : j ≤ 11) :
    addMode.loopI.loopJ m coeff i 0 j acc = acc := by
  have aux : ∀ r, j + r = 11 → addMode.loopI.loopJ m coeff i 0 j acc = acc := by
    intro r
    induction r generalizing j acc with
    | zero =>
        intro hr
        have hj' : j = 11 := by omega
        subst j
        rw [addMode.loopI.loopJ, dite_eq_right (by omega)]
    | succ r ih =>
        intro hr
        have hlt : j < 11 := by omega
        rw [addMode.loopI.loopJ, dite_eq_left hlt]
        simp only [true_or, ↓reduceIte]
        exact ih (j + 1) acc (by omega) (by omega)
  exact aux (11 - j) (by omega)

private theorem addModeLoopJ_nonzero (m : Nat) (coeff : Int) (i : Nat) (fi : Int)
    (hfi : fi ≠ 0) (j : Nat) (acc : Array Int) (hj : j ≤ 11) :
    addMode.loopI.loopJ m coeff i fi j acc =
      ((List.range' j (11 - j)).filterMap (fun x =>
          let f := wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (216 + 18 * m + 7 + x)
          if f == 0 then none else some (x, f))).foldl
        (fun a p => a.set! (i * 11 + p.1) (a[i * 11 + p.1]! + (coeff * fi) * p.2)) acc := by
  have aux : ∀ r, j + r = 11 →
      addMode.loopI.loopJ m coeff i fi j acc =
        ((List.range' j r).filterMap (fun x =>
            let f := wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (216 + 18 * m + 7 + x)
            if f == 0 then none else some (x, f))).foldl
          (fun a p => a.set! (i * 11 + p.1) (a[i * 11 + p.1]! + (coeff * fi) * p.2)) acc := by
    intro r
    induction r generalizing j acc with
    | zero =>
        intro hr
        have hj' : j = 11 := by omega
        subst j
        rw [addMode.loopI.loopJ, dite_eq_right (by omega)]
        simp
    | succ r ih =>
        intro hr
        have hlt : j < 11 := by omega
        rw [addMode.loopI.loopJ, dite_eq_left hlt, List.range'_succ]
        have hfreq : fastFrequency m (j + 1) = wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (216 + 18 * m + 7 + j) := by
          unfold fastFrequency wAt intAt
          congr 1
          omega
        rw [hfreq]
        by_cases hfj : wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (216 + 18 * m + 7 + j) = 0
        · simp only [hfj, beq_self_eq_true, ↓reduceIte, or_true, List.filterMap_cons]
          exact ih (j + 1) acc (by omega) (by omega)
        · have hbeq : (wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (216 + 18 * m + 7 + j) == 0) = false :=
            beq_false_of_ne hfj
          have hor : ¬ (fi = 0 ∨ wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (216 + 18 * m + 7 + j) = 0) :=
            not_or.mpr ⟨hfi, hfj⟩
          simp only [hor, ↓reduceIte, hbeq, List.filterMap_cons]
          exact ih (j + 1) _ (by omega) (by omega)
  exact aux (11 - j) (by omega)

private theorem addModeRecI_eq_foldl (acc : Array Int) (coeff : Int)
    (nz : Array (Nat × Int)) (pi : Nat) (hpi : pi ≤ nz.size) :
    addModeRecI acc coeff nz pi =
      (nz.toList.drop pi).foldl
        (fun a p => addModeRecJ a (coeff * p.2) (p.1 * 11) nz 0) acc := by
  have aux : ∀ r, pi + r = nz.size →
      addModeRecI acc coeff nz pi =
        (nz.toList.drop pi).foldl
          (fun a p => addModeRecJ a (coeff * p.2) (p.1 * 11) nz 0) acc := by
    intro r
    induction r generalizing pi acc with
    | zero =>
        intro hr
        have hpi' : pi = nz.size := by omega
        subst pi
        rw [addModeRecI.eq_def, dite_eq_right (by omega)]
        have hdrop : nz.toList.drop nz.size = [] := by
          rw [List.drop_eq_nil_iff]
          simp
        rw [hdrop, List.foldl_nil]
    | succ r ih =>
        intro hr
        have hlt : pi < nz.size := by omega
        rw [addModeRecI.eq_def, dite_eq_left hlt]
        have hdrop : nz.toList.drop pi = nz[pi] :: nz.toList.drop (pi + 1) := by
          have hlt' : pi < nz.toList.length := by simpa using hlt
          rw [← List.cons_getElem_drop_succ (h := hlt')]
          rfl
        rw [hdrop, List.foldl_cons]
        exact ih (addModeRecJ acc (coeff * (nz[pi]).2) ((nz[pi]).1 * 11) nz 0)
          (pi + 1) (by omega) (by omega)
  exact aux (nz.size - pi) (by omega)

private theorem addModeLoopI_eq_foldl (m : Nat) (coeff : Int)
    (nz : Array (Nat × Int))
    (hnz : nz.toList = (List.range' 0 11).filterMap (fun x =>
        let f := wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (216 + 18 * m + 7 + x)
        if f == 0 then none else some (x, f)))
    (i : Nat) (acc : Array Int) (hi : i ≤ 11) :
    addMode.loopI m coeff i acc =
      ((List.range' i (11 - i)).filterMap (fun x =>
          let f := wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (216 + 18 * m + 7 + x)
          if f == 0 then none else some (x, f))).foldl
        (fun a p => addModeRecJ a (coeff * p.2) (p.1 * 11) nz 0) acc := by
  have aux : ∀ r, i + r = 11 →
      addMode.loopI m coeff i acc =
        ((List.range' i r).filterMap (fun x =>
            let f := wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (216 + 18 * m + 7 + x)
            if f == 0 then none else some (x, f))).foldl
          (fun a p => addModeRecJ a (coeff * p.2) (p.1 * 11) nz 0) acc := by
    intro r
    induction r generalizing i acc with
    | zero =>
        intro hr
        have hi' : i = 11 := by omega
        subst i
        rw [addMode.loopI, dite_eq_right (by omega)]
        simp
    | succ r ih =>
        intro hr
        have hlt : i < 11 := by omega
        rw [addMode.loopI, dite_eq_left hlt, List.range'_succ]
        have hfreq : fastFrequency m (i + 1) = wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (216 + 18 * m + 7 + i) := by
          unfold fastFrequency wAt intAt
          congr 1
          omega
        rw [hfreq]
        by_cases hfi : wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (216 + 18 * m + 7 + i) = 0
        · simp only [hfi, beq_self_eq_true, ↓reduceIte, List.filterMap_cons]
          rw [addModeLoopJ_zero m coeff i 0 acc (by omega)]
          exact ih (i + 1) acc (by omega) (by omega)
        · have hbeq : (wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (216 + 18 * m + 7 + i) == 0) = false :=
            beq_false_of_ne hfi
          simp only [hbeq, List.filterMap_cons]
          have hJ : addMode.loopI.loopJ m coeff i (wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (216 + 18 * m + 7 + i)) 0 acc =
              addModeRecJ acc (coeff * wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (216 + 18 * m + 7 + i)) (i * 11) nz 0 := by
            rw [addModeLoopJ_nonzero m coeff i _ hfi 0 acc (by omega),
                addModeRecJ_eq_foldl acc _ (i * 11) nz 0 (by omega)]
            simp only [Nat.sub_zero, List.drop_zero, hnz]
          rw [hJ]
          exact ih (i + 1) _ (by omega) (by omega)
  exact aux (11 - i) (by omega)

private theorem fastBlockLoop_eq (recs : Array ModeRec)
    (hrecs : recs = buildModeRecs DiskCovering.N16.Lower.Candidate.QuinticData.words)
    (b m : Nat) (acc : Array Int) (hm : m ≤ 2278) :
    fastBlockLoop DiskCovering.N16.Lower.Candidate.QuinticData.words recs
      (fastIndex b 0) (fastIndex b 1) (fastIndex b 2) (fastIndex b 3) (fastIndex b 4) m acc =
      fastBlock.loop b m acc := by
  have aux : ∀ r, m + r = 2278 →
      fastBlockLoop DiskCovering.N16.Lower.Candidate.QuinticData.words recs
        (fastIndex b 0) (fastIndex b 1) (fastIndex b 2) (fastIndex b 3) (fastIndex b 4) m acc =
        fastBlock.loop b m acc := by
    intro r
    induction r generalizing m acc with
    | zero =>
        intro hr
        have hm' : m = 2278 := by omega
        subst m
        rw [fastBlockLoop.eq_def, ite_eq_right (by omega), fastBlock.loop, dite_eq_right (by omega)]
    | succ r ih =>
        intro hr
        have hlt : m < 2278 := by omega
        rw [fastBlockLoop.eq_def, ite_eq_left hlt, fastBlock.loop, dite_eq_left hlt]
        have hmr : recs[m]! =
            { r36 := (wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (216 + 18 * m)).toNat * 36
              posMask := (wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (216 + 18 * m + 1)).toNat
              negMask := (wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (216 + 18 * m + 2)).toNat
              u := wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (216 + 18 * m + 3)
              v := wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (216 + 18 * m + 4)
              rem1e8 := wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (216 + 18 * m + 5) * 100000000
              nz := collectNz DiskCovering.N16.Lower.Candidate.QuinticData.words (216 + 18 * m) 0 (Array.mkEmpty 4) } := by
          rw [hrecs, buildModeRecs]
          exact array_ofFn_get! _ ⟨m, hlt⟩
        have hcoeff :
            (recs[m]!).u * wAt DiskCovering.N16.Lower.Candidate.QuinticData.words
                (2 * ((recs[m]!).r36 +
                  maskCount5 (recs[m]!).posMask (fastIndex b 0) (fastIndex b 1)
                    (fastIndex b 2) (fastIndex b 3) (fastIndex b 4) * 6 +
                  maskCount5 (recs[m]!).negMask (fastIndex b 0) (fastIndex b 1)
                    (fastIndex b 2) (fastIndex b 3) (fastIndex b 4))) +
            (recs[m]!).v * wAt DiskCovering.N16.Lower.Candidate.QuinticData.words
                (2 * ((recs[m]!).r36 +
                  maskCount5 (recs[m]!).posMask (fastIndex b 0) (fastIndex b 1)
                    (fastIndex b 2) (fastIndex b 3) (fastIndex b 4) * 6 +
                  maskCount5 (recs[m]!).negMask (fastIndex b 0) (fastIndex b 1)
                    (fastIndex b 2) (fastIndex b 3) (fastIndex b 4)) + 1) -
            (recs[m]!).rem1e8 = fastCoefficient b m := by
          rw [hmr]
          dsimp only
          rw [maskCount5_eq_fastMaskCount, maskCount5_eq_fastMaskCount]
          rfl
        have hnz : (recs[m]!).nz.toList = (List.range' 0 11).filterMap (fun x =>
            let f := wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (216 + 18 * m + 7 + x)
            if f == 0 then none else some (x, f)) := by
          rw [hmr]
          dsimp only
          have h := collectNz_toList (216 + 18 * m) 0 (Array.mkEmpty 4) (by omega)
          simpa using h
        have hstep :
            addModeRecI acc
              ((recs[m]!).u * wAt DiskCovering.N16.Lower.Candidate.QuinticData.words
                  (2 * ((recs[m]!).r36 +
                    maskCount5 (recs[m]!).posMask (fastIndex b 0) (fastIndex b 1)
                      (fastIndex b 2) (fastIndex b 3) (fastIndex b 4) * 6 +
                    maskCount5 (recs[m]!).negMask (fastIndex b 0) (fastIndex b 1)
                      (fastIndex b 2) (fastIndex b 3) (fastIndex b 4))) +
              (recs[m]!).v * wAt DiskCovering.N16.Lower.Candidate.QuinticData.words
                  (2 * ((recs[m]!).r36 +
                    maskCount5 (recs[m]!).posMask (fastIndex b 0) (fastIndex b 1)
                      (fastIndex b 2) (fastIndex b 3) (fastIndex b 4) * 6 +
                    maskCount5 (recs[m]!).negMask (fastIndex b 0) (fastIndex b 1)
                      (fastIndex b 2) (fastIndex b 3) (fastIndex b 4)) + 1) -
              (recs[m]!).rem1e8)
              (recs[m]!).nz 0 = addMode b m acc := by
          rw [hcoeff]
          unfold addMode
          rw [addModeRecI_eq_foldl acc (fastCoefficient b m) (recs[m]!).nz 0 (by omega),
              addModeLoopI_eq_foldl m (fastCoefficient b m) (recs[m]!).nz hnz 0 acc (by omega)]
          simp only [Nat.sub_zero, List.drop_zero, hnz]
        dsimp only
        rw [hstep]
        exact ih (m + 1) (addMode b m acc) (by omega) (by omega)
  exact aux (2278 - m) (by omega)

private theorem diagSubLoop_eq (i : Nat) (acc : Array Int) (hi : i ≤ 11) :
    diagSubLoop i acc = fastBlock.diag i acc := by
  have aux : ∀ r, i + r = 11 → diagSubLoop i acc = fastBlock.diag i acc := by
    intro r
    induction r generalizing i acc with
    | zero =>
        intro hr
        have hi' : i = 11 := by omega
        subst i
        rw [diagSubLoop.eq_def, ite_eq_right (by omega), fastBlock.diag, dite_eq_right (by omega)]
    | succ r ih =>
        intro hr
        have hlt : i < 11 := by omega
        rw [diagSubLoop.eq_def, ite_eq_left hlt, fastBlock.diag, dite_eq_left hlt]
        exact ih (i + 1) _ (by omega) (by omega)
  exact aux (11 - i) (by omega)

private theorem fastBlockNative_eq (recs : Array ModeRec)
    (hrecs : recs = buildModeRecs DiskCovering.N16.Lower.Candidate.QuinticData.words) (b : Nat) :
    fastBlockNativeWithRecs DiskCovering.N16.Lower.Candidate.QuinticData.words recs b = fastBlock b := by
  unfold fastBlockNativeWithRecs fastBlock
  have hi0 : (wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (indexOff + 5 * b)).toNat = fastIndex b 0 := rfl
  have hi1 : (wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (indexOff + 5 * b + 1)).toNat = fastIndex b 1 := rfl
  have hi2 : (wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (indexOff + 5 * b + 2)).toNat = fastIndex b 2 := rfl
  have hi3 : (wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (indexOff + 5 * b + 3)).toNat = fastIndex b 3 := rfl
  have hi4 : (wAt DiskCovering.N16.Lower.Candidate.QuinticData.words (indexOff + 5 * b + 4)).toNat = fastIndex b 4 := rfl
  dsimp only
  rw [hi0, hi1, hi2, hi3, hi4,
      fastBlockLoop_eq recs hrecs b 0 _ (by omega),
      diagSubLoop_eq 0 _ (by omega)]

private theorem copyBlockLoop_eq (b k : Nat) (block acc : Array Int) (hk : k ≤ 121) :
    copyBlockLoop b k block acc = fastMatrixWords.loop.copy b block k acc := by
  have aux : ∀ r, k + r = 121 →
      copyBlockLoop b k block acc = fastMatrixWords.loop.copy b block k acc := by
    intro r
    induction r generalizing k acc with
    | zero =>
        intro hr
        have hk' : k = 121 := by omega
        subst k
        rw [copyBlockLoop.eq_def, ite_eq_right (by omega), fastMatrixWords.loop.copy, dite_eq_right (by omega)]
    | succ r ih =>
        intro hr
        have hlt : k < 121 := by omega
        rw [copyBlockLoop.eq_def, ite_eq_left hlt, fastMatrixWords.loop.copy, dite_eq_left hlt]
        exact ih (k + 1) _ (by omega) (by omega)
  exact aux (121 - k) (by omega)

private theorem fastMatrixWordsLoop_eq (recs : Array ModeRec)
    (hrecs : recs = buildModeRecs DiskCovering.N16.Lower.Candidate.QuinticData.words)
    (b : Nat) (acc : Array Int) (hb : b ≤ 4368) :
    fastMatrixWordsLoop DiskCovering.N16.Lower.Candidate.QuinticData.words recs b acc = fastMatrixWords.loop b acc := by
  have aux : ∀ r, b + r = 4368 →
      fastMatrixWordsLoop DiskCovering.N16.Lower.Candidate.QuinticData.words recs b acc = fastMatrixWords.loop b acc := by
    intro r
    induction r generalizing b acc with
    | zero =>
        intro hr
        have hb' : b = 4368 := by omega
        subst b
        rw [fastMatrixWordsLoop.eq_def, ite_eq_right (by omega), fastMatrixWords.loop, dite_eq_right (by omega)]
    | succ r ih =>
        intro hr
        have hlt : b < 4368 := by omega
        rw [fastMatrixWordsLoop.eq_def, ite_eq_left hlt, fastMatrixWords.loop, dite_eq_left hlt]
        dsimp only
        rw [fastBlockNative_eq recs hrecs b, copyBlockLoop_eq b 0 _ acc (by omega)]
        exact ih (b + 1) _ (by omega) (by omega)
  exact aux (4368 - b) (by omega)

theorem fastMatrixWordsNative_eq :
    fastMatrixWordsNative DiskCovering.N16.Lower.Candidate.QuinticData.words = fastMatrixWords := by
  unfold fastMatrixWordsNative fastMatrixWords
  exact fastMatrixWordsLoop_eq (buildModeRecs DiskCovering.N16.Lower.Candidate.QuinticData.words) rfl 0 _ (by omega)

end DiskCovering.N16.Lower.Candidate.QuinticMatrixFastBinding
