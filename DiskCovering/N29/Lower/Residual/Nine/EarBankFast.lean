module

public import DiskCovering.N29.Lower.Residual.Nine.EarAreaPrice
public import DiskCovering.N29.Lower.Residual.Nine.EarAreaDefaults
public import DiskCovering.N29.Lower.Residual.Twelve.AreaPlainAll
meta import DiskCovering.N29.Lower.Residual.Nine.EarAreaPrice
meta import DiskCovering.N29.Lower.Residual.Nine.EarAreaDefaults
meta import DiskCovering.N29.Lower.Residual.Twelve.AreaPlainAll

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area
open DiskCovering.N29.Lower.Residual.Receiver (table)
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (rows)
open Bridge.Receiver.BridgeLeaf (Slot)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Classification.OriginalArea DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular
open scoped BigOperators

private def closedLo (cl : Array (Array ℤ)) (i j : Slot) : ℚ :=
  -(Exact.Root.IntegerDifferenceClosure.matrixGet (2 * DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Screen.den) cl j i : ℚ) / DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Screen.den + Bridge.Receiver.BridgeLeaf.Window.wrap i j

private def closedHi (cl : Array (Array ℤ)) (i j : Slot) : ℚ :=
  (Exact.Root.IntegerDifferenceClosure.matrixGet (2 * DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Screen.den) cl i j : ℚ) / DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Screen.den + Bridge.Receiver.BridgeLeaf.Window.wrap i j

private theorem basePhases_checked :
    ∀ j : Fin 8, (basePhases.get j).checked = true := by native_decide

theorem standard_checked :
    ∀ k : Fin 136, (standard.get k).checked = true := by
  intro k
  change (standard[k.val]).checked = true
  simp only [standard, Vector.getElem_ofFn]
  exact basePhases_checked (Fin.ofNat 8 k.val)

@[no_expose] def withinFast (w : Slot → ℕ) (p : Vector DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Phase 136) : Bool :=
  let cl := DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Screen.closed w
  (List.finRange 136).all fun k =>
    let xy := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.pair k
    let pk := p.get k
    decide (pk.checked = true ∧ pk.lo ≤ closedLo cl xy.1 xy.2 ∧ closedHi cl xy.1 xy.2 ≤ pk.hi)

theorem withinFast_eq (w : Slot → ℕ) (p : Vector DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Phase 136) :
    withinFast w p = true ↔ within w p := by
  simp only [withinFast, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq,
    within]
  simp only [closedLo, closedHi, lo, hi]

@[no_expose] def withinStandardFast (w : Slot → ℕ) : Bool :=
  let cl := DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Screen.closed w
  (List.finRange 136).all fun k =>
    let xy := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.pair k
    let pk := standard.get k
    decide (pk.lo ≤ closedLo cl xy.1 xy.2 ∧ closedHi cl xy.1 xy.2 ≤ pk.hi)

theorem withinStandardFast_eq (w : Slot → ℕ) :
    withinStandardFast w = true ↔ within w standard := by
  rw [← withinFast_eq w standard]
  simp only [withinStandardFast, withinFast, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq]
  constructor
  · intro h k
    exact ⟨standard_checked k, h k⟩
  · intro h k
    exact ⟨(h k).2.1, (h k).2.2⟩

theorem option_any_imp {α : Type _} {p q : α → Bool} (h : ∀ x, p x = true → q x = true)
    {o : Option α} (ho : o.any p = true) : o.any q = true := by
  cases o with
  | none => simp at ho
  | some x => simpa using h x (by simpa using ho)

theorem vecGet_ofFn {n : ℕ} {α : Type _} (f : Fin n → α) :
    (fun e : Fin n => (Vector.ofFn f).get e) = f := by
  funext e
  change (Vector.ofFn f)[e.val] = f e
  simp only [Vector.getElem_ofFn]

@[no_expose] def r43AreaQ : Lower.NativeKernel.Q :=
  Lower.Classification.NativeBridge.ofRat (39 * faceCap)

theorem r43AreaQ_den_pos : 0 < r43AreaQ.den :=
  Lower.Classification.NativeBridge.ofRat_den_pos _

theorem r43AreaQ_toRat : Lower.Classification.NativeBridge.toRat r43AreaQ = 39 * faceCap :=
  Lower.Classification.NativeBridge.toRat_ofRat _

@[no_expose] def r44AreaQ : Lower.NativeKernel.Q :=
  Lower.Classification.NativeBridge.ofRat (13 * faceCap)

theorem r44AreaQ_den_pos : 0 < r44AreaQ.den :=
  Lower.Classification.NativeBridge.ofRat_den_pos _

theorem r44AreaQ_toRat : Lower.Classification.NativeBridge.toRat r44AreaQ = 13 * faceCap :=
  Lower.Classification.NativeBridge.toRat_ofRat _

@[no_expose] def r45AreaQ : Lower.NativeKernel.Q :=
  Lower.Classification.NativeBridge.ofRat (22 * faceCap)

theorem r45AreaQ_den_pos : 0 < r45AreaQ.den :=
  Lower.Classification.NativeBridge.ofRat_den_pos _

theorem r45AreaQ_toRat : Lower.Classification.NativeBridge.toRat r45AreaQ = 22 * faceCap :=
  Lower.Classification.NativeBridge.toRat_ofRat _

@[no_expose] def lFaceQ : Lower.NativeKernel.Q :=
  Lower.Classification.NativeBridge.ofRat lowerFace

theorem lFaceQ_den_pos : 0 < lFaceQ.den :=
  Lower.Classification.NativeBridge.ofRat_den_pos _

theorem lFaceQ_toRat : Lower.Classification.NativeBridge.toRat lFaceQ = lowerFace :=
  Lower.Classification.NativeBridge.toRat_ofRat _

@[no_expose] def standardPhInt : Array Lower.NativeKernel.Q :=
  DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhInt standard

theorem standardPhInt_den_pos (k : Fin 136) :
    0 < (standardPhInt.getD k.val Lower.NativeKernel.Q.zero).den :=
  DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhInt_den_pos standard k

theorem standardPhInt_toRat (k : Fin 136) :
    Lower.Classification.NativeBridge.toRat (standardPhInt.getD k.val Lower.NativeKernel.Q.zero) =
      (standard.get k).intercept :=
  DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhInt_toRat standard k

@[no_expose] def standardPhCos : Array ℤ :=
  DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhCos standard

theorem standardPhCos_getD (k : Fin 136) :
    standardPhCos.getD k.val 0 = (standard.get k).cosine :=
  DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhCos_getD standard k

@[no_expose] def standardPhSin : Array ℤ :=
  DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhSin standard

theorem standardPhSin_getD (k : Fin 136) :
    standardPhSin.getD k.val 0 = (standard.get k).sine :=
  DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhSin_getD standard k

theorem accounts_form (loss : ℚ) (w : Slot → ℕ) (tbl : Vector DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Triple 26)
    (p : Vector DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Phase 136) (e : Fin 271) :
    (accounts loss w tbl p e).form = (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rows w tbl p e).form := by
  unfold accounts DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rows
  by_cases h1 : e.val < 17
  · simp [h1]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : e.val < 43
    · simp [h2]
    · simp only [h2, ↓reduceDIte]
      by_cases h3 : e.val < 49
      · simp only [h3, ↓reduceDIte]
        suffices ∀ idx : Fin 6, (areaCells w loss idx).form = (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.bounds w idx).form from
          this ⟨e.val - 43, by omega⟩
        intro idx
        fin_cases idx <;> rfl
      · simp only [h3, ↓reduceDIte]

theorem checkNumericBase_accounts_iff (cArr : Array ℤ) (lossQ : Lower.NativeKernel.Q) (loss : ℚ)
    (hloss : 0 < lossQ.den) (hlossRat : Lower.Classification.NativeBridge.toRat lossQ = loss)
    (w : Slot → ℕ) (tbl : Vector DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Triple 26) (ph : Vector DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Phase 136)
    (phInt : Array Lower.NativeKernel.Q)
    (hphDen : ∀ k : Fin 136, 0 < (phInt.getD k.val Lower.NativeKernel.Q.zero).den)
    (hphRat : ∀ k : Fin 136,
      Lower.Classification.NativeBridge.toRat (phInt.getD k.val Lower.NativeKernel.Q.zero) = (ph.get k).intercept) :
    Lower.NativeKernel.EarArea.checkNumericBase cArr false DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.cap2Q DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.limitQ
        lossQ r43AreaQ r44AreaQ r45AreaQ lFaceQ phInt = true ↔
      DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.numeric (fun e : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags => cArr.getD e.val 0)
        (accounts loss w tbl ph) = true := by
  unfold Lower.NativeKernel.EarArea.checkNumericBase
  rw [Bool.and_eq_true_iff]
  have hcom := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.checkNumericCommon_iff cArr false DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.cap2Q
    DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.limitQ lossQ r43AreaQ r44AreaQ r45AreaQ lFaceQ phInt 0 Lower.NativeKernel.Q.zero
    DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.cap2Q_den_pos DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.limitQ_den_pos hloss
    r43AreaQ_den_pos r44AreaQ_den_pos r45AreaQ_den_pos lFaceQ_den_pos (by decide) hphDen
  dsimp only at hcom
  simp only [Int.cast_zero, Lower.Classification.NativeBridge.toRat_zero, add_zero, zero_add,
    ite_false, Bool.false_eq_true, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.cap2Q_toRat, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.limitQ_toRat,
    hlossRat, r43AreaQ_toRat, r44AreaQ_toRat, r45AreaQ_toRat, lFaceQ_toRat] at hcom
  set c := fun e : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags => cArr.getD e.val 0
  set b := accounts loss w tbl ph
  have hSignIff : (Lower.NativeKernel.Simplex.allRangeFrom 0 185 fun e => decide (0 ≤ cArr.getD e 0)) = true ↔
      ∀ e : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags, (b e).signed = false → 0 ≤ c e := by
    rw [Lower.Classification.NativeBridge.allRangeFrom_eq_true]
    constructor
    · intro hneg e hs
      by_cases hlt : e.val < 185
      · exact of_decide_eq_true (hneg e.val (Nat.zero_le _) hlt)
      · exfalso
        have hsTrue : (b e).signed = true := by
          dsimp [b]; unfold accounts; dsimp only
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right hlt]
          split_ifs <;> rfl
        rw [hs] at hsTrue; contradiction
    · intro hsign e h0 hlt
      refine decide_eq_true (hsign ⟨e, by omega⟩ ?_)
      dsimp [b]; unfold accounts; dsimp only
      by_cases h1 : e < 17
      · simp [h1]; rfl
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : e < 43
        · simp [h2]; rfl
        · simp only [h2, ↓reduceDIte]
          by_cases h3 : e < 49
          · simp only [h3, ↓reduceDIte]
            suffices ∀ idx : Fin 6, (areaCells w loss idx).signed = false from this ⟨e - 43, by omega⟩
            intro idx
            fin_cases idx <;> rfl
          · simp only [h3, ↓reduceDIte]
            rw [dite_eq_left (by omega : e < 185)]; rfl
  have hRate : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rate c b =
      (∑ i : Fin 17, 2 * (cArr.getD i.val 0 : ℚ)) +
      (∑ j : Fin 26, 3 * (cArr.getD (17 + j.val) 0 : ℚ)) +
      (cArr.getD 43 0 : ℚ) * (39 * faceCap) +
      (cArr.getD 44 0 : ℚ) * (13 * faceCap) +
      (cArr.getD 45 0 : ℚ) * (22 * faceCap) +
      ((cArr.getD 46 0 : ℚ) * (loss - 22 * lowerFace) +
       (cArr.getD 47 0 : ℚ) * (loss - 13 * lowerFace) +
       (cArr.getD 48 0 : ℚ) * (loss - 9 * lowerFace)) := by
    unfold DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rate
    rw [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.sum_fin_blocks_271 (fun e : Fin 271 => (c e : ℚ) * (b e).radius)]
    have ha : ∑ i : Fin 17, (c ⟨i.val, by omega⟩ : ℚ) * (b ⟨i.val, by omega⟩).radius =
        ∑ i : Fin 17, 2 * (cArr.getD i.val 0 : ℚ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hr : (b ⟨i.val, by omega⟩).radius = 2 := by dsimp [b]; unfold accounts; dsimp only; rw [dite_eq_left i.isLt]; rfl
      rw [hr]; dsimp [c]; ring
    have hb' : ∑ j : Fin 26, (c ⟨17 + j.val, by omega⟩ : ℚ) * (b ⟨17 + j.val, by omega⟩).radius =
        ∑ j : Fin 26, 3 * (cArr.getD (17 + j.val) 0 : ℚ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hr : (b ⟨17 + j.val, by omega⟩).radius = 3 := by
        dsimp [b]; unfold accounts; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]; rfl
      rw [hr]; dsimp [c]; ring
    have h43 : (b ⟨43, by omega⟩).radius = 39 * faceCap := by dsimp [b]; unfold accounts areaCells; rfl
    have h44 : (b ⟨44, by omega⟩).radius = 13 * faceCap := by dsimp [b]; unfold accounts areaCells; rfl
    have h45 : (b ⟨45, by omega⟩).radius = 22 * faceCap := by dsimp [b]; unfold accounts areaCells; rfl
    have h46 : (b ⟨46, by omega⟩).radius = loss - 22 * lowerFace := by dsimp [b]; unfold accounts areaCells; rfl
    have h47 : (b ⟨47, by omega⟩).radius = loss - 13 * lowerFace := by dsimp [b]; unfold accounts areaCells; rfl
    have h48 : (b ⟨48, by omega⟩).radius = loss - 9 * lowerFace := by dsimp [b]; unfold accounts areaCells; rfl
    have hc : ∑ k : Fin 136, (c ⟨49 + k.val, by omega⟩ : ℚ) * (b ⟨49 + k.val, by omega⟩).radius = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hr : (b ⟨49 + k.val, by omega⟩).radius = 0 := by
        dsimp [b]; unfold accounts; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]; rfl
      rw [hr, mul_zero]
    have hd : ∑ m : Fin 52, (c ⟨185 + m.val, by omega⟩ : ℚ) * (b ⟨185 + m.val, by omega⟩).radius = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      have hr : (b ⟨185 + m.val, by omega⟩).radius = 0 := by
        dsimp [b]; unfold accounts; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]; rfl
      rw [hr, mul_zero]
    have he : ∑ i : Fin 17, (c ⟨237 + i.val, by omega⟩ : ℚ) * (b ⟨237 + i.val, by omega⟩).radius = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hr : (b ⟨237 + i.val, by omega⟩).radius = 0 := by
        dsimp [b]; unfold accounts; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]; rfl
      rw [hr, mul_zero]
    have hf : ∑ i : Fin 17, (c ⟨254 + i.val, by omega⟩ : ℚ) * (b ⟨254 + i.val, by omega⟩).radius = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hr : (b ⟨254 + i.val, by omega⟩).radius = 0 := by
        dsimp [b]; unfold accounts; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]; rfl
      rw [hr, mul_zero]
    rw [ha, hb', h43, h44, h45, h46, h47, h48, hc, hd, he, hf]
    dsimp [c]; ring
  have hFee : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.fee c b =
      (∑ i : Fin 17, (cArr.getD (254 + i.val) 0 : ℚ)) +
      (∑ k : Fin 136, (cArr.getD (49 + k.val) 0 : ℚ) *
        Lower.Classification.NativeBridge.toRat (phInt.getD k.val Lower.NativeKernel.Q.zero)) := by
    unfold DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.fee
    rw [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.sum_fin_blocks_271 (fun e : Fin 271 => (c e : ℚ) * (b e).constant)]
    have ha : ∑ i : Fin 17, (c ⟨i.val, by omega⟩ : ℚ) * (b ⟨i.val, by omega⟩).constant = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hr : (b ⟨i.val, by omega⟩).constant = 0 := by dsimp [b]; unfold accounts; dsimp only; rw [dite_eq_left i.isLt]; rfl
      rw [hr, mul_zero]
    have hb' : ∑ j : Fin 26, (c ⟨17 + j.val, by omega⟩ : ℚ) * (b ⟨17 + j.val, by omega⟩).constant = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hr : (b ⟨17 + j.val, by omega⟩).constant = 0 := by
        dsimp [b]; unfold accounts; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]; rfl
      rw [hr, mul_zero]
    have h43 : (b ⟨43, by omega⟩).constant = 0 := by dsimp [b]; unfold accounts areaCells; rfl
    have h44 : (b ⟨44, by omega⟩).constant = 0 := by dsimp [b]; unfold accounts areaCells; rfl
    have h45 : (b ⟨45, by omega⟩).constant = 0 := by dsimp [b]; unfold accounts areaCells; rfl
    have h46 : (b ⟨46, by omega⟩).constant = 0 := by dsimp [b]; unfold accounts areaCells; rfl
    have h47 : (b ⟨47, by omega⟩).constant = 0 := by dsimp [b]; unfold accounts areaCells; rfl
    have h48 : (b ⟨48, by omega⟩).constant = 0 := by dsimp [b]; unfold accounts areaCells; rfl
    have hc : ∑ k : Fin 136, (c ⟨49 + k.val, by omega⟩ : ℚ) * (b ⟨49 + k.val, by omega⟩).constant =
        ∑ k : Fin 136, (cArr.getD (49 + k.val) 0 : ℚ) *
          Lower.Classification.NativeBridge.toRat (phInt.getD k.val Lower.NativeKernel.Q.zero) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hr : (b ⟨49 + k.val, by omega⟩).constant = (ph.get k).intercept := by
        dsimp [b]; unfold accounts; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        exact congrArg (fun idx => (ph.get idx).intercept) (Fin.ext (by simp))
      rw [hr, hphRat k]
    have hd : ∑ m : Fin 52, (c ⟨185 + m.val, by omega⟩ : ℚ) * (b ⟨185 + m.val, by omega⟩).constant = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      have hr : (b ⟨185 + m.val, by omega⟩).constant = 0 := by
        dsimp [b]; unfold accounts; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]; rfl
      rw [hr, mul_zero]
    have he : ∑ i : Fin 17, (c ⟨237 + i.val, by omega⟩ : ℚ) * (b ⟨237 + i.val, by omega⟩).constant = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hr : (b ⟨237 + i.val, by omega⟩).constant = 0 := by
        dsimp [b]; unfold accounts; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]; rfl
      rw [hr, mul_zero]
    have hf : ∑ i : Fin 17, (c ⟨254 + i.val, by omega⟩ : ℚ) * (b ⟨254 + i.val, by omega⟩).constant =
        ∑ i : Fin 17, (cArr.getD (254 + i.val) 0 : ℚ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hr : (b ⟨254 + i.val, by omega⟩).constant = 1 := by
        dsimp [b]; unfold accounts; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]; rfl
      rw [hr, mul_one]
    rw [ha, hb', h43, h44, h45, h46, h47, h48, hc, hd, he, hf]
    simp only [mul_zero, add_zero, zero_add]
    rw [add_comm]
  rw [hSignIff, hcom, ← hRate, ← hFee]
  unfold DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.numeric
  exact iff_of_eq decide_eq_true_eq.symm

@[no_expose] def walletFast (lossQ : Lower.NativeKernel.Q) (v : Array ℤ)
    (phInt : Array Lower.NativeKernel.Q) : Bool :=
  Lower.NativeKernel.EarArea.checkNumericBase v false DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.cap2Q DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.limitQ
    lossQ r43AreaQ r44AreaQ r45AreaQ lFaceQ phInt

theorem walletFast_eq (lossQ : Lower.NativeKernel.Q) (loss : ℚ)
    (hloss : 0 < lossQ.den) (hlossRat : Lower.Classification.NativeBridge.toRat lossQ = loss)
    (w : Slot → ℕ) (v : Array ℤ) (ph : Vector DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Phase 136)
    (phInt : Array Lower.NativeKernel.Q)
    (hphDen : ∀ k : Fin 136, 0 < (phInt.getD k.val Lower.NativeKernel.Q.zero).den)
    (hphRat : ∀ k : Fin 136,
      Lower.Classification.NativeBridge.toRat (phInt.getD k.val Lower.NativeKernel.Q.zero) = (ph.get k).intercept) :
    walletFast lossQ v phInt = wallet loss w v ph := by
  apply Bool.eq_iff_iff.mpr
  exact checkNumericBase_accounts_iff v lossQ loss hloss hlossRat w (table w) ph phInt hphDen hphRat

@[no_expose] def pdCheckFastWith (w : Slot → ℕ) (tbl : Vector DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Triple 26)
    (wArr : Array ℕ) (tblArr : Array (ℕ × ℕ × ℕ)) (phCos phSin : Array ℤ)
    (wiOK : Bool) (v : Array ℤ) : Bool :=
  decide (v.size = 271 ∧ (faces w).length = 26 ∧ realFaces w tbl) &&
  wiOK &&
  Lower.NativeKernel.EarArea.pdFastIntFlat 138 2000000
    (Lower.NativeKernel.EarArea.buildBaseMatrix2Flat 69 true wArr tblArr phCos phSin v)

@[no_expose] def checkFastWith (lossQ : Lower.NativeKernel.Q) (w : Slot → ℕ)
    (tbl : Vector DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Triple 26) (wArr : Array ℕ) (tblArr : Array (ℕ × ℕ × ℕ))
    (phCos phSin : Array ℤ) (phInt : Array Lower.NativeKernel.Q) (wiOK : Bool)
    (v : Array ℤ) : Bool :=
  walletFast lossQ v phInt && pdCheckFastWith w tbl wArr tblArr phCos phSin wiOK v

theorem pdCheck_sound (loss : ℚ) (p : Vector DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Phase 136)
    {w : Slot → ℕ} {tbl : Vector DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Triple 26} {wArr : Array ℕ}
    {tblArr : Array (ℕ × ℕ × ℕ)} {phCos phSin : Array ℤ} {wiOK : Bool} {v : Array ℤ}
    (htbl : tbl = table w) (hwArr : ∀ i : Slot, wArr.getD i.val 0 = w i)
    (htblArr : ∀ j : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Face, tblArr.getD j.val (0, 0, 0) = ((tbl.get j).1.val, (tbl.get j).2.1.val, (tbl.get j).2.2.val))
    (hcos : ∀ k : Fin 136, phCos.getD k.val 0 = (p.get k).cosine)
    (hsin : ∀ k : Fin 136, phSin.getD k.val 0 = (p.get k).sine)
    (hwi : wiOK = withinFast w p)
    (hnum : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.numeric (fun e : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags => v.getD e.val 0) (accounts loss w tbl p) = true)
    (hpd : pdCheckFastWith w tbl wArr tblArr phCos phSin wiOK v = true) :
    check loss w v p = true := by
  unfold pdCheckFastWith at hpd
  subst htbl hwi
  obtain ⟨h1, hpdRaw⟩ := Bool.and_eq_true_iff.mp hpd
  obtain ⟨hA, hC⟩ := Bool.and_eq_true_iff.mp h1
  obtain ⟨hsz, hf, hrf⟩ := of_decide_eq_true hA
  have hs : decide (v.size = 271 ∧ (faces w).length = 26 ∧ realFaces w (table w) ∧ within w p) = true :=
    decide_eq_true ⟨hsz, hf, hrf, (withinFast_eq w p).mp hC⟩
  have hB := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.buildBaseMatrix2Flat_eq (le_refl 69) true w wArr hwArr
    (table w) tblArr htblArr p phCos phSin hcos hsin v (accounts loss w (table w) p)
    (accounts_form loss w (table w) p) (_root_.id : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Node → Fin 69) (fun _ => rfl)
  have hAtomId : ∀ a : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom 69, a.lift (_root_.id : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Node → Fin 69) = a := fun a => by cases a <;> rfl
  have hLiftId : ∀ L : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Terms 69, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.lift (_root_.id : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Node → Fin 69) L = L := fun L => by
    simp [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.lift, hAtomId]
  have hlift : (fun e : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags => DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight ((v.getD e.val 0 : ℤ) : ℚ)
        (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.lift (_root_.id : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Node → Fin 69) (accounts loss w (table w) p e).form)) =
      fun e : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags => DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight ((v.getD e.val 0 : ℤ) : ℚ)
        (accounts loss w (table w) p e).form := by
    funext e; rw [hLiftId]
  have hobj : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (-DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.D)
        (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.lift (_root_.id : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Node → Fin 69) DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.objective) =
      DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (-DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.D) DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.objective := by
    rw [hLiftId]
  have hmatEq : ∀ i j' : Fin 138,
      ((Lower.NativeKernel.EarArea.buildBaseMatrix2Flat 69 true wArr tblArr phCos phSin v).getD
        (i.val * 138 + j'.val) 0 : ℚ) =
        (2000000 : ℚ) * DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix
          (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.combined DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.objective (fun e => v.getD e.val 0)
            (accounts loss w (table w) p)) i j' := by
    intro i j'
    have hb := hB.2 i j'
    rw [ite_eq_left (rfl : true = true), hobj, hlift] at hb
    exact hb
  have hpd' : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.pd (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.combined DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.objective
      (fun e => v.getD e.val 0) (accounts loss w (table w) p)) = true :=
    DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.pdFastIntFlat_sound _ 2000000 (by decide) _ hmatEq hpdRaw
  unfold check
  exact Bool.and_eq_true_iff.mpr ⟨hs, Bool.and_eq_true_iff.mpr ⟨hnum, hpd'⟩⟩

theorem check_of_pdCheckFastWith_standard (loss : ℚ)
    {w : Slot → ℕ} {tbl : Vector DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Triple 26} {wArr : Array ℕ}
    {tblArr : Array (ℕ × ℕ × ℕ)} {phCos phSin : Array ℤ} {wiOK : Bool} {v : Array ℤ}
    (htbl : tbl = table w) (hwArr : ∀ i : Slot, wArr.getD i.val 0 = w i)
    (htblArr : ∀ j : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Face, tblArr.getD j.val (0, 0, 0) = ((tbl.get j).1.val, (tbl.get j).2.1.val, (tbl.get j).2.2.val))
    (hcos : ∀ k : Fin 136, phCos.getD k.val 0 = (standard.get k).cosine)
    (hsin : ∀ k : Fin 136, phSin.getD k.val 0 = (standard.get k).sine)
    (hwi : wiOK = withinStandardFast w)
    (hnum : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.numeric (fun e : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags => v.getD e.val 0) (accounts loss w tbl standard) = true)
    (hpd : pdCheckFastWith w tbl wArr tblArr phCos phSin wiOK v = true) :
    check loss w v standard = true := by
  have hwi' : wiOK = withinFast w standard := by
    rw [hwi]
    exact Bool.eq_iff_iff.mpr ((withinStandardFast_eq w).trans (withinFast_eq w standard).symm)
  exact pdCheck_sound loss standard htbl hwArr htblArr hcos hsin hwi' hnum hpd

theorem check_of_fastWith (lossQ : Lower.NativeKernel.Q) (loss : ℚ)
    (hloss : 0 < lossQ.den) (hlossRat : Lower.Classification.NativeBridge.toRat lossQ = loss)
    (p : Vector DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Phase 136)
    {w : Slot → ℕ} {tbl : Vector DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Triple 26} {wArr : Array ℕ}
    {tblArr : Array (ℕ × ℕ × ℕ)} {phCos phSin : Array ℤ} {phInt : Array Lower.NativeKernel.Q}
    {wiOK : Bool} {v : Array ℤ}
    (htbl : tbl = table w) (hwArr : ∀ i : Slot, wArr.getD i.val 0 = w i)
    (htblArr : ∀ j : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Face, tblArr.getD j.val (0, 0, 0) = ((tbl.get j).1.val, (tbl.get j).2.1.val, (tbl.get j).2.2.val))
    (hcos : ∀ k : Fin 136, phCos.getD k.val 0 = (p.get k).cosine)
    (hsin : ∀ k : Fin 136, phSin.getD k.val 0 = (p.get k).sine)
    (hphDen : ∀ k : Fin 136, 0 < (phInt.getD k.val Lower.NativeKernel.Q.zero).den)
    (hphRat : ∀ k : Fin 136,
      Lower.Classification.NativeBridge.toRat (phInt.getD k.val Lower.NativeKernel.Q.zero) = (p.get k).intercept)
    (hwi : wiOK = withinFast w p)
    (h : checkFastWith lossQ w tbl wArr tblArr phCos phSin phInt wiOK v = true) :
    check loss w v p = true := by
  unfold checkFastWith at h
  obtain ⟨hwal, hpd⟩ := Bool.and_eq_true_iff.mp h
  have hnum := (checkNumericBase_accounts_iff v lossQ loss hloss hlossRat w tbl p phInt hphDen hphRat).mp hwal
  exact pdCheck_sound loss p htbl hwArr htblArr hcos hsin hwi hnum hpd

theorem check_of_fastWith_standard (lossQ : Lower.NativeKernel.Q) (loss : ℚ)
    (hloss : 0 < lossQ.den) (hlossRat : Lower.Classification.NativeBridge.toRat lossQ = loss)
    {w : Slot → ℕ} {tbl : Vector DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Triple 26} {wArr : Array ℕ}
    {tblArr : Array (ℕ × ℕ × ℕ)} {phCos phSin : Array ℤ} {phInt : Array Lower.NativeKernel.Q}
    {wiOK : Bool} {v : Array ℤ}
    (htbl : tbl = table w) (hwArr : ∀ i : Slot, wArr.getD i.val 0 = w i)
    (htblArr : ∀ j : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Face, tblArr.getD j.val (0, 0, 0) = ((tbl.get j).1.val, (tbl.get j).2.1.val, (tbl.get j).2.2.val))
    (hcos : ∀ k : Fin 136, phCos.getD k.val 0 = (standard.get k).cosine)
    (hsin : ∀ k : Fin 136, phSin.getD k.val 0 = (standard.get k).sine)
    (hphDen : ∀ k : Fin 136, 0 < (phInt.getD k.val Lower.NativeKernel.Q.zero).den)
    (hphRat : ∀ k : Fin 136,
      Lower.Classification.NativeBridge.toRat (phInt.getD k.val Lower.NativeKernel.Q.zero) = (standard.get k).intercept)
    (hwi : wiOK = withinStandardFast w)
    (h : checkFastWith lossQ w tbl wArr tblArr phCos phSin phInt wiOK v = true) :
    check loss w v standard = true := by
  have hwi' : wiOK = withinFast w standard := by
    rw [hwi]
    exact Bool.eq_iff_iff.mpr ((withinStandardFast_eq w).trans (withinFast_eq w standard).symm)
  exact check_of_fastWith lossQ loss hloss hlossRat standard htbl hwArr htblArr hcos hsin hphDen hphRat hwi' h

def bookAll (s : ℕ) (f : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source → ℕ → (Slot → ℕ) → Bool) (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) : Bool :=
  let l := (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words s).toArray
  (List.range l.size).all fun j => f b j (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read (l.getD j []))

@[no_expose] def bookShard8 (s : ℕ) (k : Fin 8) (f : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source → ℕ → (Slot → ℕ) → Bool)
    (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) : Bool :=
  let l := (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words s).toArray
  (List.range l.size).all fun j =>
    if j % 8 == k.val then f b j (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read (l.getD j [])) else true

theorem option_bookAll_of_shards {o : Option DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source} {s : ℕ}
    {f fFast : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source → ℕ → (Slot → ℕ) → Bool}
    (hf : ∀ b j w, fFast b j w = true → f b j w = true)
    (hshards : ∀ k : Fin 8, o.any (bookShard8 s k fFast) = true) :
    o.any (bookAll s f) = true := by
  cases ho : o with
  | none =>
    have h0 := hshards 0
    simp [ho] at h0
  | some b =>
    simp only [Option.any_some]
    unfold bookAll
    rw [List.all_eq_true]
    intro j hj
    have hk := hshards ⟨j % 8, Nat.mod_lt _ (by decide)⟩
    simp only [ho, Option.any_some] at hk
    unfold bookShard8 at hk
    have hjk := List.all_eq_true.mp hk j hj
    have hbeq : (j % 8 == (⟨j % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8).val) = true := by simp
    simp only [hbeq, ↓reduceIte] at hjk
    exact hf b j _ hjk

end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area
