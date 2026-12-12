module

public import DiskCovering.N29.Lower.Candidate.FlowSchur
public import DiskCovering.N29.Lower.Candidate.FlowBlocks.RowCache
public import DiskCovering.N29.Lower.Candidate.FlowSparseRows
public import DiskCovering.N29.Lower.B17.HermitianSchurBridge
meta import DiskCovering.N29.Lower.Candidate.FlowBlocks.RowCache
meta import DiskCovering.N29.Lower.NativeKernel

public import DiskCovering.Energy.Schur.HermitianSchurBridge
meta import DiskCovering.Energy.Schur.HermitianSchurBridge

@[expose] public section

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex
open DiskCovering.N29.Lower.Candidate.FlowRoot.Colex (Slot checkSchurSlot_sound decodePacked decoded index integerRows_eq slot sparseRows_get unpack)
open DiskCovering.N29.Lower.Candidate.FlowRoot (coefficientNonneg)

open DiskCovering.N29.Lower.NativeKernel
open DiskCovering.N29.Lower.B17.HermitianSchurBridge

@[noinline] def cachedSparseRow (j : Slot) : Vector Int 136 :=
  decodePacked (cachedRows.getD j.val 0)

private theorem vectorEntry {n : Nat} (rows : Vector Int n) (i : Fin n) :
    rows.toArray.getD i.val 0 = rows.get i :=
  (Array.getElem_eq_getD 0).symm

theorem cachedSparseRow_eq (j : Slot) : cachedSparseRow j = decoded j := by
  have indices : List.range 9452 = (List.finRange 9452).map Fin.val := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp
  rw [cachedSparseRow, cachedRows, indices, integerRows_eq]
  rw [vectorEntry, sparseRows_get]
  rfl

/-- Hold the decoded upper triangle fixed across all pivot steps. -/
@[noinline] def checkSparseRowSchur (row : Vector Int 136) : Bool :=
  Energy.Schur.Exact.HermitianSchur.checkSymmetricInt (fun (i j : Fin 16) =>
    row.get (slot i j) - if i = j then 10^24 else 0)

private theorem checkSparseRowSchur_sound (j : Slot)
    (ok : checkSparseRowSchur (decoded j) = true) :
    coefficientNonneg (index j) :=
  checkSchurSlot_sound j ok

/-- The exclusive stop is explicit. Out-of-range endpoints or indices fail closed. -/
def sparseSchurRange (lo stop : Nat) : Bool :=
  decide (lo ≤ stop ∧ stop ≤ 74613) && (List.range (stop - lo)).all (fun d =>
    if h : lo + d < 74613 then checkSparseRowSchur (cachedSparseRow ⟨lo + d, h⟩)
    else false)

def NonnegativeRange (lo stop : Nat) : Prop :=
  ∀ j : Slot, lo ≤ j.val → j.val < stop → coefficientNonneg (index j)

theorem sparseSchurRange_sound {lo stop : Nat} (checked : sparseSchurRange lo stop = true) :
    NonnegativeRange lo stop := by
  intro j lower upper
  have rangeOK := (Bool.and_eq_true_iff.mp checked).2
  have hd : j.val - lo < stop - lo := by omega
  have ok := List.all_eq_true.mp rangeOK (j.val - lo) (List.mem_range.mpr hd)
  have eq : lo + (j.val - lo) = j.val := by omega
  have inside : lo + (j.val - lo) < 74613 := by rw [eq]; exact j.isLt
  simp only [dite_eq_left inside] at ok
  rw [show (⟨lo + (j.val - lo), inside⟩ : Slot) = j from Fin.ext eq] at ok
  rw [cachedSparseRow_eq] at ok
  exact checkSparseRowSchur_sound j ok

theorem nonnegativeRange_join {lo cut stop : Nat}
    (left : NonnegativeRange lo cut) (right : NonnegativeRange cut stop) :
    NonnegativeRange lo stop := by
  intro j lower upper
  by_cases h : j.val < cut
  · exact left j lower h
  · exact right j (Nat.le_of_not_gt h) upper

/-! ### Native `Flow.checkPackedRange` bridge and slice extraction -/

private theorem unpackArrayAux_toList (z : Int) (n : Nat) (acc : Array Int) :
    (Flow.unpackArrayAux z n acc).toList = acc.toList ++ unpack n z := by
  induction n generalizing z acc with
  | zero => simp [Flow.unpackArrayAux, unpack]
  | succ n ih =>
    simp only [Flow.unpackArrayAux, unpack, ih, Array.toList_push, List.append_assoc,
      List.singleton_append]
    rfl

private theorem unpackArray_eq (z : Int) :
    Flow.unpackArrayAux z 136 (Array.mkEmpty 136) = (decodePacked z).toArray := by
  apply Array.ext'
  rw [unpackArrayAux_toList]
  simp [decodePacked]

private theorem upperSlot16_eq (i j : Fin 16) :
    Flow.upperSlot16 i.val j.val = (slot i j).val := by
  unfold Flow.upperSlot16 slot
  by_cases h : i.val ≤ j.val
  · simp [h, DiskCovering.N29.Lower.Candidate.FlowBlock.upperSlot]
  · have h' : j.val ≤ i.val := by omega
    simp [h, min_eq_right h', max_eq_left h', DiskCovering.N29.Lower.Candidate.FlowBlock.upperSlot]

private theorem slot_symm (i j : Fin 16) : slot i j = slot j i := by
  apply Fin.ext
  simp [slot, min_comm, max_comm]

private theorem checkPackedRow16_aux (arr : Array Int) (row : Vector Int 136)
    (harr : arr = row.toArray) :
    let A : Array (Array Int) := Array.ofFn fun i : Fin 16 =>
      Array.ofFn fun j : Fin 16 =>
        let v := arr.getD (Flow.upperSlot16 i.val j.val) 0
        if i.val == j.val then v - Flow.shiftDiag else v
    HermitianSchur.runSchur 16 0 A Flow.zero16 = checkSparseRowSchur row := by
  intro A
  unfold checkSparseRowSchur Energy.Schur.Exact.HermitianSchur.checkSymmetricInt
  have hsymm : ∀ i j : Fin 16,
      row.get (slot i j) - (if i = j then (10 : Int) ^ 24 else 0) =
      row.get (slot j i) - (if j = i then (10 : Int) ^ 24 else 0) := by
    intro i j
    rw [slot_symm i j]
    by_cases h : i = j
    · subst h; rfl
    · have h' : j ≠ i := Ne.symm h
      simp [h, h']
  rw [decide_eq_true hsymm, Bool.true_and]
  have hA_eq : A = Energy.Schur.Exact.HermitianSchur.hOfMatrix (fun (i j : Fin 16) =>
      row.get (slot i j) - if i = j then (10 : Int) ^ 24 else 0) := by
    unfold Energy.Schur.Exact.HermitianSchur.hOfMatrix
    dsimp only [A]
    apply congrArg Array.ofFn; funext i
    apply congrArg Array.ofFn; funext j
    rw [harr, upperSlot16_eq, vectorEntry]
    have hshift : Flow.shiftDiag = (10 : Int) ^ 24 := rfl
    rw [hshift]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (i.val == j.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
      simp [hij, hne]
  have hZ_eq : Flow.zero16 = Energy.Schur.Exact.HermitianSchur.hZero 16 := rfl
  rw [hA_eq, hZ_eq]
  generalize Energy.Schur.Exact.HermitianSchur.hOfMatrix (fun (i j : Fin 16) =>
      row.get (slot i j) - if i = j then (10 : Int) ^ 24 else 0) = Am at hA_eq ⊢
  have hshapeA : Shape 16 Am := by
    rw [← hA_eq]; exact ⟨by simp [A], fun i hi => by simp [A]⟩
  have hshapeZ : Shape 16 (Energy.Schur.Exact.HermitianSchur.hZero 16) :=
    ⟨by simp [Energy.Schur.Exact.HermitianSchur.hZero], fun i hi => by simp [Energy.Schur.Exact.HermitianSchur.hZero]⟩
  have hzb : ZeroDiagB 16 0 (Am, Energy.Schur.Exact.HermitianSchur.hZero 16) := by
    intro i _
    simp [Energy.Schur.Exact.HermitianSchur.hView, Energy.Schur.Exact.HermitianSchur.hZero, Array.getD, i.isLt]
  exact runSchur_eq 16 0 Am (Energy.Schur.Exact.HermitianSchur.hZero 16) (Am, Energy.Schur.Exact.HermitianSchur.hZero 16)
    hshapeA hshapeZ (fun _ _ _ _ => ⟨rfl, rfl⟩) hzb

theorem checkPackedRow16_eq (z : Int) :
    Flow.checkPackedRow16 z = checkSparseRowSchur (decodePacked z) :=
  checkPackedRow16_aux (Flow.unpackArrayAux z 136 (Array.mkEmpty 136)) (decodePacked z) (unpackArray_eq z)

private theorem checkRangeAux_eq (lo rem d : Nat) :
    Flow.checkRangeAux cachedRowsNative lo rem d =
      (List.range' d rem).all (fun k =>
        if h : lo + k < 74613 then checkSparseRowSchur (cachedSparseRow ⟨lo + k, h⟩)
        else false) := by
  induction rem generalizing d with
  | zero => rfl
  | succ rem ih =>
    rw [List.range'_succ, List.all_cons]
    unfold Flow.checkRangeAux
    by_cases hlt : lo + d < 74613
    · rw [dite_eq_left hlt]
      simp only [hlt, ↓reduceIte, ih, checkPackedRow16_eq]
      simp only [cachedSparseRow, cachedRowsNative_eq_cachedRows]
    · simp [hlt]

theorem checkPackedRange_eq (lo stop : Nat) :
    Flow.checkPackedRange cachedRowsNative lo stop = sparseSchurRange lo stop := by
  unfold Flow.checkPackedRange sparseSchurRange
  rw [checkRangeAux_eq, ← List.range_eq_range']

theorem sparseSchurRange_of_native {lo stop : Nat}
    (h : Flow.checkPackedRange cachedRowsNative lo stop = true) :
    sparseSchurRange lo stop = true :=
  (checkPackedRange_eq lo stop).symm.trans h

theorem sparseSchurRange_sub {lo₁ lo₂ stop₂ stop₁ : Nat}
    (h : sparseSchurRange lo₁ stop₁ = true)
    (hlo : lo₁ ≤ lo₂) (hmid : lo₂ ≤ stop₂) (hhi : stop₂ ≤ stop₁) :
    sparseSchurRange lo₂ stop₂ = true := by
  unfold sparseSchurRange at h ⊢
  obtain ⟨hbd, hall⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_, hstop1⟩ := of_decide_eq_true hbd
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true ⟨hmid, Nat.le_trans hhi hstop1⟩, ?_⟩
  apply List.all_eq_true.mpr
  intro d hd
  have hd_lt : d < stop₂ - lo₂ := List.mem_range.mp hd
  have hd1 : lo₂ - lo₁ + d < stop₁ - lo₁ := by omega
  have ok := List.all_eq_true.mp hall (lo₂ - lo₁ + d) (List.mem_range.mpr hd1)
  have heq : lo₁ + (lo₂ - lo₁ + d) = lo₂ + d := by omega
  simpa only [heq] using ok

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex
