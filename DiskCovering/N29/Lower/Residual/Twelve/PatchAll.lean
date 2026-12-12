module

public import DiskCovering.N29.Lower.Residual.Twelve.PatchPrice
meta import DiskCovering.N29.Lower.Residual.Twelve.PatchPrice
meta import DiskCovering.N29.Lower.Residual.Twelve.AreaPlainAll

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches
open Bridge.Receiver.BridgeLeaf (Slot)
open DiskCovering.N29.Lower.Residual.Receiver (prices table weights)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price DiskCovering.N29.Lower.Classification Classification.OriginalArea
open scoped Classical
noncomputable section

def weightAtArr (p : Key) (weights : Array ℤ) (i : Tags p) : ℤ :=
  let nx := lengthExtra p
  let h := (extraFaces p).length
  if i.val < 271 then weights.getD (nx + i.val + (if i.val < 185 then 0 else 2 * h)) 0
  else if i.val - 271 < nx then weights.getD (i.val - 271) 0
  else if i.val - 271 < nx + 2 * h then weights.getD (185 + (i.val - 271)) 0
  else 1

theorem weightAtArr_eq (p : Key) : weightAtArr p (prices (patchIndex p)) = weightAt p := rfl

def cellMeta (p : Key) (ph : Vector Phase 136) (i : Tags p) : ℚ × ℚ × Bool :=
  if _h : i.val < 271 then
    if _h1 : i.val < 17 then (2, 0, false)
    else if _h2 : i.val < 43 then (3, 0, false)
    else if _h3 : i.val < 49 then
      let k := i.val - 43
      let r : ℚ := if k = 0 then 39 * faceCap - 27 / 100
                   else if k = 1 then 13 * faceCap - 27 / 100
                   else if k = 2 then 22 * faceCap - 27 / 100
                   else 0
      (r, 0, false)
    else if _h4 : i.val < 185 then (0, (ph.get ⟨i.val - 49, by omega⟩).intercept, false)
    else if _h5 : i.val < 237 then (0, 0, true)
    else if _h6 : i.val < 254 then (0, 0, true)
    else (0, 1, true)
  else
    let u := i.val - 271
    let e := (extraEdges p).length
    let hf := (extraFaces p).length
    if u < e then (4, 0, false)
    else if u < e + hf then (3, 0, false)
    else if u = e + hf then (((13 : ℚ) - (hf : ℚ)) * faceCap, 0, false)
    else (0, 0, true)

theorem cellMeta_eq (p : Key) (t : Vector Triple 26) (ph : Vector Phase 136) (i : Tags p) :
    cellMeta p ph i = ((family p (base p t ph) i).radius, (family p (base p t ph) i).constant, (family p (base p t ph) i).signed) := by
  unfold cellMeta family
  by_cases h : i.val < 271
  · rw [dite_eq_left h, dite_eq_left h]
    simp only [liftCell, base, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rows]
    by_cases h1 : i.val < 17
    · rw [dite_eq_left h1, dite_eq_left h1]; rfl
    · rw [dite_eq_right h1, dite_eq_right h1]
      by_cases h2 : i.val < 43
      · rw [dite_eq_left h2, dite_eq_left h2]; rfl
      · rw [dite_eq_right h2, dite_eq_right h2]
        by_cases h3 : i.val < 49
        · rw [dite_eq_left h3, dite_eq_left h3]
          have hc : i.val - 43 = 0 ∨ i.val - 43 = 1 ∨ i.val - 43 = 2 ∨
              i.val - 43 = 3 ∨ i.val - 43 = 4 ∨ i.val - 43 = 5 := by omega
          rcases hc with hk | hk | hk | hk | hk | hk <;> simp [hk, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.bounds]
        · rw [dite_eq_right h3, dite_eq_right h3]
          by_cases h4 : i.val < 185
          · rw [dite_eq_left h4, dite_eq_left h4]; rfl
          · rw [dite_eq_right h4, dite_eq_right h4]
            by_cases h5 : i.val < 237
            · rw [dite_eq_left h5, dite_eq_left h5]; rfl
            · rw [dite_eq_right h5, dite_eq_right h5]
              by_cases h6 : i.val < 254
              · rw [dite_eq_left h6, dite_eq_left h6]; rfl
              · rw [dite_eq_right h6, dite_eq_right h6]; rfl
  · rw [dite_eq_right h, dite_eq_right h]
    simp only [extraCell]
    by_cases ha : i.val - 271 < (extraEdges p).length
    · rw [dite_eq_left ha, ite_eq_left ha]
    · rw [dite_eq_right ha, ite_eq_right ha]
      by_cases hb : i.val - 271 < (extraEdges p).length + (extraFaces p).length
      · rw [dite_eq_left hb, ite_eq_left hb]
      · rw [dite_eq_right hb, ite_eq_right hb]
        by_cases hc : i.val - 271 = (extraEdges p).length + (extraFaces p).length
        · rw [dite_eq_left hc, ite_eq_left hc]; rfl
        · rw [dite_eq_right hc, ite_eq_right hc]
          by_cases hd : i.val - 271 < (extraEdges p).length + (extraFaces p).length + 1 + 2 * (extraFaces p).length
          · rw [dite_eq_left hd]
          · rw [dite_eq_right hd]

def numericMeta (p : Key) (c : Tags p → ℤ) (ph : Vector Phase 136) : Bool :=
  let mArr : Vector (ℚ × ℚ × Bool) (271 + lengthExtra p + 2 * (extraFaces p).length + 1) :=
    Vector.ofFn (fun i : Tags p => cellMeta p ph i)
  let signOK := (List.finRange (271 + lengthExtra p + 2 * (extraFaces p).length + 1)).all fun i : Tags p =>
    if !(mArr.get i).2.2 then decide (0 ≤ c i) else true
  let r : ℚ := (List.finRange (271 + lengthExtra p + 2 * (extraFaces p).length + 1)).foldl
    (fun acc (i : Tags p) => acc + (c i : ℚ) * (mArr.get i).1) 0
  let f : ℚ := (List.finRange (271 + lengthExtra p + 2 * (extraFaces p).length + 1)).foldl
    (fun acc (i : Tags p) => acc + (c i : ℚ) * (mArr.get i).2.1) 0
  signOK && decide (0 ≤ r ∧ r * Root.cap ^ 2 + f < DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.D * floorCharge)

private theorem foldl_add_q {α : Type*} (l : List α) (g : α → ℚ) (a : ℚ) :
    l.foldl (fun acc x => acc + g x) a = a + (l.map g).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring

theorem finRange_foldl_eq_sum {N : ℕ} (g : Fin N → ℚ) :
    (List.finRange N).foldl (fun acc i => acc + g i) 0 = ∑ i : Fin N, g i := by
  rw [foldl_add_q, zero_add, ← List.sum_toFinset g (List.nodup_finRange N)]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext i; simp

theorem numericMeta_eq (p : Key) (c : Tags p → ℤ) (t : Vector Triple 26) (ph : Vector Phase 136) :
    numericMeta p c ph = numeric c (family p (base p t ph)) := by
  apply Bool.eq_iff_iff.mpr
  unfold numericMeta numeric
  dsimp only
  set mArr : Vector (ℚ × ℚ × Bool) (271 + lengthExtra p + 2 * (extraFaces p).length + 1) :=
    Vector.ofFn (fun i : Tags p => cellMeta p ph i)
  have hm : ∀ i : Tags p, mArr.get i =
      ((family p (base p t ph) i).radius, (family p (base p t ph) i).constant, (family p (base p t ph) i).signed) := by
    intro i
    change (Vector.ofFn (fun j : Tags p => cellMeta p ph j))[i.val] = _
    rw [Vector.getElem_ofFn]
    exact cellMeta_eq p t ph i
  have hr : (List.finRange _).foldl (fun acc (i : Tags p) => acc + (c i : ℚ) * (mArr.get i).1) 0 =
      rate c (family p (base p t ph)) := by
    rw [finRange_foldl_eq_sum]
    unfold rate
    refine Finset.sum_congr rfl fun i _ => by rw [hm i]
  have hf : (List.finRange _).foldl (fun acc (i : Tags p) => acc + (c i : ℚ) * (mArr.get i).2.1) 0 =
      fee c (family p (base p t ph)) := by
    rw [finRange_foldl_eq_sum]
    unfold fee
    refine Finset.sum_congr rfl fun i _ => by rw [hm i]
  have hs : (List.finRange _).all (fun i : Tags p => if !(mArr.get i).2.2 then decide (0 ≤ c i) else true) = true ↔
      (∀ e : Tags p, (family p (base p t ph) e).signed = false → 0 ≤ c e) := by
    rw [List.all_eq_true]
    constructor
    · intro h e he
      have h1 := h e (List.mem_finRange e)
      rw [hm e, he] at h1
      simpa using h1
    · intro h e _
      rw [hm e]
      cases hsig : (family p (base p t ph) e).signed
      · simp [h e hsig]
      · simp
  simp only [Bool.and_eq_true, decide_eq_true_eq, hr, hf, hs]

@[no_expose] def unpackPatchWeights (p : Key) (weights : Array ℤ) : Array ℤ :=
  let nx := lengthExtra p
  let h := (extraFaces p).length
  Array.ofFn fun (e : Tags p) =>
    if e.val < 271 then weights.getD (nx + e.val + (if e.val < 185 then 0 else 2 * h)) 0
    else if e.val - 271 < nx then weights.getD (e.val - 271) 0
    else if e.val - 271 < nx + 2 * h then weights.getD (185 + (e.val - 271)) 0
    else 1

private theorem array_ofFn_getD {n : ℕ} (f : Fin n → ℤ) (i : Fin n) :
    (Array.ofFn f).getD i.val 0 = f i := by
  simp only [Array.getD, Array.size_ofFn, i.isLt, ↓reduceDIte]
  have hmem : (Array.ofFn f).getInternal i.val (by simp only [Array.size_ofFn]; exact i.isLt) =
      (Array.ofFn f)[i.val]'(by simp only [Array.size_ofFn]; exact i.isLt) := rfl
  rw [hmem, Array.getElem_ofFn]

theorem unpackPatchWeights_getD (p : Key) (weights : Array ℤ) (e : Tags p) :
    (unpackPatchWeights p weights).getD e.val 0 = weightAtArr p weights e := by
  unfold unpackPatchWeights weightAtArr
  exact array_ofFn_getD _ e

theorem rows_signed (w : Slot → ℕ) (T : Vector Triple 26) (ph : Vector Phase 136)
    (i : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags) : (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rows w T ph i).signed = decide (185 ≤ i.val) := by
  unfold DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rows
  by_cases h1 : i.val < 17
  · have hb : decide (185 ≤ i.val) = false := decide_eq_false (by omega)
    rw [dite_eq_left h1, hb]; rfl
  · by_cases h2 : i.val < 43
    · have hb : decide (185 ≤ i.val) = false := decide_eq_false (by omega)
      rw [dite_eq_right h1, dite_eq_left h2, hb]; rfl
    · by_cases h3 : i.val < 49
      · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
        have hb : decide (185 ≤ i.val) = false := decide_eq_false (by omega)
        have hbn : ∀ k : Fin 6, (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.bounds w k).signed = false := by
          intro k; fin_cases k <;> rfl
        rw [hb, hbn]
      · by_cases h4 : i.val < 185
        · have hb : decide (185 ≤ i.val) = false := decide_eq_false (by omega)
          rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4, hb]; rfl
        · have hb : decide (185 ≤ i.val) = true := decide_eq_true (by omega)
          rw [hb, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4]
          by_cases h5 : i.val < 237
          · rw [dite_eq_left h5]; rfl
          · by_cases h6 : i.val < 254
            · rw [dite_eq_right h5, dite_eq_left h6]; rfl
            · rw [dite_eq_right h5, dite_eq_right h6]; rfl

theorem rows_radius (w : Slot → ℕ) (T : Vector Triple 26) (ph : Vector Phase 136)
    (i : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags) :
    (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rows w T ph i).radius =
      if i.val < 17 then 2
      else if i.val < 43 then 3
      else if i.val = 43 then Lower.Classification.NativeBridge.toRat DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r43PlainQ
      else if i.val = 44 then Lower.Classification.NativeBridge.toRat DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r44PlainQ
      else if i.val = 45 then Lower.Classification.NativeBridge.toRat DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r45PlainQ
      else if i.val = 46 then
        Lower.Classification.NativeBridge.toRat Lower.NativeKernel.Q.zero -
          22 * Lower.Classification.NativeBridge.toRat Lower.NativeKernel.Q.zero
      else if i.val = 47 then
        Lower.Classification.NativeBridge.toRat Lower.NativeKernel.Q.zero -
          13 * Lower.Classification.NativeBridge.toRat Lower.NativeKernel.Q.zero
      else if i.val = 48 then
        Lower.Classification.NativeBridge.toRat Lower.NativeKernel.Q.zero -
          9 * Lower.Classification.NativeBridge.toRat Lower.NativeKernel.Q.zero
      else 0 := by
  unfold DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rows
  by_cases h1 : i.val < 17
  · rw [dite_eq_left h1, ite_eq_left h1]; rfl
  · by_cases h2 : i.val < 43
    · rw [dite_eq_right h1, dite_eq_left h2, ite_eq_right h1, ite_eq_left h2]; rfl
    · by_cases h3 : i.val < 49
      · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3, ite_eq_right h1, ite_eq_right h2]
        have hb : ∀ k : Fin 6, (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.bounds w k).radius =
            if k.val = 0 then Lower.Classification.NativeBridge.toRat DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r43PlainQ
            else if k.val = 1 then Lower.Classification.NativeBridge.toRat DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r44PlainQ
            else if k.val = 2 then Lower.Classification.NativeBridge.toRat DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r45PlainQ
            else 0 := by
          intro k; fin_cases k <;>
            simp [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.bounds, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r43PlainQ_toRat, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r44PlainQ_toRat, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r45PlainQ_toRat]
        rw [hb ⟨i.val - 43, by omega⟩]
        simp only [Lower.Classification.NativeBridge.toRat_zero, mul_zero, sub_zero]
        rcases (by omega : i.val = 43 ∨ i.val = 44 ∨ i.val = 45 ∨
            i.val = 46 ∨ i.val = 47 ∨ i.val = 48) with h | h | h | h | h | h <;> simp [h]
      · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, ite_eq_right h1, ite_eq_right h2,
          ite_eq_right (by omega : i.val ≠ 43), ite_eq_right (by omega : i.val ≠ 44),
          ite_eq_right (by omega : i.val ≠ 45), ite_eq_right (by omega : i.val ≠ 46),
          ite_eq_right (by omega : i.val ≠ 47), ite_eq_right (by omega : i.val ≠ 48)]
        by_cases h4 : i.val < 185
        · rw [dite_eq_left h4]; rfl
        · rw [dite_eq_right h4]
          by_cases h5 : i.val < 237
          · rw [dite_eq_left h5]; rfl
          · by_cases h6 : i.val < 254
            · rw [dite_eq_right h5, dite_eq_left h6]; rfl
            · rw [dite_eq_right h5, dite_eq_right h6]; rfl

theorem rows_constant (w : Slot → ℕ) (T : Vector Triple 26) (ph : Vector Phase 136)
    (i : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags) :
    (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rows w T ph i).constant =
      if _ : i.val < 49 then 0
      else if h : i.val < 185 then (ph.get ⟨i.val - 49, by omega⟩).intercept
      else if i.val < 254 then 0
      else 1 := by
  unfold DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rows
  by_cases h1 : i.val < 17
  · rw [dite_eq_left h1, dite_eq_left (by omega : i.val < 49)]; rfl
  · by_cases h2 : i.val < 43
    · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left (by omega : i.val < 49)]; rfl
    · by_cases h3 : i.val < 49
      · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3, dite_eq_left h3]
        have hb : ∀ k : Fin 6, (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.bounds w k).constant = 0 := by intro k; fin_cases k <;> rfl
        exact hb ⟨i.val - 43, by omega⟩
      · by_cases h4 : i.val < 185
        · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4,
            dite_eq_right h3, dite_eq_left h4]; rfl
        · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4,
            dite_eq_right h3, dite_eq_right h4]
          by_cases h5 : i.val < 237
          · rw [dite_eq_left h5, ite_eq_left (by omega : i.val < 254)]; rfl
          · by_cases h6 : i.val < 254
            · rw [dite_eq_right h5, dite_eq_left h6, ite_eq_left h6]; rfl
            · rw [dite_eq_right h5, dite_eq_right h6, ite_eq_right h6]; rfl

@[no_expose] private def phasesArr : Vector Phase numPhases := Vector.ofFn phase

private theorem phasesArr_get (k : Fin numPhases) : phasesArr.get k = phase k := by
  unfold phasesArr
  change (Vector.ofFn phase)[k.val] = phase k
  simp only [Vector.getElem_ofFn]

@[no_expose] private def allPhasesCheckedFast : Bool :=
  (List.finRange numPhases).all fun k => (phasesArr.get k).checked

private theorem allPhasesChecked_ok : allPhasesCheckedFast = true := by native_decide

private theorem phase_checked (k : Fin numPhases) : (phase k).checked = true := by
  rw [← phasesArr_get]
  exact List.all_eq_true.mp allPhasesChecked_ok k (List.mem_finRange k)

@[no_expose] private def lookupFast (D : Table) (i j : Slot) : Option (Fin numPhases) :=
  let lo := -entry D j i + Bridge.Receiver.BridgeLeaf.Window.wrap i j
  let hi := entry D i j + Bridge.Receiver.BridgeLeaf.Window.wrap i j
  (List.finRange numPhases).find? fun k => decide ((phasesArr.get k).lo = lo ∧ (phasesArr.get k).hi = hi)

private theorem lookupFast_eq (D : Table) (i j : Slot) : lookupFast D i j = lookup D i j := by
  unfold lookupFast lookup
  simp only [phasesArr_get]

@[no_expose] def phaseTableOfTable (D : Table) : Vector Phase 136 :=
  Vector.ofFn fun k =>
    let z := pair k
    phasesArr.get ((lookupFast D z.1 z.2).getD ⟨0, by decide⟩)

theorem phaseTableOfTable_eq (id : Id) : phaseTableOfTable (table id) = phaseTable id := by
  unfold phaseTableOfTable phaseTable
  refine congrArg Vector.ofFn (funext fun k => ?_)
  simp only [phasesArr_get, lookupFast_eq]

@[no_expose] private def rowValidOfTable (t : Table) (p : Vector Phase 136) : Bool :=
  decide (∀ k : Fin 136, rowPhase (p.get k) t (pair k).1 (pair k).2)

private theorem phaseValid_of_rowValid (id : Id)
    (h : rowValidOfTable (table id) (phaseTable id) = true) :
    phaseValid id (phaseTable id) = true := by
  unfold rowValidOfTable at h
  unfold phaseValid
  refine decide_eq_true fun k => ⟨?_, of_decide_eq_true h k⟩
  unfold phaseTable
  change (Vector.ofFn fun k =>
      let z := pair k
      phase ((lookup (table id) z.1 z.2).getD ⟨0, by decide⟩))[k.val].checked = true
  rw [Vector.getElem_ofFn]
  exact phase_checked _

@[no_expose] def rowCheckTailFast (p : Key) (cArr : Array ℤ) (w : Slot → ℕ)
    (D : Table) (t : Vector Triple 26) (ph : Vector Phase 136) : Bool :=
  let wArr := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toWArr w
  let tblArr := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toTblArr t
  let phCos := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhCos ph
  let phSin := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhSin ph
  shape p && (rowValidOfTable D ph &&
    Lower.NativeKernel.EarArea.schurPairFast 74
      (Lower.NativeKernel.EarArea.addLocalExtraFlat 74 (localOffArr.get p)
        (localEdgesArr.get p) (localFacesArr.get p)
        (Lower.NativeKernel.EarArea.buildBaseMatrix2Flat 74 true wArr tblArr phCos phSin cArr) cArr))

theorem rowCheckTail_sound (p : Key) (cArr : Array ℤ) (w : Slot → ℕ)
    (D : Table) (t : Vector Triple 26) (ph : Vector Phase 136)
    (hc : ∀ e : Tags p, cArr.getD e.val 0 = weightAt p e)
    (hw : w = DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word (sourceId p))
    (hD : D = table (sourceId p))
    (hph : ph = phaseTable (sourceId p))
    (htail : rowCheckTailFast p cArr w D t ph = true) :
    shape p = true ∧ phaseValid (sourceId p) (phaseTable (sourceId p)) = true ∧
      pd (combined (lift embed objective) (weightAt p) (family p (base p t (phaseTable (sourceId p))))) = true := by
  unfold rowCheckTailFast at htail
  obtain ⟨hsh, hmore⟩ := Bool.and_eq_true_iff.mp htail
  obtain ⟨hphv, hpd⟩ := Bool.and_eq_true_iff.mp hmore
  subst hD hph
  refine ⟨hsh, phaseValid_of_rowValid (sourceId p) hphv, ?_⟩
  exact localPd_of_schurFast p hsh w t (phaseTable (sourceId p)) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toWArr w) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toTblArr t)
    (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhCos (phaseTable (sourceId p))) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhSin (phaseTable (sourceId p)))
    (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toWArr_getD w) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toTblArr_getD t)
    (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhCos_getD (phaseTable (sourceId p))) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhSin_getD (phaseTable (sourceId p)))
    (base p t (phaseTable (sourceId p))) (fun e => by unfold base; rw [hw])
    cArr (weightAt p) hc hpd

@[no_expose] private def rowCheckFast (p : Key) : Bool :=
  let id := sourceId p
  let weights := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.pricesFast (patchIndex p)
  let cArr := unpackPatchWeights p weights
  let D := table id
  let ph := phaseTableOfTable D
  let phInt := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhInt ph
  if !Lower.NativeKernel.EarArea.checkNumericLocal cArr DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.cap2Q DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.limitQ
      Lower.NativeKernel.Q.zero DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r43PlainQ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r44PlainQ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r45PlainQ
      Lower.NativeKernel.Q.zero DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.fCapQ phInt (extraEdges p).length (extraFaces p).length then true
  else
    let w := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word id
    let t := faceTable w
    decide (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.parent p = (id.val : ℤ) ∧ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.kind id = 5 ∧ realRows w t ∧
      weights.size = 271 + lengthExtra p + 2 * (extraFaces p).length) &&
      rowCheckTailFast p cArr w D t ph

private theorem rowCheck_of_fast (p : Key) (h : rowCheckFast p = true) :
    (if cheap p then checked p else true) = true := by
  unfold rowCheckFast at h
  dsimp only at h
  set id := sourceId p
  set weights := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.pricesFast (patchIndex p)
  set cArr := unpackPatchWeights p weights
  set D := table id
  set ph := phaseTableOfTable D
  set w := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word id
  set t := faceTable w
  have hweights : weights = prices (patchIndex p) := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.pricesFast_eq (patchIndex p)
  have hph : ph = phaseTable id := phaseTableOfTable_eq id
  have hc : ∀ e : Tags p, cArr.getD e.val 0 = weightAt p e := fun e => by
    dsimp [cArr]
    rw [hweights, ← weightAtArr_eq p]
    exact unpackPatchWeights_getD p (prices (patchIndex p)) e
  have hnum : Lower.NativeKernel.EarArea.checkNumericLocal cArr DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.cap2Q DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.limitQ
      Lower.NativeKernel.Q.zero DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r43PlainQ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r44PlainQ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r45PlainQ
      Lower.NativeKernel.Q.zero DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.fCapQ (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhInt ph)
      (extraEdges p).length (extraFaces p).length = cheap p := by
    unfold cheap
    rw [hph]
    exact checkNumericLocal_eq_of_base p cArr (weightAt p) hc (base p t (phaseTable id))
      (phaseTable id) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhInt (phaseTable id))
      Lower.NativeKernel.Q.zero DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r43PlainQ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r44PlainQ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r45PlainQ
      Lower.NativeKernel.Q.zero
      (by decide) DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r43PlainQ_den_pos DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r44PlainQ_den_pos DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r45PlainQ_den_pos
      (by decide) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhInt_den_pos (phaseTable id)) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhInt_toRat (phaseTable id))
      (rows_signed w t (phaseTable id)) (rows_radius w t (phaseTable id))
      (rows_constant w t (phaseTable id))
  by_cases hch : cheap p = true
  · rw [ite_eq_left hch]
    have hnot : (!Lower.NativeKernel.EarArea.checkNumericLocal cArr DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.cap2Q DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.limitQ
        Lower.NativeKernel.Q.zero DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r43PlainQ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r44PlainQ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r45PlainQ
        Lower.NativeKernel.Q.zero DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.fCapQ (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhInt ph)
        (extraEdges p).length (extraFaces p).length) = false := by
      rw [hnum, hch]; rfl
    simp only [hnot, Bool.false_eq_true, ite_false] at h
    obtain ⟨h1, htail⟩ := Bool.and_eq_true_iff.mp h
    rw [hweights] at h1
    obtain ⟨hsh, hphv, hpd⟩ := rowCheckTail_sound p cArr w D t ph hc rfl rfl hph htail
    unfold checked
    dsimp only
    have hnum2 : numeric (weightAt p) (family p (base p t (phaseTable id))) = true := hch
    exact Bool.and_eq_true_iff.mpr ⟨h1, Bool.and_eq_true_iff.mpr
      ⟨hsh, Bool.and_eq_true_iff.mpr ⟨hphv, Bool.and_eq_true_iff.mpr ⟨hnum2, hpd⟩⟩⟩⟩
  · rw [ite_eq_right hch]

def tranche := (List.finRange 282).all (fun p => if cheap p then checked p else true)

@[no_expose] private def trancheFast : Bool := (List.finRange 282).all rowCheckFast

private theorem verified_fast : trancheFast = true := by native_decide

theorem verified : tranche=true := by
  rw [tranche, List.all_eq_true]
  intro p hp
  exact rowCheck_of_fast p (List.all_eq_true.mp verified_fast p hp)

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {A : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {Y : Worded A Q hb P hs}

def Remaining (Y : Worded A Q hb P hs) : Prop := ∃ K : CanonicalAnnulus Y,∃ p : Key,K.w=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word (sourceId p) ∧
    DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.PaidPatch K p ∧ cheap p=false

theorem remaining (source : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Remaining Y) (hn : n=29) (dis : Disjoint Q (positiveOwners d))
    (tax : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.StarTax.Budget Y) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) : Remaining Y := by
  obtain ⟨K,i,same,_,p,par,paid⟩ := source
  have eq := (source_eq p par).symm ▸ same
  refine ⟨K,p,eq,paid,?_⟩
  apply Bool.eq_false_of_not_eq_true
  intro good
  have test := List.all_eq_true.mp verified p (List.mem_finRange p)
  exact exclude (by simpa [good] using test) K eq paid hn dis tax hc hu

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches
