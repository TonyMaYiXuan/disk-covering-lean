module

public import DiskCovering.N29.Lower.Residual.Twelve.PatchStrong
public import DiskCovering.N29.Lower.Residual.Twelve.PatchAll
meta import DiskCovering.N29.Lower.Residual.Twelve.PatchStrong
meta import DiskCovering.N29.Lower.Residual.Twelve.PatchAll
meta import DiskCovering.N29.Lower.Residual.Twelve.AreaPlainAll

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches
open DiskCovering.N29.Lower.Residual.Receiver (prices table weights)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Classification.OriginalArea
open scoped Classical
noncomputable section

private def strongCellMeta (p : Key) (ph : Vector Phase 136) (i : Tags p) : ℚ × ℚ × Bool :=
  if i.val = 46 ∨ i.val = 47 then (-(66 / 5), 0, false) else cellMeta p ph i

private theorem strongCellMeta_eq (p : Key) (t : Vector Triple 26) (ph : Vector Phase 136) (i : Tags p) :
    strongCellMeta p ph i =
      ((family p (strongBase p t ph) i).radius, (family p (strongBase p t ph) i).constant,
        (family p (strongBase p t ph) i).signed) := by
  unfold strongCellMeta
  by_cases h46 : i.val = 46 ∨ i.val = 47
  · rw [ite_eq_left h46]
    have h271 : i.val < 271 := by omega
    have hcm := cellMeta_eq p t ph i
    unfold cellMeta family at hcm
    rw [dite_eq_left h271] at hcm
    rcases h46 with hi | hi <;> simp only [hi] at hcm
    · have h0 := congrArg Prod.snd hcm
      simp only [liftCell] at h0
      unfold family
      rw [dite_eq_left h271, show (⟨i.val, h271⟩ : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags) = 46 from Fin.ext hi]
      simp only [liftCell, strongBase]
      rw [ite_eq_left (by decide : (46 : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags).val = 46 ∨ (46 : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags).val = 47)]
      exact Prod.ext rfl (Prod.ext (by simpa using congrArg Prod.fst h0) (by simpa using congrArg Prod.snd h0))
    · have h0 := congrArg Prod.snd hcm
      simp only [liftCell] at h0
      unfold family
      rw [dite_eq_left h271, show (⟨i.val, h271⟩ : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags) = 47 from Fin.ext hi]
      simp only [liftCell, strongBase]
      rw [ite_eq_left (by decide : (47 : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags).val = 46 ∨ (47 : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags).val = 47)]
      exact Prod.ext rfl (Prod.ext (by simpa using congrArg Prod.fst h0) (by simpa using congrArg Prod.snd h0))
  · rw [ite_eq_right h46, cellMeta_eq p t ph i]
    unfold family
    by_cases h271 : i.val < 271
    · rw [dite_eq_left h271, dite_eq_left h271]
      simp only [liftCell, strongBase, h46, ↓reduceIte]
    · rw [dite_eq_right h271, dite_eq_right h271]

@[no_expose] private def strongNumericMeta (p : Key) (cArr : Array ℤ) (ph : Vector Phase 136) : Bool :=
  let mArr : Vector (ℚ × ℚ × Bool) (271 + lengthExtra p + 2 * (extraFaces p).length + 1) :=
    Vector.ofFn (fun i : Tags p => strongCellMeta p ph i)
  let signOK := (List.finRange (271 + lengthExtra p + 2 * (extraFaces p).length + 1)).all fun i : Tags p =>
    if !(mArr.get i).2.2 then decide (0 ≤ cArr.getD i.val 0) else true
  let r : ℚ := (List.finRange (271 + lengthExtra p + 2 * (extraFaces p).length + 1)).foldl
    (fun acc (i : Tags p) => acc + (cArr.getD i.val 0 : ℚ) * (mArr.get i).1) 0
  let f : ℚ := (List.finRange (271 + lengthExtra p + 2 * (extraFaces p).length + 1)).foldl
    (fun acc (i : Tags p) => acc + (cArr.getD i.val 0 : ℚ) * (mArr.get i).2.1) 0
  signOK && decide (0 ≤ r ∧ r * Root.cap ^ 2 + f < DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.D * floorCharge)

private theorem strongNumericMeta_eq (p : Key) (cArr : Array ℤ) (c : Tags p → ℤ)
    (hc : ∀ e : Tags p, cArr.getD e.val 0 = c e)
    (t : Vector Triple 26) (ph : Vector Phase 136) :
    strongNumericMeta p cArr ph = numeric c (family p (strongBase p t ph)) := by
  apply Bool.eq_iff_iff.mpr
  unfold strongNumericMeta numeric
  dsimp only
  set mArr : Vector (ℚ × ℚ × Bool) (271 + lengthExtra p + 2 * (extraFaces p).length + 1) :=
    Vector.ofFn (fun i : Tags p => strongCellMeta p ph i)
  have hm : ∀ i : Tags p, mArr.get i =
      ((family p (strongBase p t ph) i).radius, (family p (strongBase p t ph) i).constant,
        (family p (strongBase p t ph) i).signed) := by
    intro i
    change (Vector.ofFn (fun j : Tags p => strongCellMeta p ph j))[i.val] = _
    rw [Vector.getElem_ofFn]
    exact strongCellMeta_eq p t ph i
  have hr : (List.finRange _).foldl (fun acc (i : Tags p) => acc + (cArr.getD i.val 0 : ℚ) * (mArr.get i).1) 0 =
      rate c (family p (strongBase p t ph)) := by
    rw [finRange_foldl_eq_sum]
    unfold rate
    refine Finset.sum_congr rfl fun i _ => by rw [hc i, hm i]
  have hf : (List.finRange _).foldl (fun acc (i : Tags p) => acc + (cArr.getD i.val 0 : ℚ) * (mArr.get i).2.1) 0 =
      fee c (family p (strongBase p t ph)) := by
    rw [finRange_foldl_eq_sum]
    unfold fee
    refine Finset.sum_congr rfl fun i _ => by rw [hc i, hm i]
  have hs : (List.finRange _).all (fun i : Tags p =>
      if !(mArr.get i).2.2 then decide (0 ≤ cArr.getD i.val 0) else true) = true ↔
      (∀ e : Tags p, (family p (strongBase p t ph) e).signed = false → 0 ≤ c e) := by
    rw [List.all_eq_true]
    constructor
    · intro h e he
      have h1 := h e (List.mem_finRange e)
      rw [hm e, he, hc e] at h1
      simpa using h1
    · intro h e _
      rw [hm e, hc e]
      cases hsig : (family p (strongBase p t ph) e).signed
      · simp [h e hsig]
      · simp
  simp only [Bool.and_eq_true, decide_eq_true_eq, hr, hf, hs]

private theorem pd_strongBase_of_base (p : Key) (c : Tags p → ℤ) (t : Vector Triple 26)
    (ph : Vector Phase 136)
    (h : pd (combined (lift embed objective) c (family p (base p t ph))) = true) :
    pd (combined (lift embed objective) c (family p (strongBase p t ph))) = true := by
  have hform : ∀ e : Tags p, (family p (strongBase p t ph) e).form = (family p (base p t ph) e).form := by
    intro e
    unfold family
    by_cases h271 : e.val < 271
    · rw [dite_eq_left h271, dite_eq_left h271]
      unfold liftCell strongBase
      split_ifs <;> rfl
    · rw [dite_eq_right h271, dite_eq_right h271]
  have hcomb : combined (lift embed objective) c (family p (strongBase p t ph)) =
      combined (lift embed objective) c (family p (base p t ph)) := by
    unfold combined
    simp_rw [hform]
  rw [hcomb]
  exact h

@[no_expose] private def strongRowFast (p : Key) : Bool :=
  let id := sourceId p
  let weights := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.pricesFast (patchIndex p)
  let cArr := unpackPatchWeights p weights
  let D := table id
  let ph := phaseTableOfTable D
  let phInt := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhInt ph
  if Lower.NativeKernel.EarArea.checkNumericLocal cArr DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.cap2Q DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.limitQ
      Lower.NativeKernel.Q.zero DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r43PlainQ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r44PlainQ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r45PlainQ
      Lower.NativeKernel.Q.zero DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.fCapQ phInt (extraEdges p).length (extraFaces p).length then true
  else
    let w := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word id
    let t := faceTable w
    decide (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.parent p = (id.val : ℤ) ∧ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.kind id = 5 ∧ (∀ i, w i ≤ 2) ∧ realRows w t ∧
      weights.size = 271 + lengthExtra p + 2 * (extraFaces p).length) &&
      (strongNumericMeta p cArr ph && rowCheckTailFast p cArr w D t ph)

private theorem strongRow_of_fast (p : Key) (h : strongRowFast p = true) :
    (if cheap p then true else strongChecked p) = true := by
  unfold strongRowFast at h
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
  · rw [ite_eq_right hch]
    have hcond : Lower.NativeKernel.EarArea.checkNumericLocal cArr DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.cap2Q DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.limitQ
        Lower.NativeKernel.Q.zero DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r43PlainQ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r44PlainQ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.r45PlainQ
        Lower.NativeKernel.Q.zero DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.fCapQ (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhInt ph)
        (extraEdges p).length (extraFaces p).length = false := by
      rw [hnum]; exact Bool.eq_false_iff.mpr hch
    simp only [hcond, Bool.false_eq_true, ite_false] at h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hsnum, htail⟩ := Bool.and_eq_true_iff.mp h2
    rw [hweights] at h1
    rw [hph] at hsnum
    have hnum2 : numeric (weightAt p) (family p (strongBase p t (phaseTable id))) = true := by
      rw [← strongNumericMeta_eq p cArr (weightAt p) hc t (phaseTable id)]; exact hsnum
    obtain ⟨hsh, hphv, hpd0⟩ := rowCheckTail_sound p cArr w D t ph hc rfl rfl hph htail
    have hpd := pd_strongBase_of_base p (weightAt p) t (phaseTable id) hpd0
    unfold strongChecked
    dsimp only
    have h1' : decide (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.parent p = ((sourceId p).val : ℤ) ∧ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.kind (sourceId p) = 5 ∧
        (∀ i, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word (sourceId p) i ≤ 2) ∧ realRows (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word (sourceId p)) (faceTable (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word (sourceId p))) ∧
        (prices (patchIndex p)).size = 271 + lengthExtra p + 2 * (extraFaces p).length) = true :=
      decide_eq_true (of_decide_eq_true h1)
    exact Bool.and_eq_true_iff.mpr ⟨h1', Bool.and_eq_true_iff.mpr
      ⟨hsh, Bool.and_eq_true_iff.mpr ⟨hphv, Bool.and_eq_true_iff.mpr ⟨hnum2, hpd⟩⟩⟩⟩

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {A : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {Y : Worded A Q hb P hs}

def finalTranche := (List.finRange 282).all (fun p => if cheap p then true else strongChecked p)

@[no_expose] private def finalTrancheFast : Bool := (List.finRange 282).all strongRowFast

private theorem final_verified_fast : finalTrancheFast = true := by native_decide

theorem final_verified : finalTranche=true := by
  rw [finalTranche, List.all_eq_true]
  intro p hp
  exact strongRow_of_fast p (List.all_eq_true.mp final_verified_fast p hp)

/-- The remaining 21 rows have nine distinct shell supporters. Their signed area
lower bounds charge exactly the two original negative-core rows. -/
theorem no_remaining (source : Remaining Y) (hn : n=29) (full : Q=Finset.univ \ positiveOwners d)
    (tax : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.StarTax.Budget Y) (aut : Autonomous d mark r A.labels Q) (M : CappedMinimum 29 n r d)
    (win : CountWindow d r) (hu : r≤(Root.cap:ℝ)) (attach : n<(positiveOwners d).card+Q.card+4) : False := by
  obtain ⟨K,p,w,paid,neg⟩ := source
  have test := List.all_eq_true.mp final_verified p (List.mem_finRange p)
  exact exclude_strong (by simpa [neg] using test) K w paid hn aut.nonowners tax aut M win full attach hu

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches
