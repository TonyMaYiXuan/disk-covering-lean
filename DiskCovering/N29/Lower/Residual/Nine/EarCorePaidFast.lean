module

public import DiskCovering.N29.Lower.Residual.Nine.EarCorePrice
public import DiskCovering.N29.Lower.Residual.Nine.EarChordCenter
public import DiskCovering.N29.Lower.Residual.Nine.EarBankFast
meta import DiskCovering.N29.Lower.Residual.Nine.EarCorePrice
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordCenter
meta import DiskCovering.N29.Lower.Residual.Nine.EarBankFast

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.PatchPrice
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (rows)
open Bridge.Receiver.BridgeLeaf (Slot)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Classification.OriginalArea DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Complex DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
open scoped Classical Fin.NatCast

def coreAt (rows : Array DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Patch) (i : Fin 3) := rows[81+i.val]?
def patchCheck (w : Slot→ℕ) (rows : Array DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Patch) : Bool :=
  decide (accounting w ∧ twoOwners w) && (List.finRange 3).all (fun i=>(coreAt rows i).any
    (fun p=>p.kind=="core" && p.marks==#[i.val] && check w i p.prices))

def entry (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) (a : ℕ) (w : Slot→ℕ) :=
  (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup b a).any (fun k=>if k.1=.patch then (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.patches b a).any (patchCheck w) else true)

def bank (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) :=
  let W:=(DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words 1).toArray
  (List.range W.size).all (fun i=>entry b i (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read (W.getD i [])))

@[no_expose] private def lossCoreQ : Lower.NativeKernel.Q :=
  Lower.Classification.NativeBridge.ofRat (1013 / 500)

private def coreTriples (p : Fin 3) : Array (ℕ × ℕ × ℕ) :=
  Array.ofFn fun j : Fin 13 =>
    let f := (coreRows.get p).get j
    ((node f.1).val, (node f.2.1).val, (node f.2.2).val)

@[no_expose] private def coreTriplesArr : Vector (Array (ℕ × ℕ × ℕ)) 3 :=
  Vector.ofFn coreTriples

private theorem coreTriplesArr_getD (p : Fin 3) (j : ℕ) (hj : j < 13) :
    (coreTriplesArr.get p).getD j (0, 0, 0) =
      let f := (coreRows.get p).get ⟨j, hj⟩
      ((node f.1).val, (node f.2.1).val, (node f.2.2).val) := by
  change (Vector.ofFn coreTriples)[p.val].getD j (0, 0, 0) = _
  rw [Vector.getElem_ofFn]
  dsimp [coreTriples]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hj, dite_true, Option.getD_some]

@[no_expose] private def unpackCorePrice (v : Array ℤ) : Array ℤ :=
  Array.ofFn fun i : Tags => price v i

private theorem unpackCorePrice_getD (v : Array ℤ) (i : Tags) :
    (unpackCorePrice v).getD i.val 0 = price v i := by
  unfold unpackCorePrice
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, i.isLt, dite_true, Option.getD_some]

private theorem sum_fin_blocks_310 {α : Type*} [AddCommMonoid α] (f : Fin 310 → α) :
    (∑ i : Fin 310, f i) =
      (∑ i : Fin 271, f ⟨i.val, by omega⟩) +
      (∑ j : Fin 13, f ⟨271 + j.val, by omega⟩) +
      (∑ k : Fin 26, f ⟨284 + k.val, by omega⟩) := by
  let G : ℕ → α := fun k => if hk : k < 310 then f ⟨k, hk⟩ else 0
  have h310 : (∑ i : Fin 310, f i) = ∑ x ∈ Finset.range (271 + 13 + 26), G x := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => G x) 310]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [G]; rw [dite_eq_left (by omega)]
  have hA : (∑ x ∈ Finset.range 271, G x) = ∑ i : Fin 271, f ⟨i.val, by omega⟩ := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => G x) 271]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [G]; rw [dite_eq_left (by omega)]
  have hB : (∑ x ∈ Finset.range 13, G (271 + x)) = ∑ j : Fin 13, f ⟨271 + j.val, by omega⟩ := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => G (271 + x)) 13]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [G]; rw [dite_eq_left (by omega)]
  have hC : (∑ x ∈ Finset.range 26, G (271 + 13 + x)) = ∑ k : Fin 26, f ⟨284 + k.val, by omega⟩ := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => G (271 + 13 + x)) 26]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [G]; rw [dite_eq_left (by omega)]
  rw [h310, Finset.sum_range_add, Finset.sum_range_add, hA, hB, hC]

private theorem sumWeightedC_core_eq (cArr : Array ℤ) :
    (Lower.NativeKernel.EarArea.sumWeightedC cArr 271 284 3 0 : ℚ) =
      ∑ j : Fin 13, 3 * (cArr.getD (271 + j.val) 0 : ℚ) := by
  rw [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.sumWeightedC_eq cArr 284 3 271 0 (by omega), zero_add]
  have h271 : ∑ k ∈ Finset.Ico 271 284, (3 : ℤ) * cArr.getD k 0 =
      ∑ j : Fin 13, 3 * cArr.getD (271 + j.val) 0 := by
    rw [show Finset.Ico 271 284 = (Finset.range 13).image (271 + ·) by
      ext x; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hx; exact ⟨x - 271, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega]
    rw [Finset.sum_image (fun a _ b _ hab => by omega), ← Fin.sum_univ_eq_sum_range]
  rw [h271]; push_cast; rfl

private theorem checkNumericCore_sound (v : Array ℤ) (w : Slot → ℕ)
    (ph : Vector DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Phase 136)
    (phInt : Array Lower.NativeKernel.Q) (p : Fin 3)
    (hphDen : ∀ k : Fin 136, 0 < (phInt.getD k.val Lower.NativeKernel.Q.zero).den)
    (hphRat : ∀ k : Fin 136,
      Lower.Classification.NativeBridge.toRat (phInt.getD k.val Lower.NativeKernel.Q.zero) = (ph.get k).intercept)
    (hph : ph = DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w)
    (h : Lower.NativeKernel.EarArea.checkNumericCore (unpackCorePrice v)
        DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.cap2Q DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.limitQ lossCoreQ
        DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r43AreaQ DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r44AreaQ DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r45AreaQ DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.lFaceQ phInt = true) :
    DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.numeric (price v) (family w p) = true := by
  subst hph
  unfold Lower.NativeKernel.EarArea.checkNumericCore at h
  obtain ⟨h1, hcom⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hneg0, hneg1⟩ := Bool.and_eq_true_iff.mp h1
  set cArr := unpackCorePrice v
  have hneg0' : ∀ e, 0 ≤ e → e < 185 → 0 ≤ cArr.getD e 0 := fun e h1 h2 =>
    of_decide_eq_true ((Lower.Classification.NativeBridge.allRangeFrom_eq_true 0 185 _).mp hneg0 e h1 h2)
  have hneg1' : ∀ e, 271 ≤ e → e < 284 → 0 ≤ cArr.getD e 0 := fun e h1 h2 =>
    of_decide_eq_true ((Lower.Classification.NativeBridge.allRangeFrom_eq_true 271 13 _).mp hneg1 e h1 h2)
  have hspec := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.checkNumericCommon_spec cArr false DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.cap2Q
    DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.limitQ lossCoreQ DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r43AreaQ DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r44AreaQ DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r45AreaQ DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.lFaceQ phInt
    (Lower.NativeKernel.EarArea.sumWeightedC cArr 271 284 3 0) Lower.NativeKernel.Q.zero
    DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.cap2Q_den_pos DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.limitQ_den_pos
    (Lower.Classification.NativeBridge.ofRat_den_pos _) DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r43AreaQ_den_pos
    DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r44AreaQ_den_pos DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r45AreaQ_den_pos DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.lFaceQ_den_pos (by decide) hphDen hcom
  dsimp only at hspec
  simp only [Lower.Classification.NativeBridge.toRat_zero, add_zero, ite_false, Bool.false_eq_true,
    DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.cap2Q_toRat, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.limitQ_toRat, lossCoreQ,
    Lower.Classification.NativeBridge.toRat_ofRat, DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r43AreaQ_toRat, DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r44AreaQ_toRat,
    DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r45AreaQ_toRat, DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.lFaceQ_toRat, sumWeightedC_core_eq] at hspec
  set b := family w p
  set c := fun e : Tags => cArr.getD e.val 0
  have hcEq : c = price v := by
    funext e; exact unpackCorePrice_getD v e
  have hSign : ∀ e : Tags, (b e).signed = false → 0 ≤ c e := by
    intro e hs
    by_cases h271 : e.val < 271
    · by_cases h185 : e.val < 185
      · exact hneg0' e.val (Nat.zero_le _) h185
      · exfalso
        have hsTrue : (b e).signed = true := by
          dsimp [b]; unfold family; rw [dite_eq_left h271]
          change (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨e.val, h271⟩).signed = true
          unfold accounts; dsimp only
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right h185]
          split_ifs <;> rfl
        exact (Bool.false_ne_true (hs.symm.trans hsTrue)).elim
    · by_cases h284 : e.val < 284
      · exact hneg1' e.val (by omega) h284
      · exfalso
        have hsTrue : (b e).signed = true := by
          dsimp [b]; unfold family; dsimp only; rw [dite_eq_right h271, dite_eq_right h284]
        exact (Bool.false_ne_true (hs.symm.trans hsTrue)).elim
  have hBase0 : ∀ i : Fin 271, b ⟨i.val, by omega⟩ = liftCell (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) i) := by
    intro i; dsimp [b]; unfold family; rw [dite_eq_left i.isLt]
  have hRate : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rate c b =
      (∑ j : Fin 13, 3 * (cArr.getD (271 + j.val) 0 : ℚ)) +
      (∑ i : Fin 17, 2 * (cArr.getD i.val 0 : ℚ)) +
      (∑ j : Fin 26, 3 * (cArr.getD (17 + j.val) 0 : ℚ)) +
      (cArr.getD 43 0 : ℚ) * (39 * faceCap) +
      (cArr.getD 44 0 : ℚ) * (13 * faceCap) +
      (cArr.getD 45 0 : ℚ) * (22 * faceCap) +
      ((cArr.getD 46 0 : ℚ) * (1013 / 500 - 22 * lowerFace) +
       (cArr.getD 47 0 : ℚ) * (1013 / 500 - 13 * lowerFace) +
       (cArr.getD 48 0 : ℚ) * (1013 / 500 - 9 * lowerFace)) := by
    unfold DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rate
    rw [sum_fin_blocks_310 (fun e : Tags => (c e : ℚ) * (b e).radius)]
    have h271_eq : (∑ i : Fin 271, (c ⟨i.val, by omega⟩ : ℚ) * (b ⟨i.val, by omega⟩).radius) =
        ∑ i : Fin 271, (cArr.getD i.val 0 : ℚ) * (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) i).radius := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hBase0 i]; rfl
    rw [h271_eq, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.sum_fin_blocks_271 (fun i : Fin 271 =>
      (cArr.getD i.val 0 : ℚ) * (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) i).radius)]
    have ha : ∑ i : Fin 17, (cArr.getD i.val 0 : ℚ) * (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨i.val, by omega⟩).radius =
        ∑ i : Fin 17, 2 * (cArr.getD i.val 0 : ℚ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hr : (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨i.val, by omega⟩).radius = 2 := by
        unfold accounts; dsimp only; rw [dite_eq_left i.isLt]; rfl
      rw [hr]; ring
    have hb' : ∑ j : Fin 26, (cArr.getD (17 + j.val) 0 : ℚ) * (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨17 + j.val, by omega⟩).radius =
        ∑ j : Fin 26, 3 * (cArr.getD (17 + j.val) 0 : ℚ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hr : (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨17 + j.val, by omega⟩).radius = 3 := by
        unfold accounts; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]; rfl
      rw [hr]; ring
    have h43 : (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨43, by omega⟩).radius = 39 * faceCap := by unfold accounts areaCells; rfl
    have h44 : (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨44, by omega⟩).radius = 13 * faceCap := by unfold accounts areaCells; rfl
    have h45 : (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨45, by omega⟩).radius = 22 * faceCap := by unfold accounts areaCells; rfl
    have h46 : (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨46, by omega⟩).radius = 1013 / 500 - 22 * lowerFace := by unfold accounts areaCells; rfl
    have h47 : (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨47, by omega⟩).radius = 1013 / 500 - 13 * lowerFace := by unfold accounts areaCells; rfl
    have h48 : (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨48, by omega⟩).radius = 1013 / 500 - 9 * lowerFace := by unfold accounts areaCells; rfl
    have hc : ∑ k : Fin 136, (cArr.getD (49 + k.val) 0 : ℚ) * (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨49 + k.val, by omega⟩).radius = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hr : (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨49 + k.val, by omega⟩).radius = 0 := by
        unfold accounts; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]; rfl
      rw [hr, mul_zero]
    have hd : ∑ m : Fin 52, (cArr.getD (185 + m.val) 0 : ℚ) * (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨185 + m.val, by omega⟩).radius = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      have hr : (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨185 + m.val, by omega⟩).radius = 0 := by
        unfold accounts; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]; rfl
      rw [hr, mul_zero]
    have he : ∑ i : Fin 17, (cArr.getD (237 + i.val) 0 : ℚ) * (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨237 + i.val, by omega⟩).radius = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hr : (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨237 + i.val, by omega⟩).radius = 0 := by
        unfold accounts; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]; rfl
      rw [hr, mul_zero]
    have hf : ∑ i : Fin 17, (cArr.getD (254 + i.val) 0 : ℚ) * (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨254 + i.val, by omega⟩).radius = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hr : (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨254 + i.val, by omega⟩).radius = 0 := by
        unfold accounts; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]; rfl
      rw [hr, mul_zero]
    have hcoreF : ∑ j : Fin 13, (c ⟨271 + j.val, by omega⟩ : ℚ) * (b ⟨271 + j.val, by omega⟩).radius =
        ∑ j : Fin 13, 3 * (cArr.getD (271 + j.val) 0 : ℚ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hr : (b ⟨271 + j.val, by omega⟩).radius = 3 := by
        dsimp [b]; unfold family; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      rw [hr]; dsimp [c]; ring
    have hcoreEq : ∑ k : Fin 26, (c ⟨284 + k.val, by omega⟩ : ℚ) * (b ⟨284 + k.val, by omega⟩).radius = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hr : (b ⟨284 + k.val, by omega⟩).radius = 0 := by
        dsimp [b]; unfold family; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      rw [hr, mul_zero]
    rw [ha, hb', h43, h44, h45, h46, h47, h48, hc, hd, he, hf, hcoreF, hcoreEq]
    dsimp [c]; ring
  have hFee : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.fee c b =
      (∑ i : Fin 17, (cArr.getD (254 + i.val) 0 : ℚ)) +
      (∑ k : Fin 136, (cArr.getD (49 + k.val) 0 : ℚ) *
        Lower.Classification.NativeBridge.toRat (phInt.getD k.val Lower.NativeKernel.Q.zero)) := by
    unfold DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.fee
    rw [sum_fin_blocks_310 (fun e : Tags => (c e : ℚ) * (b e).constant)]
    have h271_eq : (∑ i : Fin 271, (c ⟨i.val, by omega⟩ : ℚ) * (b ⟨i.val, by omega⟩).constant) =
        ∑ i : Fin 271, (cArr.getD i.val 0 : ℚ) * (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) i).constant := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hBase0 i]; rfl
    rw [h271_eq, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.sum_fin_blocks_271 (fun i : Fin 271 =>
      (cArr.getD i.val 0 : ℚ) * (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) i).constant)]
    have ha : ∑ i : Fin 17, (cArr.getD i.val 0 : ℚ) * (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨i.val, by omega⟩).constant = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hr : (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨i.val, by omega⟩).constant = 0 := by
        unfold accounts; dsimp only; rw [dite_eq_left i.isLt]; rfl
      rw [hr, mul_zero]
    have hb' : ∑ j : Fin 26, (cArr.getD (17 + j.val) 0 : ℚ) * (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨17 + j.val, by omega⟩).constant = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hr : (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨17 + j.val, by omega⟩).constant = 0 := by
        unfold accounts; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]; rfl
      rw [hr, mul_zero]
    have h43 : (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨43, by omega⟩).constant = 0 := by unfold accounts areaCells; rfl
    have h44 : (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨44, by omega⟩).constant = 0 := by unfold accounts areaCells; rfl
    have h45 : (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨45, by omega⟩).constant = 0 := by unfold accounts areaCells; rfl
    have h46 : (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨46, by omega⟩).constant = 0 := by unfold accounts areaCells; rfl
    have h47 : (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨47, by omega⟩).constant = 0 := by unfold accounts areaCells; rfl
    have h48 : (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨48, by omega⟩).constant = 0 := by unfold accounts areaCells; rfl
    have hc : ∑ k : Fin 136, (cArr.getD (49 + k.val) 0 : ℚ) * (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨49 + k.val, by omega⟩).constant =
        ∑ k : Fin 136, (cArr.getD (49 + k.val) 0 : ℚ) *
          Lower.Classification.NativeBridge.toRat (phInt.getD k.val Lower.NativeKernel.Q.zero) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hr : (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨49 + k.val, by omega⟩).constant = ((DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w).get k).intercept := by
        unfold accounts; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        exact congrArg (fun idx => ((DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w).get idx).intercept) (Fin.ext (by simp))
      rw [hr, hphRat k]
    have hd : ∑ m : Fin 52, (cArr.getD (185 + m.val) 0 : ℚ) * (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨185 + m.val, by omega⟩).constant = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      have hr : (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨185 + m.val, by omega⟩).constant = 0 := by
        unfold accounts; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]; rfl
      rw [hr, mul_zero]
    have he : ∑ i : Fin 17, (cArr.getD (237 + i.val) 0 : ℚ) * (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨237 + i.val, by omega⟩).constant = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hr : (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨237 + i.val, by omega⟩).constant = 0 := by
        unfold accounts; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]; rfl
      rw [hr, mul_zero]
    have hf : ∑ i : Fin 17, (cArr.getD (254 + i.val) 0 : ℚ) * (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨254 + i.val, by omega⟩).constant =
        ∑ i : Fin 17, (cArr.getD (254 + i.val) 0 : ℚ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hr : (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨254 + i.val, by omega⟩).constant = 1 := by
        unfold accounts; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]; rfl
      rw [hr, mul_one]
    have hcoreF : ∑ j : Fin 13, (c ⟨271 + j.val, by omega⟩ : ℚ) * (b ⟨271 + j.val, by omega⟩).constant = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hr : (b ⟨271 + j.val, by omega⟩).constant = 0 := by
        dsimp [b]; unfold family; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      rw [hr, mul_zero]
    have hcoreEq : ∑ k : Fin 26, (c ⟨284 + k.val, by omega⟩ : ℚ) * (b ⟨284 + k.val, by omega⟩).constant = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hr : (b ⟨284 + k.val, by omega⟩).constant = 0 := by
        dsimp [b]; unfold family; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      rw [hr, mul_zero]
    rw [ha, hb', h43, h44, h45, h46, h47, h48, hc, hd, he, hf, hcoreF, hcoreEq]
    simp only [mul_zero, add_zero, zero_add]
    rw [add_comm]
  rw [← hRate, ← hFee] at hspec
  rw [← hcEq]
  exact decide_eq_true ⟨hSign, hspec⟩

@[no_expose] private def coreCheckFast (w : Slot → ℕ) (tbl : Vector DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Triple 26)
    (wArr : Array ℕ) (tblArr : Array (ℕ × ℕ × ℕ)) (phCos phSin : Array ℤ)
    (phInt : Array Lower.NativeKernel.Q) (wiOK : Bool) (p : Fin 3) (v : Array ℤ) : Bool :=
  let cArr := unpackCorePrice v
  decide (v.size = 310 ∧ (faces w).length = 26 ∧ realFaces w tbl) &&
  wiOK &&
  (Lower.NativeKernel.EarArea.checkNumericCore cArr DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.cap2Q DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.limitQ
     lossCoreQ DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r43AreaQ DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r44AreaQ DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r45AreaQ DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.lFaceQ phInt &&
   Lower.NativeKernel.EarArea.pdFastIntFlat 170 2000000
     (Lower.NativeKernel.EarArea.addCoreExtraFlat 85 (coreTriplesArr.get p)
       (Lower.NativeKernel.EarArea.buildBaseMatrix2Flat 85 true wArr tblArr phCos phSin cArr) cArr))

private theorem coreCheck_of_fast {w : Slot → ℕ} {tbl : Vector DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Triple 26}
    {ph : Vector DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Phase 136} {wArr : Array ℕ} {tblArr : Array (ℕ × ℕ × ℕ)}
    {phCos phSin : Array ℤ} {phInt : Array Lower.NativeKernel.Q}
    {wiOK : Bool} {p : Fin 3} {v : Array ℤ}
    (htbl : tbl = DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (hph : ph = DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w)
    (hwArr : ∀ i : Slot, wArr.getD i.val 0 = w i)
    (htblArr : ∀ j : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Face, tblArr.getD j.val (0, 0, 0) = ((tbl.get j).1.val, (tbl.get j).2.1.val, (tbl.get j).2.2.val))
    (hcos : ∀ k : Fin 136, phCos.getD k.val 0 = (ph.get k).cosine)
    (hsin : ∀ k : Fin 136, phSin.getD k.val 0 = (ph.get k).sine)
    (hphDen : ∀ k : Fin 136, 0 < (phInt.getD k.val Lower.NativeKernel.Q.zero).den)
    (hphRat : ∀ k : Fin 136,
      Lower.Classification.NativeBridge.toRat (phInt.getD k.val Lower.NativeKernel.Q.zero) = (ph.get k).intercept)
    (hwi : wiOK = DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.withinFast w ph)
    (h : coreCheckFast w tbl wArr tblArr phCos phSin phInt wiOK p v = true) : check w p v = true := by
  unfold coreCheckFast at h
  subst htbl hph hwi
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hsrc0, hwi'⟩ := Bool.and_eq_true_iff.mp h1
  obtain ⟨hnum, hpd⟩ := Bool.and_eq_true_iff.mp h2
  obtain ⟨hsz, hfaces, hreal⟩ := of_decide_eq_true hsrc0
  have hsrc : decide (v.size = 310 ∧ (faces w).length = 26 ∧ realFaces w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) ∧ within w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w)) = true :=
    decide_eq_true ⟨hsz, hfaces, hreal, (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.withinFast_eq w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w)).mp hwi'⟩
  have hnum' := checkNumericCore_sound v w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) phInt p hphDen hphRat rfl hnum
  set cArr := unpackCorePrice v
  have hcEq : ∀ e : Tags, cArr.getD e.val 0 = price v e := unpackCorePrice_getD v
  have hB := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.buildBaseMatrix2Flat_eq (by decide : 69 ≤ 85) true w wArr hwArr
    (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) tblArr htblArr (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) phCos phSin hcos hsin cArr
    (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w))
    (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.accounts_form (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w)) embed (fun _ => rfl)
  set triples := coreTriplesArr.get p
  have htriples : ∀ j (hj : j < 13), (triples.getD j (0, 0, 0)).1 < 85 ∧
      (triples.getD j (0, 0, 0)).2.1 < 85 ∧ (triples.getD j (0, 0, 0)).2.2 < 85 := by
    intro j hj
    dsimp [triples]; rw [coreTriplesArr_getD p j hj]
    exact ⟨(node _).isLt, (node _).isLt, (node _).isLt⟩
  set M0 := Lower.NativeKernel.EarArea.buildBaseMatrix2Flat 85 true wArr tblArr phCos phSin cArr
  have hF := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.addLocalFaceLoopFlat_spec (v := 85) (off := 72) (cBase := 271) (hLen := 13)
    triples cArr (by decide) htriples 0 M0 (Nat.zero_le _) hB.1
  set M1 := Lower.NativeKernel.EarArea.addLocalFaceLoopFlat 85 72 triples cArr 271 0 13 M0
  have hE := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.addLocalEqLoopFlat_spec (v := 85) (off := 72) (mBase := 284) (hLen := 13)
    triples cArr (by decide) htriples 0 M1 (Nat.zero_le _) hF.1
  have hmatEq : ∀ r col : Fin (85 + 85),
      ((Lower.NativeKernel.EarArea.addCoreExtraFlat 85 triples M0 cArr).getD (r.val * (85 + 85) + col.val) 0 : ℚ) =
        (2000000 : ℚ) * DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix
          (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.combined (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.lift embed DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.objective)
            (price v) (family w p)) r col := by
    intro r col
    unfold Lower.NativeKernel.EarArea.addCoreExtraFlat
    have hL : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix ((if true = true then DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (-DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.D) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.lift embed DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.objective) else []) ++
          DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.all fun e => DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (cArr.getD e.val 0 : ℚ)
            (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.lift embed (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) e).form)) r col =
        DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (-DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.D) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.lift embed DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.objective)) r col +
          ∑ e : Fin 271, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (cArr.getD e.val 0 : ℚ)
            (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.lift embed (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) e).form)) r col := by
      rw [ite_eq_left (rfl : true = true), DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_append, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_all]
    have hR : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix
        (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.combined (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.lift embed DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.objective)
          (price v) (family w p)) r col =
        DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (-DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.D) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.lift embed DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.objective)) r col +
          ((∑ i : Fin 271, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (price v ⟨i.val, by omega⟩ : ℚ) (family w p ⟨i.val, by omega⟩).form) r col) +
           (∑ j : Fin 13, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (price v ⟨271 + j.val, by omega⟩ : ℚ) (family w p ⟨271 + j.val, by omega⟩).form) r col) +
           (∑ k : Fin 26, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (price v ⟨284 + k.val, by omega⟩ : ℚ) (family w p ⟨284 + k.val, by omega⟩).form) r col)) := by
      rw [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.combined, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_append, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_all]
      exact congrArg (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (-DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.D)
          (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.lift embed DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.objective)) r col + ·)
        (sum_fin_blocks_310 (fun e : Tags =>
          DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (price v e : ℚ) (family w p e).form) r col))
    rw [hE.2 r col, hF.2 r col, hB.2 r col, hL, hR]
    simp only [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
    have hBaseEq : (∑ e : Fin 271, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (cArr.getD e.val 0 : ℚ)
          (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.lift embed (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) e).form)) r col) =
        ∑ e : Fin 271, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (price v ⟨e.val, by omega⟩ : ℚ)
          (family w p ⟨e.val, by omega⟩).form) r col := by
      refine Finset.sum_congr rfl fun e _ => ?_
      have hf : (family w p ⟨e.val, by omega⟩).form =
          DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.lift embed (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) e).form := by
        unfold family; dsimp only; rw [dite_eq_left e.isLt]; rfl
      rw [hcEq ⟨e.val, by omega⟩, hf]
    have hFaceEq : (∑ j : Fin 13, if hj : j.val < 13 then
          (cArr.getD (271 + j.val) 0 : ℚ) *
            ((DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.sq ⟨72 + j.val, by omega⟩ ⟨(triples.getD j.val (0, 0, 0)).1, (htriples j.val hj).1⟩).mat r col +
             (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.sq ⟨72 + j.val, by omega⟩ ⟨(triples.getD j.val (0, 0, 0)).2.1, (htriples j.val hj).2.1⟩).mat r col +
             (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.sq ⟨72 + j.val, by omega⟩ ⟨(triples.getD j.val (0, 0, 0)).2.2, (htriples j.val hj).2.2⟩).mat r col)
          else 0) =
        ∑ j : Fin 13, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (price v ⟨271 + j.val, by omega⟩ : ℚ)
          (family w p ⟨271 + j.val, by omega⟩).form) r col := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dite_eq_left j.isLt, hcEq ⟨271 + j.val, by omega⟩, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_weight]
      refine congrArg ((price v ⟨271 + j.val, by omega⟩ : ℚ) * ·) ?_
      have hf : (family w p ⟨271 + j.val, by omega⟩).form = DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.all (rod p j) := by
        unfold family; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        simp only [Nat.add_sub_cancel_left, Fin.eta]
      have h1 : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix (rod p j 0) r col =
          (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.sq (witness j) (node ((coreRows.get p).get j).1)).mat r col := by
        dsimp only [rod]; exact DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_atom _ r col
      have h2 : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix (rod p j 1) r col =
          (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.sq (witness j) (node ((coreRows.get p).get j).2.1)).mat r col := by
        dsimp only [rod]; exact DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_atom _ r col
      have h3 : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix (rod p j 2) r col =
          (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.sq (witness j) (node ((coreRows.get p).get j).2.2)).mat r col := by
        dsimp only [rod]; exact DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_atom _ r col
      have ht1 : (⟨(triples.getD j.val (0, 0, 0)).1, (htriples j.val j.isLt).1⟩ : Fin 85) =
          node ((coreRows.get p).get j).1 := by
        refine Fin.ext ?_
        have hg := congrArg Prod.fst (coreTriplesArr_getD p j.val j.isLt)
        exact hg
      have ht2 : (⟨(triples.getD j.val (0, 0, 0)).2.1, (htriples j.val j.isLt).2.1⟩ : Fin 85) =
          node ((coreRows.get p).get j).2.1 := by
        refine Fin.ext ?_
        have hg := congrArg (fun x => x.2.1) (coreTriplesArr_getD p j.val j.isLt)
        exact hg
      have ht3 : (⟨(triples.getD j.val (0, 0, 0)).2.2, (htriples j.val j.isLt).2.2⟩ : Fin 85) =
          node ((coreRows.get p).get j).2.2 := by
        refine Fin.ext ?_
        have hg := congrArg (fun x => x.2.2) (coreTriplesArr_getD p j.val j.isLt)
        exact hg
      rw [hf, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_all, Fin.sum_univ_three, h1, h2, h3, ht1, ht2, ht3]
      rfl
    have hEqEq : (∑ t : Fin 26, if ht : t.val < 26 then
          (cArr.getD (284 + t.val) 0 : ℚ) *
            ((DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.sq ⟨72 + t.val / 2, by omega⟩
                (if t.val % 2 = 0 then ⟨(triples.getD (t.val / 2) (0, 0, 0)).2.1, (htriples (t.val / 2) (by omega)).2.1⟩
                 else ⟨(triples.getD (t.val / 2) (0, 0, 0)).2.2, (htriples (t.val / 2) (by omega)).2.2⟩)).mat r col -
              (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.sq ⟨72 + t.val / 2, by omega⟩
                ⟨(triples.getD (t.val / 2) (0, 0, 0)).1, (htriples (t.val / 2) (by omega)).1⟩).mat r col)
          else 0) =
        ∑ k : Fin 26, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (price v ⟨284 + k.val, by omega⟩ : ℚ)
          (family w p ⟨284 + k.val, by omega⟩).form) r col := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dite_eq_left k.isLt, hcEq ⟨284 + k.val, by omega⟩, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_weight]
      refine congrArg ((price v ⟨284 + k.val, by omega⟩ : ℚ) * ·) ?_
      let j : Fin 13 := ⟨k.val / 2, by omega⟩
      let kf : Fin 2 := (k.val : Fin 2)
      have hf : (family w p ⟨284 + k.val, by omega⟩).form =
          rod p j kf.succ ++ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (-1) (rod p j 0) := by
        unfold family
        dsimp only
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        simp only [Nat.add_sub_cancel_left]; rfl
      have h1 : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix (rod p j kf.succ) r col =
          (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.sq (witness j) (node (tip ((coreRows.get p).get j) kf.succ))).mat r col := by
        dsimp only [rod]; exact DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_atom _ r col
      have h0' : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.matrix (rod p j 0) r col =
          (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.sq (witness j) (node ((coreRows.get p).get j).1)).mat r col := by
        dsimp only [rod]; exact DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_atom _ r col
      have ht1 : (⟨(triples.getD (k.val / 2) (0, 0, 0)).1, (htriples (k.val / 2) (by omega)).1⟩ : Fin 85) =
          node ((coreRows.get p).get j).1 := by
        refine Fin.ext ?_
        have hg := congrArg Prod.fst (coreTriplesArr_getD p j.val j.isLt)
        exact hg
      have ht2 : (if k.val % 2 = 0 then
            (⟨(triples.getD (k.val / 2) (0, 0, 0)).2.1, (htriples (k.val / 2) (by omega)).2.1⟩ : Fin 85)
          else
            (⟨(triples.getD (k.val / 2) (0, 0, 0)).2.2, (htriples (k.val / 2) (by omega)).2.2⟩ : Fin 85)) =
          node (tip ((coreRows.get p).get j) kf.succ) := by
        rcases Nat.mod_two_eq_zero_or_one k.val with hm | hm
        · have hkf : kf = 0 := Fin.ext (by simp [kf, Fin.val_natCast, hm])
          simp only [hm, ite_true, hkf, tip]
          refine Fin.ext ?_
          have hg := congrArg (fun x => x.2.1) (coreTriplesArr_getD p j.val j.isLt)
          exact hg
        · have hkf : kf = 1 := Fin.ext (by simp [kf, Fin.val_natCast, hm])
          simp only [hm, show ¬ (1 = 0) by decide, ite_false, hkf, tip]
          refine Fin.ext ?_
          have hg := congrArg (fun x => x.2.2) (coreTriplesArr_getD p j.val j.isLt)
          exact hg
      have hwj : (⟨72 + k.val / 2, by omega⟩ : Fin 85) = witness j := rfl
      rw [hf, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_append, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_weight, h1, h0', ht1, ht2, hwj]
      ring
    rw [hBaseEq, hFaceEq, hEqEq]
    ring
  have hpd' : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.pd (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.combined (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.lift embed DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.objective)
      (price v) (family w p)) = true :=
    DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.pdFastIntFlat_sound _ 2000000 (by decide) _ hmatEq hpd
  unfold check
  exact Bool.and_eq_true_iff.mpr ⟨hsrc, Bool.and_eq_true_iff.mpr ⟨hnum', hpd'⟩⟩

@[no_expose] private def patchCheckFastWith (w : Slot → ℕ) (tbl : Vector DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Triple 26)
    (wArr : Array ℕ) (tblArr : Array (ℕ × ℕ × ℕ))
    (phCos phSin : Array ℤ) (phInt : Array Lower.NativeKernel.Q) (wiOK : Bool)
    (rows : Array DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Patch) : Bool :=
  (List.finRange 3).all fun i =>
    (coreAt rows i).any fun p =>
      p.kind == "core" && p.marks == #[i.val] &&
      coreCheckFast w tbl wArr tblArr phCos phSin phInt wiOK i p.prices

private theorem patchCheckFastWith_sound {w : Slot → ℕ} {tbl : Vector DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Triple 26}
    {ph : Vector DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Phase 136} {wArr : Array ℕ} {tblArr : Array (ℕ × ℕ × ℕ)}
    {phCos phSin : Array ℤ} {phInt : Array Lower.NativeKernel.Q}
    {wiOK : Bool} {rows : Array DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Patch}
    (htbl : tbl = DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (hph : ph = DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w)
    (hwArr : ∀ i : Slot, wArr.getD i.val 0 = w i)
    (htblArr : ∀ j : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Face, tblArr.getD j.val (0, 0, 0) = ((tbl.get j).1.val, (tbl.get j).2.1.val, (tbl.get j).2.2.val))
    (hcos : ∀ k : Fin 136, phCos.getD k.val 0 = (ph.get k).cosine)
    (hsin : ∀ k : Fin 136, phSin.getD k.val 0 = (ph.get k).sine)
    (hphDen : ∀ k : Fin 136, 0 < (phInt.getD k.val Lower.NativeKernel.Q.zero).den)
    (hphRat : ∀ k : Fin 136,
      Lower.Classification.NativeBridge.toRat (phInt.getD k.val Lower.NativeKernel.Q.zero) = (ph.get k).intercept)
    (hwi : wiOK = DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.withinFast w ph)
    (h : patchCheckFastWith w tbl wArr tblArr phCos phSin phInt wiOK rows = true) :
    ((List.finRange 3).all fun i =>
      (coreAt rows i).any fun p => p.kind == "core" && p.marks == #[i.val] && check w i p.prices) = true := by
  unfold patchCheckFastWith at h
  rw [List.all_eq_true] at h ⊢
  intro i hi
  exact DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.option_any_imp (fun p hp' => by
    obtain ⟨hm, hchk⟩ := Bool.and_eq_true_iff.mp hp'
    exact Bool.and_eq_true_iff.mpr ⟨hm,
      coreCheck_of_fast htbl hph hwArr htblArr hcos hsin hphDen hphRat hwi hchk⟩) (h i hi)

@[no_expose] private def patchCheckFast (w : Slot → ℕ) (rows : Array DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Patch) : Bool :=
  if decide (accounting w ∧ twoOwners w) then
    let tbl := DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w
    let ph := DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w
    let wArr := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toWArr w
    let tblArr := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toTblArr tbl
    let phCos := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhCos ph
    let phSin := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhSin ph
    let phInt := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhInt ph
    let wiOK := DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.withinFast w ph
    patchCheckFastWith w tbl wArr tblArr phCos phSin phInt wiOK rows
  else false

private theorem patchCheck_of_fast {w : Slot → ℕ} {rows : Array DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Patch}
    (h : patchCheckFast w rows = true) : patchCheck w rows = true := by
  unfold patchCheckFast at h
  by_cases hacc : decide (accounting w ∧ twoOwners w) = true
  · simp only [hacc, ite_true] at h
    unfold patchCheck
    refine Bool.and_eq_true_iff.mpr ⟨hacc, ?_⟩
    exact patchCheckFastWith_sound rfl rfl (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toWArr_getD w)
      (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toTblArr_getD (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w)) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhCos_getD (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w))
      (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhSin_getD (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w)) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhInt_den_pos (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w))
      (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhInt_toRat (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w)) rfl h
  · simp [hacc] at h

@[no_expose] def entryFast (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) (a : ℕ) (w : Slot → ℕ) : Bool :=
  (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup b a).any fun k =>
    if k.1 = .patch then (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.patches b a).any (patchCheckFast w) else true

theorem entry_of_fast {b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source} {a : ℕ} {w : Slot → ℕ}
    (h : entryFast b a w = true) : entry b a w = true := by
  unfold entryFast at h
  unfold entry
  cases hk : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup b a with
  | none => simp [hk] at h
  | some kp =>
    simp only [hk, Option.any_some] at h ⊢
    by_cases hp : kp.1 = .patch
    · simp only [hp, ite_true] at h ⊢
      cases hr : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.patches b a with
      | none => simp [hr] at h
      | some rows =>
        simp only [hr, Option.any_some] at h ⊢
        exact patchCheck_of_fast h
    · simp only [hp, ite_false] at h ⊢

end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.PatchPrice
