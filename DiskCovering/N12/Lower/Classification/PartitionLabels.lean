module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic
public import DiskCovering.N12.Lower.Classification.LegalDisk

@[expose] public section

/-! Fixed enumerations of an actual subset of the interior labels and its
complement.  The enumeration is chosen once from the finite set, so the
same subset always gives the same relabeling in deletion and recovery. -/

namespace DiskCovering.N12.Lower.Classification.PartitionLabels

noncomputable section
variable {I : ℕ}

theorem card_le (S : Finset (Fin I)) : S.card ≤ I := by
  simpa using S.card_le_univ

theorem complement_card (S : Finset (Fin I)) : Sᶜ.card = I-S.card := by
  simp only [Finset.card_compl,Fintype.card_fin]

def insideEnum (S : Finset (Fin I)) : Fin S.card ≃ ↥S := S.equivFin.symm

def outsideEnum (S : Finset (Fin I)) : Fin (I-S.card) ≃ ↥(Sᶜ) :=
  (finCongr (complement_card S).symm).trans (Sᶜ).equivFin.symm

def inside (S : Finset (Fin I)) (i : Fin S.card) : Fin I := (insideEnum S i).val
def outside (S : Finset (Fin I)) (i : Fin (I-S.card)) : Fin I := (outsideEnum S i).val

theorem inside_mem (S : Finset (Fin I)) (i : Fin S.card) : inside S i ∈ S :=
  (insideEnum S i).property

theorem outside_not_mem (S : Finset (Fin I)) (i : Fin (I-S.card)) : outside S i ∉ S := by
  simpa only [outside,Finset.mem_compl] using (outsideEnum S i).property

theorem inside_injective (S : Finset (Fin I)) : Function.Injective (inside S) :=
  Subtype.val_injective.comp (insideEnum S).injective

theorem outside_injective (S : Finset (Fin I)) : Function.Injective (outside S) :=
  Subtype.val_injective.comp (outsideEnum S).injective

theorem inside_range (S : Finset (Fin I)) (x : Fin I) :
    (∃ i, inside S i = x) ↔ x ∈ S := by
  constructor
  · rintro ⟨i,rfl⟩
    exact inside_mem S i
  · intro hx
    refine ⟨(insideEnum S).symm ⟨x,hx⟩,?_⟩
    simp only [inside,Equiv.apply_symm_apply]

theorem outside_range (S : Finset (Fin I)) (x : Fin I) :
    (∃ i, outside S i = x) ↔ x ∉ S := by
  constructor
  · rintro ⟨i,rfl⟩
    exact outside_not_mem S i
  · intro hx
    refine ⟨(outsideEnum S).symm ⟨x,by simpa only [Finset.mem_compl] using hx⟩,?_⟩
    simp only [outside,Equiv.apply_symm_apply]

theorem inside_ne_outside (S : Finset (Fin I)) (i : Fin S.card) (j : Fin (I-S.card)) :
    inside S i ≠ outside S j := by
  intro h
  exact outside_not_mem S j (h ▸ inside_mem S i)

def sumEquiv (S : Finset (Fin I)) : Fin S.card ⊕ Fin (I-S.card) ≃ Fin I :=
  Equiv.ofBijective (Sum.elim (inside S) (outside S)) ⟨by
    intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (inside_injective S h)
      | inr j => exact False.elim (inside_ne_outside S i j h)
    | inr i =>
      cases y with
      | inl j => exact False.elim (inside_ne_outside S j i h.symm)
      | inr j => exact congrArg Sum.inr (outside_injective S h), by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨i,hi⟩ := (inside_range S x).2 hx
      exact ⟨Sum.inl i,hi⟩
    · obtain ⟨i,hi⟩ := (outside_range S x).2 hx
      exact ⟨Sum.inr i,hi⟩⟩

/-- The standard first-`card S` / remaining-index split. -/
def indexSplit (S : Finset (Fin I)) : Fin I ≃ Fin S.card ⊕ Fin (I-S.card) where
  toFun := fun x => if h : x.val < S.card then Sum.inl ⟨x.val,h⟩
    else Sum.inr ⟨x.val-S.card,by have hx := x.isLt; omega⟩
  invFun := fun x => match x with
    | Sum.inl i => ⟨i.val,by have hi := i.isLt; have hc := card_le S; omega⟩
    | Sum.inr i => ⟨S.card+i.val,by have hi := i.isLt; have hc := card_le S; omega⟩
  left_inv := by
    intro x
    dsimp only
    split_ifs with h
    · rfl
    · apply Fin.ext
      change S.card+(x.val-S.card) = x.val
      have hx := x.isLt
      omega
  right_inv := by
    intro x
    cases x with
    | inl i =>
        dsimp only
        simp only [dite_eq_left i.isLt]
    | inr i =>
        dsimp only
        have hn : ¬ S.card+i.val < S.card := by omega
        simp only [dite_eq_right hn,Nat.add_sub_cancel_left]

/-- A genuine permutation sending the first block precisely onto `S`. -/
def partitionPerm (S : Finset (Fin I)) : Equiv.Perm (Fin I) :=
  (indexSplit S).trans (sumEquiv S)

theorem partitionPerm_left (S : Finset (Fin I)) (i : Fin S.card)
    (hi : i.val < I) : partitionPerm S ⟨i.val,hi⟩ = inside S i := by
  simp only [partitionPerm,Equiv.trans_apply,indexSplit,Equiv.coe_fn_mk,
    dite_eq_left i.isLt]
  rfl

theorem partitionPerm_right (S : Finset (Fin I)) (i : Fin (I-S.card))
    (hi : S.card+i.val < I) : partitionPerm S ⟨S.card+i.val,hi⟩ = outside S i := by
  have hn : ¬ S.card+i.val < S.card := by omega
  simp only [partitionPerm,Equiv.trans_apply,indexSplit,Equiv.coe_fn_mk,
    dite_eq_right hn,Nat.add_sub_cancel_left]
  rfl

def insideOfCard (S : Finset (Fin I)) {j : ℕ} (h : S.card = j) : Fin j ≃ ↥S :=
  (finCongr h.symm).trans (insideEnum S)

def outsideOfCard (S : Finset (Fin I)) {j : ℕ} (h : S.card = j) :
    Fin (I-j) ≃ ↥(Sᶜ) :=
  (finCongr (congrArg (fun n => I-n) h.symm)).trans (outsideEnum S)

def extendInteriorFn (B I : ℕ) (p : Equiv.Perm (Fin I)) (x : Fin (B+I)) :
    Fin (B+I) :=
  if hx : x.val < B then x else
    ⟨B+(p ⟨x.val-B,by have h := x.isLt; omega⟩).val,
      by have h := (p ⟨x.val-B,by have h := x.isLt; omega⟩).isLt; omega⟩

theorem extendInteriorFn_boundary (B I : ℕ) (p : Equiv.Perm (Fin I))
    (x : Fin (B+I)) (hx : x.val < B) : extendInteriorFn B I p x = x := by
  simp only [extendInteriorFn,dite_eq_left hx]

theorem extendInteriorFn_interior (B I : ℕ) (p : Equiv.Perm (Fin I))
    (x : Fin I) :
    extendInteriorFn B I p ⟨B+x.val,by have h := x.isLt; omega⟩ =
      ⟨B+(p x).val,by have h := (p x).isLt; omega⟩ := by
  have hn : ¬ B+x.val < B := by omega
  simp only [extendInteriorFn,dite_eq_right hn,Nat.add_sub_cancel_left]

theorem extendInteriorFn_left_inv (B I : ℕ) (p : Equiv.Perm (Fin I)) :
    Function.LeftInverse (extendInteriorFn B I p.symm) (extendInteriorFn B I p) := by
  intro x
  by_cases hx : x.val < B
  · rw [extendInteriorFn_boundary B I p x hx,extendInteriorFn_boundary B I p.symm x hx]
  · let y : Fin I := ⟨x.val-B,by have h := x.isLt; omega⟩
    have he : x = (⟨B+y.val,by have h := y.isLt; omega⟩ : Fin (B+I)) := by
      apply Fin.ext
      dsimp [y]
      omega
    rw [he,extendInteriorFn_interior,extendInteriorFn_interior]
    simp only [Equiv.symm_apply_apply]

def extendInteriorPerm (B I : ℕ) (p : Equiv.Perm (Fin I)) : Equiv.Perm (Fin (B+I)) where
  toFun := extendInteriorFn B I p
  invFun := extendInteriorFn B I p.symm
  left_inv := extendInteriorFn_left_inv B I p
  right_inv x := by
    simpa only [Equiv.symm_symm] using extendInteriorFn_left_inv B I p.symm x

theorem extendInteriorPerm_boundary (B I : ℕ) (p : Equiv.Perm (Fin I))
    (x : Fin (B+I)) (hx : x.val < B) : extendInteriorPerm B I p x = x :=
  extendInteriorFn_boundary B I p x hx

theorem extendInteriorPerm_interior (B I : ℕ) (p : Equiv.Perm (Fin I))
    (x : Fin I) :
    extendInteriorPerm B I p ⟨B+x.val,by have h := x.isLt; omega⟩ =
      ⟨B+(p x).val,by have h := (p x).isLt; omega⟩ :=
  extendInteriorFn_interior B I p x

theorem extendInteriorPerm_boundary_lt (B I : ℕ) (p : Equiv.Perm (Fin I))
    (x : Fin (B+I)) : (extendInteriorPerm B I p x).val < B ↔ x.val < B := by
  by_cases hx : x.val < B
  · rw [extendInteriorPerm_boundary B I p x hx]
  · change (extendInteriorFn B I p x).val < B ↔ x.val < B
    simp only [extendInteriorFn,dite_eq_right hx]
    omega

theorem extendInteriorPerm_boundaryPair (B I : ℕ) (p : Equiv.Perm (Fin I))
    (x y : Fin (B+I)) :
    boundaryPair B (extendInteriorPerm B I p x).val (extendInteriorPerm B I p y).val ↔
      boundaryPair B x.val y.val := by
  by_cases hx : x.val < B
  · by_cases hy : y.val < B
    · rw [extendInteriorPerm_boundary B I p x hx,extendInteriorPerm_boundary B I p y hy]
    · have hy' := (extendInteriorPerm_boundary_lt B I p y).not.mpr hy
      simp only [boundaryPair,hy,hy',and_false,false_and]
  · have hx' := (extendInteriorPerm_boundary_lt B I p x).not.mpr hx
    simp only [boundaryPair,hx,hx',false_and]

end
end DiskCovering.N12.Lower.Classification.PartitionLabels
