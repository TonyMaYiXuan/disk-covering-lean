module

public import DiskCovering.N18.Lower.Classification.Kernels
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sort

@[expose] public section

/-!
Computable canonical face tables.

`Finset.toList` is useful in semantic permutation lemmas but must not occur
in an executable census.  Both levels of the table below are obtained by
sorting finite sets.  The order is exactly the explicit Boolean order of
`faceCode`, so the representation remains the original literal face table.
-/

namespace DiskCovering.N18.Lower.Classification.Census

def FaceLE (a b : Face) : Prop := lexLE (fun x y => decide (x≤y)) a b=true

instance : DecidableRel FaceLE := fun a b => by
  unfold FaceLE
  infer_instance

@[simp] theorem faceLE_nil (b : Face) : FaceLE [] b := rfl
@[simp] theorem not_faceLE_cons_nil (a : Nat) (as : Face) : ¬FaceLE (a::as) [] := by
  simp [FaceLE,lexLE]

theorem faceLE_cons (a b : Nat) (as bs : Face) :
    FaceLE (a::as) (b::bs) ↔ a<b ∨ a=b ∧ FaceLE as bs := by
  by_cases hab : a≤b
  · by_cases hba : b≤a
    · have he : a=b := Nat.le_antisymm hab hba
      subst b
      simp [FaceLE,lexLE]
    · have hlt : a<b := by omega
      simp [FaceLE,lexLE,hab,hba,hlt]
  · have hne : a≠b := by omega
    have hnot : ¬a<b := by omega
    simp [FaceLE,lexLE,hab,hne,hnot]

theorem faceLE_refl (a : Face) : FaceLE a a := by
  induction a with
  | nil => rfl
  | cons a as ih => exact (faceLE_cons a a as as).2 (Or.inr ⟨rfl,ih⟩)

theorem faceLE_antisymm {a b : Face} (hab : FaceLE a b) (hba : FaceLE b a) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [FaceLE,lexLE]
  | cons a as ih =>
      cases b with
      | nil => exact (not_faceLE_cons_nil a as hab).elim
      | cons b bs =>
          rw [faceLE_cons] at hab hba
          have he : a=b := by rcases hab with h|⟨h,_⟩ <;> rcases hba with h'|⟨h',_⟩ <;> omega
          subst b
          have ht := ih (by simpa using hab) (by simpa using hba)
          exact congrArg (List.cons a) ht

theorem faceLE_trans {a b c : Face} (hab : FaceLE a b) (hbc : FaceLE b c) : FaceLE a c := by
  induction a generalizing b c with
  | nil => exact faceLE_nil c
  | cons a as ih =>
      cases b with
      | nil => exact (not_faceLE_cons_nil a as hab).elim
      | cons b bs =>
          cases c with
          | nil => exact (not_faceLE_cons_nil b bs hbc).elim
          | cons c cs =>
              rw [faceLE_cons] at hab hbc ⊢
              rcases hab with hab|⟨hab,ht⟩
              · left; rcases hbc with hbc|⟨hbc,_⟩ <;> omega
              · subst b
                rcases hbc with hbc|⟨hbc,hu⟩
                · exact Or.inl hbc
                · exact Or.inr ⟨hbc,ih ht hu⟩

theorem faceLE_total (a b : Face) : FaceLE a b ∨ FaceLE b a := by
  induction a generalizing b with
  | nil => exact Or.inl (faceLE_nil b)
  | cons a as ih =>
      cases b with
      | nil => exact Or.inr (faceLE_nil _)
      | cons b bs =>
          rcases lt_trichotomy a b with hab|hab|hba
          · exact Or.inl ((faceLE_cons _ _ _ _).2 (Or.inl hab))
          · subst b
            rcases ih bs with h|h
            · exact Or.inl ((faceLE_cons _ _ _ _).2 (Or.inr ⟨rfl,h⟩))
            · exact Or.inr ((faceLE_cons _ _ _ _).2 (Or.inr ⟨rfl,h⟩))
          · exact Or.inr ((faceLE_cons _ _ _ _).2 (Or.inl hba))

instance : Std.Antisymm FaceLE := ⟨fun _ _ => faceLE_antisymm⟩
instance : IsTrans Face FaceLE := ⟨fun _ _ _ => faceLE_trans⟩
instance : Std.Total FaceLE := ⟨faceLE_total⟩

def sortFace (f : Face) : Face := f.mergeSort (fun a b => decide (a≤b))

theorem sortFace_sorted (f : Face) : List.Pairwise (·≤·) (sortFace f) := by
  simpa only [sortFace] using List.pairwise_mergeSort' (·≤·) f

theorem sortFace_perm (f : Face) : (sortFace f).Perm f := List.mergeSort_perm _ _

@[simp] theorem sortFace_toFinset (f : Face) : (sortFace f).toFinset=f.toFinset := by
  ext i
  simp only [sortFace,List.mem_toFinset,List.mem_mergeSort]

theorem faceCode_sorted (fs : Faces) : List.Pairwise FaceLE (faceCode fs) := by
  unfold faceCode
  exact List.pairwise_mergeSort (le := lexLE (fun a b => decide (a ≤ b)))
    (fun _ _ _ h₁ h₂ => faceLE_trans h₁ h₂)
    (fun a b => by
      rcases faceLE_total a b with h|h
      · exact Bool.or_eq_true_iff.mpr (Or.inl h)
      · exact Bool.or_eq_true_iff.mpr (Or.inr h)) _

theorem faceCode_perm_sortFaces (fs : Faces) : (faceCode fs).Perm (fs.map sortFace) :=
  List.mergeSort_perm _ _

theorem faceCode_eq_of_perm {fs gs : Faces} (h : fs.Perm gs) : faceCode fs=faceCode gs :=
  List.Perm.eq_of_pairwise' (faceCode_sorted fs) (faceCode_sorted gs)
    ((faceCode_perm_sortFaces fs).trans ((h.map sortFace).trans
      (faceCode_perm_sortFaces gs).symm))

theorem sortFace_of_sorted {f : Face} (hf : List.Pairwise (·≤·) f) : sortFace f=f := by
  exact List.Perm.eq_of_pairwise' (sortFace_sorted f) hf (sortFace_perm f)

theorem sort_set_eq_sortFace (f : Face) (hf : f.Nodup) :
    f.toFinset.sort (·≤·)=sortFace f := by
  apply List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) (sortFace_sorted f)
  apply (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
    ((sortFace_perm f).symm.nodup hf)).2
  intro i
  simp [sortFace]

theorem sortFace_idempotent (f : Face) : sortFace (sortFace f)=sortFace f :=
  sortFace_of_sorted (sortFace_sorted f)

theorem faceCode_rows_sorted {fs : Faces} {f : Face} (hf : f∈faceCode fs) :
    List.Pairwise (·≤·) f := by
  have hm := (faceCode_perm_sortFaces fs).mem_iff.mp hf
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hm
  exact sortFace_sorted g

/-- A computable, fully sorted literal face table. -/
def finiteFaceTable (fs : Finset (Finset Nat)) : Faces :=
  (fs.image (fun f => f.sort (·≤·))).sort FaceLE

theorem finiteFaceTable_sorted (fs : Finset (Finset Nat)) :
    List.Pairwise FaceLE (finiteFaceTable fs) := Finset.pairwise_sort _ _

theorem finiteFaceTable_nodup (fs : Finset (Finset Nat)) :
    (finiteFaceTable fs).Nodup := Finset.sort_nodup _ _

theorem finiteFaceTable_rows_sorted {fs : Finset (Finset Nat)} {f : Face}
    (hf : f∈finiteFaceTable fs) : List.Pairwise (·≤·) f := by
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort FaceLE).mp hf)
  exact Finset.pairwise_sort _ _

theorem finiteFaceTable_rows_nodup {fs : Finset (Finset Nat)} {f : Face}
    (hf : f∈finiteFaceTable fs) : f.Nodup := by
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort FaceLE).mp hf)
  exact Finset.sort_nodup _ _

/-- Semantic compatibility with the former, noncomputable description. -/
theorem finiteFaceTable_eq (fs : Finset (Finset Nat)) :
    finiteFaceTable fs=faceCode (fs.toList.map (fun f => f.sort (·≤·))) := by
  classical
  have hinj : Function.Injective (fun f : Finset Nat => f.sort (·≤·)) := by
    intro a b h
    have hh := congrArg List.toFinset h
    simpa using hh
  have hmap : (fs.toList.map (fun f => f.sort (·≤·))).Nodup :=
    List.Nodup.map hinj fs.nodup_toList
  have hp : (finiteFaceTable fs).Perm (fs.toList.map (fun f => f.sort (·≤·))) := by
    apply (List.perm_ext_iff_of_nodup (finiteFaceTable_nodup fs) hmap).2
    intro f
    simp [finiteFaceTable]
  have hm : (fs.toList.map (fun f => f.sort (·≤·))).map sortFace=
      fs.toList.map (fun f => f.sort (·≤·)) := by
    simp only [List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro f _
    exact sortFace_of_sorted (Finset.pairwise_sort _ _)
  apply List.Perm.eq_of_pairwise' (finiteFaceTable_sorted fs) (faceCode_sorted _)
  exact hp.trans (by simpa only [hm] using (faceCode_perm_sortFaces
    (fs.toList.map (fun f => f.sort (·≤·)))).symm)

end DiskCovering.N18.Lower.Classification.Census
