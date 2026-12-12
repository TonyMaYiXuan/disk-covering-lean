module

public import DiskCovering.N12.Lower.Classification.InteriorIncidence

@[expose] public section

/-! The newly exposed vertex receives label `B`; old boundary labels are
fixed.  A single involution exchanges its old interior label with `B`.
The exact new boundary relation is proved, including the closing edge. -/

namespace DiskCovering.N12.Lower.Classification

private theorem boundaryPair_linear {B : ℕ} (hB : 1 ≤ B) (u v : ℕ) :
    boundaryPair B u v ↔ u < B ∧ v < B ∧
      (u+1 = v ∨ v+1 = u ∨ (u = 0 ∧ v = B-1) ∨ (v = 0 ∧ u = B-1)) := by
  by_cases hu : u < B
  · by_cases hv : v < B
    · have hum : (u+1)%B = if u+1 = B then 0 else u+1 := by
        by_cases he : u+1 = B
        · simp [he]
        · rw [ite_eq_right he,Nat.mod_eq_of_lt (by omega)]
      have hvm : (v+1)%B = if v+1 = B then 0 else v+1 := by
        by_cases he : v+1 = B
        · simp [he]
        · rw [ite_eq_right he,Nat.mod_eq_of_lt (by omega)]
      simp only [boundaryPair,hu,hv,true_and,hum,hvm]
      split_ifs <;> omega
    · simp only [boundaryPair,hv,false_and,and_false]
  · simp only [boundaryPair,hu,false_and]

theorem boundaryPair_insert_last {B : ℕ} (hB : 3 ≤ B) (u v : ℕ) :
    boundaryPair (B+1) u v ↔
      (boundaryPair B u v ∧
        ¬ ((u = 0 ∧ v = B-1) ∨ (u = B-1 ∧ v = 0))) ∨
      (u = B ∧ (v = 0 ∨ v = B-1)) ∨
      ((u = 0 ∨ u = B-1) ∧ v = B) := by
  rw [boundaryPair_linear (by omega),boundaryPair_linear (by omega)]
  omega

open scoped Classical

noncomputable section

namespace InteriorRoot

variable {B I : ℕ} {fs : List DiskCovering.N12.Lower.Energy.Metric.Face} {h : LegalDisk B I fs}
  (r : InteriorRoot h)

def promotedSlot : Fin (B+I) := ⟨B,by have hi := r.interior_pos; omega⟩

def promoteMap (x : Fin (B+I)) : Fin (B+I) :=
  if x = r.promotedSlot then r.vertex else if x = r.vertex then r.promotedSlot else x

theorem promoteMap_involutive : Function.Involutive r.promoteMap := by
  intro x
  by_cases hsv : r.promotedSlot = r.vertex
  · by_cases hx : x = r.vertex
    · simp [promoteMap,hsv,hx]
    · simp [promoteMap,hsv,hx]
  · have hvs : r.vertex ≠ r.promotedSlot := fun hv => hsv hv.symm
    by_cases hs : x = r.promotedSlot
    · subst x
      simp [promoteMap,hvs]
    · by_cases hv : x = r.vertex
      · subst x
        simp [promoteMap,hvs]
      · simp [promoteMap,hs,hv]

def promoteEquiv : Equiv.Perm (Fin (B+I)) where
  toFun := r.promoteMap
  invFun := r.promoteMap
  left_inv := r.promoteMap_involutive
  right_inv := r.promoteMap_involutive

def newLabels : Fin ((B+1)+(I-1)) ≃ Fin (B+I) :=
  (finCongr r.new_vertex_count).trans r.promoteEquiv

theorem newLabels_apply (x : Fin ((B+1)+(I-1))) :
    r.newLabels x = r.promoteMap ⟨x.val,by rw [← r.new_vertex_count]; exact x.is_lt⟩ := rfl

theorem promoteMap_fixed_below (x : Fin (B+I)) (hx : x.val < B) :
    r.promoteMap x = x := by
  have hs : x ≠ r.promotedSlot := by
    intro heq
    have hv := congrArg Fin.val heq
    change x.val = B at hv
    omega
  have hv : x ≠ r.vertex := by
    intro heq
    have hv := congrArg Fin.val heq
    have hi := r.interior
    omega
  simp only [promoteMap,ite_eq_right hs,ite_eq_right hv]

theorem promoteMap_below_iff (x : Fin (B+I)) :
    (r.promoteMap x).val < B ↔ x.val < B := by
  constructor
  · intro hx
    have heq := r.promoteMap_fixed_below (r.promoteMap x) hx
    rw [r.promoteMap_involutive x] at heq
    exact lt_of_eq_of_lt (congrArg Fin.val heq) hx
  · intro hx
    rw [r.promoteMap_fixed_below x hx]
    exact hx

theorem newLabels_below_iff (x : Fin ((B+1)+(I-1))) :
    (r.newLabels x).val < B ↔ x.val < B := by
  rw [r.newLabels_apply]
  exact r.promoteMap_below_iff _

theorem newLabels_val_of_below (x : Fin ((B+1)+(I-1))) (hx : x.val < B) :
    (r.newLabels x).val = x.val := by
  rw [r.newLabels_apply,r.promoteMap_fixed_below _ hx]

def newPromotedSlot (_r : InteriorRoot h) : Fin ((B+1)+(I-1)) := ⟨B,by omega⟩
def newLeft (_r : InteriorRoot h) : Fin ((B+1)+(I-1)) := ⟨0,by omega⟩
def newRight (_r : InteriorRoot h) : Fin ((B+1)+(I-1)) :=
  ⟨B-1,by have hB := h.boundary_ge_three; omega⟩

theorem newLabels_promoted : r.newLabels r.newPromotedSlot = r.vertex := by
  rw [r.newLabels_apply]
  have heq : (⟨r.newPromotedSlot.val,by
      rw [← r.new_vertex_count]; exact r.newPromotedSlot.is_lt⟩ : Fin (B+I)) =
      r.promotedSlot := Fin.ext rfl
  rw [heq]
  simp [promoteMap]

theorem newLabels_left : r.newLabels r.newLeft = h.rootLeft := by
  apply Fin.ext
  rw [r.newLabels_val_of_below _ (by
    have hB := h.boundary_ge_three
    change 0 < B
    omega)]
  rfl

theorem newLabels_right : r.newLabels r.newRight = h.rootRight := by
  apply Fin.ext
  rw [r.newLabels_val_of_below _ (by
    have hB := h.boundary_ge_three
    change B-1 < B
    omega)]
  rfl

theorem newLabels_eq_vertex (x : Fin ((B+1)+(I-1))) :
    r.newLabels x = r.vertex ↔ x.val = B := by
  constructor
  · intro hx
    exact congrArg Fin.val (r.newLabels.injective (hx.trans r.newLabels_promoted.symm))
  · intro hx
    have heq : x = r.newPromotedSlot := Fin.ext hx
    rw [heq,r.newLabels_promoted]

theorem newLabels_eq_left (x : Fin ((B+1)+(I-1))) :
    r.newLabels x = h.rootLeft ↔ x.val = 0 := by
  constructor
  · intro hx
    exact congrArg Fin.val (r.newLabels.injective (hx.trans r.newLabels_left.symm))
  · intro hx
    have heq : x = r.newLeft := Fin.ext hx
    rw [heq,r.newLabels_left]

theorem newLabels_eq_right (x : Fin ((B+1)+(I-1))) :
    r.newLabels x = h.rootRight ↔ x.val = B-1 := by
  constructor
  · intro hx
    exact congrArg Fin.val (r.newLabels.injective (hx.trans r.newLabels_right.symm))
  · intro hx
    have heq : x = r.newRight := Fin.ext hx
    rw [heq,r.newLabels_right]

theorem newLabels_old_boundary (u v : Fin ((B+1)+(I-1))) :
    boundaryPair B (r.newLabels u).val (r.newLabels v).val ↔
      boundaryPair B u.val v.val := by
  by_cases hu : u.val < B
  · by_cases hv : v.val < B
    · rw [r.newLabels_val_of_below u hu,r.newLabels_val_of_below v hv]
    · have hv' : ¬ (r.newLabels v).val < B :=
        fun ht => hv ((r.newLabels_below_iff v).1 ht)
      simp only [boundaryPair,hv,hv',false_and,and_false]
  · have hu' : ¬ (r.newLabels u).val < B :=
      fun ht => hu ((r.newLabels_below_iff u).1 ht)
    simp only [boundaryPair,hu,hu',false_and]

/-- Exact equality between the geometric deletion boundary and the
standard cyclic labels for `(B+1,I-1)`. -/
theorem newLabels_boundary (u v : Fin ((B+1)+(I-1))) :
    r.newBoundaryPair (r.newLabels u) (r.newLabels v) ↔
      boundaryPair (B+1) u.val v.val := by
  simp only [newBoundaryPair,RootPair,RootSpoke,r.newLabels_old_boundary,
    r.newLabels_eq_left,r.newLabels_eq_right,r.newLabels_eq_vertex]
  exact (boundaryPair_insert_last h.boundary_ge_three u.val v.val).symm

end InteriorRoot


end
end DiskCovering.N12.Lower.Classification
