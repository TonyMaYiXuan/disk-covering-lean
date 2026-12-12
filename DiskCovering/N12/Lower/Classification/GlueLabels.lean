module

public import DiskCovering.N12.Lower.Classification.LegalDisk

@[expose] public section

/-! Standard labels for gluing a `(3,i)` disk and a `(B,j)` disk along
their common edge.  The new boundary is `0,...,B`; the former root edge
`{0,B-1}` is an interior edge. -/

namespace DiskCovering.N12.Lower.Classification.BadGlueLabels

def leftNat (B x : ℕ) : ℕ :=
  if x = 0 then 0 else if x = 1 then B else if x = 2 then B-1 else B+x-2

def rightNat (B i x : ℕ) : ℕ := if x < B then x else x+i+1

theorem leftNat_lt {B i j x : ℕ} (hB : 3 ≤ B) (hx : x < 3+i) :
    leftNat B x < (B+1)+(i+j) := by
  unfold leftNat
  split_ifs <;> (try simp_all) <;> omega

theorem rightNat_lt {B i j x : ℕ} (hx : x < B+j) :
    rightNat B i x < (B+1)+(i+j) := by
  unfold rightNat
  split_ifs <;> (try simp_all) <;> omega

def leftLabel (B i j : ℕ) (hB : 3 ≤ B) (x : Fin (3+i)) :
    Fin ((B+1)+(i+j)) := ⟨leftNat B x.val,leftNat_lt hB x.isLt⟩

def rightLabel (B i j : ℕ) (x : Fin (B+j)) :
    Fin ((B+1)+(i+j)) := ⟨rightNat B i x.val,rightNat_lt x.isLt⟩

theorem leftNat_injective {B : ℕ} (hB : 3 ≤ B) : Function.Injective (leftNat B) := by
  intro x y he
  unfold leftNat at he
  split_ifs at he <;> omega

theorem rightNat_injective (B i : ℕ) : Function.Injective (rightNat B i) := by
  intro x y he
  unfold rightNat at he
  split_ifs at he <;> omega

theorem leftLabel_injective (B i j : ℕ) (hB : 3 ≤ B) :
    Function.Injective (leftLabel B i j hB) := by
  intro x y he
  exact Fin.ext (leftNat_injective hB (congrArg Fin.val he))

theorem rightLabel_injective (B i j : ℕ) :
    Function.Injective (rightLabel B i j) := by
  intro x y he
  exact Fin.ext (rightNat_injective B i (congrArg Fin.val he))

theorem left_zero (B : ℕ) : leftNat B 0 = 0 := by simp [leftNat]
theorem left_one (B : ℕ) : leftNat B 1 = B := by simp [leftNat]
theorem left_two (B : ℕ) : leftNat B 2 = B-1 := by simp [leftNat]
theorem left_interior (B t : ℕ) : leftNat B (3+t) = B+1+t := by
  simp only [leftNat,show 3+t ≠ 0 by omega,show 3+t ≠ 1 by omega,
    show 3+t ≠ 2 by omega,ite_false]
  omega
theorem right_boundary {B i x : ℕ} (hx : x < B) : rightNat B i x = x := by
  simp [rightNat,hx]
theorem right_interior (B i t : ℕ) : rightNat B i (B+t) = B+1+i+t := by
  simp only [rightNat,show ¬ B+t < B by omega,ite_false]
  omega

/-- The two site images meet in precisely the two endpoints of the glued edge. -/
theorem common_image {B i j x y : ℕ} (hB : 3 ≤ B)
    (hx : x < 3+i) (_hy : y < B+j) :
    leftNat B x = rightNat B i y ↔
      (x = 0 ∧ y = 0) ∨ (x = 2 ∧ y = B-1) := by
  unfold leftNat rightNat
  split_ifs <;> (simp_all) <;> omega

theorem label_common_image (B i j : ℕ) (hB : 3 ≤ B)
    (x : Fin (3+i)) (y : Fin (B+j)) :
    leftLabel B i j hB x = rightLabel B i j y ↔
      (x.val = 0 ∧ y.val = 0) ∨ (x.val = 2 ∧ y.val = B-1) := by
  rw [Fin.ext_iff]
  exact common_image hB x.isLt y.isLt

theorem labels_cover (B i j : ℕ) (hB : 3 ≤ B)
    (v : Fin ((B+1)+(i+j))) :
    (∃ x, leftLabel B i j hB x = v) ∨ (∃ y, rightLabel B i j y = v) := by
  by_cases hvB : v.val < B
  · refine Or.inr ⟨⟨v.val,by omega⟩,?_⟩
    apply Fin.ext
    exact right_boundary hvB
  · by_cases he : v.val = B
    · refine Or.inl ⟨⟨1,by omega⟩,?_⟩
      apply Fin.ext
      simpa only [leftLabel,left_one] using he.symm
    · by_cases hleft : v.val < B+1+i
      · let x : Fin (3+i) := ⟨v.val-B+2,by omega⟩
        refine Or.inl ⟨x,?_⟩
        apply Fin.ext
        change leftNat B (v.val-B+2) = v.val
        unfold leftNat
        split_ifs <;> (simp_all) <;> omega
      · let y : Fin (B+j) := ⟨v.val-i-1,by have h := v.isLt; omega⟩
        refine Or.inr ⟨y,?_⟩
        apply Fin.ext
        change rightNat B i (v.val-i-1) = v.val
        unfold rightNat
        split_ifs <;> (simp_all) <;> omega

theorem boundaryPair_linear {B u v : ℕ} (hB : 3 ≤ B) :
    boundaryPair B u v ↔ u < B ∧ v < B ∧
      (u+1=v ∨ v+1=u ∨ (u=0 ∧ v=B-1) ∨ (v=0 ∧ u=B-1)) := by
  have hm (x : ℕ) (hx : x < B) :
      (x+1)%B = if x+1 < B then x+1 else 0 := by
    by_cases h : x+1 < B
    · simp [h,Nat.mod_eq_of_lt h]
    · have he : x+1 = B := by omega
      simp [he]
  by_cases hu : u < B
  · by_cases hv : v < B
    · simp only [boundaryPair,hu,hv,true_and,hm u hu,hm v hv]
      split_ifs <;> (try simp_all) <;> omega
    · simp [boundaryPair,hv]
  · simp [boundaryPair,hu]

def oldRootEdge (B u v : ℕ) : Prop :=
  (u=0 ∧ v=B-1) ∨ (v=0 ∧ u=B-1)

theorem left_boundary_pair {B i : ℕ} (hB : 3 ≤ B)
    (u v : Fin (3+i)) :
    boundaryPair 3 u.val v.val ↔
      boundaryPair (B+1) (leftNat B u.val) (leftNat B v.val) ∨
        oldRootEdge B (leftNat B u.val) (leftNat B v.val) := by
  have aux (u v : ℕ) : boundaryPair 3 u v ↔
      boundaryPair (B+1) (leftNat B u) (leftNat B v) ∨
        oldRootEdge B (leftNat B u) (leftNat B v) := by
    rw [boundaryPair_linear (by decide),boundaryPair_linear (by omega)]
    unfold leftNat oldRootEdge
    split_ifs <;> (simp_all) <;> omega
  exact aux u.val v.val

theorem right_boundary_pair {B i j : ℕ} (hB : 3 ≤ B)
    (u v : Fin (B+j)) :
    boundaryPair B u.val v.val ↔
      boundaryPair (B+1) (rightNat B i u.val) (rightNat B i v.val) ∨
        oldRootEdge B (rightNat B i u.val) (rightNat B i v.val) := by
  have aux (u v : ℕ) : boundaryPair B u v ↔
      boundaryPair (B+1) (rightNat B i u) (rightNat B i v) ∨
        oldRootEdge B (rightNat B i u) (rightNat B i v) := by
    rw [boundaryPair_linear hB,boundaryPair_linear (by omega)]
    unfold rightNat oldRootEdge
    split_ifs <;> (simp_all) <;> omega
  exact aux u.val v.val

theorem oldRootEdge_not_boundary {B u v : ℕ} (hB : 3 ≤ B)
    (h : oldRootEdge B u v) : ¬ boundaryPair (B+1) u v := by
  rw [boundaryPair_linear (by omega)]
  unfold oldRootEdge at h
  omega

end DiskCovering.N12.Lower.Classification.BadGlueLabels
