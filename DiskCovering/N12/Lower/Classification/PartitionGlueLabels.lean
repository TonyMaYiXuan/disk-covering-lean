module

public import DiskCovering.N12.Lower.Classification.PartitionLabels
public import DiskCovering.N12.Lower.Classification.GlueLabels
public import DiskCovering.N12.Lower.Geometry.FiniteComplexEmbedding

@[expose] public section

/-! The two genuine embeddings for the forbidden-edge construction with
an arbitrary subset of the original interior labels.  No enumeration or
face data is part of these maps. -/

namespace DiskCovering.N12.Lower.Classification.PartitionGlueLabels
open DiskCovering.N12.Lower.Classification.PartitionLabels DiskCovering.N12.Lower.Classification.BadGlueLabels
open DiskCovering.N12.Lower.Geometry.FiniteComplexGlue
noncomputable section
variable {B K i : ℕ} (S : Finset (Fin K)) (hS : S.card=i)

def insideAt (x : Fin i) : Fin K := (insideOfCard S hS x).val
def outsideAt (x : Fin (K-i)) : Fin K := (outsideOfCard S hS x).val

theorem insideAt_mem (x : Fin i) : insideAt S hS x ∈ S := (insideOfCard S hS x).property
theorem outsideAt_not_mem (x : Fin (K-i)) : outsideAt S hS x ∉ S := by
  simpa only [outsideAt,Finset.mem_compl] using (outsideOfCard S hS x).property
theorem insideAt_injective : Function.Injective (insideAt S hS) :=
  Subtype.val_injective.comp (insideOfCard S hS).injective
theorem outsideAt_injective : Function.Injective (outsideAt S hS) :=
  Subtype.val_injective.comp (outsideOfCard S hS).injective
theorem insideAt_ne_outsideAt (x : Fin i) (y : Fin (K-i)) :
    insideAt S hS x ≠ outsideAt S hS y := by
  intro he
  exact outsideAt_not_mem S hS y (he ▸ insideAt_mem S hS x)

def leftPoint (hB : 3 ≤ B) (x : Fin (3+i)) : Fin ((B+1)+K) :=
  if h0 : x.val=0 then ⟨0,by omega⟩
  else if h1 : x.val=1 then ⟨B,by omega⟩
  else if h2 : x.val=2 then ⟨B-1,by omega⟩
  else
    ⟨B+1+(insideAt S hS ⟨x.val-3,by have h := x.isLt; omega⟩).val,
      by have h := (insideAt S hS ⟨x.val-3,by have h := x.isLt; omega⟩).isLt; omega⟩

def rightPoint (x : Fin (B+(K-i))) : Fin ((B+1)+K) :=
  if hx : x.val<B then ⟨x.val,by omega⟩
  else
    ⟨B+1+(outsideAt S hS ⟨x.val-B,by have h := x.isLt; omega⟩).val,
      by have h := (outsideAt S hS ⟨x.val-B,by have h := x.isLt; omega⟩).isLt; omega⟩

theorem leftPoint_injective (hB : 3 ≤ B) : Function.Injective (leftPoint S hS hB) := by
  intro x y he
  have hv := congrArg Fin.val he
  by_cases hx0 : x.val=0
  · dsimp only [leftPoint] at hv
    split_ifs at hv <;> dsimp only at hv <;> apply Fin.ext <;> omega
  · by_cases hx1 : x.val=1
    · dsimp only [leftPoint] at hv
      split_ifs at hv <;> dsimp only at hv <;> apply Fin.ext <;> omega
    · by_cases hx2 : x.val=2
      · dsimp only [leftPoint] at hv
        split_ifs at hv <;> dsimp only at hv <;> apply Fin.ext <;> omega
      · by_cases hy0 : y.val=0
        · dsimp only [leftPoint] at hv
          split_ifs at hv; dsimp only at hv; omega
        · by_cases hy1 : y.val=1
          · dsimp only [leftPoint] at hv
            split_ifs at hv; dsimp only at hv; omega
          · by_cases hy2 : y.val=2
            · dsimp only [leftPoint] at hv
              split_ifs at hv; dsimp only at hv; omega
            · simp only [leftPoint,dite_eq_right hx0,dite_eq_right hx1,dite_eq_right hx2,
                dite_eq_right hy0,dite_eq_right hy1,dite_eq_right hy2] at hv
              have hmap : insideAt S hS ⟨x.val-3,by have h := x.isLt; omega⟩=
                  insideAt S hS ⟨y.val-3,by have h := y.isLt; omega⟩ := by
                apply Fin.ext
                omega
              have hi := congrArg Fin.val (insideAt_injective S hS hmap)
              change x.val-3 = y.val-3 at hi
              apply Fin.ext
              omega

theorem rightPoint_injective : Function.Injective (rightPoint (B:=B) S hS) := by
  intro x y he
  have hv := congrArg Fin.val he
  by_cases hx : x.val<B
  · by_cases hy : y.val<B
    · apply Fin.ext
      simpa only [rightPoint,dite_eq_left hx,dite_eq_left hy] using hv
    · simp only [rightPoint,dite_eq_left hx,dite_eq_right hy] at hv
      omega
  · by_cases hy : y.val<B
    · simp only [rightPoint,dite_eq_right hx,dite_eq_left hy] at hv
      omega
    · simp only [rightPoint,dite_eq_right hx,dite_eq_right hy] at hv
      have hmap : outsideAt S hS ⟨x.val-B,by have h := x.isLt; omega⟩=
          outsideAt S hS ⟨y.val-B,by have h := y.isLt; omega⟩ := by
        apply Fin.ext
        omega
      have hi := congrArg Fin.val (outsideAt_injective S hS hmap)
      change x.val-B = y.val-B at hi
      apply Fin.ext
      omega

def left (hB : 3 ≤ B) : Fin (3+i) ↪ Fin ((B+1)+K) :=
  ⟨leftPoint S hS hB,leftPoint_injective S hS hB⟩

def right : Fin (B+(K-i)) ↪ Fin ((B+1)+K) :=
  ⟨rightPoint S hS,rightPoint_injective S hS⟩

theorem left_zero (hB : 3 ≤ B) :
    (left S hS hB ⟨0,by omega⟩).val=0 := by simp [left,leftPoint]
theorem left_one (hB : 3 ≤ B) :
    (left S hS hB ⟨1,by omega⟩).val=B := by simp [left,leftPoint]
theorem left_two (hB : 3 ≤ B) :
    (left S hS hB ⟨2,by omega⟩).val=B-1 := by simp [left,leftPoint]
theorem left_interior (hB : 3 ≤ B) (x : Fin i) :
    (left S hS hB ⟨3+x.val,by have h := x.isLt; omega⟩).val=
      B+1+(insideAt S hS x).val := by
  have h0 : 3+x.val ≠ 0 := by omega
  have h1 : 3+x.val ≠ 1 := by omega
  have h2 : 3+x.val ≠ 2 := by omega
  change (leftPoint S hS hB ⟨3+x.val,by have h := x.isLt; omega⟩).val = _
  simp only [leftPoint,dite_eq_right h0,dite_eq_right h1,dite_eq_right h2,Nat.add_sub_cancel_left]

theorem right_boundary (x : Fin (B+(K-i))) (hx : x.val<B) :
    (right S hS x).val=x.val := by
  change (rightPoint S hS x).val = x.val
  simp only [rightPoint,dite_eq_left hx]

theorem right_interior (x : Fin (K-i)) :
    (right (B:=B) S hS ⟨B+x.val,by have h := x.isLt; omega⟩).val=
      B+1+(outsideAt S hS x).val := by
  have hn : ¬ B+x.val < B := by omega
  change (rightPoint S hS ⟨B+x.val,by have h := x.isLt; omega⟩).val = _
  simp only [rightPoint,dite_eq_right hn,Nat.add_sub_cancel_left]

/-- Intersection of the two images, including its exact source indices. -/
theorem common_image (hB : 3 ≤ B) (x : Fin (3+i)) (y : Fin (B+(K-i))) :
    left S hS hB x=right S hS y ↔
      (x.val=0 ∧ y.val=0) ∨ (x.val=2 ∧ y.val=B-1) := by
  constructor
  · intro he
    have hv := congrArg Fin.val he
    change (leftPoint S hS hB x).val = (rightPoint S hS y).val at hv
    by_cases hx0 : x.val=0
    · dsimp only [leftPoint,rightPoint] at hv
      split_ifs at hv <;> dsimp only at hv <;> omega
    · by_cases hx1 : x.val=1
      · dsimp only [leftPoint,rightPoint] at hv
        split_ifs at hv <;> dsimp only at hv <;> omega
      · by_cases hx2 : x.val=2
        · dsimp only [leftPoint,rightPoint] at hv
          split_ifs at hv <;> dsimp only at hv <;> omega
        · by_cases hy : y.val<B
          · simp only [leftPoint,rightPoint,dite_eq_right hx0,dite_eq_right hx1,
              dite_eq_right hx2,dite_eq_left hy] at hv
            omega
          · simp only [leftPoint,rightPoint,dite_eq_right hx0,dite_eq_right hx1,
              dite_eq_right hx2,dite_eq_right hy] at hv
            have hbad := insideAt_ne_outsideAt S hS
              ⟨x.val-3,by have h := x.isLt; omega⟩
              ⟨y.val-B,by have h := y.isLt; omega⟩
            exact False.elim (hbad (Fin.ext (by omega)))
  · rintro (⟨hx,hy⟩ | ⟨hx,hy⟩)
    · apply Fin.ext
      change (leftPoint S hS hB x).val = (rightPoint S hS y).val
      have hb : y.val<B := by omega
      dsimp only [leftPoint,rightPoint]
      rw [dite_eq_left hx,dite_eq_left hb]
      exact hy.symm
    · apply Fin.ext
      change (leftPoint S hS hB x).val = (rightPoint S hS y).val
      have hb : y.val<B := by omega
      have h0 : x.val ≠ 0 := by omega
      have h1 : x.val ≠ 1 := by omega
      dsimp only [leftPoint,rightPoint]
      rw [dite_eq_right h0,dite_eq_right h1,dite_eq_left hx,dite_eq_left hb]
      exact hy.symm

theorem left_range_interior (hB : 3 ≤ B) (v : Fin K) :
    (∃ x, left S hS hB x=⟨B+1+v.val,by have h := v.isLt; omega⟩) ↔ v ∈ S := by
  constructor
  · rintro ⟨x,hx⟩
    have he := congrArg Fin.val hx
    change (leftPoint S hS hB x).val = B+1+v.val at he
    by_cases h0 : x.val=0
    · simp only [leftPoint,dite_eq_left h0] at he
      omega
    · by_cases h1 : x.val=1
      · simp only [leftPoint,dite_eq_right h0,dite_eq_left h1] at he
        omega
      · by_cases h2 : x.val=2
        · simp only [leftPoint,dite_eq_right h0,dite_eq_right h1,dite_eq_left h2] at he
          omega
        · simp only [leftPoint,dite_eq_right h0,dite_eq_right h1,dite_eq_right h2] at he
          have hi := insideAt_mem S hS ⟨x.val-3,by have h := x.isLt; omega⟩
          have hv : insideAt S hS ⟨x.val-3,by have h := x.isLt; omega⟩=v :=
            Fin.ext (by omega)
          exact hv ▸ hi
  · intro hv
    let t : Fin i := (insideOfCard S hS).symm ⟨v,hv⟩
    refine ⟨⟨3+t.val,by have h := t.isLt; omega⟩,?_⟩
    apply Fin.ext
    rw [left_interior]
    have ht : insideAt S hS t=v := by simp only [insideAt,t,Equiv.apply_symm_apply]
    rw [ht]

theorem right_range_interior (v : Fin K) :
    (∃ x, right (B:=B) S hS x=⟨B+1+v.val,by have h := v.isLt; omega⟩) ↔ v ∉ S := by
  constructor
  · rintro ⟨x,hx⟩
    have he := congrArg Fin.val hx
    change (rightPoint (B:=B) S hS x).val = B+1+v.val at he
    by_cases hB : x.val<B
    · simp only [rightPoint,dite_eq_left hB] at he
      omega
    · simp only [rightPoint,dite_eq_right hB] at he
      have hi := outsideAt_not_mem S hS ⟨x.val-B,by have h := x.isLt; omega⟩
      have hv : outsideAt S hS ⟨x.val-B,by have h := x.isLt; omega⟩=v :=
        Fin.ext (by omega)
      exact hv ▸ hi
  · intro hv
    let t : Fin (K-i) := (outsideOfCard S hS).symm ⟨v,by simpa only [Finset.mem_compl] using hv⟩
    refine ⟨⟨B+t.val,by have h := t.isLt; omega⟩,?_⟩
    apply Fin.ext
    rw [right_interior]
    have ht : outsideAt S hS t=v := by simp only [outsideAt,t,Equiv.apply_symm_apply]
    rw [ht]

theorem labels_cover (hB : 3 ≤ B) (v : Fin ((B+1)+K)) :
    (∃ x, left S hS hB x=v) ∨ (∃ y, right S hS y=v) := by
  by_cases hb : v.val<B
  · refine Or.inr ⟨⟨v.val,by omega⟩,?_⟩
    exact Fin.ext (right_boundary S hS _ hb)
  · by_cases he : v.val=B
    · refine Or.inl ⟨⟨1,by omega⟩,?_⟩
      apply Fin.ext
      exact (left_one S hS hB).trans he.symm
    · let w : Fin K := ⟨v.val-(B+1),by have h := v.isLt; omega⟩
      have hw : (⟨B+1+w.val,by have h := w.isLt; omega⟩ : Fin ((B+1)+K))=v := by
        apply Fin.ext
        dsimp [w]
        omega
      by_cases hm : w ∈ S
      · obtain ⟨x,hx⟩ := (left_range_interior S hS hB w).2 hm
        exact Or.inl ⟨x,hx.trans hw⟩
      · obtain ⟨x,hx⟩ := (right_range_interior (B:=B) S hS w).2 hm
        exact Or.inr ⟨x,hx.trans hw⟩

private theorem large_not_boundary {u v : ℕ} (hv : B+1 ≤ v) :
    ¬ (boundaryPair (B+1) u v ∨ oldRootEdge B u v) := by
  rintro (h | h)
  · exact (not_lt_of_ge hv) h.2.1
  · rcases h with ⟨_,h⟩ | ⟨h,_⟩ <;> omega

private theorem large_not_boundary_left {u v : ℕ} (hu : B+1 ≤ u) :
    ¬ (boundaryPair (B+1) u v ∨ oldRootEdge B u v) := by
  rintro (h | h)
  · exact (not_lt_of_ge hu) h.1
  · rcases h with ⟨h,_⟩ | ⟨_,h⟩ <;> omega

private theorem left_boundary_value (hB : 3 ≤ B) (x : Fin (3+i)) (hx : x.val < 3) :
    (leftPoint S hS hB x).val = leftNat B x.val := by
  unfold leftPoint leftNat
  split_ifs <;> first | rfl | omega

private theorem left_interior_value (hB : 3 ≤ B) (x : Fin (3+i)) (hx : 3 ≤ x.val) :
    B+1 ≤ (leftPoint S hS hB x).val := by
  have h0 : x.val ≠ 0 := by omega
  have h1 : x.val ≠ 1 := by omega
  have h2 : x.val ≠ 2 := by omega
  unfold leftPoint
  rw [dite_eq_right h0,dite_eq_right h1,dite_eq_right h2]
  change B+1 ≤ B+1+_
  omega

private theorem right_boundary_value (x : Fin (B+(K-i))) (hx : x.val < B) :
    (rightPoint S hS x).val = x.val := by
  unfold rightPoint
  rw [dite_eq_left hx]

private theorem right_interior_value (x : Fin (B+(K-i))) (hx : B ≤ x.val) :
    B+1 ≤ (rightPoint S hS x).val := by
  unfold rightPoint
  rw [dite_eq_right (show ¬x.val < B by omega)]
  change B+1 ≤ B+1+_
  omega

theorem left_boundary_pair (hB : 3 ≤ B) (x y : Fin (3+i)) :
    boundaryPair 3 x.val y.val ↔
      boundaryPair (B+1) (left S hS hB x).val (left S hS hB y).val ∨
        oldRootEdge B (left S hS hB x).val (left S hS hB y).val := by
  change boundaryPair 3 x.val y.val ↔
    boundaryPair (B+1) (leftPoint S hS hB x).val (leftPoint S hS hB y).val ∨
      oldRootEdge B (leftPoint S hS hB x).val (leftPoint S hS hB y).val
  by_cases hx : x.val < 3
  · by_cases hy : y.val < 3
    · rw [left_boundary_value S hS hB x hx,left_boundary_value S hS hB y hy]
      exact DiskCovering.N12.Lower.Classification.BadGlueLabels.left_boundary_pair hB x y
    · exact iff_of_false (fun h => hy h.2.1)
        (large_not_boundary (left_interior_value S hS hB y (by omega)))
  · exact iff_of_false (fun h => hx h.1)
      (large_not_boundary_left (left_interior_value S hS hB x (by omega)))

theorem right_boundary_pair (hB : 3 ≤ B) (x y : Fin (B+(K-i))) :
    boundaryPair B x.val y.val ↔
      boundaryPair (B+1) (right S hS x).val (right S hS y).val ∨
        oldRootEdge B (right S hS x).val (right S hS y).val := by
  change boundaryPair B x.val y.val ↔
    boundaryPair (B+1) (rightPoint S hS x).val (rightPoint S hS y).val ∨
      oldRootEdge B (rightPoint S hS x).val (rightPoint S hS y).val
  by_cases hx : x.val < B
  · by_cases hy : y.val < B
    · rw [right_boundary_value S hS x hx,right_boundary_value S hS y hy]
      simpa only [DiskCovering.N12.Lower.Classification.BadGlueLabels.right_boundary hx,DiskCovering.N12.Lower.Classification.BadGlueLabels.right_boundary hy] using
        (DiskCovering.N12.Lower.Classification.BadGlueLabels.right_boundary_pair (i:=0) hB x y)
    · exact iff_of_false (fun h => hy h.2.1)
        (large_not_boundary (right_interior_value S hS y (by omega)))
  · exact iff_of_false (fun h => hx h.1)
      (large_not_boundary_left (right_interior_value S hS x (by omega)))

def leftBoundary (hB : 3 ≤ B) : Fin ((B+1)+K) → Fin ((B+1)+K) → Prop :=
  mappedBoundary (left S hS hB) (fun x y => boundaryPair 3 x.val y.val)

def rightBoundary : Fin ((B+1)+K) → Fin ((B+1)+K) → Prop :=
  mappedBoundary (right S hS) (fun x y => boundaryPair B x.val y.val)

theorem source_boundary_forward (hB : 3 ≤ B) (u v : Fin ((B+1)+K))
    (h : leftBoundary S hS hB u v ∨ rightBoundary S hS u v) :
    boundaryPair (B+1) u.val v.val ∨ oldRootEdge B u.val v.val := by
  rcases h with ⟨a,b,rfl,rfl,hab⟩ | ⟨a,b,rfl,rfl,hab⟩
  · exact (left_boundary_pair S hS hB a b).1 hab
  · exact (right_boundary_pair S hS hB a b).1 hab

theorem target_boundary_source (hB : 3 ≤ B) (u v : Fin ((B+1)+K))
    (hb : boundaryPair (B+1) u.val v.val) :
    leftBoundary S hS hB u v ∨ rightBoundary S hS u v := by
  have hb' := (boundaryPair_linear (by omega : 3 ≤ B+1)).1 hb
  have hleft (x y : Fin (3+i)) (hx : left S hS hB x=u)
      (hy : left S hS hB y=v) (hxy : boundaryPair 3 x.val y.val) :
      leftBoundary S hS hB u v := ⟨x,y,hx,hy,hxy⟩
  by_cases hu : u.val=B
  · have hv : v.val=0 ∨ v.val=B-1 := by omega
    left
    rcases hv with hv | hv
    · apply hleft ⟨1,by omega⟩ ⟨0,by omega⟩
      · exact Fin.ext ((left_one S hS hB).trans hu.symm)
      · exact Fin.ext ((left_zero S hS hB).trans hv.symm)
      · norm_num [boundaryPair]
    · apply hleft ⟨1,by omega⟩ ⟨2,by omega⟩
      · exact Fin.ext ((left_one S hS hB).trans hu.symm)
      · exact Fin.ext ((left_two S hS hB).trans hv.symm)
      · norm_num [boundaryPair]
  · by_cases hv : v.val=B
    · have hu' : u.val=0 ∨ u.val=B-1 := by omega
      left
      rcases hu' with hu' | hu'
      · apply hleft ⟨0,by omega⟩ ⟨1,by omega⟩
        · exact Fin.ext ((left_zero S hS hB).trans hu'.symm)
        · exact Fin.ext ((left_one S hS hB).trans hv.symm)
        · norm_num [boundaryPair]
      · apply hleft ⟨2,by omega⟩ ⟨1,by omega⟩
        · exact Fin.ext ((left_two S hS hB).trans hu'.symm)
        · exact Fin.ext ((left_one S hS hB).trans hv.symm)
        · norm_num [boundaryPair]
    · have huB : u.val<B := by omega
      have hvB : v.val<B := by omega
      let a : Fin (B+(K-i)) := ⟨u.val,by omega⟩
      let b : Fin (B+(K-i)) := ⟨v.val,by omega⟩
      have ha : right S hS a=u := Fin.ext (right_boundary S hS a huB)
      have hb'' : right S hS b=v := Fin.ext (right_boundary S hS b hvB)
      right
      refine ⟨a,b,ha,hb'',(right_boundary_pair S hS hB a b).2 (Or.inl ?_)⟩
      simpa only [ha,hb''] using hb

theorem boundary_union (hB : 3 ≤ B) (u v : Fin ((B+1)+K)) :
    ((mappedBoundary (left S hS hB) (fun x y => boundaryPair 3 x.val y.val) u v ∨
      mappedBoundary (right S hS) (fun x y => boundaryPair B x.val y.val) u v) ∧
      ¬ oldRootEdge B u.val v.val) ↔ boundaryPair (B+1) u.val v.val := by
  constructor
  · rintro ⟨hb,hn⟩
    exact (source_boundary_forward S hS hB u v hb).resolve_right hn
  · intro hb
    exact ⟨target_boundary_source S hS hB u v hb,
      fun he => oldRootEdge_not_boundary hB he hb⟩

end
end DiskCovering.N12.Lower.Classification.PartitionGlueLabels
