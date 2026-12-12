module

public import DiskCovering.Geometry.FiniteComplex.FiniteWalkRows
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-! Cyclic finite walks and indexed row concatenation. -/

namespace DiskCovering.N18.Lower.Geometry.FiniteWalkRows
open DiskCovering.Geometry.FiniteComplex.FiniteWalkRows (Walk appendRows)

open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

variable {α β : Type*} {source target : α → β}

theorem Walk.head {a b : β} {s : α} {xs : List α}
    (h : Walk source target a (s::xs) b) : source s=a := by
  cases h
  rfl

theorem Walk.nil_eq {a b : β} (h : Walk source target a [] b) : a=b := by
  cases h
  rfl

theorem Walk.tail {a b : β} {s : α} {xs : List α}
    (h : Walk source target a (s::xs) b) : Walk source target (target s) xs b := by
  cases h with
  | cons _ ht => exact ht

theorem Walk.drop_prefix {a b c : β} {xs ys : List α}
    (hfull : Walk source target a (xs++ys) c)
    (hp : Walk source target a xs b) : Walk source target b ys c := by
  induction hp with
  | nil => exact hfull
  | cons s hp ih => exact ih (Walk.tail hfull)

theorem Walk.consecutive {a b : β} {xs : List α} (h : Walk source target a xs b)
    (j : Nat) (hj : j+1<xs.length) :
    target (xs.get ⟨j,by omega⟩)=source (xs.get ⟨j+1,hj⟩) := by
  induction h generalizing j with
  | nil => simp at hj
  | @cons s xs b ht ih =>
      cases xs with
      | nil => simp at hj
      | cons t ys =>
          cases j with
          | zero =>
              simpa using (Walk.head ht).symm
          | succ j =>
              have hsmall : j+1<(t::ys).length := by
                simp only [List.length_cons] at hj ⊢
                omega
              exact ih j hsmall

theorem Walk.last {a b : β} {xs : List α} (h : Walk source target a xs b)
    (hp : 0<xs.length) : target (xs.get ⟨xs.length-1,by omega⟩)=b := by
  induction h with
  | nil => simp at hp
  | @cons s xs b ht ih =>
      by_cases hxs : xs=[]
      · subst xs
        simpa using (Walk.nil_eq ht)
      · have hxp : 0<xs.length := by
          cases xs with
          | nil => exact False.elim (hxs rfl)
          | cons _ _ => simp
        have he : (⟨(s::xs).length-1,by omega⟩ : Fin (s::xs).length) =
            (⟨xs.length-1,by omega⟩ : Fin xs.length).succ := by
          apply Fin.ext
          simp only [List.length_cons,Fin.val_succ]
          omega
        rw [he,List.get_cons_succ']
        exact ih hxp

theorem Walk.first {a b : β} {xs : List α} (h : Walk source target a xs b)
    (hp : 0<xs.length) : source (xs.get ⟨0,hp⟩)=a := by
  cases h with
  | nil => simp at hp
  | cons s h => rfl

theorem Walk.cyclic {a : β} {xs : List α} (h : Walk source target a xs a)
    (hp : 0<xs.length) (j : Fin xs.length) :
    target (xs.get j)=source (xs.get (finRotate xs.length j)) := by
  by_cases hj : j.val+1<xs.length
  · have hn : finRotate xs.length j=⟨j.val+1,hj⟩ := by
      apply Fin.ext
      rw [finRotate_val,Nat.mod_eq_of_lt hj]
    rw [hn]
    exact (Walk.consecutive h) j.val hj
  · have hjlast : j.val=xs.length-1 := by have := j.isLt; omega
    have hn : finRotate xs.length j=⟨0,hp⟩ := by
      apply Fin.ext
      rw [finRotate_val,show j.val+1=xs.length by have := j.isLt; omega,Nat.mod_self]
    have hindex : j=⟨xs.length-1,by omega⟩ := Fin.ext hjlast
    rw [hn,hindex,(Walk.last h) hp,(Walk.first h) hp]

theorem appendRows_prefix (row : Nat→List α) {m n : Nat} (hmn : m≤n) :
    ∃ ys, appendRows row n=appendRows row m++ys := by
  induction n with
  | zero =>
      have hm : m=0 := by omega
      subst m
      exact ⟨[],by simp⟩
  | succ n ih =>
      by_cases hm : m=n+1
      · subst m
        exact ⟨[],by simp⟩
      · obtain ⟨ys,hy⟩ := ih (by omega)
        exact ⟨ys++row n,by simp only [appendRows,hy,List.append_assoc]⟩

theorem appendRows_segment (row : Nat→List α) {m n : Nat} (hmn : m<n) :
    ∃ ys, appendRows row n=appendRows row m++(row m++ys) := by
  obtain ⟨ys,hy⟩ := appendRows_prefix row (show m+1≤n by omega)
  exact ⟨ys,by simpa only [appendRows,List.append_assoc] using hy⟩

theorem appendRows_map (f : α→β) (row : Nat→List α) (n : Nat) :
    (appendRows row n).map f=appendRows (fun t => (row t).map f) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [appendRows,List.map_append,ih]

private theorem get_append_left (xs ys : List α) (j : Fin xs.length) :
    (xs++ys).get ⟨j.val,by simp only [List.length_append]; omega⟩=xs.get j := by
  simpa only [List.get_eq_getElem] using
    (List.getElem_append_left' j.isLt ys).symm

theorem get_after_prefix (xs ys : List α) (j : Fin ys.length) :
    (xs++ys).get ⟨xs.length+j.val,by simp only [List.length_append]; omega⟩=ys.get j := by
  simpa only [List.get_eq_getElem,Nat.add_comm] using
    (List.getElem_append_right' xs j.isLt).symm

theorem appendRows_get_segment (row : Nat→List α) {m n : Nat} (hmn : m<n)
    (j : Fin (row m).length) :
    ∃ hbound : (appendRows row m).length+j.val<(appendRows row n).length,
      (appendRows row n).get ⟨(appendRows row m).length+j.val,hbound⟩=(row m).get j := by
  obtain ⟨ys,hy⟩ := appendRows_segment row hmn
  have hb : (appendRows row m).length+j.val<(appendRows row n).length := by
    rw [hy,List.length_append,List.length_append]
    omega
  refine ⟨hb,?_⟩
  simp only [List.get_eq_getElem]
  rw [List.getElem_of_eq hy]
  simpa only [List.get_eq_getElem] using
    (get_after_prefix (appendRows row m) (row m++ys)
      (⟨j.val,by simp only [List.length_append]; omega⟩ : Fin (row m++ys).length)).trans
        (get_append_left (row m) ys j)

theorem Walk.source_at_prefix {a b : β} {xs ys : List α}
    (hfull : Walk source target a (xs++ys) a)
    (hprefix : Walk source target a xs b) (hpos : 0<(xs++ys).length) :
    source ((xs++ys).get ⟨xs.length%(xs++ys).length,Nat.mod_lt _ hpos⟩)=b := by
  have htail := (Walk.drop_prefix hfull) hprefix
  cases ys with
  | nil =>
      have hb := (Walk.nil_eq htail)
      subst b
      simpa only [List.append_nil,Nat.mod_self] using (Walk.first hfull) hpos
  | cons s ys =>
      have hlt : xs.length<(xs++s::ys).length := by simp
      have hi : (⟨xs.length%(xs++s::ys).length,Nat.mod_lt _ hpos⟩ :
          Fin (xs++s::ys).length) = ⟨xs.length,hlt⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hlt)
      rw [hi]
      have hget := get_after_prefix xs (s::ys) (⟨0,by simp⟩ : Fin (s::ys).length)
      simpa only [Nat.add_zero] using (congrArg source hget).trans (Walk.head htail)


end DiskCovering.N18.Lower.Geometry.FiniteWalkRows
