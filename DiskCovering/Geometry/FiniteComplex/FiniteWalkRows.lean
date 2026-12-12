module

public import Mathlib.Tactic

@[expose] public section

/-! Concatenating finite edge words while retaining endpoints, including
empty words.  The words may carry arbitrary original physical witnesses. -/
namespace DiskCovering.Geometry.FiniteComplex.FiniteWalkRows

variable {α β : Type*}

inductive Walk (source target : α → β) : β → List α → β → Prop
  | nil (b : β) : Walk source target b [] b
  | cons (s : α) {xs : List α} {b : β} (h : Walk source target (target s) xs b) :
      Walk source target (source s) (s::xs) b

variable {source target : α → β}

theorem Walk.append {a b c : β} {xs ys : List α}
    (hx : Walk source target a xs b) (hy : Walk source target b ys c) :
    Walk source target a (xs++ys) c := by
  induction hx with
  | nil => exact hy
  | cons s h ih => exact .cons s (ih hy)

/-- Consecutive indexed edges from an indexed vertex word form a walk. -/
theorem Walk.ofFn {n : Nat} (owner : Fin (n+1) → β) (step : Fin n → α)
    (hs : ∀ j, source (step j) = owner j.castSucc)
    (ht : ∀ j, target (step j) = owner j.succ) :
    Walk source target (owner ⟨0,by omega⟩) (List.ofFn step) (owner (Fin.last n)) := by
  induction n with
  | zero => simpa using Walk.nil (source:=source) (target:=target) (owner ⟨0,by omega⟩)
  | succ n ih =>
      let ot : Fin (n+1) → β := fun j => owner j.succ
      let st : Fin n → α := fun j => step j.succ
      have htail := ih ot st (fun j => hs j.succ) (fun j => ht j.succ)
      have hfirst := Walk.cons (source:=source) (target:=target) (step ⟨0,by omega⟩)
        (by simpa only [ht,ot] using htail)
      have hz : (0 : Fin (n+1)).castSucc = (⟨0,by omega⟩ : Fin (n+2)) := Fin.ext rfl
      have hl : (Fin.last n).succ = Fin.last (n+1) := Fin.ext rfl
      have he : (⟨0,by omega⟩ : Fin (n+1)) = 0 := Fin.ext rfl
      simpa only [List.ofFn_succ,hs,ot,st,he,hz,hl] using hfirst

def appendRows (row : Nat → List α) : Nat → List α
  | 0 => []
  | n+1 => appendRows row n ++ row n

theorem appendRows_mem (row : Nat → List α) (n : Nat) (a : α) :
    a ∈ appendRows row n ↔ ∃ t<n, a ∈ row t := by
  induction n with
  | zero => simp [appendRows]
  | succ n ih =>
      simp only [appendRows,List.mem_append,ih]
      constructor
      · rintro (⟨t,ht,ha⟩ | ha)
        · exact ⟨t,by omega,ha⟩
        · exact ⟨n,by omega,ha⟩
      · rintro ⟨t,ht,ha⟩
        by_cases he : t=n
        · subst t
          exact Or.inr ha
        · exact Or.inl ⟨t,by omega,ha⟩

/-- Compatible rows form one walk; no row is required to be nonempty. -/
theorem appendRows_walk (row : Nat → List α) (cursor : Nat → β)
    (hrow : ∀ n, Walk source target (cursor n) (row n) (cursor (n+1))) :
    ∀ n, Walk source target (cursor 0) (appendRows row n) (cursor n) := by
  intro n
  induction n with
  | zero => exact .nil _
  | succ n ih => exact ih.append (hrow n)

end DiskCovering.Geometry.FiniteComplex.FiniteWalkRows
