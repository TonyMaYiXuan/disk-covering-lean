module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Enumerate all pairwise-compatible subsets of a finite input list.
The input need not be duplicate-free, and compatibility need not be
symmetric or reflexive. Each new distinct pair is checked in both
directions. Completeness is for the original full finite subset domain,
not a presumed graph grammar or a sampled list of successful cases. -/
namespace DiskCovering.Exact.CompatibleSubsets

variable {α : Type*} [DecidableEq α]

def Pairwise (compatible : α → α → Bool) (S : Finset α) : Prop :=
  ∀ a∈S,∀ b∈S,a≠b → compatible a b=true

def canInsert (compatible : α → α → Bool) (a : α) (S : Finset α) : Bool :=
  @decide (∀ b ∈ S, a = b ∨ (compatible a b = true ∧ compatible b a = true))
    (Finset.decidableDforallFinset (s := S))

def enumerate (compatible : α → α → Bool) : List α → List (Finset α)
  | [] => [∅]
  | a::xs =>
      let rest := enumerate compatible xs
      rest ++ (rest.filter (canInsert compatible a)).map (insert a)

theorem canInsert_iff (compatible : α → α → Bool) (a : α) (S : Finset α) :
    canInsert compatible a S=true ↔
      ∀ b∈S,a=b ∨ (compatible a b=true ∧ compatible b a=true) := by
  rw [canInsert, decide_eq_true_eq]

theorem sound (compatible : α → α → Bool) (xs : List α) (S : Finset α)
    (h : S∈enumerate compatible xs) : S⊆xs.toFinset ∧ Pairwise compatible S := by
  induction xs generalizing S with
  | nil =>
      have hS : S=∅ := by simpa only [enumerate,List.mem_singleton] using h
      subst S
      simp [Pairwise]
  | cons a xs ih =>
      change S∈enumerate compatible xs ++
        ((enumerate compatible xs).filter (canInsert compatible a)).map (insert a) at h
      rcases List.mem_append.mp h with h|h
      · obtain ⟨hsub,hpair⟩ := ih S h
        refine ⟨?_,hpair⟩
        intro x hx
        simp only [List.mem_toFinset,List.mem_cons]
        exact Or.inr (List.mem_toFinset.mp (hsub hx))
      · obtain ⟨T,hT,rfl⟩ := List.mem_map.mp h
        obtain ⟨hT,hcan⟩ := List.mem_filter.mp hT
        obtain ⟨hsub,hpair⟩ := ih T hT
        have hc := (canInsert_iff compatible a T).mp hcan
        constructor
        · intro x hx
          simp only [List.mem_toFinset,List.mem_cons]
          rcases Finset.mem_insert.mp hx with he|hx
          · exact Or.inl he
          · exact Or.inr (List.mem_toFinset.mp (hsub hx))
        · intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with hx | hx
          · subst x
            rcases Finset.mem_insert.mp hy with hy | hy
            · exact False.elim (hxy hy.symm)
            · exact ((hc y hy).resolve_left hxy).1
          · rcases Finset.mem_insert.mp hy with hy | hy
            · subst y
              exact ((hc x hx).resolve_left hxy.symm).2
            · exact hpair x hx y hy hxy

theorem complete (compatible : α → α → Bool) (xs : List α) (S : Finset α)
    (hsub : S⊆xs.toFinset) (hpair : Pairwise compatible S) :
    S∈enumerate compatible xs := by
  induction xs generalizing S with
  | nil =>
      have hS : S=∅ := by
        apply Finset.ext
        intro x
        constructor
        · intro hx
          simpa using hsub hx
        · simp
      subst S
      simp [enumerate]
  | cons a xs ih =>
      change S∈enumerate compatible xs ++
        ((enumerate compatible xs).filter (canInsert compatible a)).map (insert a)
      by_cases ha : a∈S
      · have ht : S.erase a⊆xs.toFinset := by
          intro x hx
          have hm := List.mem_toFinset.mp (hsub (Finset.mem_of_mem_erase hx))
          rcases List.mem_cons.mp hm with he|hm
          · exact False.elim ((Finset.mem_erase.mp hx).1 he)
          · exact List.mem_toFinset.mpr hm
        have hp : Pairwise compatible (S.erase a) := by
          intro x hx y hy hxy
          exact hpair x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
        have hm := ih (S.erase a) ht hp
        have hc : canInsert compatible a (S.erase a)=true := by
          apply (canInsert_iff compatible a (S.erase a)).mpr
          intro b hb
          have hbS := Finset.mem_of_mem_erase hb
          have hba := (Finset.mem_erase.mp hb).1
          exact Or.inr ⟨hpair a ha b hbS hba.symm,hpair b hbS a ha hba⟩
        apply List.mem_append.mpr
        right
        have hmap : insert a (S.erase a)∈
            ((enumerate compatible xs).filter (canInsert compatible a)).map (insert a) :=
          List.mem_map.mpr ⟨S.erase a,List.mem_filter.mpr ⟨hm,hc⟩,rfl⟩
        simpa only [Finset.insert_erase ha] using hmap
      · apply List.mem_append.mpr
        left
        apply ih S ?_ hpair
        intro x hx
        have hm := List.mem_toFinset.mp (hsub hx)
        rcases List.mem_cons.mp hm with he|hm
        · exact False.elim (ha (he ▸ hx))
        · exact List.mem_toFinset.mpr hm

theorem mem_iff (compatible : α → α → Bool) (xs : List α) (S : Finset α) :
    S∈enumerate compatible xs ↔ S⊆xs.toFinset ∧ Pairwise compatible S :=
  ⟨sound compatible xs S,fun h => complete compatible xs S h.1 h.2⟩


end DiskCovering.Exact.CompatibleSubsets
