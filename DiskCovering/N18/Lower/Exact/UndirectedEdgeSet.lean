module

public import Mathlib.Data.Finset.Basic

@[expose] public section

/-! Finite undirected edge equality. Normalize renamed endpoints once before
comparing sets, instead of recomputing the renaming at every pair of edges. -/
namespace DiskCovering.N18.Lower.Exact.UndirectedEdgeSet

abbrev Edge := Nat × Nat

def normalize (e : Edge) : Edge := (min e.1 e.2, max e.1 e.2)

def Matches (f : Nat → Nat) (e g : Edge) : Prop :=
  (f e.1 = g.1 ∧ f e.2 = g.2) ∨ (f e.1 = g.2 ∧ f e.2 = g.1)

instance (f : Nat → Nat) (e g : Edge) : Decidable (Matches f e g) := by
  unfold Matches
  infer_instance

private theorem normalize_eq_iff (e g : Edge) :
    normalize e = normalize g ↔
      (e.1 = g.1 ∧ e.2 = g.2) ∨ (e.1 = g.2 ∧ e.2 = g.1) := by
  simp only [normalize, Prod.mk.injEq]
  omega

def check (f : Nat → Nat) (source target : List Edge) : Bool :=
  source.all (fun e => target.any (fun g => decide (Matches f e g))) &&
    target.all (fun g => source.any (fun e => decide (Matches f e g)))

def setCheck (f : Nat → Nat) (source target : List Edge) : Bool :=
  decide ((source.map (fun e => normalize (f e.1, f e.2))).toFinset =
    (target.map normalize).toFinset)

theorem set_eq_iff (f : Nat → Nat) (source target : List Edge) :
    (source.map (fun e => normalize (f e.1, f e.2))).toFinset =
      (target.map normalize).toFinset ↔
    (∀ e ∈ source, ∃ g ∈ target, Matches f e g) ∧
      (∀ g ∈ target, ∃ e ∈ source, Matches f e g) := by
  constructor
  · intro h
    constructor
    · intro e he
      have hm : normalize (f e.1, f e.2) ∈ (target.map normalize).toFinset := by
        rw [← h]
        simp only [List.mem_toFinset, List.mem_map]
        exact ⟨e, he, rfl⟩
      obtain ⟨g, hg, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact ⟨g, hg, (normalize_eq_iff _ _).mp heq.symm⟩
    · intro g hg
      have hm : normalize g ∈ (source.map (fun e => normalize (f e.1, f e.2))).toFinset := by
        rw [h]
        simp only [List.mem_toFinset, List.mem_map]
        exact ⟨g, hg, rfl⟩
      obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact ⟨e, he, (normalize_eq_iff _ _).mp heq⟩
  · rintro ⟨hf, hb⟩
    apply Finset.ext
    intro v
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨g, hg, hm⟩ := hf e he
      exact ⟨g, hg, ((normalize_eq_iff (f e.1, f e.2) g).mpr hm).symm⟩
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨e, he, hm⟩ := hb g hg
      exact ⟨e, he, (normalize_eq_iff (f e.1, f e.2) g).mpr hm⟩

@[csimp] theorem check_eq_setCheck : @check = @setCheck := by
  funext f source target
  apply Bool.eq_iff_iff.mpr
  simp only [check, setCheck, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq]
  exact (set_eq_iff f source target).symm

end DiskCovering.N18.Lower.Exact.UndirectedEdgeSet
