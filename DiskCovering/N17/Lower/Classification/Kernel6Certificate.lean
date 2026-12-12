module

public import DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan
meta import DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

/-! The six-vertex kernel gate ranges over all 2^20 subsets of the twenty
possible triangles.  It uses actual Euler, one face on each prescribed
Hamiltonian edge, and at most two faces at every pair.  No geometric
orientation enumeration or disk-symmetry restriction is present.
-/

namespace DiskCovering.N17.Lower.Classification.Kernel6Certificate

open Geometry.FiniteComplex.FiniteTriangleFan

abbrev State := Fin 20 → Fin 2

def slots (j : Fin 20) : Triangle 6 := match j.val with
  | 0 => (0,1,2) | 1 => (0,1,3) | 2 => (0,1,4) | 3 => (0,1,5) | 4 => (0,2,3)
  | 5 => (0,2,4) | 6 => (0,2,5) | 7 => (0,3,4) | 8 => (0,3,5) | 9 => (0,4,5)
  | 10 => (1,2,3) | 11 => (1,2,4) | 12 => (1,2,5) | 13 => (1,3,4) | 14 => (1,3,5)
  | 15 => (1,4,5) | 16 => (2,3,4) | 17 => (2,3,5) | 18 => (2,4,5) | _ => (3,4,5)

def faceCount (state : State) : ℕ := (Finset.univ.filter (fun j => state j ≠ 0)).card

def multiplicity (state : State) (u v : Fin 6) : ℕ :=
  (Finset.univ.filter (fun j => state j ≠ 0 ∧
    u ∈ vertices (slots j) ∧ v ∈ vertices (slots j))).card

def graph (state : State) : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ ∃ j : Fin 20,
    state j ≠ 0 ∧ u ∈ vertices (slots j) ∧ v ∈ vertices (slots j)
  symm := ⟨by
    rintro u v ⟨hne,j,hj,hu,hv⟩
    exact ⟨hne.symm,j,hj,hv,hu⟩⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

instance (state : State) : DecidableRel (graph state).Adj := by
  unfold graph
  infer_instance

def edgeCount (state : State) : ℕ := (graph state).edgeFinset.card

def Admissible (state : State) : Prop :=
  faceCount state + 6 = edgeCount state + 1 ∧
  (∀ i : Fin 6, multiplicity state i (finRotate 6 i) = 1) ∧
  ∀ u v : Fin 6, u ≠ v → multiplicity state u v ≤ 2

instance (state : State) : Decidable (Admissible state) := by
  unfold Admissible
  infer_instance

/-- The three unoriented hexagonal templates, in their boundary order. -/
def template : Fin 3 → Fin 4 → Triangle 6 := ![
  ![(0,1,2),(0,2,3),(0,3,4),(0,4,5)],
  ![(0,1,2),(0,2,5),(2,3,5),(3,4,5)],
  ![(0,1,2),(0,2,4),(2,3,4),(0,4,5)]]

def dihedral (shift : Fin 6) (reflected : Bool) (i : Fin 6) : Fin 6 :=
  ⟨(if reflected then shift.val + 6 - i.val else shift.val + i.val) % 6,
    Nat.mod_lt _ (by decide)⟩

def IsTemplate (state : State) : Prop :=
  ∃ kind : Fin 3, ∃ shift : Fin 6, ∃ reflected : Bool, ∀ j : Fin 20,
    state j ≠ 0 ↔ ∃ k : Fin 4,
      vertices (slots j) = (vertices (template kind k)).image (dihedral shift reflected)

instance (state : State) : Decidable (IsTemplate state) := by
  unfold IsTemplate
  infer_instance

/-- A cheap necessary condition: each of the six ring edges appears once. -/
def bit (s : State) (j : Fin 20) : ℕ := if s j = 0 then 0 else 1

def edgeCount4 (s : State) (a b c d : Fin 20) : ℕ :=
  bit s a + bit s b + bit s c + bit s d

def boundaryFast (s : State) : Bool :=
  decide (edgeCount4 s 0 1 2 3 = 1) &&
  decide (edgeCount4 s 0 10 11 12 = 1) &&
  decide (edgeCount4 s 4 10 16 17 = 1) &&
  decide (edgeCount4 s 7 13 16 19 = 1) &&
  decide (edgeCount4 s 9 15 18 19 = 1) &&
  decide (edgeCount4 s 3 6 8 9 = 1)

set_option maxHeartbeats 1000000 in
theorem boundaryFast_of_admissible (s : State) (h : Admissible s) :
    boundaryFast s = true := by
  have h0 := h.2.1 0
  have h1 := h.2.1 1
  have h2 := h.2.1 2
  have h3 := h.2.1 3
  have h4 := h.2.1 4
  have h5 := h.2.1 5
  have r0 : finRotate 6 0 = 1 := by decide
  have r1 : finRotate 6 1 = 2 := by decide
  have r2 : finRotate 6 2 = 3 := by decide
  have r3 : finRotate 6 3 = 4 := by decide
  have r4 : finRotate 6 4 = 5 := by decide
  have r5 : finRotate 6 5 = 0 := by decide
  rw [r0] at h0
  rw [r1] at h1
  rw [r2] at h2
  rw [r3] at h3
  rw [r4] at h4
  rw [r5] at h5
  simp only [boundaryFast, Bool.and_eq_true, decide_eq_true_eq]
  simp [multiplicity, slots, vertices, Finset.card_filter, -Finset.sum_boole, Fin.sum_univ_succ,
    bit, edgeCount4, Nat.add_assoc] at h0 h1 h2 h3 h4 h5 ⊢
  exact ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩

/-- Boundary filtering is only a necessary-condition shortcut. -/
def gate (code : Fin (2^20)) : Bool :=
  let state : State := finFunctionFinEquiv.symm code
  if boundaryFast state then decide (Admissible state → IsTemplate state) else true

def check : Bool := (List.finRange (2^20)).all gate

theorem gate_sound (code : Fin (2^20)) (hg : gate code = true)
    (ha : Admissible (finFunctionFinEquiv.symm code)) :
    IsTemplate (finFunctionFinEquiv.symm code) := by
  have hb := boundaryFast_of_admissible _ ha
  simp only [gate, hb, ↓reduceIte, decide_eq_true_eq] at hg
  exact hg ha

theorem sound_of_check (hc : check = true) (state : State)
    (ha : Admissible state) : IsTemplate state := by
  have hg := (List.all_eq_true.mp hc) (finFunctionFinEquiv state) (by simp)
  have ha' : Admissible (finFunctionFinEquiv.symm (finFunctionFinEquiv state)) := by
    simpa using ha
  simpa only [Equiv.symm_apply_apply] using gate_sound _ hg ha'

/-- The optimized check has exactly the original admissible-state meaning. -/
theorem check_iff : check = true ↔ ∀ state : State, Admissible state → IsTemplate state := by
  constructor
  · intro hc state ha
    exact sound_of_check hc state ha
  · intro h
    apply List.all_eq_true.mpr
    intro code _
    simp only [gate]
    split
    · exact decide_eq_true (h _)
    · rfl

theorem slots_complete (f : Finset (Fin 6)) (hf : f.card = 3) :
    ∃! j, vertices (slots j) = f := by
  have hex : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c →
      ∃ j : Fin 20, vertices (slots j) = ({a,b,c} : Finset (Fin 6)) := by
    native_decide
  have hinj : Function.Injective (fun j : Fin 20 => vertices (slots j)) := by
    native_decide
  obtain ⟨a,b,c,hab,hac,hbc,hf⟩ := Finset.card_eq_three.mp hf
  obtain ⟨j,hj⟩ := hex a b c hab hac hbc
  refine ⟨j, ?_, ?_⟩
  · rw [hf]; exact hj
  · intro k hk
    apply hinj
    rw [hf] at hk
    exact hk.trans hj.symm

theorem dihedral_injective : ∀ (shift : Fin 6) (reflected : Bool),
    Function.Injective (dihedral shift reflected) := by native_decide

theorem template_card : ∀ (kind : Fin 3) (k : Fin 4),
    (vertices (template kind k)).card = 3 := by native_decide

end DiskCovering.N17.Lower.Classification.Kernel6Certificate
