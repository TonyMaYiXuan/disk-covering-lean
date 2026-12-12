module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport

@[expose] public section

/-! The necessary OII graph of one support word, common to all four
parents. Valid uses have B+word.length ≤ 27. The explicit label_val lemma
proves that the total Nat encoding does not wrap any valid owner/shell
label. The graph contains only edges of the recorded OII triples. -/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport

def label (a : ℕ) : Fin 27 := ⟨a % 27, Nat.mod_lt _ (by decide)⟩

theorem label_val {a : ℕ} (ha : a < 27) : (label a).val = a :=
  Nat.mod_eq_of_lt ha

theorem label_injective_on {a b : ℕ} (ha : a < 27) (hb : b < 27)
    (he : label a = label b) : a = b := by
  have h := congrArg Fin.val he
  simpa only [label_val ha, label_val hb] using h

def support (B : ℕ) (word : List ℕ) (j : Fin word.length) : ℕ :=
  (word.take j.val).sum % B

def face (B : ℕ) (word : List ℕ) (j : Fin word.length) : Finset (Fin 27) :=
  {label (B+j.val), label (B+(j.val+1)%word.length), label (support B word j)}

def graph (B : ℕ) (word : List ℕ) : Target B 27 where
  owner := fun i => label i.val
  edge := fun a b => decide (a ≠ b ∧
    ∃ j : Fin word.length, a ∈ face B word j ∧ b ∈ face B word j)

theorem owner_label (B : ℕ) (word : List ℕ) (i : Fin B) :
    (graph B word).owner i = label i.val := rfl

theorem edge_sound (B : ℕ) (word : List ℕ) (a b : Fin 27)
    (he : (graph B word).edge a b = true) :
    a ≠ b ∧ ∃ j : Fin word.length, a ∈ face B word j ∧ b ∈ face B word j :=
  of_decide_eq_true he

theorem edge_complete (B : ℕ) (word : List ℕ) (a b : Fin 27) (hab : a ≠ b)
    (j : Fin word.length) (ha : a ∈ face B word j) (hb : b ∈ face B word j) :
    (graph B word).edge a b = true := decide_eq_true ⟨hab, j, ha, hb⟩

theorem face_members (B : ℕ) (word : List ℕ) (j : Fin word.length) (a : Fin 27) :
    a ∈ face B word j ↔
      a = label (B+j.val) ∨ a = label (B+(j.val+1)%word.length) ∨
        a = label (support B word j) := by
  simp only [face, Finset.mem_insert, Finset.mem_singleton]






end DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII
