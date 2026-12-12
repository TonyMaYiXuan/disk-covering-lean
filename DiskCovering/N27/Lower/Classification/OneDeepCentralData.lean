module

public import DiskCovering.N27.Lower.Classification.ShellArcData
meta import DiskCovering.N27.Lower.Classification.ShellArcData

@[expose] public section


/-! The induced circle on a subset of the complete shell.  This is a
finite relation on physical shell indices; it does not choose a proposed
geometric neighbor order. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepCentralData
open DiskCovering.N27.Lower.Classification.ShellArcData

def openArc {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) : Finset (Fin n) :=
  S.filter (between a (position a b))

def InducedAdjacent {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) : Prop :=
  a∈S ∧ b∈S ∧ a≠b ∧ (openArc S a b=∅ ∨ openArc S b a=∅)

instance {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) :
    Decidable (InducedAdjacent S a b) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def inducedNeighbors {n : ℕ} (S : Finset (Fin n)) (a : Fin n) : Finset (Fin n) :=
  S.filter (InducedAdjacent S a)

def InducedDegreeTwo : Prop := ∀ n : Fin 13, ∀ S : Finset (Fin n.val), 3 ≤ S.card →
    ∀ a∈S, (inducedNeighbors S a).card=2

opaque InducedDegreeTwo.decision : Decidable InducedDegreeTwo := by
  unfold InducedDegreeTwo
  infer_instance

def degreeCheck : Bool := @decide InducedDegreeTwo InducedDegreeTwo.decision

theorem degree_check : degreeCheck = true := by native_decide

private theorem degree_decided : InducedDegreeTwo :=
  @of_decide_eq_true InducedDegreeTwo InducedDegreeTwo.decision degree_check


theorem induced_degree_two {n : ℕ} (hn : n≤12) (S : Finset (Fin n))
    (hS : 3≤S.card) (a : Fin n) (ha : a∈S) : (inducedNeighbors S a).card=2 := by
  exact degree_decided ⟨n,by omega⟩ S hS a ha

theorem inducedAdjacent_symm {n : ℕ} {S : Finset (Fin n)} {a b : Fin n}
    (h : InducedAdjacent S a b) : InducedAdjacent S b a :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

def gaps {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun ab => ab.1∈S ∧ ab.2∈S ∧ ab.1≠ab.2 ∧ openArc S ab.1 ab.2=∅)

def NoSplit {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) : Prop :=
  openArc S a b=∅ ∨ openArc S b a=∅

instance {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) : Decidable (NoSplit S a b) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- A triangle whose edges do not split four or more marked vertices
lies in one of the intervals between consecutive marked vertices. -/
def TrianglesInGaps : Prop := ∀ n : Fin 13, ∀ S : Finset (Fin n.val), 4≤S.card →
    ∀ a b c : Fin n.val, a≠b → a≠c → b≠c →
      NoSplit S a b → NoSplit S b c → NoSplit S c a →
      ∃ ab∈gaps S, ({a,b,c} : Finset (Fin n.val))⊆vertices ab.1 (position ab.1 ab.2)

opaque TrianglesInGaps.decision : Decidable TrianglesInGaps := by
  unfold TrianglesInGaps
  infer_instance

def triangleGapCheck : Bool := @decide TrianglesInGaps TrianglesInGaps.decision

theorem triangleGap_check : triangleGapCheck=true := by native_decide

private theorem triangleGap_decided : TrianglesInGaps :=
  @of_decide_eq_true TrianglesInGaps TrianglesInGaps.decision triangleGap_check


theorem triangle_in_gap {n : ℕ} (hn : n≤12) (S : Finset (Fin n)) (hS : 4≤S.card)
    (a b c : Fin n) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (habS : NoSplit S a b) (hbcS : NoSplit S b c) (hcaS : NoSplit S c a) :
    ∃ ab∈gaps S, ({a,b,c} : Finset (Fin n))⊆vertices ab.1 (position ab.1 ab.2) := by
  exact triangleGap_decided ⟨n,by omega⟩ S hS a b c hab hac hbc habS hbcS hcaS

theorem gap_induced {n : ℕ} {S : Finset (Fin n)} {ab : Fin n × Fin n}
    (hab : ab∈gaps S) : InducedAdjacent S ab.1 ab.2 := by
  have h := (Finset.mem_filter.mp hab).2
  exact ⟨h.1,h.2.1,h.2.2.1,Or.inl h.2.2.2⟩

theorem gap_empty {n : ℕ} {S : Finset (Fin n)} {ab : Fin n × Fin n}
    (hab : ab∈gaps S) : openArc S ab.1 ab.2=∅ :=
  (Finset.mem_filter.mp hab).2.2.2.2

end DiskCovering.N27.Lower.Classification.OneDeepCentralData
