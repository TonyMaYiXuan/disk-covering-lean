module

public import DiskCovering.N27.Lower.Classification.Bundle06

@[expose] public section

/-! The pure finite graph used for support-network homomorphisms. Its
edges are precisely owner-cycle edges and pairs in the actual supported
shell triangles. The soundness theorem transports every accepted edge
through the same global physical label map. -/
namespace DiskCovering.N27.Lower.Classification.BoundaryGraph

def ownerLabel {b k : ℕ} (i : Fin b) : Fin (b + k) := i.castAdd k
def shellLabel {b k : ℕ} (j : Fin k) : Fin (b + k) := Fin.natAdd b j

def corner {b k : ℕ} (u : Fin k → Fin b) (j : Fin k) : Fin 3 → Fin (b + k) :=
  ![shellLabel (finRotate k j), shellLabel j, ownerLabel (u j)]

/-- Both orientations of every edge are retained. A diagonal is not an
edge; coalesced source labels are handled explicitly by `Related`. -/
def edge {b k : ℕ} (u : Fin k → Fin b) (a d : Fin (b + k)) : Bool :=
  decide (a ≠ d ∧
    ((∃ i : Fin b,
        (a = ownerLabel i ∧ d = ownerLabel (finRotate b i)) ∨
        (a = ownerLabel (finRotate b i) ∧ d = ownerLabel i)) ∨
      ∃ j : Fin k, ∃ s t : Fin 3, a = corner u j s ∧ d = corner u j t))

def Related {b k : ℕ} (u : Fin k → Fin b) (a d : Fin (b + k)) : Bool :=
  decide (a = d) || edge u a d

theorem edge_iff {b k : ℕ} (u : Fin k → Fin b) (a d : Fin (b + k)) :
    edge u a d = true ↔ a ≠ d ∧
      ((∃ i : Fin b,
        (a = ownerLabel i ∧ d = ownerLabel (finRotate b i)) ∨
        (a = ownerLabel (finRotate b i) ∧ d = ownerLabel i)) ∨
        ∃ j : Fin k, ∃ s t : Fin 3, a = corner u j s ∧ d = corner u j t) := by
  simp only [edge, decide_eq_true_eq]

theorem related_iff {b k : ℕ} (u : Fin k → Fin b) (a d : Fin (b + k)) :
    Related u a d = true ↔ a = d ∨ edge u a d = true := by
  simp only [Related, Bool.or_eq_true, decide_eq_true_eq]

noncomputable section
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi
variable {R : ℝ} (C : ActualCompetitor R) {b k : ℕ}

theorem actual_owner_edge (hB : C.owners.card = b)
    (hk : C.interfaceShell.card = k) (i : Fin b) :
    VoronoiAdjacent C.centers
      (DiskCovering.N27.Lower.Classification.BoundaryLabels.center C hB hk (ownerLabel i))
      (DiskCovering.N27.Lower.Classification.BoundaryLabels.center C hB hk (ownerLabel (finRotate b i))) := by
  change VoronoiAdjacent C.centers
    (DiskCovering.N27.Lower.Classification.BoundaryLabels.center C hB hk (DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerLabel i))
    (DiskCovering.N27.Lower.Classification.BoundaryLabels.center C hB hk (DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerLabel (finRotate b i)))
  rw [DiskCovering.N27.Lower.Classification.BoundaryLabels.center_owner, DiskCovering.N27.Lower.Classification.BoundaryLabels.center_owner]
  have h := C.ownerCycle_step_adjacent (DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerIndex C hB i)
  rw [DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerIndex_rotate] at h
  exact h

/-- A finite true edge is an actual two-cell adjacency, stronger than a
short Euclidean segment. This is the input required to derive a common
face for three pairwise adjacent, distinct source images. -/
theorem edge_sound (hB : C.owners.card = b) (hk : C.interfaceShell.card = k)
    {a d : Fin (b + k)} (he : edge (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk) a d = true) :
    VoronoiAdjacent C.centers
      (DiskCovering.N27.Lower.Classification.BoundaryLabels.center C hB hk a) (DiskCovering.N27.Lower.Classification.BoundaryLabels.center C hB hk d) := by
  have h := (edge_iff _ _ _).mp he
  rcases h.2 with ⟨i, hforward | hreverse⟩ | ⟨j, s, t, ha, hd⟩
  · rcases hforward with ⟨rfl, rfl⟩
    exact actual_owner_edge C hB hk i
  · rcases hreverse with ⟨rfl, rfl⟩
    obtain ⟨hne, p, hp, hq⟩ := actual_owner_edge C hB hk i
    exact ⟨hne.symm, p, hq, hp⟩
  · subst a
    subst d
    apply C.face_adjacency (DiskCovering.N27.Lower.Classification.BoundaryLabels.face C hk j)
    · exact DiskCovering.N27.Lower.Classification.BoundaryLabels.face_binding C hB hk j s
    · exact DiskCovering.N27.Lower.Classification.BoundaryLabels.face_binding C hB hk j t
    · exact fun hh => h.1 (DiskCovering.N27.Lower.Classification.BoundaryLabels.center_injective C hB hk hh)

theorem related_sound (hB : C.owners.card = b) (hk : C.interfaceShell.card = k)
    {a d : Fin (b + k)} (he : Related (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk) a d = true) :
    DiskCovering.N27.Lower.Classification.BoundaryLabels.center C hB hk a = DiskCovering.N27.Lower.Classification.BoundaryLabels.center C hB hk d ∨
      VoronoiAdjacent C.centers
        (DiskCovering.N27.Lower.Classification.BoundaryLabels.center C hB hk a) (DiskCovering.N27.Lower.Classification.BoundaryLabels.center C hB hk d) := by
  rcases (related_iff _ _ _).mp he with he | he
  · exact Or.inl (congrArg (DiskCovering.N27.Lower.Classification.BoundaryLabels.center C hB hk) he)
  · exact Or.inr (edge_sound C hB hk he)

end
end DiskCovering.N27.Lower.Classification.BoundaryGraph
