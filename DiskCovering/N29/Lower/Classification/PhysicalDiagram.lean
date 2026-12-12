module

public import DiskCovering.N29.Lower.Classification.ArcLength

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi

/-- Original face and directed edge labels together with the very same boundary
cycle of positive arcs. The selected face set may triangulate a larger
cocircular empty polygon. -/
structure PhysicalDiagram {n : ℕ} (d : Fin n → Point) (mark : Fin n → Rim) (r : ℝ) where
  labels : DiagramLabels n
  incidences : OriginalIncidences d mark r labels
  owner : Fin (positiveOwners d).card → Fin n
  turns : TurnBox (positiveOwners d).card
  listed : Listed (positiveOwners d) labels.2 owner
  arcs : StrictArcFamily owner d turns

theorem physical_diagram {M n : ℕ} {d : Fin n → Point} {r : ℝ} (h : CappedMinimum M n r d)
    (hU : r ≤ (Root.cap : ℝ)) (mark : Fin n → Rim) : Nonempty (PhysicalDiagram d mark r) := by
  have hquarter : r < 1/4 := hU.trans_lt (by norm_num [Root.cap])
  obtain ⟨K,hK⟩ := exists_original_incidences h hquarter mark
  obtain ⟨o,t,ho,ht⟩ := hK.recurs.strict_arcs h.covering hU
  exact ⟨⟨K,hK,o,t,ho,ht⟩⟩

/-- A *single* real face point pays the three center-to-face rods at the
original radius, and every other label is at least as far from this point. -/
theorem PhysicalDiagram.face_rods {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) (hc : covers n d r) {f : Finset (Fin n)} (hf : f ∈ D.labels.1) :
    ∃ p, inUnitDisk p ∧ ∀ i ∈ f, sqDist (d i) p ≤ r^2 ∧
      ∀ j : Fin n, sqDist p (d i) ≤ sqDist p (d j) := by
  obtain ⟨_,p,hp,hn⟩ := D.incidences.faces f hf
  refine ⟨p,hp,fun i hi => ⟨?_,hn i hi⟩⟩
  calc
    sqDist (d i) p = sqDist p (d i) := by dsimp [sqDist]; ring
    _ ≤ r^2 := cell_distance_le hc ⟨hp,hn i hi⟩

end DiskCovering.N29.Lower.Classification
