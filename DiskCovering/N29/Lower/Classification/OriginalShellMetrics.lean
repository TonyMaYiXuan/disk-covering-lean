module

public import DiskCovering.N29.Lower.Classification.PhysicalDiagram
public import DiskCovering.N29.Lower.Classification.ShellPatch
public import DiskCovering.N29.Lower.Classification.CountWindow

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.Eighteen
open Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)

open Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section

/-- Neighbours in the actual selected triangulation. A diagonal of a weak
cocircular face must occur in the selected face table to enter this set. -/
def neighbors {n : ℕ} (F : FaceSet n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => ({i,j} : Finset (Fin n)) ∈ diskEdges F

theorem mem_neighbors {n : ℕ} {F : FaceSet n} {i j : Fin n} :
    j ∈ neighbors F i ↔ ({i,j} : Finset (Fin n)) ∈ diskEdges F := by simp [neighbors]

theorem not_self {n : ℕ} (F : FaceSet n) (i : Fin n) : i ∉ neighbors F i := by
  intro hi
  obtain ⟨_,_,hf⟩ := Finset.mem_biUnion.mp (mem_neighbors.mp hi)
  simpa using (Finset.mem_powersetCard.mp hf).2

/-- Real centres at both ends of every chosen weak edge are at most 2r
apart. This estimate is valid even when extra diagonals could be drawn. -/
theorem edge_length {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) (hc : covers n d r) {i j : Fin n}
    (h : j∈neighbors D.labels.1 i) : length (vsub (d i) (d j))≤2*r := by
  obtain ⟨f,hf,hpair⟩ := Finset.mem_biUnion.mp (mem_neighbors.mp h)
  have sub := (Finset.mem_powersetCard.mp hpair).1
  obtain ⟨p,_,hw⟩ := D.face_rods hc hf
  have hi := length_le_radius_of_sqDist_le hc.1 (hw i (sub (by simp))).1
  have hj := length_le_radius_of_sqDist_le hc.1 (hw j (sub (by simp))).1
  have hh := length_vsub_triangle (d i) p (d j)
  rw [length_vsub_swap p (d j)] at hh
  linarith

def shell {n : ℕ} (Q O : Finset (Fin n)) (F : FaceSet n) := ownerShell Q O (diskEdges F)

theorem shell_lower {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) (hc : covers n d r) (W : CountWindow d r)
    {Q : Finset (Fin n)} {i : Fin n} (hi : i∈shell Q (positiveOwners d) D.labels.1) :
    1-3*r ≤ length (d i) := by
  obtain ⟨_,j,hj,he⟩ := Finset.mem_filter.mp hi
  have h := length_vsub_triangle (d j) (d i) (0,0)
  rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (d j) (d i)] at h
  linarith [edge_length D hc (mem_neighbors.mpr he),DiskCovering.N29.Lower.Classification.NineDisk.far hc.1 j (W.positive_touch hj)]

end
end DiskCovering.N29.Lower.Classification.Eighteen
