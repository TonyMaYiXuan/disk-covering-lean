module

public import DiskCovering.N16.Upper.Regions
public import DiskCovering.Geometry.Rod.MeshRegionCoverage

@[expose] public section

namespace DiskCovering.N16.Upper
open Geometry.Basic (cross sector_triangle_or_cap vsmul)
open Geometry.Circle (CircularCap mirror mirror_involutive sqDist_mirror)

open DiskCovering.N16.Root
noncomputable section

private theorem cross_swap (a b : Point) : cross a b = -cross b a := by
  unfold cross
  ring

theorem quarter_sector_exists (p : Point) (hx : 0 ≤ p.1) (hy : 0 ≤ p.2) :
    ∃ i : Fin 3, 0 ≤ cross (anchors ⟨i.val,by omega⟩) p ∧
      0 ≤ cross p (anchors ⟨i.val+1,by omega⟩) := by
  have ha : 0 ≤ cross (anchors 0) p := by rw [anchor_axis_A]; simpa [cross] using hy
  have he : 0 ≤ cross p (anchors 3) := by rw [anchor_axis_E]; simpa [cross] using hx
  by_cases h1 : 0 ≤ cross (anchors 1) p
  · by_cases h2 : 0 ≤ cross (anchors 2) p
    · exact ⟨2,h2,he⟩
    · exact ⟨1,h1,by rw [cross_swap]; exact neg_nonneg.mpr (le_of_not_ge h2)⟩
  · exact ⟨0,ha,by rw [cross_swap]; exact neg_nonneg.mpr (le_of_not_ge h1)⟩

private def quarterCap (i : Fin 3) (p : Point) : Prop :=
  CircularCap (anchors ⟨i.val, by omega⟩) (anchors ⟨i.val + 1, by omega⟩) p

private theorem quarter_regions (h : ExactUpperFacts) {p : Point} (hp : inUnitDisk p)
    (hx : 0 ≤ p.1) (hy : 0 ≤ p.2) :
    Geometry.Rod.MeshCertificate.Contains vertices Input.initial p ∨ ∃ i, quarterCap i p := by
  obtain ⟨i,hi,hj⟩ := quarter_sector_exists p hx hy
  have ha := anchors_unit h ⟨i.val,by omega⟩
  have hb := anchors_unit h ⟨i.val+1,by omega⟩
  obtain ht | ht := sector_triangle_or_cap ha hb hp (h.fan i) hi hj
  · exact Or.inl (fan_triangle_mem_initial i ht)
  · exact Or.inr ⟨i, ht⟩

private theorem quarter_cap_covered (h : ExactUpperFacts) (i : Fin 3) {p : Point}
    (hp : quarterCap i p) : ∃ j, sqDist p (centers j) ≤ radius^2 :=
  ⟨Input.capCenters i,
    Geometry.Circle.CircularCap.distance_le (anchors_unit h _) (anchors_unit h _)
      (by nlinarith only [radius_positive,radius_lt_one])
      (anchor_contacts h i 0) (anchor_contacts h i 1) hp⟩

theorem quarter_cover (h : ExactUpperFacts) {p : Point} (hp : inUnitDisk p)
    (hx : 0 ≤ p.1) (hy : 0 ≤ p.2) : ∃ i, sqDist p (centers i) ≤ radius^2 := by
  refine Geometry.Rod.MeshCertificate.point_covered_of_regions
    (quarter_regions h hp hx hy) h.mesh ?_ (fun i hi => quarter_cap_covered h i hi)
  intro face member inside
  rw [Input.trace_endpoint] at member
  exact final_regions_cover h ⟨face, member, inside⟩

private def reflectX (p : Point) : Point := (-p.1,p.2)
private def reflectionXIndex : Fin 16 → Fin 16 :=
  fun i => (#v[1,0,2,3,5,4,7,6,9,8,11,10,13,12,15,14] : Vector (Fin 16) 16)[i]
private def reflectionYIndex : Fin 16 → Fin 16 :=
  fun i => (#v[0,1,3,2,7,6,5,4,11,10,9,8,15,14,13,12] : Vector (Fin 16) 16)[i]

private theorem centers_reflectX (i : Fin 16) : reflectX (centers i) = centers (reflectionXIndex i) := by
  fin_cases i <;> simp [reflectX,centers,rawCenters,reflectionXIndex,vsmul]

private theorem centers_reflectY (i : Fin 16) : mirror (centers i) = centers (reflectionYIndex i) := by
  fin_cases i <;> simp [mirror,centers,rawCenters,reflectionYIndex,vsmul] <;> ring

private theorem lift_reflectX {p : Point}
    (hp : ∃ i, sqDist (reflectX p) (centers i) ≤ radius^2) :
    ∃ i, sqDist p (centers i) ≤ radius^2 := by
  obtain ⟨i,hi⟩ := hp
  refine ⟨reflectionXIndex i,?_⟩
  rw [← centers_reflectX]
  have he : sqDist p (reflectX (centers i)) = sqDist (reflectX p) (centers i) := by
    dsimp [reflectX,sqDist]
    ring
  rwa [he]

private theorem lift_reflectY {p : Point}
    (hp : ∃ i, sqDist (mirror p) (centers i) ≤ radius^2) :
    ∃ i, sqDist p (centers i) ≤ radius^2 := by
  obtain ⟨i,hi⟩ := hp
  refine ⟨reflectionYIndex i,?_⟩
  rw [← centers_reflectY]
  have he := sqDist_mirror (mirror p) (centers i)
  rw [mirror_involutive] at he
  rwa [he]

private theorem upper_half_cover (h : ExactUpperFacts) {p : Point} (hp : inUnitDisk p)
    (hy : 0 ≤ p.2) : ∃ i, sqDist p (centers i) ≤ radius^2 := by
  by_cases hx : 0 ≤ p.1
  · exact quarter_cover h hp hx hy
  · apply lift_reflectX
    have hd : inUnitDisk (reflectX p) := by simpa [inUnitDisk,sqDist,reflectX] using hp
    exact quarter_cover h hd (by dsimp [reflectX]; linarith) hy

/-- Actual continuous coverage of the whole closed unit disk by the sixteen
specified normalized centers, under the finite exact interface conditions. -/
theorem centers_cover_of_exact_facts (h : ExactUpperFacts) : covers 16 centers radius := by
  refine ⟨radius_positive.le,?_⟩
  intro p hp
  by_cases hy : 0 ≤ p.2
  · exact upper_half_cover h hp hy
  · apply lift_reflectY
    have hd : inUnitDisk (mirror p) := by simpa [inUnitDisk,sqDist,mirror] using hp
    exact upper_half_cover h hd (by dsimp [mirror]; linarith)


end
end DiskCovering.N16.Upper
