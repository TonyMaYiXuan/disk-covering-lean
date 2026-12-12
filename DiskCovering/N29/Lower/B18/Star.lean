module

public import DiskCovering.N29.Lower.Classification.OriginalShellMetrics
public import DiskCovering.N29.Lower.Classification.ShellCount
public import DiskCovering.N29.Lower.Classification.TenInnerRadial
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNeighborCircle

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen
open DiskCovering.N29.Lower.Classification.Eighteen (mem_neighbors neighbors)
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim cover_radius_pos normalized_edges positiveOwners)
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm unitDisk_iff vsmul)
open Geometry.Radial (length_vsmul_nonneg)
open Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N29.Lower.Classification.TenInnerRadial Set
open scoped Classical BigOperators
noncomputable section

/-- The complete closed circle of the original point at the original
radius is covered by these very same neighbour labels. The enlarged
sample circles enter only before passing to the original physical limit. -/
theorem neighbor_circle {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) (hr : 0<r) {i : Fin n} (hi : i∉positiveOwners d)
    {u : Point} (hu : sqNorm u=1) :
    ∃ j ∈ neighbors D.labels.1 i, sqDist (Geometry.Basic.vadd (d i) (vsmul r u)) (d j) ≤ r^2 := by
  let p := Geometry.Basic.vadd (d i) (vsmul r u)
  let N := neighbors D.labels.1 i
  have hu' : length u=1 := by nlinarith [length_sq u,length_nonneg u]
  have approx (η : ℝ) (hη : 0<η) : ∃ j∈N,length (Geometry.Basic.vsub p (d j)) ≤ r+10*η := by
    obtain ⟨ε,hε,hsmall,e,C,H,hh,hfaces,_⟩ := D.incidences.recurs η hη
    let t := r+3*ε
    let z := Geometry.Basic.vadd (e i) (vsmul t u)
    have hz : sqDist z (e i)=t^2 := by
      have : sqDist z (e i)=t^2*sqNorm u := by dsimp [sqDist,z,Geometry.Basic.vadd,vsmul,Geometry.Basic.vsub,sqNorm]; ring
      rw [this,hu,mul_one]
    have hunit : inUnitDisk (e i) := (unitDisk_iff _).mpr (by
      have := H.normalized.radial_wall i
      linarith only [this,sq_nonneg (r+2*ε)])
    obtain ⟨j,hj,hd⟩ := Geometry.UnitDiskVoronoi.VoronoiNeighborCircle.circle_covered_by_neighbors
      H.normalized.covering (by linarith) (show r+2*ε<t by dsimp [t]; linarith)
      H.normalized.distinct hunit (by simpa only [H.boundary_labels] using hi) hz
    refine ⟨j,mem_neighbors.mpr ?_,?_⟩
    · rw [← hfaces,normalized_edges C H.normalized hh]
      exact (pair_mem_voronoiEdges_iff e i j).mpr hj
    · let q := Geometry.Basic.vadd (e i) (vsmul r u)
      have hA : Geometry.Basic.vsub p q=Geometry.Basic.vsub (d i) (e i) := by ext <;> dsimp [p,q,Geometry.Basic.vsub,Geometry.Basic.vadd,vsmul] <;> ring
      have hB : Geometry.Basic.vsub z q=vsmul (3*ε) u := by ext <;> dsimp [q,z,t,Geometry.Basic.vsub,Geometry.Basic.vadd,vsmul] <;> ring
      have h₁ := length_vsub_triangle p q z
      rw [hA,length_vsub_swap q z,hB,length_vsmul_nonneg _ _ (by positivity),hu',mul_one] at h₁
      have h₂ := length_vsub_triangle p z (e j)
      have h₃ := length_vsub_triangle p (e j) (d j)
      rw [length_vsub_swap (e j) (d j)] at h₃
      have h₄ := length_le_radius_of_sqDist_le (show 0≤t by dsimp [t]; positivity) hd
      dsimp [t] at h₄
      linarith [H.moved i,H.moved j]
  obtain ⟨k,hk,_⟩ := approx 1 (by norm_num)
  obtain ⟨j,hj,hmin⟩ := Set.exists_min_image (N : Set (Fin n)) (fun k => length (Geometry.Basic.vsub p (d k)))
    N.finite_toSet ⟨k,hk⟩
  have hb : length (Geometry.Basic.vsub p (d j)) ≤ r := by
    by_contra! bad
    obtain ⟨k,hk,hl⟩ := approx ((length (Geometry.Basic.vsub p (d j))-r)/20) (by linarith)
    have hm := hmin k hk
    linarith
  refine ⟨j,hj,?_⟩
  change sqNorm (Geometry.Basic.vsub p (d j)) ≤ r^2
  rw [← length_sq]
  exact pow_le_pow_left₀ (length_nonneg _) hb 2

/-- Every competitor outside one designated original label is either a
true positive owner or one of ten specified high nonowners. This also
applies to the nine-shell case with one high deep point. -/
theorem original_one_deep {n : ℕ} {d : Fin n → Point} {r : ℝ}
    (hc : covers n d r) (hU : r≤(Root.cap : ℝ)) {j : Fin n}
    (high : ∀ k,k≠j → k∈DiskCovering.N29.Lower.Classification.NineDisk.touches d r ∨ 1-3*r≤length (d k)) :
    OneDeep d r j := by
  have sub : ∀ k∈deeps d r,k=j := by
    intro k hk
    by_contra hne
    have hh := Finset.mem_sdiff.mp hk
    rcases high k hne with ho | hs
    · exact DiskCovering.N29.Lower.Classification.NineDisk.mem_others.mp hh.1 ho
    · exact hh.2 (Finset.mem_filter.mpr ⟨hh.1,hs⟩)
  obtain ⟨k,hk,_⟩ := deep_at_origin hc hU
  have hsame : deeps d r={j} := by
    ext i
    simp only [Finset.mem_singleton]
    constructor
    · exact sub i
    · intro he
      rw [he,← sub k hk]; exact hk
  obtain ⟨i,hi⟩ := one_deep hc (cover_radius_pos hc) hU (by simp [hsame])
  have he := hi.sole.symm.trans hsame
  have hij : i=j := by simpa using he
  simpa [hij] using hi

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen
