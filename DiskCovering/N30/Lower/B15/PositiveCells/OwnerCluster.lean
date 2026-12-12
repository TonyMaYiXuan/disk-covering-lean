module

public import DiskCovering.N30.Lower.Classification.NineShellCaps
public import DiskCovering.N30.Lower.Classification.ShortCapsFifteenBlock
meta import DiskCovering.N30.Lower.Classification.NineShellCaps
meta import DiskCovering.N30.Lower.Classification.ShortCapsFifteenBlock

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.OwnerCluster
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (unitDisk_iff)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le closest_cell_exists unitBoundaryCells)
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

private theorem single (c : Point) : Classification.NineShellCaps.Footprint c upperRadius 0.07 := by
  apply Classification.NineShellCaps.small_cap (by norm_num [upperRadius,upperRadiusQ])
    (by norm_num [upperRadius,upperRadiusQ]) (by constructor <;> norm_num) (H:=0.97593)
  · exact_mod_cast Classification.NineShellCaps.checked_cos (W:=0.07) (H:=0.97593) (by native_decide)
  · norm_num [upperRadius,upperRadiusQ]

private theorem joined (c : Point) : Classification.NineShellCaps.Footprint c (3*upperRadius) 0.229 := by
  apply Classification.NineShellCaps.small_cap (by norm_num [upperRadius,upperRadiusQ])
    (by norm_num [upperRadius,upperRadiusQ]) (by constructor <;> norm_num) (H:=0.754)
  · exact_mod_cast Classification.NineShellCaps.checked_cos (W:=0.229) (H:=0.754) (by native_decide)
  · norm_num [upperRadius,upperRadiusQ]

private theorem boundary_cover (t : ℝ) :
    ∃ j : Fin D.B,sqDist (boundaryPoint t) (D.center (D.boundary.owner j))≤D.rho^2 := by
  let : NeZero D.m:=⟨D.positive.ne'⟩
  have norm:=boundaryPoint_sqNorm t
  obtain ⟨v,hv⟩:=closest_cell_exists D.center (boundaryPoint t) ((unitDisk_iff _).mpr norm.le)
  have outer : v∈unitBoundaryCells D.center:=Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,_,norm,hv⟩
  obtain ⟨j,rfl⟩:=(D.boundary.owner_range v).mp outer
  exact ⟨j,cell_distance_le D.covering hv⟩

/-- A closed ball of radius two original radii holds at most three of the
fifteen boundary centers. Their boundary arcs inside the enlarged ball
are all charged to a single circular interval. -/
theorem at_most_three (hB : D.B=15) (hU : D.rho<upperRadius)
    (c : Point) (A : Finset (Fin D.B))
    (hit : ∀ i∈A,sqDist (D.center (D.boundary.owner i)) c≤(2*upperRadius)^2) : A.card≤3 := by
  let rest:=Finset.univ\A
  let J:=Fin 1 ⊕ {i // i∈rest}
  let ctr : J→Point:=Sum.elim (fun _=>c) (fun i=>D.center (D.boundary.owner i.val))
  let cap : J→ℝ:=Sum.elim (fun _=>0.229) (fun _=>0.07)
  have sum:=DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.one_le_sum_widths (fun i=>DiskCovering.Geometry.CentralPatch.DiskRayCone.center (ctr i)) cap
    (fun _=>DiskCovering.Geometry.CentralPatch.DiskRayCone.center_mem _) (fun i=>by cases i <;> constructor <;> norm_num [cap])
    (fun t _=>by
      obtain ⟨j,h⟩:=boundary_cover D t
      have tU : sqDist (boundaryPoint t) (D.center (D.boundary.owner j))≤upperRadius^2:=
        h.trans (pow_le_pow_left₀ D.radius_nonneg hU.le 2)
      by_cases ha : j∈A
      · have u : 0≤upperRadius:=by norm_num [upperRadius,upperRadiusQ]
        have big:=Classification.NineShellCaps.join_rods u (by linarith : 0≤2*upperRadius) tU (hit j ha)
        exact ⟨Sum.inl 0,joined _ t (by simpa only [ctr,Sum.elim_inl,show upperRadius+2*upperRadius=3*upperRadius by ring] using big)⟩
      · exact ⟨Sum.inr ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ha⟩⟩,single _ t tU⟩)
  have ne : 1≤(0.229:ℝ)+(rest.card:ℝ)*0.07 := by
    simpa [cap,J,Fintype.sum_sum_type,nsmul_eq_mul] using sum
  have card : rest.card+A.card=D.B:=by
    simpa only [rest,Finset.card_univ,Fintype.card_fin] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
  by_contra! hn
  have low : rest.card≤11:=by omega
  have bound : (rest.card:ℝ)≤11:=by exact_mod_cast low
  linarith only [bound,ne]

def adjacentOwners (v : Fin D.m) : Finset (Fin D.B) :=
  Finset.univ.filter (fun i => VoronoiAdjacent D.center v (D.boundary.owner i))

theorem neighbor_count (hB : D.B=15) (hU : D.rho<upperRadius) (v : Fin D.m) :
    (adjacentOwners D v).card≤3 := by
  apply at_most_three D hB hU (D.center v)
  intro i hi
  obtain ⟨_,p,hv,ho⟩:=(Finset.mem_filter.mp hi).2
  have a:=cell_distance_le D.covering ho
  rw [sqDist_swap] at a
  have pair:=Classification.NineShellCaps.join_rods D.radius_nonneg D.radius_nonneg a (cell_distance_le D.covering hv)
  apply pair.trans
  apply pow_le_pow_left₀ (add_nonneg D.radius_nonneg D.radius_nonneg) (by linarith only [hU.le]) 2

end
end DiskCovering.N30.Lower.B15.PositiveCells.OwnerCluster
