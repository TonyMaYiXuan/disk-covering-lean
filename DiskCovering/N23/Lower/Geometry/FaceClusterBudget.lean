module

public import DiskCovering.N23.Lower.Geometry.BoundaryClusterBudget
public import DiskCovering.N23.Lower.Classification.B15AdjacentFanCluster

@[expose] public section

/-! A radius-4ρ cluster has at most half a turn of footprint because
ρ<1/4.  This weaker cap needs no radial information and therefore applies
to a genuine all-inner face witness as well. At most six remaining owner
disks cannot fill its complementary half-circle. -/
namespace DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover (adjacentFanOwners adjacentFanOwners_card adjacentFanOwners_close adjacentFanWitness adjacentFanWitness_radial arcsin_radius_lt_cap centralBoundary fanLength outsideCentral rho_quarter single_cluster_budget)
open DiskCovering.N23.Lower.Classification (StrictVoronoiCover)
open Root (gapCap)
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem no_radius_four_cluster (K : Finset (Fin D.B)) (hcount : D.B≤K.card+6)
    (w : Point)
    (hclose : ∀ j∈K,
      length (vsub (D.center (D.boundary.owner j)) w)≤3*D.rho) : False := by
  have h:=D.single_cluster_budget K w (4*D.rho)
    (by linarith [D.radius_nonneg]) (by linarith [D.rho_quarter])
    (by intro j hj;linarith [hclose j hj])
  have hhalf : Real.arcsin (4*D.rho)/Real.pi≤1/2 := by
    apply (div_le_iff₀ Real.pi_pos).2
    linarith [Real.arcsin_le_pi_div_two (4*D.rho)]
  have hn : D.B-K.card≤6 := by omega
  have hnR : ((D.B-K.card : ℕ) : ℝ)≤6 := by exact_mod_cast hn
  have h0 : 0≤Real.arcsin D.rho/Real.pi := by
    apply div_nonneg _ Real.pi_pos.le
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin D.radius_nonneg
  have hm:=mul_le_mul_of_nonneg_right hnR h0
  have ha:=D.arcsin_radius_lt_cap
  norm_num [gapCap] at ha
  linarith

theorem face_owner_cluster_close (f : D.Face) (K : Finset (Fin D.B))
    (hcontact : ∀ j∈K,∃ v∈f.val,VoronoiAdjacent D.center v (D.boundary.owner j))
    (j : Fin D.B) (hj : j∈K) :
    length (vsub (D.center (D.boundary.owner j)) (D.witness f))≤3*D.rho := by
  obtain ⟨v,hv,hadj⟩:=hcontact j hj
  have he:=DiskCovering.Geometry.Radial.BoundaryPathSpan.edge_length D.covering hadj
  have hw:=D.witness_rod_length f hv
  have ht:=length_vsub_triangle (D.center (D.boundary.owner j)) (D.center v) (D.witness f)
  rw [length_vsub_swap (D.center (D.boundary.owner j)) (D.center v),
    length_vsub_swap (D.center v) (D.witness f)] at ht
  linarith

theorem no_face_owner_cluster (f : D.Face) (K : Finset (Fin D.B))
    (hcount : D.B≤K.card+6)
    (hcontact : ∀ j∈K,∃ v∈f.val,VoronoiAdjacent D.center v (D.boundary.owner j)) : False :=
  (no_radius_four_cluster D) K hcount (D.witness f) ((face_owner_cluster_close D) f K hcontact)

/-- This B14 bound uses the actual union cardinality and is independent
of the outer-cap count or the number of shallow sites. -/
theorem b14_adjacent_fan_sum_le_five (hB : D.B=14)
    (hq : D.outsideCentral.card=0) (i : Fin D.centralBoundary.size) :
    D.fanLength i+D.fanLength (finRotate D.centralBoundary.size i)≤5 := by
  by_contra h
  have hc:=D.adjacentFanOwners_card hq i
  exact (no_radial_cluster D) (D.adjacentFanOwners hq i) (by omega)
    (D.adjacentFanWitness i) (D.adjacentFanWitness_radial i)
    (D.adjacentFanOwners_close hq i)

end
end DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
