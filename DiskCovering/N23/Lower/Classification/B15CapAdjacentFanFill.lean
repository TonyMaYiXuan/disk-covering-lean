module

public import DiskCovering.N23.Lower.Classification.B15AdjacentFanCluster
public import DiskCovering.N23.Lower.Classification.B15CapSupport
public import DiskCovering.N23.Lower.Geometry.PeriodicCapShortArcFill
public import DiskCovering.Geometry.Radial.RadialBoundaryAdjacency

@[expose] public section

/-! The missing original tip interval can be filled in a radial
cluster cap when both neighboring responsibility owners are in the
cluster. Only that assigned interval is added, never the full footprint
of the tip disk. The actual BoundaryCycle partition supplies the cover.
Applied to the two fans adjoining a cap-base fan, this improves their
length-sum bound to five on either side of that base.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover (radial_cluster_footprint)
open Root (gapCap gapCap_pos)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

/-- A cap containing every assigned interval of the owners in K,
together with the individual caps of the remaining original owners,
covers the circle. The owner is selected from the original increasing
turn partition, not from an arbitrary disk that happens to cover t.
-/
theorem assigned_arc_cap_budget (K : Finset (Fin D.B)) (c w : ℝ)
    (hc : c∈Set.Icc (0 : ℝ) 1) (hw : w∈Set.Icc (0 : ℝ) 1)
    (hK : ∀ o∈K,∀ t∈Set.Icc (D.boundary.turns o.castSucc) (D.boundary.turns o.succ),
      PeriodicCap c w t) :
    1≤w+((D.B-K.card : ℕ) : ℝ)*(gapCap : ℝ) := by
  let remaining := (Finset.univ : Finset (Fin D.B))\K
  let J := Fin 1 ⊕ {o // o∈remaining}
  let center : J→ℝ := Sum.elim (fun _=>c)
    (fun o=>DiskCovering.Geometry.CentralPatch.DiskRayCone.center (D.center (D.boundary.owner o.val)))
  let width : J→ℝ := Sum.elim (fun _=>w) (fun _=>(gapCap : ℝ))
  have hcenter (j : J) : center j∈Set.Icc (0 : ℝ) 1 := by
    cases j with
    | inl j => exact hc
    | inr j => exact DiskCovering.Geometry.CentralPatch.DiskRayCone.center_mem _
  have hwidth (j : J) : width j∈Set.Icc (0 : ℝ) 1 := by
    cases j with
    | inl j => exact hw
    | inr j => norm_num [width,gapCap]
  have hcover (t : ℝ) (_ht : t∈Set.Icc (0 : ℝ) 1) :
      ∃ j : J,PeriodicCap (center j) (width j) t := by
    obtain ⟨z,hlo,hhi⟩ := DiskCovering.N23.Lower.Geometry.PeriodicCapShortArcFill.shifted_into_period
      (D.boundary.turns 0) t
    have hlast : t+(z : ℝ)≤D.boundary.turns (Fin.last D.B) := by
      rw [D.boundary.period]
      exact hhi
    obtain ⟨o,hol,hor⟩ := D.boundary.exists_half_open_arc hlo hlast
    have hu : t+(z : ℝ)∈Set.Icc (D.boundary.turns o.castSucc) (D.boundary.turns o.succ) :=
      ⟨hol.le,hor⟩
    by_cases ho : o∈K
    · refine ⟨Sum.inl 0,?_⟩
      change PeriodicCap c w t
      exact (DiskCovering.N23.Lower.Geometry.PeriodicCapShortArcFill.add_int_iff c w t z).mp
        (hK o ho _ hu)
    · refine ⟨Sum.inr ⟨o,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ho⟩⟩,?_⟩
      have hcell := D.owns_closed_arc o (t+(z : ℝ)) hu
      have hrod := cell_distance_le D.covering hcell
      have hcap := DiskCovering.Geometry.Circle.UnitCircleCover.disk_footprint_cap D.radius_nonneg
        (by linarith [D.rho_quarter] : D.rho<1) hrod
      have hcap' := DiskCovering.Geometry.CentralPatch.DiskRayCone.periodicCap_mono D.arcsin_radius_lt_cap.le hcap
      change PeriodicCap (DiskCovering.Geometry.CentralPatch.DiskRayCone.center (D.center (D.boundary.owner o)))
        (gapCap : ℝ) t
      exact (DiskCovering.N23.Lower.Geometry.PeriodicCapShortArcFill.add_int_iff _ _ t z).mp hcap'
  have h := DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.one_le_sum_widths center width hcenter hwidth hcover
  have hcard : remaining.card=D.B-K.card := by
    dsimp only [remaining]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ K),
      Finset.card_univ,Fintype.card_fin]
  simpa only [J,width,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Fin.sum_univ_one,Finset.sum_const,Finset.card_univ,Fintype.card_coe,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_one,one_mul,hcard] using h

/-- The old radial-cluster footprint theorem is applied to one
specified covered unit point. This helper keeps its original owner.
-/
theorem radial_cluster_owner_point_cap (w : Point)
    (hw : 1-2*D.rho≤length w) (o : Fin D.B)
    (ho : length (vsub (D.center (D.boundary.owner o)) w)≤3*D.rho)
    {t : ℝ}
    (ht : sqDist (boundaryPoint t) (D.center (D.boundary.owner o))≤D.rho^2) :
    PeriodicCap (DiskCovering.Geometry.CentralPatch.DiskRayCone.center w) (43/100) t := by
  apply (DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.radial_cluster_footprint D) hw
  change sqNorm (vsub (boundaryPoint t) (D.center (D.boundary.owner o))) ≤ D.rho^2 at ht
  have hl := length_le_of_sq_le D.radius_nonneg ht
  have htri := length_vsub_triangle (boundaryPoint t)
    (D.center (D.boundary.owner o)) w
  have hs := length_sq (vsub (boundaryPoint t) w)
  change _=sqDist (boundaryPoint t) w at hs
  nlinarith [D.radius_nonneg,length_nonneg (vsub (boundaryPoint t) w)]

/-- Fill exactly one omitted assigned arc. Its first endpoint is
owned by a, its last endpoint by next tip. These original neighboring
owners lie in the radial cluster; the tip center is not constrained.
-/
theorem radial_cluster_filled_arc (K : Finset (Fin D.B)) (w : Point)
    (hw : 1-2*D.rho≤length w)
    (hclose : ∀ o∈K,length (vsub (D.center (D.boundary.owner o)) w)≤3*D.rho)
    (a tip : Fin D.B) (hnext : D.boundary.next a=tip)
    (ha : a∈K) (hn : D.boundary.next tip∈K)
    {t : ℝ}
    (ht : t∈Set.Icc (D.boundary.turns tip.castSucc) (D.boundary.turns tip.succ)) :
    PeriodicCap (DiskCovering.Geometry.CentralPatch.DiskRayCone.center w) (43/100) t := by
  have hleft := cell_distance_le D.covering (D.boundary.switch_cells a).1
  rw [D.boundary.switch_eq_next_start,hnext] at hleft
  have hright := cell_distance_le D.covering (D.boundary.switch_cells tip).2
  change sqDist (boundaryPoint (D.boundary.turns tip.succ))
    (D.center (D.boundary.owner (D.boundary.next tip)))≤D.rho^2 at hright
  have hlo := D.radial_cluster_owner_point_cap w hw a (hclose a ha) hleft
  have hhi := D.radial_cluster_owner_point_cap w hw (D.boundary.next tip)
    (hclose _ hn) hright
  have horder : D.boundary.turns tip.castSucc≤D.boundary.turns tip.succ := by
    have h := (Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) tip
    change 0<D.boundary.turns tip.succ-D.boundary.turns tip.castSucc at h
    linarith only [h]
  have hshort : D.boundary.turns tip.succ-D.boundary.turns tip.castSucc<1-(43/100 : ℝ) := by
    change (Energy.Analytic.RadialStrictVoronoiCover.arc D) tip<1-(43/100 : ℝ)
    exact (D.arc_lt_gapCap tip).trans (by norm_num [gapCap])
  exact DiskCovering.N23.Lower.Geometry.PeriodicCapShortArcFill.interval (by norm_num) horder hshort hlo hhi ht

/-- The original assigned-arc cover permits one missing interval to
be added to a radial cluster. Unlike a full disk-footprint assertion,
this conclusion requires only the two neighboring original owners.
-/
theorem filled_radial_cluster_budget (K : Finset (Fin D.B)) (w : Point)
    (hw : 1-2*D.rho≤length w)
    (hclose : ∀ o∈K,length (vsub (D.center (D.boundary.owner o)) w)≤3*D.rho)
    (a tip : Fin D.B) (hnext : D.boundary.next a=tip)
    (ha : a∈K) (hn : D.boundary.next tip∈K) :
    1≤(43/100 : ℝ)+((D.B-(insert tip K).card : ℕ) : ℝ)*(gapCap : ℝ) := by
  apply D.assigned_arc_cap_budget (insert tip K) (DiskCovering.Geometry.CentralPatch.DiskRayCone.center w) (43/100)
    (DiskCovering.Geometry.CentralPatch.DiskRayCone.center_mem w) (by norm_num)
  intro o ho t ht
  rcases Finset.mem_insert.mp ho with he | ho
  · subst o
    exact D.radial_cluster_filled_arc K w hw hclose a tip hnext ha hn ht
  · exact D.radial_cluster_owner_point_cap w hw o (hclose o ho)
      (cell_distance_le D.covering (D.owns_closed_arc o t ht))

/-- Eight assigned original owner arcs in the completed radial cap
leave at most seven original individual caps. The strict numerical
gap is the existing 0.0070919998 turn radial-cluster margin.
-/
theorem no_filled_radial_cluster (K : Finset (Fin D.B)) (w : Point)
    (hw : 1-2*D.rho≤length w)
    (hclose : ∀ o∈K,length (vsub (D.center (D.boundary.owner o)) w)≤3*D.rho)
    (a tip : Fin D.B) (hnext : D.boundary.next a=tip)
    (ha : a∈K) (hn : D.boundary.next tip∈K)
    (hcount : D.B≤(insert tip K).card+7) : False := by
  have h := D.filled_radial_cluster_budget K w hw hclose a tip hnext ha hn
  have hr : ((D.B-(insert tip K).card : ℕ) : ℝ)≤7 := by
    exact_mod_cast (show D.B-(insert tip K).card≤7 by omega)
  have hm := mul_le_mul_of_nonneg_right hr gapCap_pos.le
  have hfixed : (43/100 : ℝ)+7*(gapCap : ℝ)<1 := by norm_num [gapCap]
  linarith only [h,hm,hfixed]

namespace B15Ear
variable {D} (P : D.B15Ear)
include P

/-- Any adjacent pair of original fans containing both cap-base
owners has total fan length at most five. The eighth responsibility
arc would be the original cap tip, filled by its two true switches.
-/
theorem adjacent_fan_sum_le_five_of_base_owners (hq : D.outsideCentral.card=0)
    (e : Fin D.centralBoundary.size)
    (h₀ : P.index 0∈D.adjacentFanOwners hq e)
    (h₂ : P.index 2∈D.adjacentFanOwners hq e) :
    D.fanLength e+D.fanLength (finRotate D.centralBoundary.size e)≤5 := by
  by_contra hsum
  have hn₀ : D.boundary.next (P.index 0)=P.index 1 :=
    (D.boundary.next_eq_finRotate _).trans (P.index_next (0 : Fin 15)).symm
  have hn₁ : D.boundary.next (P.index 1)=P.index 2 :=
    (D.boundary.next_eq_finRotate _).trans (P.index_next (1 : Fin 15)).symm
  apply D.no_filled_radial_cluster (D.adjacentFanOwners hq e) (D.adjacentFanWitness e)
    (D.adjacentFanWitness_radial e) (D.adjacentFanOwners_close hq e)
    (P.index 0) (P.index 1) hn₀ h₀ (by simpa only [hn₁] using h₂)
  rw [Finset.card_insert_of_notMem (P.tip_not_in_adjacentFanOwners hq e),
    D.adjacentFanOwners_card,P.boundary]
  omega

/-- The two original cap-base endpoint owners belong to the
distinguished fan itself, so both adjoining fan pairs satisfy the
completed-cluster inequality. This does not assume selected charge
counts, zero repetition, or the base being in an end slot.
-/
theorem base_adjacent_fan_sums_le_five (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i))
    (hbase : P.fanOwner hq i k.castSucc=0) :
    D.fanLength (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary i)+D.fanLength i≤5 ∧
      D.fanLength i+D.fanLength (finRotate D.centralBoundary.size i)≤5 := by
  have hb := P.base_original_endpoints hq i k hbase
  have h₀ : P.index 0∈D.fanOwners hq i :=
    Finset.mem_image.mpr ⟨k.castSucc,Finset.mem_univ _,hb.1⟩
  have h₂ : P.index 2∈D.fanOwners hq i :=
    Finset.mem_image.mpr ⟨k.succ,Finset.mem_univ _,hb.2⟩
  have hprev : finRotate D.centralBoundary.size
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary i)=i :=
    (finRotate D.centralBoundary.size).apply_symm_apply i
  constructor
  · have h := P.adjacent_fan_sum_le_five_of_base_owners hq
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary i)
      (by apply Finset.mem_union_right; simpa only [hprev] using h₀)
      (by apply Finset.mem_union_right; simpa only [hprev] using h₂)
    simpa only [hprev] using h
  · exact P.adjacent_fan_sum_le_five_of_base_owners hq i
      (Finset.mem_union_left _ h₀) (Finset.mem_union_left _ h₂)

/-- In particular neither neighbor of a genuine three-step cap-base
fan is a three-fan. Both original neighboring fan lengths are at most
two, including the side of the omitted middle rim edge.
-/
theorem base_three_fan_neighbors_le_two (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i))
    (hbase : P.fanOwner hq i k.castSucc=0) (hlen : D.fanLength i=3) :
    D.fanLength (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary i)≤2 ∧
      D.fanLength (finRotate D.centralBoundary.size i)≤2 := by
  have h := P.base_adjacent_fan_sums_le_five hq i k hbase
  omega

end B15Ear
end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
