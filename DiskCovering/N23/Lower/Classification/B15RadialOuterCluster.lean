module

public import DiskCovering.N23.Lower.Classification.B15FourFansCaps
public import DiskCovering.N23.Lower.Classification.B15CapAdjacentFanFill
public import DiskCovering.N23.Lower.Classification.B15ShortCapOwners

@[expose] public section

/-! The original radial/outer cluster exclusion, separated from the
historical single-cap consumers. Only actual owner sets and witnesses
enter these general geometric results. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (gapCap)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Classification.B15ShortEars
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

private theorem arcsin_width_mem {r : ℝ} (hr : 0≤r) :
    Real.arcsin r/Real.pi∈Set.Icc (0 : ℝ) 1 := by
  have h0 : 0≤Real.arcsin r := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hr
  refine ⟨div_nonneg h0 Real.pi_pos.le,?_⟩
  apply (div_le_iff₀ Real.pi_pos).2
  linarith [Real.arcsin_le_pi_div_two r,Real.pi_pos]

/-- Both groups consist of original physical owners. In particular
the radial group here satisfies full owner-distance bounds; the tip
responsibility-only filling theorem is not used as a disk inclusion.
-/
theorem radial_outer_cluster_budget (K T : Finset (Fin D.B)) (w q : Point)
    (hw : 1-2*D.rho≤length w)
    (hK : ∀ o∈K,length (vsub (D.center (D.boundary.owner o)) w)≤3*D.rho)
    (hT : ∀ o∈T,length (vsub (D.center (D.boundary.owner o)) q)≤D.rho) :
    1≤(43/100 : ℝ)+Real.arcsin (2*D.rho)/Real.pi+
      ((D.B-(K∪T).card : ℕ) : ℝ)*(Real.arcsin D.rho/Real.pi) := by
  let remaining := (Finset.univ : Finset (Fin D.B))\(K∪T)
  let J := Fin 2 ⊕ {o // o∈remaining}
  let centers : J→Point := Sum.elim ![w,q] (fun o=>D.center (D.boundary.owner o.val))
  let widths : J→ℝ := Sum.elim ![43/100,Real.arcsin (2*D.rho)/Real.pi]
    (fun _=>Real.arcsin D.rho/Real.pi)
  have hwidth : ∀ j,widths j∈Set.Icc (0 : ℝ) 1 := by
    intro j
    cases j with
    | inl i =>
      fin_cases i
      · norm_num [widths]
      · exact arcsin_width_mem (by linarith [D.radius_nonneg] : 0≤2*D.rho)
    | inr i => exact arcsin_width_mem D.radius_nonneg
  have hcover : ∀ t∈Set.Icc (0 : ℝ) 1,
      ∃ j,DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (DiskCovering.Geometry.CentralPatch.DiskRayCone.center (centers j)) (widths j) t := by
    intro t _
    obtain ⟨o,ho⟩:=D.unit_circle_owner (boundaryPoint t) (boundaryPoint_sqNorm t)
    by_cases hoK : o∈K
    · refine ⟨Sum.inl 0,?_⟩
      exact D.radial_cluster_owner_point_cap w hw o (hK o hoK) ho
    · by_cases hoT : o∈T
      · refine ⟨Sum.inl 1,?_⟩
        have hnear : length (vsub (boundaryPoint t)
            (D.center (D.boundary.owner o)))≤D.rho :=
          length_le_of_sq_le D.radius_nonneg ho
        have htriangle:=length_vsub_triangle (boundaryPoint t)
          (D.center (D.boundary.owner o)) q
        have hrod:=hT o hoT
        have hnorm:=length_nonneg (vsub (boundaryPoint t) q)
        have hsquare:=length_sq (vsub (boundaryPoint t) q)
        have hsq : sqDist (boundaryPoint t) q≤(2*D.rho)^2 := by
          change sqNorm (vsub (boundaryPoint t) q)≤(2*D.rho)^2
          rw [←hsquare]
          exact (sq_le_sq₀ hnorm (by linarith [D.radius_nonneg] : 0≤2*D.rho)).mpr
            (by linarith only [hnear,htriangle,hrod])
        exact DiskCovering.Geometry.Circle.UnitCircleCover.disk_footprint_cap
          (by linarith [D.radius_nonneg] : 0≤2*D.rho)
          (by linarith [D.rho_quarter] : 2*D.rho<1) hsq
      · have hremaining : o∈remaining := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
          intro h
          rcases Finset.mem_union.mp h with h|h
          · exact hoK h
          · exact hoT h
        refine ⟨Sum.inr ⟨o,hremaining⟩,?_⟩
        exact DiskCovering.Geometry.Circle.UnitCircleCover.disk_footprint_cap D.radius_nonneg
          (by linarith [D.rho_quarter]) ho
  have h:=DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.one_le_sum_widths
    (fun j=>DiskCovering.Geometry.CentralPatch.DiskRayCone.center (centers j)) widths
    (fun j=>DiskCovering.Geometry.CentralPatch.DiskRayCone.center_mem (centers j)) hwidth hcover
  have hcard : remaining.card=D.B-(K∪T).card := by
    dsimp only [remaining]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,Fintype.card_fin]
  simpa [J,widths,Fintype.sum_sum_type,Fin.sum_univ_two,hcard] using h

theorem no_five_rest_radial_outer_clusters (K T : Finset (Fin D.B))
    (hrest : D.B-(K∪T).card≤5) (w q : Point)
    (hw : 1-2*D.rho≤length w)
    (hK : ∀ o∈K,length (vsub (D.center (D.boundary.owner o)) w)≤3*D.rho)
    (hT : ∀ o∈T,length (vsub (D.center (D.boundary.owner o)) q)≤D.rho) : False := by
  have hb:=D.radial_outer_cluster_budget K T w q hw hK hT
  have hn : ((D.B-(K∪T).card : ℕ) : ℝ)≤5 := by exact_mod_cast hrest
  have h0 : 0≤Real.arcsin D.rho/Real.pi := (arcsin_width_mem D.radius_nonneg).1
  have hm:=mul_le_mul_of_nonneg_right hn h0
  have ha:=D.arcsin_radius_lt_cap
  have ht:=D.arcsin_two_radius_lt
  have hfixed : (43/100 : ℝ)+1/6+5*(gapCap : ℝ)<1 := by norm_num [gapCap]
  linarith only [hb,hm,ha,ht,hfixed]

/-- The two clusters have seven and three distinct original owners.
The outer-face witness is the original OOO witness, not a new center
chosen to realize a replacement triangulation.
-/
theorem b15_adjacent_six_fans_meet_outer_face (hB : D.B=15)
    (hq : D.outsideCentral.card=0) (i : Fin D.centralBoundary.size)
    (hlen : D.fanLength i+D.fanLength (finRotate D.centralBoundary.size i)=6)
    (f : D.Face) (hf : f∈D.outerFaces) :
    ¬Disjoint (D.adjacentFanOwners hq i) (D.outerIndices f) := by
  intro hdis
  have hK : (D.adjacentFanOwners hq i).card=7 := by
    rw [D.adjacentFanOwners_card,hlen]
  have hT:=D.outerIndices_card f hf
  have hcount : D.B-((D.adjacentFanOwners hq i)∪D.outerIndices f).card≤5 := by
    rw [Finset.card_union_of_disjoint hdis,hK,hT,hB]
  exact D.no_five_rest_radial_outer_clusters
    (D.adjacentFanOwners hq i) (D.outerIndices f) hcount
    (D.adjacentFanWitness i) (D.witness f) (D.adjacentFanWitness_radial i)
    (D.adjacentFanOwners_close hq i) (fun o ho=>D.outerIndices_witness f ho)

theorem b15_adjacent_six_fans_meet_short_ear (hB : D.B=15)
    (hq : D.outsideCentral.card=0) (i : Fin D.centralBoundary.size)
    (hlen : D.fanLength i+D.fanLength (finRotate D.centralBoundary.size i)=6)
    {a : Fin D.B} (ha : a∈D.shortEarStarts) :
    ¬Disjoint (D.adjacentFanOwners hq i) (window a) := by
  obtain ⟨f,hf,hindices⟩:=(D.mem_shortEarStarts a).mp ha
  rw [←hindices]
  exact D.b15_adjacent_six_fans_meet_outer_face hB hq i hlen f hf

/-- Every actual short cap, for every cap count, meets such a seven-
owner fan cluster at exactly one of its two base endpoints. Its tip is
absent, and two base endpoints would fill an eighth assigned arc.
-/
theorem b15_adjacent_six_short_ear_single_endpoint (hB : D.B=15)
    (hq : D.outsideCentral.card=0) (i : Fin D.centralBoundary.size)
    (hlen : D.fanLength i+D.fanLength (finRotate D.centralBoundary.size i)=6)
    {a : Fin D.B} (ha : a∈D.shortEarStarts) :
    (a∈D.adjacentFanOwners hq i ∧ advance a 2∉D.adjacentFanOwners hq i) ∨
      (a∉D.adjacentFanOwners hq i ∧ advance a 2∈D.adjacentFanOwners hq i) := by
  let K:=D.adjacentFanOwners hq i
  have htip : advance a 1∉K := by
    intro ho
    rcases Finset.mem_union.mp ho with h|h
    · exact D.short_ear_tip_not_in_fan hq i ha h
    · exact D.short_ear_tip_not_in_fan hq _ ha h
  have hnext₀ : D.boundary.next a=advance a 1 := by
    simp only [D.boundary.next_eq_finRotate,advance,
      Function.iterate_succ_apply',Function.iterate_zero_apply]
  have hnext₁ : D.boundary.next (advance a 1)=advance a 2 := by
    simp only [D.boundary.next_eq_finRotate,advance,
      Function.iterate_succ_apply',Function.iterate_zero_apply]
  have hnotboth (h₀ : a∈K) (h₂ : advance a 2∈K) : False := by
    apply D.no_filled_radial_cluster K (D.adjacentFanWitness i)
      (D.adjacentFanWitness_radial i) (D.adjacentFanOwners_close hq i)
      a (advance a 1) hnext₀ h₀ (by simpa only [hnext₁] using h₂)
    rw [Finset.card_insert_of_notMem htip,D.adjacentFanOwners_card,hlen,hB]
  have hmeet:=D.b15_adjacent_six_fans_meet_short_ear hB hq i hlen ha
  obtain ⟨o,hoK,hoT⟩ : ∃ o,o∈K ∧ o∈window a := by
    by_contra hn
    exact hmeet (Finset.disjoint_left.mpr (fun o ho ht=>hn ⟨o,ho,ht⟩))
  have hwindow : window a={a,advance a 1,advance a 2} := by
    simp only [window,advance,Function.iterate_succ_apply',Function.iterate_zero_apply]
  rw [hwindow] at hoT
  simp only [Finset.mem_insert,Finset.mem_singleton] at hoT
  rcases hoT with rfl | rfl | rfl
  · exact Or.inl ⟨hoK,fun h=>hnotboth hoK h⟩
  · exact (htip hoK).elim
  · exact Or.inr ⟨fun h=>hnotboth h hoK,hoK⟩

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
