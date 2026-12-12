module

public import DiskCovering.N16.Lower.Classification.BoundaryArcs
public import DiskCovering.Geometry.UnitDiskVoronoi.OwnerIntervals

@[expose] public section

/-! The actual cyclic walk from sorted circle cuts and short contact arcs. -/

namespace DiskCovering.N16.Lower.Classification
open Root (radius)
open Geometry.Circle (CircularCap)
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular cross length length_nonneg length_sq no_bisector_tangent_to_unit_boundary sqNorm unitDisk_iff vsub)
open Geometry.UnitDiskVoronoi (PrivateWitnesses VoronoiCell cell_distance_le irredundant_cell_contains_cap unitBoundaryCells)

open DiskCovering.N16.Root
set_option maxHeartbeats 0

noncomputable def positiveBoundaryCells {m : ℕ} (centers : Fin m → Point)
    (lo hi : Fin m → ℝ) : Finset (Fin m) :=
  (unitBoundaryCells centers).filter (fun i => lo i < hi i)

/-- A compact finite interface for the boundary of a strict smaller cover.
The sorted cuts carry all pairwise ties, each open sector has one unique owner,
and the owner sequence closes across the identified turns 0 and 1. Positive
contact arcs inject into distinct sectors; point-only contacts remain attached
to cut events. -/
structure CyclicBoundaryOwnerWalk (m : ℕ) (r : ℝ)
    (centers : Fin m → Point) where
  count_positive : 0 < m
  count_at_most_sixteen : m ≤ 16
  cover : covers m centers r
  radius_below_candidate : r < radius
  private_witnesses : PrivateWitnesses centers r
  centers_in_disk : ∀ i, inUnitDisk (centers i)
  centers_injective : Function.Injective centers
  boundary_cells_lower : 11 ≤ (unitBoundaryCells centers).card
  boundary_cells_upper : (unitBoundaryCells centers).card ≤ 15
  arcLo : Fin m → ℝ
  arcHi : Fin m → ℝ
  arc_characterization : ∀ i, i ∈ unitBoundaryCells centers →
    arcLo i ≤ arcHi i ∧
    arcHi i - arcLo i < (boundaryArcTurns : ℝ) ∧
    ∀ u, (0 ≤ u ∧ u ≤ 1) →
      (VoronoiCell centers i (boundaryPoint u) ↔
        ∃ v ∈ Set.Icc (arcLo i) (arcHi i),
          v = u ∨ v = u+1 ∨ v+1 = u)
  cuts : List ℝ
  cuts_sorted : cuts.SortedLT
  cuts_exact : ∀ u, u ∈ cuts ↔
    u = 0 ∨ u = 1 ∨ u ∈ boundaryTieTurns centers
  cuts_lower : 12 ≤ cuts.length
  cuts_upper : cuts.length ≤ 62
  first_cut_zero : cuts.get ⟨0, by omega⟩ = 0
  last_cut_one : cuts.get ⟨cuts.length-1, by omega⟩ = 1
  gapOwner : Fin (cuts.length - 1) → Fin m
  gap_owner : ∀ (k : Fin (cuts.length - 1)) (hk : k.val + 1 < cuts.length) u,
    u ∈ Set.Ioo (cuts.get ⟨k.val, by omega⟩)
      (cuts.get ⟨k.val+1, by omega⟩) →
      VoronoiCell centers (gapOwner k) (boundaryPoint u)
  gap_owner_unique : ∀ (k : Fin (cuts.length - 1))
      (hk : k.val + 1 < cuts.length) {i j : Fin m},
    (∀ u, u ∈ Set.Ioo (cuts.get ⟨k.val, by omega⟩)
        (cuts.get ⟨k.val+1, by omega⟩) →
      VoronoiCell centers i (boundaryPoint u)) →
    (∀ u, u ∈ Set.Ioo (cuts.get ⟨k.val, by omega⟩)
        (cuts.get ⟨k.val+1, by omega⟩) →
      VoronoiCell centers j (boundaryPoint u)) → i = j
  gap_endpoints : ∀ (k : Fin (cuts.length - 1))
      (hk : k.val + 1 < cuts.length),
    VoronoiCell centers (gapOwner k)
      (boundaryPoint (cuts.get ⟨k.val, by omega⟩)) ∧
    VoronoiCell centers (gapOwner k)
      (boundaryPoint (cuts.get ⟨k.val+1, by omega⟩))
  adjacent_transition : ∀ k (hk : k + 2 < cuts.length),
    gapOwner ⟨k, by omega⟩ = gapOwner ⟨k+1, by omega⟩ ∨
      boundaryPoint (cuts.get ⟨k+1, by omega⟩) ∈
        boundaryTiePoints centers
  wrap_transition :
    gapOwner ⟨0, by omega⟩ = gapOwner ⟨cuts.length-2, by omega⟩ ∨
      boundaryPoint 0 ∈ boundaryTiePoints centers
  positive_count : 11 ≤ (positiveBoundaryCells centers arcLo arcHi).card
  positive_sector :
    {i : Fin m // i ∈ positiveBoundaryCells centers arcLo arcHi} →
      Fin (cuts.length - 1)
  positive_sector_injective : Function.Injective positive_sector
  positive_sector_owner : ∀ x,
    gapOwner (positive_sector x) = x.val
  zero_width_contacts_are_cuts : ∀ i, i ∈ unitBoundaryCells centers →
    arcLo i = arcHi i →
      ∃ u, u ∈ cuts ∧ VoronoiCell centers i (boundaryPoint u)
  boundary_cell_representation : ∀ i, i ∈ unitBoundaryCells centers →
    (∃ u, u ∈ cuts ∧ VoronoiCell centers i (boundaryPoint u)) ∨
    ∃ a b, a ∈ cuts ∧ b ∈ cuts ∧ a < b ∧
      ∀ u, u ∈ Set.Ioo a b → VoronoiCell centers i (boundaryPoint u)

/-- Construct the owner walk on the supplied normalized centers themselves.
In particular this preserves any general-position facts already proved for
those centers, instead of normalizing to a second unrelated subcover. -/
theorem normalized_cover_has_cyclic_boundary_owner_walk
    {m : ℕ} (d : Fin m → Point) {r : ℝ}
    (hm : 0 < m) (hmn : m ≤ 16)
    (hd : covers m d r) (hradius : r < radius)
    (hprivate : PrivateWitnesses d r) (hunit : ∀ i, inUnitDisk (d i))
    (hinj : Function.Injective d)
    (hBLower : 11 ≤ (unitBoundaryCells d).card)
    (hBUpper : (unitBoundaryCells d).card ≤ 15)
    (hnoReturn : ∀ i a b, sqNorm a=1 → sqNorm b=1 →
      VoronoiCell d i a → VoronoiCell d i b →
      ∀ x, CircularCap a b x → VoronoiCell d i x) :
    Nonempty (CyclicBoundaryOwnerWalk m r d) := by
  classical
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hfindArc (i : Fin m) : ∃ lo hi : ℝ,
      i ∈ unitBoundaryCells d →
        lo ≤ hi ∧ (-(1/10 : ℝ) ≤ lo ∧ hi ≤ 11/10) ∧
        hi-lo < (boundaryArcTurns : ℝ) ∧
        ∀ u, (0 ≤ u ∧ u ≤ 1) →
          (VoronoiCell d i (boundaryPoint u) ↔
            ∃ v ∈ Set.Icc lo hi, v=u ∨ v=u+1 ∨ v+1=u) := by
    by_cases hib : i ∈ unitBoundaryCells d
    · obtain ⟨lo,hi,hdata⟩ :=
        every_boundary_cell_has_cyclic_contact_arc d hd hradius hnoReturn hib
      exact ⟨lo,hi,fun _ => hdata⟩
    · exact ⟨0,0,fun h => False.elim (hib h)⟩
  choose lo hi hdata using hfindArc
  have harc : ∀ i, i ∈ unitBoundaryCells d →
      lo i ≤ hi i ∧ hi i-lo i < (boundaryArcTurns : ℝ) ∧
      ∀ u, (0 ≤ u ∧ u ≤ 1) →
        (VoronoiCell d i (boundaryPoint u) ↔
          ∃ v ∈ Set.Icc (lo i) (hi i), v=u ∨ v=u+1 ∨ v+1=u) := by
    intro i hib
    exact ⟨(hdata i hib).1,(hdata i hib).2.2⟩
  have hband : ∀ i, i ∈ unitBoundaryCells d →
      -(1/10 : ℝ) ≤ lo i ∧ hi i ≤ 11/10 :=
    fun i hib => (hdata i hib).2.1
  have hpositive := boundary_arc_positive_cells_card_ge_eleven
    d hd hradius lo hi harc hBUpper
  obtain ⟨cuts,hsorted,hcuts,hcutCount⟩ := boundaryTieTurns_sorted_cuts d hinj
  have hpointCount := boundaryTiePoints_ncard_le_twice_boundary_cells_of_arcs
    d hinj lo hi harc
  have hturnCount := boundaryTieTurns_ncard_le_twice_tiePoints d hinj
  have hcutupper : cuts.length ≤ 62 := by omega
  let P := (unitBoundaryCells d).filter (fun i => lo i < hi i)
  have hfindSector (x : {i : Fin m // i ∈ P}) :
      ∃ k : Fin cuts.length, ∃ hk : k.val+1 < cuts.length,
        ∀ u, u ∈ Set.Ioo (cuts.get k) (cuts.get ⟨k.val+1,hk⟩) →
          VoronoiCell d x.val (boundaryPoint u) := by
    have hx := Finset.mem_filter.mp x.prop
    obtain ⟨k,hk,howner⟩ := boundary_positive_arc_cell_owns_indexed_gap
      d cuts hsorted hcuts lo hi hband harc hx.1 hx.2
    exact ⟨⟨k,by omega⟩,hk,howner⟩
  choose sector hnext hsectorOwner using hfindSector
  have hsectorInj : Function.Injective sector := by
    intro x y hxy
    apply Subtype.ext
    have hyOwner : ∀ u, u ∈ Set.Ioo (cuts.get (sector x))
        (cuts.get ⟨(sector x).val+1,hnext x⟩) →
          VoronoiCell d y.val (boundaryPoint u) := by
      intro u hu
      apply hsectorOwner y u
      simpa [hxy] using hu
    exact boundary_sorted_cut_gap_owner_unique d cuts hsorted hcuts
      (sector x).val (hnext x) (hsectorOwner x) hyOwner
  let sectorGap : {i : Fin m // i ∈ P} → Fin (cuts.length-1) :=
    fun x => ⟨(sector x).val,by have h := hnext x; omega⟩
  have hsectorGapInj : Function.Injective sectorGap := by
    intro x y hxy
    apply hsectorInj
    have hval := congrArg Fin.val hxy
    exact Fin.ext (by simpa [sectorGap] using hval)
  have hcardBound := Fintype.card_le_of_injective sectorGap hsectorGapInj
  have hcutlower : 12 ≤ cuts.length := by
    have hsectorCount : 11 ≤ Fintype.card {i : Fin m // i ∈ P} := by
      rw [Fintype.card_coe]
      exact hpositive
    simp only [Fintype.card_fin] at hcardBound
    omega
  have hgapOwner : ∀ k (hk : k+1<cuts.length),
      ∃ i, ∀ u, u ∈ Set.Ioo (cuts.get ⟨k, by omega⟩)
          (cuts.get ⟨k+1, hk⟩) → VoronoiCell d i (boundaryPoint u) := by
    intro k hk
    exact boundary_sorted_cut_gap_owner d cuts hsorted hcuts k hk
  let owner : Fin (cuts.length-1) → Fin m := fun k =>
    Classical.choose (hgapOwner k.val (by omega))
  have howner : ∀ (k : Fin (cuts.length-1)) (hk : k.val+1<cuts.length) u,
      u ∈ Set.Ioo (cuts.get ⟨k.val, by omega⟩)
        (cuts.get ⟨k.val+1, by omega⟩) →
        VoronoiCell d (owner k) (boundaryPoint u) := by
    intro k hk u hu
    have hs := Classical.choose_spec (hgapOwner k.val hk)
    simpa [owner] using hs u (by simpa using hu)
  have hownerUnique : ∀ (k : Fin (cuts.length-1)) (hk : k.val+1<cuts.length)
      {i j : Fin m},
      (∀ u, u ∈ Set.Ioo (cuts.get ⟨k.val, by omega⟩)
        (cuts.get ⟨k.val+1, by omega⟩) →
        VoronoiCell d i (boundaryPoint u)) →
      (∀ u, u ∈ Set.Ioo (cuts.get ⟨k.val, by omega⟩)
        (cuts.get ⟨k.val+1, by omega⟩) →
        VoronoiCell d j (boundaryPoint u)) → i=j := by
    intro k hk i j hi hj
    exact boundary_sorted_cut_gap_owner_unique d cuts hsorted hcuts
      k.val hk (by simpa using hi) (by simpa using hj)
  have hownerEnds : ∀ (k : Fin (cuts.length-1)) (hk : k.val+1<cuts.length),
      VoronoiCell d (owner k)
        (boundaryPoint (cuts.get ⟨k.val, by omega⟩)) ∧
      VoronoiCell d (owner k)
        (boundaryPoint (cuts.get ⟨k.val+1, by omega⟩)) := by
    intro k hk
    have hab : cuts.get ⟨k.val, by omega⟩ <
        cuts.get ⟨k.val+1, by omega⟩ := by
      have hlt := hsorted.getElem_lt_getElem_of_lt
        (i:=k.val) (j:=k.val+1) (hi:=by omega) (hj:=by omega) (by omega)
      simpa using hlt
    exact boundary_gap_owner_touches_endpoints d hab (owner k)
      (by simpa using howner k hk)
  have hfirstCut : cuts.get ⟨0, by omega⟩ = 0 := by
    have hzero : (0:ℝ)∈cuts := (hcuts 0).2 (Or.inl rfl)
    obtain ⟨j,hj⟩ := (List.exists_mem_iff_get (p := fun x : ℝ => x=0)).mp
      ⟨0,hzero,rfl⟩
    have hfirstMem : cuts.get ⟨0, by omega⟩∈cuts := List.get_mem cuts _
    have hfirstBounds : cuts.get ⟨0, by omega⟩∈Set.Icc (0:ℝ) 1 := by
      rcases (hcuts _).mp hfirstMem with h0|h1|htie
      · rw [h0]; norm_num
      · rw [h1]; norm_num
      · exact htie.1
    by_cases hj0 : j.val=0
    · have hidx : (⟨0,by omega⟩ : Fin cuts.length)=j := by
        apply Fin.ext
        simpa using hj0.symm
      simpa [hidx] using hj
    · have hjpos : 0<j.val := Nat.pos_of_ne_zero hj0
      have hlt := hsorted.getElem_lt_getElem_of_lt
        (i:=0) (j:=j.val) (hi:=by omega) (hj:=j.isLt) hjpos
      have hlt' : cuts.get ⟨0,by omega⟩ < 0 := by
        have hltGet : cuts.get ⟨0,by omega⟩ < cuts.get j := by
          simpa using hlt
        rw [hj] at hltGet
        exact hltGet
      linarith [hfirstBounds.1]
  have hlastCut : cuts.get ⟨cuts.length-1, by omega⟩ = 1 := by
    have hone : (1:ℝ)∈cuts := (hcuts 1).2 (Or.inr (Or.inl rfl))
    obtain ⟨j,hj⟩ := (List.exists_mem_iff_get (p := fun x : ℝ => x=1)).mp
      ⟨1,hone,rfl⟩
    have hlastMem : cuts.get ⟨cuts.length-1, by omega⟩∈cuts :=
      List.get_mem cuts _
    have hlastBounds : cuts.get ⟨cuts.length-1, by omega⟩∈Set.Icc (0:ℝ) 1 := by
      rcases (hcuts _).mp hlastMem with h0|h1|htie
      · rw [h0]; norm_num
      · rw [h1]; norm_num
      · exact htie.1
    by_cases hjlast : j.val=cuts.length-1
    · have hidx : (⟨cuts.length-1,by omega⟩ : Fin cuts.length)=j := by
        apply Fin.ext
        exact hjlast.symm
      simpa [hidx] using hj
    · have hjlt : j.val<cuts.length-1 := by omega
      have hlt := hsorted.getElem_lt_getElem_of_lt
        (i:=j.val) (j:=cuts.length-1) (hi:=j.isLt) (hj:=by omega) hjlt
      have hgt' : 1<cuts.get ⟨cuts.length-1,by omega⟩ := by
        have hltGet : cuts.get j < cuts.get ⟨cuts.length-1,by omega⟩ := by
          simpa using hlt
        rw [hj] at hltGet
        exact hltGet
      linarith [hlastBounds.2]
  have hadjacent : ∀ k (hk : k+2<cuts.length),
      owner ⟨k,by omega⟩=owner ⟨k+1,by omega⟩ ∨
      boundaryPoint (cuts.get ⟨k+1,by omega⟩)∈boundaryTiePoints d := by
    intro k hk
    have hkleft : k+1<cuts.length := by omega
    have hkright : k+2<cuts.length := hk
    have hleft := hownerEnds (⟨k,by omega⟩ : Fin (cuts.length-1)) hkleft
    have hright := hownerEnds (⟨k+1,by omega⟩ : Fin (cuts.length-1)) hkright
    by_cases heq : owner ⟨k,by omega⟩=owner ⟨k+1,by omega⟩
    · exact Or.inl heq
    · exact Or.inr (boundaryTiePoints_of_two_cells d heq
        (boundaryPoint_sqNorm _) hleft.2 hright.1)
  have hwrap : owner ⟨0,by omega⟩=owner ⟨cuts.length-2,by omega⟩ ∨
      boundaryPoint 0∈boundaryTiePoints d := by
    have hfirst := hownerEnds (⟨0,by omega⟩ : Fin (cuts.length-1)) (by omega)
    have hlast := hownerEnds
      (⟨cuts.length-2,by omega⟩ : Fin (cuts.length-1)) (by omega)
    by_cases heq : owner ⟨0,by omega⟩=owner ⟨cuts.length-2,by omega⟩
    · exact Or.inl heq
    · have hlastAtZero : VoronoiCell d (owner ⟨cuts.length-2,by omega⟩)
          (boundaryPoint 0) := by
        have h := hlast.2
        have hidxValue : cuts.length-2+1 = cuts.length-1 := by omega
        have hidx : (⟨cuts.length-2+1, by omega⟩ : Fin cuts.length) =
            ⟨cuts.length-1, by omega⟩ := Fin.ext hidxValue
        rw [hidx, hlastCut] at h
        have hperiod : boundaryPoint 1=boundaryPoint 0 := by
          simpa using boundaryPoint_period_one 0
        rw [hperiod] at h
        exact h
      have hfirstAtZero : VoronoiCell d (owner ⟨0,by omega⟩)
          (boundaryPoint 0) := by
        have h := hfirst.1
        rw [hfirstCut] at h
        exact h
      exact Or.inr (boundaryTiePoints_of_two_cells d (Ne.symm heq)
        (boundaryPoint_sqNorm 0) hlastAtZero hfirstAtZero)
  let gapSector : {i : Fin m // i∈positiveBoundaryCells d lo hi} →
      Fin (cuts.length-1) := fun x => ⟨(sector x).val, by have := hnext x; omega⟩
  have hgapSectorInj : Function.Injective gapSector := by
    intro x y hxy
    apply hsectorInj
    apply Fin.ext
    have hval := congrArg Fin.val hxy
    simpa [gapSector] using hval
  have hsectorOwn : ∀ x,
      owner (gapSector x)=x.val := by
    intro x
    have hxnext := hnext x
    have hsecOwn := hsectorOwner x
    have hownerX : ∀ u, u∈Set.Ioo (cuts.get (sector x))
        (cuts.get ⟨(sector x).val+1,hxnext⟩) →
        VoronoiCell d x.val (boundaryPoint u) := hsecOwn
    have hownerGap := howner ⟨(sector x).val, by omega⟩ (by omega)
    have heq := hownerUnique (gapSector x) (by omega) hownerX hownerGap
    exact heq.symm
  have hcellRep : ∀ i, i∈unitBoundaryCells d →
      (∃ u, u∈cuts ∧ VoronoiCell d i (boundaryPoint u)) ∨
      ∃ a b, a∈cuts ∧ b∈cuts ∧ a<b ∧
        ∀ u, u∈Set.Ioo a b → VoronoiCell d i (boundaryPoint u) := by
    intro i hi
    exact boundary_cell_is_cut_contact_or_gap_owner d cuts hcuts hi
  have hzeroCut : ∀ i, i∈unitBoundaryCells d → lo i=hi i →
      ∃ u, u∈cuts ∧ VoronoiCell d i (boundaryPoint u) := by
    intro i hib hdeg
    exact boundary_zero_width_arc_cell_is_cut_contact d cuts hcuts lo hi harc hib hdeg
  refine ⟨{
    count_positive := hm
    count_at_most_sixteen := hmn
    cover := hd
    radius_below_candidate := hradius
    private_witnesses := hprivate
    centers_in_disk := hunit
    centers_injective := hinj
    boundary_cells_lower := hBLower
    boundary_cells_upper := hBUpper
    arcLo := lo
    arcHi := hi
    arc_characterization := harc
    cuts := cuts
    cuts_sorted := hsorted
    cuts_exact := hcuts
    cuts_lower := hcutlower
    cuts_upper := hcutupper
    first_cut_zero := hfirstCut
    last_cut_one := hlastCut
    gapOwner := owner
    gap_owner := howner
    gap_owner_unique := hownerUnique
    gap_endpoints := hownerEnds
    adjacent_transition := hadjacent
    wrap_transition := hwrap
    positive_count := hpositive
    positive_sector := gapSector
    positive_sector_injective := hgapSectorInj
    positive_sector_owner := hsectorOwn
    zero_width_contacts_are_cuts := hzeroCut
    boundary_cell_representation := hcellRep
  }⟩

/-- Every strict N=16 counterexample gives a closed cyclic walk of unique
boundary-sector owners, with all ties retained and at least eleven distinct
positive sectors. -/
theorem small_cover_has_cyclic_boundary_owner_walk
    {centers : Fin 16 → Point} {r : ℝ}
    (hcover : covers 16 centers r) (hradius : r < radius) :
    ∃ m : ℕ, ∃ d : Fin m → Point,
      Nonempty (CyclicBoundaryOwnerWalk m r d) := by
  obtain ⟨m,hm,hmn,d,hd,hprivate,hunit,hinj,hBLower,hBUpper,hnoReturn⟩ :=
    small_cover_reduces_with_11_to_15_boundary_cells hcover hradius
  exact ⟨m,d,normalized_cover_has_cyclic_boundary_owner_walk d hm hmn
    hd hradius hprivate hunit hinj hBLower hBUpper hnoReturn⟩

/-- The generic perturbation and boundary walk refer to exactly the same
centers. All later no-boundary-circumcenter and trivalence lemmas can therefore
be applied to this walk from an arbitrary original strict counterexample. -/
theorem arbitrary_strict_cover_has_general_position_owner_walk
    {centers : Fin 16 → Point} {r : ℝ}
    (hcover : covers 16 centers r) (hradius : r < radius) :
    ∃ (m : ℕ) (ρ : ℝ) (d : Fin m → Point),
      r < ρ ∧ ρ < radius ∧ Nonempty (CyclicBoundaryOwnerWalk m ρ d) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k →
        SitePerturbationCurve.orientation (d i) (d j) (d k) ≠ 0) ∧
      (∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        ¬ FourPointCocircular (d i) (d j) (d k) (d l)) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k →
        ¬ BoundaryCircumcenter (d i) (d j) (d k)) := by
  obtain ⟨m,ρ,d,hm,hmn,hrρ,hρradius,hd,hprivate,hunit,hinj,
    hBLower,hBUpper,hnoThree,hnoFour,hnoBoundary,hnoReturn⟩ :=
      arbitrary_strict_cover_has_general_position_subcover hcover hradius
  exact ⟨m,ρ,d,hrρ,hρradius,
    normalized_cover_has_cyclic_boundary_owner_walk d hm hmn hd hρradius
      hprivate hunit hinj hBLower hBUpper hnoReturn,
    hnoThree,hnoFour,hnoBoundary⟩

/-- A change of sector owner gives the two original disk centers a common
boundary point and exact radius bounds there. This is the center-side rod
fact carried by every nontrivial step of the finite owner walk. -/
theorem CyclicBoundaryOwnerWalk.transition_has_shared_radius_point
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (k : ℕ) (hk : k+2<model.cuts.length) :
    model.gapOwner ⟨k, by omega⟩ = model.gapOwner ⟨k+1, by omega⟩ ∨
      (boundaryPoint (model.cuts.get ⟨k+1, by omega⟩) ∈
          boundaryTiePoints centers ∧
        sqDist (boundaryPoint (model.cuts.get ⟨k+1, by omega⟩))
          (centers (model.gapOwner ⟨k, by omega⟩)) ≤ r^2 ∧
        sqDist (boundaryPoint (model.cuts.get ⟨k+1, by omega⟩))
          (centers (model.gapOwner ⟨k+1, by omega⟩)) ≤ r^2) := by
  rcases model.adjacent_transition k hk with heq | htie
  · exact Or.inl heq
  · right
    have hleft := model.gap_endpoints
      (⟨k, by omega⟩ : Fin (model.cuts.length-1)) (by omega)
    have hright := model.gap_endpoints
      (⟨k+1, by omega⟩ : Fin (model.cuts.length-1)) (by omega)
    exact ⟨htie,
      cell_distance_le model.cover hleft.2,
      cell_distance_le model.cover hright.1⟩

/-- A boundary Voronoi contact gives the actual auxiliary rod bound, in the
length convention used by `CaseRealization`. -/
theorem CyclicBoundaryOwnerWalk.contact_rod_length_le_radius
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    {i : Fin m} {p : Point}
    (hcell : VoronoiCell centers i p) :
    length (vsub p (centers i)) ≤ r := by
  have hsq : sqDist p (centers i) ≤ r^2 := cell_distance_le model.cover hcell
  have hlength : length (vsub p (centers i))^2 =
      sqDist p (centers i) := by
    rw [length_sq]
    dsimp [sqDist, sqNorm, vsub]
  have hnonneg : 0 ≤ length (vsub p (centers i)) := length_nonneg _
  have hr : 0 ≤ r := model.cover.1
  nlinarith

/-- Each genuine change of boundary-sector owner contributes both required
contact rods at the same tie point. This is exactly the local boundary part
of the auxiliary realization input. -/
theorem CyclicBoundaryOwnerWalk.transition_contact_rods_le_radius
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (k : ℕ) (hk : k+2<model.cuts.length) :
    model.gapOwner ⟨k, by omega⟩ = model.gapOwner ⟨k+1, by omega⟩ ∨
      (let p := boundaryPoint (model.cuts.get ⟨k+1, by omega⟩)
       p ∈ boundaryTiePoints centers ∧
       length (vsub p (centers (model.gapOwner ⟨k, by omega⟩))) ≤ r ∧
       length (vsub p (centers (model.gapOwner ⟨k+1, by omega⟩))) ≤ r) := by
  rcases model.transition_has_shared_radius_point k hk with heq | ⟨htie, hleft, hright⟩
  · exact Or.inl heq
  · let p := boundaryPoint (model.cuts.get ⟨k+1, by omega⟩)
    have hleftCell : VoronoiCell centers (model.gapOwner ⟨k, by omega⟩) p := by
      exact (model.gap_endpoints ⟨k, by omega⟩ (by omega)).2
    have hrightCell : VoronoiCell centers (model.gapOwner ⟨k+1, by omega⟩) p := by
      exact (model.gap_endpoints ⟨k+1, by omega⟩ (by omega)).1
    have hleftRod := model.contact_rod_length_le_radius hleftCell
    have hrightRod := model.contact_rod_length_le_radius hrightCell
    exact Or.inr ⟨htie, hleftRod, hrightRod⟩

/-- The identified 0/1 cut is governed by the same exact contact-rod rule as
an interior owner change. -/
theorem CyclicBoundaryOwnerWalk.wrap_contact_rods_le_radius
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) :
    model.gapOwner ⟨0, by have h := model.cuts_lower; omega⟩ =
        model.gapOwner ⟨model.cuts.length-2, by have h := model.cuts_lower; omega⟩ ∨
      (boundaryPoint 0 ∈ boundaryTiePoints centers ∧
       length (vsub (boundaryPoint 0)
          (centers (model.gapOwner ⟨0, by have h := model.cuts_lower; omega⟩))) ≤ r ∧
       length (vsub (boundaryPoint 0)
          (centers (model.gapOwner ⟨model.cuts.length-2,
            by have h := model.cuts_lower; omega⟩))) ≤ r) := by
  rcases model.wrap_transition with heq | htie
  · exact Or.inl heq
  · have hlen : 12 ≤ model.cuts.length := model.cuts_lower
    have hfirst := model.gap_endpoints ⟨0, by omega⟩ (by omega)
    have hlast := model.gap_endpoints
      ⟨model.cuts.length-2, by omega⟩ (by omega)
    have hfirstCell : VoronoiCell centers (model.gapOwner ⟨0, by omega⟩)
        (boundaryPoint 0) := by
      rw [model.first_cut_zero] at hfirst
      exact hfirst.1
    have hlastCell : VoronoiCell centers (model.gapOwner ⟨model.cuts.length-2, by omega⟩)
        (boundaryPoint 0) := by
      have h := hlast.2
      have hidxval : model.cuts.length-2+1 = model.cuts.length-1 := by
        omega
      have hidx : (⟨model.cuts.length-2+1, by omega⟩ : Fin model.cuts.length) =
          ⟨model.cuts.length-1, by omega⟩ := Fin.ext hidxval
      rw [hidx, model.last_cut_one] at h
      have hperiod : boundaryPoint 1 = boundaryPoint 0 := by
        simpa using boundaryPoint_period_one 0
      rw [hperiod] at h
      exact h
    exact Or.inr ⟨htie,
      model.contact_rod_length_le_radius hfirstCell,
      model.contact_rod_length_le_radius hlastCell⟩

/-- If adjacent linear sectors really change owner, their shared cut is a tie
and the two rods to the two centers satisfy the exact radius bound. -/
theorem CyclicBoundaryOwnerWalk.owner_change_contact_rods_le_radius
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (k : ℕ) (hk : k+2<model.cuts.length)
    (hchange : model.gapOwner ⟨k, by omega⟩ ≠
        model.gapOwner ⟨k+1, by omega⟩) :
    let p := boundaryPoint (model.cuts.get ⟨k+1, by omega⟩)
    p ∈ boundaryTiePoints centers ∧
      length (vsub p (centers (model.gapOwner ⟨k, by omega⟩))) ≤ r ∧
      length (vsub p (centers (model.gapOwner ⟨k+1, by omega⟩))) ≤ r := by
  rcases model.transition_contact_rods_le_radius k hk with heq | hrods
  · exact (hchange heq).elim
  · exact hrods

/-- The same change-of-owner rod bound holds at the identified circular seam. -/
theorem CyclicBoundaryOwnerWalk.wrap_owner_change_contact_rods_le_radius
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hchange : model.gapOwner ⟨0, by have h := model.cuts_lower; omega⟩ ≠
        model.gapOwner ⟨model.cuts.length-2,
          by have h := model.cuts_lower; omega⟩) :
    boundaryPoint 0 ∈ boundaryTiePoints centers ∧
      length (vsub (boundaryPoint 0)
        (centers (model.gapOwner ⟨0, by have h := model.cuts_lower; omega⟩))) ≤ r ∧
      length (vsub (boundaryPoint 0)
        (centers (model.gapOwner ⟨model.cuts.length-2,
          by have h := model.cuts_lower; omega⟩))) ≤ r := by
  rcases model.wrap_contact_rods_le_radius with heq | hrods
  · exact (hchange heq).elim
  · exact hrods

/-- The normalized cyclic model retains the private-point hypothesis needed
for the geometric no-return lemma; the cap-containment property is derived
from its actual strict cover and unit-disk centers. -/
theorem CyclicBoundaryOwnerWalk.cell_no_return
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) :
    ∀ i a b, sqNorm a=1 → sqNorm b=1 →
      VoronoiCell centers i a → VoronoiCell centers i b →
      ∀ x, CircularCap a b x → VoronoiCell centers i x := by
  have : NeZero m := ⟨Nat.ne_of_gt model.count_positive⟩
  have hrsmall : r^2 < 1 := by
    have hr : 0≤r := model.cover.1
    nlinarith [model.radius_below_candidate, radius_twice_lt_one]
  exact irredundant_cell_contains_cap model.cover model.private_witnesses
    model.centers_in_disk hrsmall

theorem CyclicBoundaryOwnerWalk.cell_on_short_turn_interval
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin m) {u v : ℝ} (hspan : v-u≤1/2)
    (hcellU : VoronoiCell centers i (boundaryPoint u))
    (hcellV : VoronoiCell centers i (boundaryPoint v)) :
    ∀ x, x∈Set.Icc u v → VoronoiCell centers i (boundaryPoint x) := by
  intro x hx
  exact model.cell_no_return i (boundaryPoint u) (boundaryPoint v)
    (boundaryPoint_sqNorm u) (boundaryPoint_sqNorm v) hcellU hcellV
    (boundaryPoint x)
    (boundaryPoint_short_arc_cap hx.1 hx.2 hspan)

private theorem CyclicBoundaryOwnerWalk.cut_get_le
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    {j k : ℕ} (hj : j<model.cuts.length) (hk : k<model.cuts.length)
    (hjk : j≤k) :
    model.cuts.get ⟨j,hj⟩≤model.cuts.get ⟨k,hk⟩ := by
  by_cases heq : j=k
  · subst k
    rfl
  · have hlt : j<k := lt_of_le_of_ne hjk heq
    have h := model.cuts_sorted.getElem_lt_getElem_of_lt
      (i:=j) (j:=k) (hi:=hj) (hj:=hk) hlt
    exact le_of_lt (by simpa using h)

private theorem CyclicBoundaryOwnerWalk.cut_get_bounds
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (j : ℕ) (hj : j<model.cuts.length) :
    model.cuts.get ⟨j,hj⟩∈Set.Icc (0:ℝ) 1 := by
  have hmem : model.cuts.get ⟨j,hj⟩∈model.cuts := List.get_mem _ _
  rcases model.cuts_exact _ |>.mp hmem with heq | heq | hturn
  · rw [heq]
    norm_num
  · rw [heq]
    norm_num
  · exact hturn.1

/-- A cell cannot disappear from the cut-gap owner sequence and reappear as a
separate linear block: its short circular contact arc forces one of the two
cyclic paths between any two of its sectors to keep the same owner. -/
theorem CyclicBoundaryOwnerWalk.same_owner_gaps_form_cyclic_interval
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (k l : ℕ) (hk : k+1<model.cuts.length)
    (hl : l+1<model.cuts.length) (hkl : k<l)
    (i : Fin m)
    (hki : model.gapOwner ⟨k,by omega⟩=i)
    (hli : model.gapOwner ⟨l,by omega⟩=i) :
    (∀ j (_hkj : k<j) (_hjl : j<l) (hjvalid : j+1<model.cuts.length),
      model.gapOwner ⟨j,by omega⟩=i) ∨
    ((∀ j (_hjk : j<k) (hjvalid : j+1<model.cuts.length),
        model.gapOwner ⟨j,by omega⟩=i) ∧
      (∀ j (_hlj : l<j) (hjvalid : j+1<model.cuts.length),
        model.gapOwner ⟨j,by omega⟩=i)) :=
  Geometry.UnitDiskVoronoi.same_owner_gaps_form_cyclic_interval
    model.cuts model.cuts_sorted model.cut_get_bounds model.gapOwner
    model.gap_owner model.gap_owner_unique (model.cell_on_short_turn_interval)
    k l hk hl hkl i hki hli

/-- An open sector owner must have a positive-width boundary contact arc;
point-only cells can occur at cuts but cannot own an open interval. -/
theorem CyclicBoundaryOwnerWalk.gap_owner_has_positive_arc
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (k : Fin (model.cuts.length-1))
    (hk : k.val+1<model.cuts.length) :
    model.gapOwner k ∈ positiveBoundaryCells centers model.arcLo model.arcHi := by
  let a := model.cuts.get ⟨k.val,by omega⟩
  let b := model.cuts.get ⟨k.val+1,hk⟩
  have hab : a<b := by
    have h := model.cuts_sorted.getElem_lt_getElem_of_lt
      (i:=k.val) (j:=k.val+1) (hi:=by omega) (hj:=by omega) (by omega)
    simpa [a,b] using h
  have ha := model.cut_get_bounds k.val (by omega)
  have hb := model.cut_get_bounds (k.val+1) (by omega)
  change a∈Set.Icc (0:ℝ) 1 at ha
  change b∈Set.Icc (0:ℝ) 1 at hb
  let u := (2*a+b)/3
  let v := (a+2*b)/3
  have huOpen : u∈Set.Ioo a b := by
    constructor <;> dsimp [u] <;> nlinarith
  have hvOpen : v∈Set.Ioo a b := by
    constructor <;> dsimp [v] <;> nlinarith
  have huv : u<v := by dsimp [u,v]; nlinarith [hab]
  have huBounds : 0≤u ∧ u≤1 := by
    constructor <;> dsimp [u] <;> nlinarith [ha.1,hb.1,hb.2]
  have hvBounds : 0≤v ∧ v≤1 := by
    constructor <;> dsimp [v] <;> nlinarith [ha.1,hb.1,hb.2]
  have hcellU := model.gap_owner k hk u (by simpa [a,b] using huOpen)
  have hcellV := model.gap_owner k hk v (by simpa [a,b] using hvOpen)
  have hi : model.gapOwner k∈unitBoundaryCells centers := by
    simp only [unitBoundaryCells,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨boundaryPoint u,boundaryPoint_sqNorm u,hcellU⟩
  have hArc := model.arc_characterization (model.gapOwner k) hi
  by_cases hpositive : model.arcLo (model.gapOwner k)<
      model.arcHi (model.gapOwner k)
  · exact Finset.mem_filter.mpr ⟨hi,hpositive⟩
  · have hdeg : model.arcLo (model.gapOwner k)=model.arcHi (model.gapOwner k) :=
      le_antisymm hArc.1 (le_of_not_gt hpositive)
    obtain ⟨wu,hwu,hshiftU⟩ := (hArc.2.2 u huBounds).1 hcellU
    obtain ⟨wv,hwv,hshiftV⟩ := (hArc.2.2 v hvBounds).1 hcellV
    have hwuEq : wu=model.arcLo (model.gapOwner k) := by
      rcases hwu with ⟨hlo,hhi⟩
      rw [← hdeg] at hhi
      exact le_antisymm hhi hlo
    have hwvEq : wv=model.arcLo (model.gapOwner k) := by
      rcases hwv with ⟨hlo,hhi⟩
      rw [← hdeg] at hhi
      exact le_antisymm hhi hlo
    have hpointU : boundaryPoint u=
        boundaryPoint (model.arcLo (model.gapOwner k)) := by
      calc
        boundaryPoint u=boundaryPoint wu :=
          (boundaryPoint_eq_of_turn_shift hshiftU).symm
        _=boundaryPoint (model.arcLo (model.gapOwner k)) := by rw [hwuEq]
    have hpointV : boundaryPoint v=
        boundaryPoint (model.arcLo (model.gapOwner k)) := by
      calc
        boundaryPoint v=boundaryPoint wv :=
          (boundaryPoint_eq_of_turn_shift hshiftV).symm
        _=boundaryPoint (model.arcLo (model.gapOwner k)) := by rw [hwvEq]
    have hnotEndpoints : ¬(u=0∧v=1) := by
      intro h
      rcases h with ⟨hu0,hv1⟩
      have hpos : 0<u := by dsimp [u]; linarith [huOpen.1,ha.1]
      have hlt : v<1 := by dsimp [v]; linarith [hvOpen.2,hb.2]
      linarith
    have hpointsNe : boundaryPoint u≠boundaryPoint v :=
      boundaryPoint_ne_of_turns_lt huBounds hvBounds huv hnotEndpoints
    have hsame : boundaryPoint u=boundaryPoint v := hpointU.trans hpointV.symm
    exact (hpointsNe hsame).elim

/-- The predecessor of the first gap is the last gap; other predecessors are
the immediately previous gap. -/
def CyclicBoundaryOwnerWalk.previousGap
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (j : Fin (model.cuts.length-1)) : Fin (model.cuts.length-1) :=
  if hj : j.val=0 then
    ⟨model.cuts.length-2, by have hlen := model.cuts_lower; omega⟩
  else ⟨j.val-1, by omega⟩

private theorem CyclicBoundaryOwnerWalk.previousGap_val_zero
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (j : Fin (model.cuts.length-1)) (hj : j.val=0) :
    (model.previousGap j).val=model.cuts.length-2 := by
  simp [previousGap,hj]

private theorem CyclicBoundaryOwnerWalk.previousGap_val_pos
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (j : Fin (model.cuts.length-1)) (hj : j.val≠0) :
    (model.previousGap j).val=j.val-1 := by
  simp [previousGap,hj]

noncomputable def CyclicBoundaryOwnerWalk.ownerEntryGaps
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) :
    Finset (Fin (model.cuts.length-1)) :=
  Finset.univ.filter (fun j =>
    model.gapOwner (model.previousGap j) ≠ model.gapOwner j)

/-- No boundary cell can enter the cyclic owner sequence twice. The short
contact arc forces one of the two cyclic paths between repeated labels to
remain in that cell, contradicting a second entry. -/
theorem CyclicBoundaryOwnerWalk.ownerEntry_target_injective
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) :
    Function.Injective
      (fun j : {j : Fin (model.cuts.length-1) // j ∈ model.ownerEntryGaps} =>
        model.gapOwner j.1) := by
  classical
  intro a b hab
  by_contra hne
  have hlen : 12≤model.cuts.length := model.cuts_lower
  have hvalne : a.1.val≠b.1.val := by
    intro hval
    apply hne
    exact Subtype.ext (Fin.ext hval)
  have hentryA : model.gapOwner (model.previousGap a.1) ≠ model.gapOwner a.1 :=
    (Finset.mem_filter.mp a.2).2
  have hentryB : model.gapOwner (model.previousGap b.1) ≠ model.gapOwner b.1 :=
    (Finset.mem_filter.mp b.2).2
  have hordered (x y : {j : Fin (model.cuts.length-1) //
      j ∈ model.ownerEntryGaps}) (hxy : x.1.val<y.1.val)
      (howner : model.gapOwner x.1=model.gapOwner y.1) : False := by
    have hxentry : model.gapOwner (model.previousGap x.1) ≠ model.gapOwner x.1 :=
      (Finset.mem_filter.mp x.2).2
    have hyentry : model.gapOwner (model.previousGap y.1) ≠ model.gapOwner y.1 :=
      (Finset.mem_filter.mp y.2).2
    have hinterval := model.same_owner_gaps_form_cyclic_interval
      x.1.val y.1.val (by omega) (by omega) hxy (model.gapOwner x.1)
      (by simp) howner.symm
    rcases hinterval with hbetween | ⟨hbefore,hafter⟩
    · by_cases hconsecutive : y.1.val=x.1.val+1
      · have hprev : model.previousGap y.1=x.1 := by
          apply Fin.ext
          have hypos : y.1.val≠0 := by omega
          rw [model.previousGap_val_pos y.1 hypos]
          omega
        exact hyentry (by rw [hprev]; exact howner)
      · have hypos : y.1.val≠0 := by omega
        have hprevRange : x.1.val<(model.previousGap y.1).val ∧
            (model.previousGap y.1).val<y.1.val := by
          rw [model.previousGap_val_pos y.1 hypos]
          omega
        have hprevIndex :
            (⟨y.1.val-1,by omega⟩ : Fin (model.cuts.length-1)) =
              model.previousGap y.1 := by
          apply Fin.ext
          rw [model.previousGap_val_pos y.1 hypos]
        have hmid := hbetween (y.1.val-1) (by omega) (by omega) (by omega)
        have hprevOwner : model.gapOwner (model.previousGap y.1)=
            model.gapOwner x.1 := by
          rw [← hprevIndex]
          exact hmid
        exact hyentry (hprevOwner.trans howner)
    · by_cases hxpos : x.1.val≠0
      · have hprevRange : (model.previousGap x.1).val<x.1.val := by
          rw [model.previousGap_val_pos x.1 hxpos]
          omega
        have hprevIndex :
            (⟨x.1.val-1,by omega⟩ : Fin (model.cuts.length-1)) =
              model.previousGap x.1 := by
          apply Fin.ext
          rw [model.previousGap_val_pos x.1 hxpos]
        have hprev := hbefore (x.1.val-1) (by omega) (by omega)
        have hprevOwner : model.gapOwner (model.previousGap x.1)=
            model.gapOwner x.1 := by
          rw [← hprevIndex]
          exact hprev
        exact hxentry hprevOwner
      · have hxzero : x.1.val=0 := by omega
        by_cases hylast : y.1.val=model.cuts.length-2
        · have hprev : model.previousGap x.1=y.1 := by
            apply Fin.ext
            rw [model.previousGap_val_zero x.1 hxzero]
            exact hylast.symm
          exact hxentry (by rw [hprev]; exact howner.symm)
        · have hlastAfter : y.1.val<model.cuts.length-2 := by omega
          have hlast := hafter (model.cuts.length-2) hlastAfter (by omega)
          have hlastIndex :
              (⟨model.cuts.length-2,
                by have hlen := model.cuts_lower; omega⟩ :
                Fin (model.cuts.length-1)) = model.previousGap x.1 := by
            apply Fin.ext
            rw [model.previousGap_val_zero x.1 hxzero]
          have hprevOwner : model.gapOwner (model.previousGap x.1)=
              model.gapOwner x.1 := by
            rw [← hlastIndex]
            exact hlast
          exact hxentry hprevOwner
  rcases lt_or_gt_of_ne hvalne with hablt | habgt
  · exact hordered a b hablt hab
  · exact hordered b a habgt hab.symm

theorem CyclicBoundaryOwnerWalk.ownerEntry_count_le_boundary_cells
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) :
    model.ownerEntryGaps.card ≤
      (positiveBoundaryCells centers model.arcLo model.arcHi).card := by
  classical
  let P := positiveBoundaryCells centers model.arcLo model.arcHi
  let entries := model.ownerEntryGaps
  let f : {j : Fin (model.cuts.length-1) // j∈entries} → {i : Fin m // i∈P} :=
    fun j => ⟨model.gapOwner j.1, by
      have hvalid : j.1.val+1<model.cuts.length := by
        have hlen := model.cuts_lower
        omega
      exact model.gap_owner_has_positive_arc j.1 hvalid⟩
  have hf : Function.Injective f := by
    intro j k hjk
    apply Subtype.ext
    exact congrArg Subtype.val
      (model.ownerEntry_target_injective (congrArg Subtype.val hjk))
  have hcard : Fintype.card {j : Fin (model.cuts.length-1) // j∈entries} ≤
      Fintype.card {i : Fin m // i∈P} :=
    Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe] at hcard
  simpa [entries,P] using hcard

/-- Every owner label in a nonconstant cyclic sequence has an entry. Starting
from a different owner, take the first occurrence of the chosen label; if it
lies across the seam, use its first occurrence in the linear cut order. -/
theorem CyclicBoundaryOwnerWalk.ownerEntry_target_surjective
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin m) (hi : i∈Finset.univ.image model.gapOwner) :
    ∃ j, j∈model.ownerEntryGaps ∧ model.gapOwner j=i := by
  classical
  have hlen : 12≤model.cuts.length := model.cuts_lower
  obtain ⟨j0,hj0,hjOwner⟩ := Finset.mem_image.mp hi
  have hother : ∃ k : Fin (model.cuts.length-1), model.gapOwner k≠i := by
    by_contra hnone
    have hall : ∀ k : Fin (model.cuts.length-1), model.gapOwner k=i := by
      intro k
      by_contra hne
      exact hnone ⟨k,hne⟩
    let P := positiveBoundaryCells centers model.arcLo model.arcHi
    have hsubset : P ⊆ {i} := by
      intro x hx
      let y : {j : Fin m // j∈P} := ⟨x,hx⟩
      have howner := model.positive_sector_owner y
      have hxEq : x=i := by
        calc
          x = y.val := rfl
          _ = model.gapOwner (model.positive_sector y) := howner.symm
          _ = i := hall (model.positive_sector y)
      exact Finset.mem_singleton.mpr hxEq
    have hcard : P.card≤1 := by
      have := Finset.card_le_card hsubset
      simpa using this
    have hP : 11≤P.card := by simpa [P] using model.positive_count
    omega
  obtain ⟨k,hkOwner⟩ := hother
  let after : Finset (Fin (model.cuts.length-1)) :=
    Finset.univ.filter (fun j => k.val<j.val ∧ model.gapOwner j=i)
  by_cases hAfter : after.Nonempty
  · let q := after.min' hAfter
    have hqmem : q∈after := Finset.min'_mem _ _
    have hqprops : k.val<q.val ∧ model.gapOwner q=i :=
      (Finset.mem_filter.mp hqmem).2
    have hqpos : q.val≠0 := by omega
    have hprevNe : model.gapOwner (model.previousGap q)≠i := by
      intro hprevEq
      have hprevVal := model.previousGap_val_pos q hqpos
      by_cases hprevK : (model.previousGap q).val=k.val
      · have hprevIdx : model.previousGap q=k := Fin.ext hprevK
        exact hkOwner (by rw [← hprevIdx]; exact hprevEq)
      · have hprevAfter : k.val<(model.previousGap q).val := by omega
        have hprevMem : model.previousGap q∈after := by
          change model.previousGap q ∈
            Finset.univ.filter (fun j =>
              k.val<j.val ∧ model.gapOwner j=i)
          simp only [Finset.mem_filter,Finset.mem_univ,true_and]
          exact ⟨hprevAfter,hprevEq⟩
        have hminle := Finset.min'_le after (model.previousGap q) hprevMem
        have hvalle := Fin.le_iff_val_le_val.mp hminle
        omega
    refine ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hqprops.2⟩
    intro heq
    exact hprevNe (by rw [heq]; exact hqprops.2)
  · let occ : Finset (Fin (model.cuts.length-1)) :=
      Finset.univ.filter (fun q => model.gapOwner q=i)
    have hocc : occ.Nonempty := ⟨j0,by simp [occ,hjOwner]⟩
    let q := occ.min' hocc
    have hqmem : q∈occ := Finset.min'_mem _ _
    have hqOwner : model.gapOwner q=i := (Finset.mem_filter.mp hqmem).2
    have hprevNe : model.gapOwner (model.previousGap q)≠i := by
      intro hprevEq
      by_cases hqzero : q.val=0
      · let last : Fin (model.cuts.length-1) :=
          ⟨model.cuts.length-2,by omega⟩
        have hlastIdx : model.previousGap q=last := by
          apply Fin.ext
          simpa [last] using model.previousGap_val_zero q hqzero
        have hlastOwner : model.gapOwner last=i := by
          rw [← hlastIdx]
          exact hprevEq
        have hlastNe : model.gapOwner last≠i := by
          intro hlastEq
          by_cases hklast : k=last
          · exact hkOwner (by rw [hklast]; exact hlastEq)
          · have hle : k.val≤last.val := by
              have hkvalid : k.val<model.cuts.length-1 := k.isLt
              have hlastval : last.val=model.cuts.length-2 := rfl
              omega
            have hvalne : k.val≠last.val := by
              intro hval
              apply hklast
              exact Fin.ext hval
            have hklastVal : k.val<last.val := lt_of_le_of_ne hle hvalne
            have hlastAfter : last∈after := by
              change last ∈ Finset.univ.filter (fun j =>
                k.val<j.val ∧ model.gapOwner j=i)
              simp only [Finset.mem_filter,Finset.mem_univ,true_and]
              exact ⟨hklastVal,hlastEq⟩
            exact hAfter ⟨last,hlastAfter⟩
        exact hlastNe hlastOwner
      · have hprevVal := model.previousGap_val_pos q hqzero
        have hprevMem : model.previousGap q∈occ := by
          simp [occ,hprevEq]
        have hminle := Finset.min'_le occ (model.previousGap q) hprevMem
        have hvalle := Fin.le_iff_val_le_val.mp hminle
        omega
    refine ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hqOwner⟩
    intro heq
    exact hprevNe (by rw [heq]; exact hqOwner)

/-- The distinct labels in the finite owner sequence are exactly the
positive-width boundary cells. This pins the cyclic sector count to `B`. -/
theorem CyclicBoundaryOwnerWalk.gap_owner_image_eq_positive_cells
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) :
    Finset.univ.image model.gapOwner =
      positiveBoundaryCells centers model.arcLo model.arcHi := by
  classical
  ext i
  constructor
  · intro hi
    rcases Finset.mem_image.mp hi with ⟨k,_,howner⟩
    have hpositive := model.gap_owner_has_positive_arc k (by omega)
    simpa [howner] using hpositive
  · intro hi
    let x : {i : Fin m // i ∈ positiveBoundaryCells centers model.arcLo model.arcHi} :=
      ⟨i,hi⟩
    apply Finset.mem_image.mpr
    refine ⟨model.positive_sector x,Finset.mem_univ _,?_⟩
    simpa [x] using model.positive_sector_owner x

/-- Owner-entry cuts and positive-width boundary cells are in bijection:
each positive cell occurs in the cyclic owner list, and the cyclic-interval
property prevents a second entry for the same cell. -/
theorem CyclicBoundaryOwnerWalk.ownerEntry_count_eq_positive_cells
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) :
    model.ownerEntryGaps.card =
      (positiveBoundaryCells centers model.arcLo model.arcHi).card := by
  classical
  let P := positiveBoundaryCells centers model.arcLo model.arcHi
  let E := model.ownerEntryGaps
  let f : {j : Fin (model.cuts.length-1) // j∈E} → {i : Fin m // i∈P} :=
    fun j => ⟨model.gapOwner j.1, by
      have hvalid : j.1.val+1<model.cuts.length := by
        have hlen := model.cuts_lower
        omega
      exact model.gap_owner_has_positive_arc j.1 hvalid⟩
  have hf : Function.Injective f := by
    intro j k hjk
    apply Subtype.ext
    exact congrArg Subtype.val
      (model.ownerEntry_target_injective (congrArg Subtype.val hjk))
  have hs : Function.Surjective f := by
    intro i
    have hiImage : i.1 ∈ Finset.univ.image model.gapOwner := by
      rw [model.gap_owner_image_eq_positive_cells]
      exact i.2
    obtain ⟨j,hj,hji⟩ := model.ownerEntry_target_surjective i.1 hiImage
    refine ⟨⟨j,hj⟩, ?_⟩
    apply Subtype.ext
    exact hji
  have hcard : Fintype.card {j : Fin (model.cuts.length-1) // j∈E} =
      Fintype.card {i : Fin m // i∈P} :=
    Fintype.card_congr (Equiv.ofBijective f ⟨hf,hs⟩)
  simpa [E,P] using hcard

/-- The owner-entry cuts in strictly increasing angular order. -/
noncomputable def CyclicBoundaryOwnerWalk.ownerEntrySequence
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) :
    List (Fin (model.cuts.length-1)) :=
  model.ownerEntryGaps.sort

theorem CyclicBoundaryOwnerWalk.ownerEntrySequence_length
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) :
    model.ownerEntrySequence.length =
      (positiveBoundaryCells centers model.arcLo model.arcHi).card := by
  rw [ownerEntrySequence,Finset.length_sort,
    model.ownerEntry_count_eq_positive_cells]

theorem CyclicBoundaryOwnerWalk.ownerEntrySequence_sorted
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) :
    model.ownerEntrySequence.SortedLT := by
  simpa [ownerEntrySequence] using
    (Finset.sortedLT_sort model.ownerEntryGaps)

theorem CyclicBoundaryOwnerWalk.ownerEntrySequence_mem
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (j : Fin (model.cuts.length-1)) :
    j ∈ model.ownerEntrySequence ↔ j ∈ model.ownerEntryGaps := by
  simp [ownerEntrySequence]

/-- Consecutive values of the sorted entry list have no other owner-entry
index between them. -/
theorem CyclicBoundaryOwnerWalk.ownerEntrySequence_no_entry_between
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin (model.ownerEntrySequence.length-1)) :
    ∀ j : Fin (model.cuts.length-1), j∈model.ownerEntryGaps →
      ¬ ((model.ownerEntrySequence.get ⟨i.val,by omega⟩).val < j.val ∧
        j.val < (model.ownerEntrySequence.get ⟨i.val+1,by omega⟩).val) := by
  let ia : Fin model.ownerEntrySequence.length := ⟨i.val,by omega⟩
  let ib : Fin model.ownerEntrySequence.length := ⟨i.val+1,by omega⟩
  let a : Fin (model.cuts.length-1) := model.ownerEntrySequence.get ia
  let b : Fin (model.cuts.length-1) := model.ownerEntrySequence.get ib
  have habFin : a<b := by
    have hiVal : ia.val < ib.val := by
      dsimp [ia,ib]
      exact Nat.lt_succ_self i.val
    have hi : ia < ib := Fin.lt_def.mpr hiVal
    have h := model.ownerEntrySequence_sorted.strictMono_get hi
    simpa [a,b,ia,ib] using h
  have hab : a.val < b.val := Fin.lt_def.mp habFin
  intro j hjEntry hjBetween
  have hjSeq : j∈model.ownerEntrySequence :=
    (model.ownerEntrySequence_mem j).2 hjEntry
  obtain ⟨q,hq⟩ :=
    (List.exists_mem_iff_get (p:=fun x : Fin (model.cuts.length-1) => x=j)).mp
      ⟨j,hjSeq,rfl⟩
  have hposition : q.val ≤ i.val ∨ i.val+1 ≤ q.val := by omega
  rcases hposition with hleft | hright
  · by_cases heq : q.val=i.val
    · have hqia : q=ia := Fin.ext heq
      have hEq : j=a := by
        calc
          j = model.ownerEntrySequence.get q := hq.symm
          _ = model.ownerEntrySequence.get ia := by rw [hqia]
          _ = a := rfl
      have hval := congrArg Fin.val hEq
      have hval' : j.val=(model.ownerEntrySequence.get
          ⟨i.val,by omega⟩).val := by simpa [a,ia] using hval
      omega
    · have hqLt : q.val < i.val := lt_of_le_of_ne hleft heq
      have hlt : q < ia := Fin.lt_def.mpr (by simpa [ia] using hqLt)
      have hsort := model.ownerEntrySequence_sorted.strictMono_get hlt
      rw [hq] at hsort
      have hjltA : j < a := by simpa [a,ia] using hsort
      have hjltAval := Fin.lt_def.mp hjltA
      have hjltAval' : j.val < (model.ownerEntrySequence.get
          ⟨i.val,by omega⟩).val := by simpa [a,ia] using hjltAval
      omega
  · by_cases heq : q.val=i.val+1
    · have hqib : q=ib := Fin.ext heq
      have hEq : j=b := by
        calc
          j = model.ownerEntrySequence.get q := hq.symm
          _ = model.ownerEntrySequence.get ib := by rw [hqib]
          _ = b := rfl
      have hval := congrArg Fin.val hEq
      have hval' : j.val=(model.ownerEntrySequence.get
          ⟨i.val+1,by omega⟩).val := by simpa [b,ib] using hval
      omega
    · have hqGt : i.val+1 < q.val := lt_of_le_of_ne hright (Ne.symm heq)
      have hlt : ib < q := Fin.lt_def.mpr (by simpa [ib] using hqGt)
      have hsort := model.ownerEntrySequence_sorted.strictMono_get hlt
      rw [hq] at hsort
      have hbltJ : b < j := by simpa [b,ib] using hsort
      have hbltJval := Fin.lt_def.mp hbltJ
      have hbltJval' : (model.ownerEntrySequence.get
          ⟨i.val+1,by omega⟩).val < j.val := by simpa [b,ib] using hbltJval
      omega

/-- In angular order, every positive-width boundary cell appears exactly once
as the owner entered at one of the listed cuts. -/
theorem CyclicBoundaryOwnerWalk.ownerEntrySequence_labels_nodup
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) :
    (model.ownerEntrySequence.map model.gapOwner).Nodup := by
  have hnd : model.ownerEntrySequence.Nodup := by
    simp [ownerEntrySequence]
  apply hnd.map_on
  intro a ha b hb hab
  have hma : a ∈ model.ownerEntryGaps :=
    (model.ownerEntrySequence_mem a).mp ha
  have hmb : b ∈ model.ownerEntryGaps :=
    (model.ownerEntrySequence_mem b).mp hb
  have hsub : (⟨a,hma⟩ : {j : Fin (model.cuts.length-1) //
      j ∈ model.ownerEntryGaps}) = ⟨b,hmb⟩ := by
    apply model.ownerEntry_target_injective
    exact hab
  exact congrArg Subtype.val hsub

theorem CyclicBoundaryOwnerWalk.ownerEntrySequence_labels_cover
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin m) (hi : i ∈ positiveBoundaryCells centers model.arcLo model.arcHi) :
    ∃ j ∈ model.ownerEntrySequence, model.gapOwner j=i := by
  have hiImage : i ∈ Finset.univ.image model.gapOwner := by
    rw [model.gap_owner_image_eq_positive_cells]
    exact hi
  obtain ⟨j,hj,hji⟩ := model.ownerEntry_target_surjective i hiImage
  exact ⟨j,(model.ownerEntrySequence_mem j).2 hj,hji⟩

theorem CyclicBoundaryOwnerWalk.gap_owner_label_count_bounds
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) :
    11≤(Finset.univ.image model.gapOwner).card ∧
      (Finset.univ.image model.gapOwner).card≤15 := by
  have heq := model.gap_owner_image_eq_positive_cells
  constructor
  · rw [heq]
    exact model.positive_count
  · calc
      (Finset.univ.image model.gapOwner).card =
          (positiveBoundaryCells centers model.arcLo model.arcHi).card :=
        congrArg Finset.card heq
      _ ≤ (unitBoundaryCells centers).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ 15 := model.boundary_cells_upper

/-- Every consecutive cut gap is shorter than the exact case-table turn cap.
If a gap were at least the cap, two interior points of its unique owner would
have circular separation between the cap and one half, contradicting the
strict Voronoi cell diameter bound. -/
theorem CyclicBoundaryOwnerWalk.gap_turn_width_lt_cap
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (k : Fin (model.cuts.length-1))
    (hk : k.val+1<model.cuts.length) :
    model.cuts.get ⟨k.val+1, by omega⟩ -
      model.cuts.get ⟨k.val, by omega⟩ < (boundaryArcTurns : ℝ) := by
  let a := model.cuts.get ⟨k.val, by omega⟩
  let b := model.cuts.get ⟨k.val+1, by omega⟩
  have hab : a<b := by
    have hlt := model.cuts_sorted.getElem_lt_getElem_of_lt
      (i:=k.val) (j:=k.val+1) (hi:=by omega) (hj:=by omega) (by omega)
    simpa [a,b] using hlt
  have haBounds : a∈Set.Icc (0:ℝ) 1 := by
    have hmem : a∈model.cuts := List.get_mem _ _
    rcases model.cuts_exact a |>.mp hmem with ha0 | ha1 | htie
    · rw [ha0]; norm_num
    · rw [ha1]; norm_num
    · exact htie.1
  have hbBounds : b∈Set.Icc (0:ℝ) 1 := by
    have hmem : b∈model.cuts := List.get_mem _ _
    rcases model.cuts_exact b |>.mp hmem with hb0 | hb1 | htie
    · rw [hb0]; norm_num
    · rw [hb1]; norm_num
    · exact htie.1
  have hcapPos : 0 < (boundaryArcTurns : ℝ) := by
    norm_num [boundaryArcTurns]
  have hcapHalf : (boundaryArcTurns : ℝ) < 1/2 := by
    norm_num [boundaryArcTurns]
  by_contra hnot
  have hcapLe : (boundaryArcTurns : ℝ) ≤ b-a := le_of_not_gt hnot
  by_cases hshort : b-a ≤ 1/2
  · have hends := model.gap_endpoints k hk
    have hdiam := boundary_voronoi_cell_turn_diameter_lt model.cover
      model.radius_below_candidate (model.gapOwner k) a b haBounds hbBounds
      hends.1 hends.2
    have habs : |a-b|=b-a := by
      rw [abs_of_nonpos (by linarith [hab])]
      ring
    have hmin : min |a-b| (1-|a-b|)=b-a := by
      rw [habs]
      exact min_eq_left (by linarith [hshort])
    rw [hmin] at hdiam
    exact (not_lt_of_ge hcapLe) hdiam
  · have hlong : 1/2 < b-a := lt_of_not_ge hshort
    let d := ((boundaryArcTurns : ℝ)+(1/2))/2
    have hdLo : (boundaryArcTurns : ℝ) < d := by
      dsimp [d]
      linarith [hcapHalf]
    have hdHalf : d < 1/2 := by
      dsimp [d]
      linarith [hcapHalf]
    have hdSpan : d < b-a := hdHalf.trans hlong
    let δ := (b-a-d)/2
    let u := a+δ
    let v := b-δ
    have hδPos : 0<δ := by dsimp [δ]; linarith
    have huLeft : a<u := by dsimp [u]; linarith
    have huv : u<v := by dsimp [u,v,δ]; linarith
    have hvRight : v<b := by dsimp [v]; linarith
    have huRight : u<b := huv.trans hvRight
    have huBounds : 0≤u ∧ u≤1 := by
      constructor
      · exact le_trans haBounds.1 huLeft.le
      · exact le_trans huv.le (le_trans hvRight.le hbBounds.2)
    have hvBounds : 0≤v ∧ v≤1 := by
      constructor
      · exact le_trans haBounds.1 (le_trans huLeft.le huv.le)
      · exact le_trans hvRight.le hbBounds.2
    have hdiff : v-u=d := by dsimp [u,v,δ]; ring
    have hucell : VoronoiCell centers (model.gapOwner k) (boundaryPoint u) := by
      exact model.gap_owner k hk u (by simpa [a,b] using ⟨huLeft,huRight⟩)
    have hvcell : VoronoiCell centers (model.gapOwner k) (boundaryPoint v) := by
      exact model.gap_owner k hk v (by simpa [a,b] using ⟨huLeft.trans huv,hvRight⟩)
    have hdistance : |u-v|=d := by
      rw [abs_of_nonpos (by linarith [huv] : u-v≤0)]
      linarith
    have hmin : min |u-v| (1-|u-v|)=d := by
      rw [hdistance]
      exact min_eq_left (by linarith [hdHalf])
    have hdiam := boundary_voronoi_cell_turn_diameter_lt model.cover
      model.radius_below_candidate (model.gapOwner k) u v huBounds hvBounds hucell hvcell
    rw [hmin] at hdiam
    linarith [hdLo]

/-- The same radius contact closes the owner walk at the identified turn 0/1. -/
theorem CyclicBoundaryOwnerWalk.wrap_has_shared_radius_point
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) :
    model.gapOwner ⟨0, by have := model.cuts_lower; omega⟩ =
        model.gapOwner ⟨model.cuts.length-2, by have := model.cuts_lower; omega⟩ ∨
      (boundaryPoint 0 ∈ boundaryTiePoints centers ∧
        sqDist (boundaryPoint 0)
          (centers (model.gapOwner ⟨0, by have := model.cuts_lower; omega⟩)) ≤ r^2 ∧
        sqDist (boundaryPoint 0)
          (centers (model.gapOwner
            ⟨model.cuts.length-2, by have := model.cuts_lower; omega⟩)) ≤ r^2) := by
  have hlen : 12 ≤ model.cuts.length := model.cuts_lower
  rcases model.wrap_transition with heq | htie
  · exact Or.inl heq
  · right
    have hfirst := model.gap_endpoints
      (⟨0, by omega⟩ : Fin (model.cuts.length-1)) (by omega)
    have hlast := model.gap_endpoints
      (⟨model.cuts.length-2, by omega⟩ : Fin (model.cuts.length-1)) (by omega)
    have hlastPoint : boundaryPoint (model.cuts.get
        ⟨model.cuts.length-1, by omega⟩) = boundaryPoint 0 := by
      rw [model.last_cut_one]
      simpa only [zero_add] using boundaryPoint_period_one 0
    have hlastCell : VoronoiCell centers
        (model.gapOwner ⟨model.cuts.length-2, by omega⟩) (boundaryPoint 0) := by
      have h := hlast.2
      have hidxValue : model.cuts.length-2+1=model.cuts.length-1 := by omega
      have hidx : (⟨model.cuts.length-2+1, by omega⟩ : Fin model.cuts.length) =
          ⟨model.cuts.length-1, by omega⟩ := Fin.ext hidxValue
      rw [hidx, hlastPoint] at h
      exact h
    have hfirstCell : VoronoiCell centers (model.gapOwner ⟨0, by omega⟩)
        (boundaryPoint 0) := by
      have h := hfirst.1
      rw [model.first_cut_zero] at h
      exact h
    exact ⟨htie,
      cell_distance_le model.cover hfirstCell,
      cell_distance_le model.cover hlastCell⟩

/-- At a changing boundary sector, the two adjacent owners are the only
Voronoi cells incident to the cut when boundary circumcenters are excluded. -/
theorem CyclicBoundaryOwnerWalk.owner_change_has_exactly_two_boundary_owners
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (k : ℕ) (hk : k+2<model.cuts.length)
    (hchange : model.gapOwner ⟨k, by omega⟩ ≠
      model.gapOwner ⟨k+1, by omega⟩) :
    ∀ l, VoronoiCell centers l
      (boundaryPoint (model.cuts.get ⟨k+1, by omega⟩)) →
      l = model.gapOwner ⟨k, by omega⟩ ∨
        l = model.gapOwner ⟨k+1, by omega⟩ := by
  have htransition := model.adjacent_transition k hk
  rcases htransition with hsame | htie
  · exact (hchange hsame).elim
  have hpUnit := boundaryTiePoints_unit htie
  have hendpoints := model.gap_endpoints ⟨k, by omega⟩ (by omega)
  let i := model.gapOwner ⟨k, by omega⟩
  let j := model.gapOwner ⟨k+1, by omega⟩
  have hi : VoronoiCell centers i
      (boundaryPoint (model.cuts.get ⟨k+1, by omega⟩)) := hendpoints.2
  have hj : VoronoiCell centers j
      (boundaryPoint (model.cuts.get ⟨k+1, by omega⟩)) := by
    simpa [j] using (model.gap_endpoints ⟨k+1, by omega⟩ (by omega)).1
  intro l hl
  by_cases hli : l = i
  · exact Or.inl hli
  by_cases hlj : l = j
  · exact Or.inr hlj
  have hjl : j ≠ l := by
    intro heq
    exact hlj heq.symm
  have hil : i ≠ l := by
    intro heq
    exact hli heq.symm
  exact (no_three_way_boundary_voronoi_tie_of_no_boundary_circumcenter
    centers hnoBoundary hpUnit hchange hjl hil hi hj hl).elim

/-- The boundary bisector at an owner-changing cut crosses the unit circle
transversely. -/
theorem CyclicBoundaryOwnerWalk.owner_change_bisector_transverse
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (k : ℕ) (hk : k+2<model.cuts.length)
    (hchange : model.gapOwner ⟨k, by omega⟩ ≠
      model.gapOwner ⟨k+1, by omega⟩) :
    cross (vsub (centers (model.gapOwner ⟨k+1, by omega⟩))
      (centers (model.gapOwner ⟨k, by omega⟩)))
      (boundaryPoint (model.cuts.get ⟨k+1, by omega⟩)) ≠ 0 := by
  let i := model.gapOwner ⟨k, by omega⟩
  let j := model.gapOwner ⟨k+1, by omega⟩
  have hcenterNe : centers i ≠ centers j := by
    intro heq
    apply hchange
    exact model.centers_injective heq
  have hleft := model.gap_endpoints ⟨k, by omega⟩ (by omega)
  have hright := model.gap_endpoints ⟨k+1, by omega⟩ (by omega)
  have hi : VoronoiCell centers i
      (boundaryPoint (model.cuts.get ⟨k+1, by omega⟩)) := by
    simpa [i] using hleft.2
  have hj : VoronoiCell centers j
      (boundaryPoint (model.cuts.get ⟨k+1, by omega⟩)) := by
    simpa [j] using hright.1
  have hdist : sqDist (boundaryPoint (model.cuts.get ⟨k+1, by omega⟩))
      (centers i) = sqDist (boundaryPoint (model.cuts.get ⟨k+1, by omega⟩))
        (centers j) := le_antisymm (hi.2 j) (hj.2 i)
  have hpUnit := boundaryPoint_sqNorm (model.cuts.get ⟨k+1, by omega⟩)
  intro hcross
  exact no_bisector_tangent_to_unit_boundary
    (model.centers_in_disk i) (model.centers_in_disk j) hcenterNe
    hpUnit hcross hdist

noncomputable abbrev boundaryDistanceDifference {n : ℕ} (centers : Fin n → Point)
    (i j : Fin n) (u : ℝ) : ℝ :=
  Geometry.UnitDiskVoronoi.boundaryDistanceDifference (n := n) (centers := centers) (i := i) (j := j) (u := u)

theorem hasDerivAt_boundaryDistanceDifference {n : ℕ}
    (centers : Fin n → Point) (i j : Fin n) (u : ℝ) :
    HasDerivAt (boundaryDistanceDifference centers i j)
      (-4*Real.pi*cross (vsub (centers j) (centers i)) (boundaryPoint u)) u := by
  exact Geometry.UnitDiskVoronoi.hasDerivAt_boundaryDistanceDifference
     (n := n) (centers := centers) (i := i) (j := j) (u := u)

theorem exists_strict_side_of_boundary_tie {n : ℕ}
    (centers : Fin n → Point) (i j : Fin n) (u : ℝ) (hijIndex : i ≠ j)
    (hcenters : Function.Injective centers)
    (hdisks : ∀ k, inUnitDisk (centers k))
    (ε : ℝ) (hε : 0 < ε)
    (htie : boundaryDistanceDifference centers i j u = 0)
    (P : ℝ → Prop) (hP : ∀ᶠ t in nhds u, P t) :
    ∃ v, |v-u| < ε ∧
      boundaryDistanceDifference centers i j v < 0 ∧ P v := by
  exact Geometry.UnitDiskVoronoi.exists_strict_side_of_boundary_tie
     (n := n) (centers := centers) (i := i) (j := j) (u := u) (hijIndex := hijIndex)
     (hcenters := hcenters) (hdisks := hdisks) (ε := ε) (hε := hε) (htie := htie) (P := P)
     (hP := hP)

theorem exists_positive_side_of_boundary_tie {n : ℕ}
    (centers : Fin n → Point) (i j : Fin n) (u : ℝ) (hij : i ≠ j)
    (hcenters : Function.Injective centers)
    (hdisks : ∀ k, inUnitDisk (centers k))
    (ε : ℝ) (hε : 0 < ε)
    (htie : boundaryDistanceDifference centers i j u = 0) :
    ∃ v, |v-u| < ε ∧ boundaryDistanceDifference centers i j v > 0 := by
  exact Geometry.UnitDiskVoronoi.exists_positive_side_of_boundary_tie
     (n := n) (centers := centers) (i := i) (j := j) (u := u) (hij := hij)
     (hcenters := hcenters) (hdisks := hdisks) (ε := ε) (hε := hε) (htie := htie)

private theorem boundaryDistanceDifference_continuousAt {n : ℕ}
    (centers : Fin n → Point) (i j : Fin n) (u : ℝ) :
    ContinuousAt (boundaryDistanceDifference centers i j) u := by
  fun_prop [boundaryDistanceDifference, Geometry.UnitDiskVoronoi.boundaryDistanceDifference, sqDist, boundaryPoint, Geometry.UnitDiskVoronoi.boundaryPoint]

private theorem strict_boundary_competitors_eventually {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) (u : ℝ) (s : Finset (Fin n))
    (hstrict : ∀ j ∈ s, boundaryDistanceDifference centers i j u < 0) :
    ∀ᶠ t in nhds u, ∀ j ∈ s, boundaryDistanceDifference centers i j t < 0 := by
  rw [Filter.eventually_all_finset]
  intro j hj
  have hcont := boundaryDistanceDifference_continuousAt centers i j u
  filter_upwards [hcont.eventually (isOpen_Iio.mem_nhds (hstrict j hj))] with t ht
  exact ht

/-- A cell that owns one point of the unit circle also owns another nearby
point when distinct centers are in the disk and no three centers tie there.
The two-owner case uses the transverse crossing of their bisector; all other
distance inequalities persist by continuity. -/
theorem boundary_cell_has_nearby_contact {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) (anchor : ℝ)
    (hcenters : Function.Injective centers)
    (hdisks : ∀ j, inUnitDisk (centers j))
    (hnoBoundary : ∀ j k l, j≠k → k≠l → j≠l →
      ¬ BoundaryCircumcenter (centers j) (centers k) (centers l))
    (ε : ℝ) (hε : 0 < ε)
    (hcell : VoronoiCell centers i (boundaryPoint anchor)) :
    ∃ v, v ≠ anchor ∧ |v-anchor| < ε ∧
      VoronoiCell centers i (boundaryPoint v) := by
  classical
  have hnonpos (j : Fin n) :
      boundaryDistanceDifference centers i j anchor ≤ 0 := by
    dsimp [boundaryDistanceDifference, Geometry.UnitDiskVoronoi.boundaryDistanceDifference]
    exact sub_nonpos.mpr (hcell.2 j)
  by_cases htie : ∃ j, j ≠ i ∧
      boundaryDistanceDifference centers i j anchor = 0
  · obtain ⟨j,hji,hfj⟩ := htie
    let s : Finset (Fin n) := Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j)
    have hstrict (k : Fin n) (hk : k ∈ s) :
        boundaryDistanceDifference centers i k anchor < 0 := by
      have hk' : k ≠ i ∧ k ≠ j := (Finset.mem_filter.mp hk).2
      rcases (hnonpos k).eq_or_lt with heq | hlt
      · have hzero : boundaryDistanceDifference centers i k anchor = 0 := heq
        have hq := boundaryPoint_sqNorm anchor
        have hik : sqDist (boundaryPoint anchor) (centers i) =
            sqDist (boundaryPoint anchor) (centers j) := by
          exact sub_eq_zero.mp (by simpa [boundaryDistanceDifference, Geometry.UnitDiskVoronoi.boundaryDistanceDifference] using hfj)
        have hik' : sqDist (boundaryPoint anchor) (centers i) =
            sqDist (boundaryPoint anchor) (centers k) := by
          exact sub_eq_zero.mp (by simpa [boundaryDistanceDifference, Geometry.UnitDiskVoronoi.boundaryDistanceDifference] using hzero)
        exact (hnoBoundary i j k (Ne.symm hji) (Ne.symm hk'.2)
          (Ne.symm hk'.1) ⟨boundaryPoint anchor,hq,hik,hik'⟩).elim
      · exact hlt
    let P : ℝ → Prop := fun t =>
      ∀ k ∈ s, boundaryDistanceDifference centers i k t < 0
    have hP : ∀ᶠ t in nhds anchor, P t := by
      simpa [P] using strict_boundary_competitors_eventually
        centers i anchor s hstrict
    have hfj' : boundaryDistanceDifference centers i j anchor = 0 := hfj
    obtain ⟨v,hvDist,hvTieNeg,hvStrict⟩ :=
      exists_strict_side_of_boundary_tie centers i j anchor (Ne.symm hji)
        hcenters hdisks ε hε hfj' P hP
    have hvne : v ≠ anchor := by
      intro hEq
      subst v
      linarith [hfj,hvTieNeg]
    have hcellv : VoronoiCell centers i (boundaryPoint v) := by
      refine ⟨?_, ?_⟩
      · rw [unitDisk_iff, boundaryPoint_sqNorm]
      · intro k
        by_cases hki : k = i
        · subst k
          simp
        by_cases hkj : k = j
        · subst k
          exact (sub_nonpos.mp hvTieNeg.le)
        · have hk : k ∈ s := by
            simp [s, hki, hkj]
          exact (sub_nonpos.mp (hvStrict k hk).le)
    exact ⟨v,hvne,hvDist,hcellv⟩
  · let s : Finset (Fin n) := Finset.univ.filter (fun j => j ≠ i)
    have hstrict (j : Fin n) (hj : j ∈ s) :
        boundaryDistanceDifference centers i j anchor < 0 := by
      have hji : j ≠ i := (Finset.mem_filter.mp hj).2
      rcases (hnonpos j).eq_or_lt with heq | hlt
      · exact (htie ⟨j,hji,heq⟩).elim
      · exact hlt
    let P : ℝ → Prop := fun t =>
      ∀ j ∈ s, boundaryDistanceDifference centers i j t < 0
    have hP : ∀ᶠ t in nhds anchor, P t := by
      simpa [P] using strict_boundary_competitors_eventually
        centers i anchor s hstrict
    have hclose : ∀ᶠ t in nhds anchor,
        anchor-ε < t := by
      filter_upwards [Ioi_mem_nhds (a := anchor-ε)
        (b := anchor) (by linarith)] with t ht
      exact ht
    have hlocal : ∀ᶠ t in nhdsWithin anchor (Set.Iio anchor),
        P t ∧ anchor-ε < t ∧ t < anchor := by
      filter_upwards [hP.filter_mono nhdsWithin_le_nhds,
        hclose.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
        with t htP htclose htleft
      exact ⟨htP,htclose,htleft⟩
    have : Filter.NeBot (nhdsWithin anchor (Set.Iio anchor)) := inferInstance
    obtain ⟨v,hv⟩ := hlocal.exists
    have hcellv : VoronoiCell centers i (boundaryPoint v) := by
      refine ⟨?_, ?_⟩
      · rw [unitDisk_iff, boundaryPoint_sqNorm]
      · intro j
        by_cases hji : j = i
        · subst j
          simp
        · have hj : j ∈ s := by simp [s,hji]
          exact (sub_nonpos.mp ((hv.1 j hj).le))
    exact ⟨v,(ne_of_lt hv.2.2),by
      rw [abs_of_nonpos (sub_nonpos.mpr hv.2.2.le)]
      linarith [hv.2.1],hcellv⟩

theorem boundaryPoint_eq_of_turn_difference_lt_half {u v : ℝ}
    (hsmall : |u-v| < 1/2)
    (heq : boundaryPoint u = boundaryPoint v) : u = v := by
  let α := 2*Real.pi*u
  let β := 2*Real.pi*v
  have hcomponents : Real.cos α=Real.cos β ∧ Real.sin α=Real.sin β := by
    change (Real.cos α,Real.sin α)=(Real.cos β,Real.sin β) at heq
    exact ⟨congrArg Prod.fst heq,congrArg Prod.snd heq⟩
  have hcosdiff : Real.cos (α-β)=1 := by
    rw [Real.cos_sub,hcomponents.1,hcomponents.2]
    nlinarith [Real.sin_sq_add_cos_sq β]
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff (α-β)).mp hcosdiff
  have hperiod : (k:ℝ)=u-v := by
    dsimp [α,β] at hk
    have hnonzero : 2*Real.pi ≠ 0 := by positivity
    calc
      (k:ℝ) = ((k:ℝ)*(2*Real.pi))/(2*Real.pi) := by field_simp [hnonzero]
      _ = (2*Real.pi*u-2*Real.pi*v)/(2*Real.pi) := by rw [hk]
      _ = u-v := by field_simp [hnonzero]
  have hbounds := abs_lt.mp hsmall
  have hklo : (-1:ℝ) < (k:ℝ) := by rw [hperiod]; linarith [hbounds.1]
  have hkhi : (k:ℝ) < 1 := by rw [hperiod]; linarith [hbounds.2]
  have hkint : (-1:ℤ) < k ∧ k < 1 := by
    constructor
    · exact_mod_cast hklo
    · exact_mod_cast hkhi
  have hkzero : k=0 := by omega
  rw [hkzero] at hperiod
  have hzero : u-v=0 := by simpa using hperiod.symm
  linarith [hzero]

/-- Under general position, no boundary contact is isolated as a circle point:
every contact point has a distinct contact point for the same Voronoi cell
within any prescribed positive turn distance. -/
theorem boundary_contact_has_distinct_circle_point {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) (anchor ε : ℝ)
    (hcenters : Function.Injective centers)
    (hdisks : ∀ j, inUnitDisk (centers j))
    (hnoBoundary : ∀ j k l, j≠k → k≠l → j≠l →
      ¬ BoundaryCircumcenter (centers j) (centers k) (centers l))
    (hε : 0 < ε)
    (hcell : VoronoiCell centers i (boundaryPoint anchor)) :
    ∃ v, |v-anchor| < ε ∧ boundaryPoint v ≠ boundaryPoint anchor ∧
      VoronoiCell centers i (boundaryPoint v) := by
  let δ : ℝ := min ε (1/4)
  have hδpos : 0 < δ := lt_min hε (by norm_num)
  have hδle : δ ≤ ε := min_le_left _ _
  have hδlt : δ < 1/2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨v,hvne,hvsmall,hvcell⟩ :=
    boundary_cell_has_nearby_contact centers i anchor hcenters hdisks
      hnoBoundary δ hδpos hcell
  have hsmall : |anchor-v| < 1/2 := by
    calc
      |anchor-v| = |v-anchor| := abs_sub_comm anchor v
      _ < δ := hvsmall
      _ < 1/2 := hδlt
  have hpoints : boundaryPoint anchor ≠ boundaryPoint v := by
    intro heq
    have hturn := boundaryPoint_eq_of_turn_difference_lt_half hsmall heq
    exact hvne hturn.symm
  exact ⟨v,hvsmall.trans_le hδle,hpoints.symm,hvcell⟩

/-- Combining the local non-isolation result with the short-arc description,
every boundary cell of a general-position strict cover has positive-width
cyclic contact. -/
theorem every_boundary_cell_has_positive_cyclic_arc {n : ℕ}
    (centers : Fin n → Point) {r : ℝ}
    (hcover : covers n centers r) (hr : r < radius)
    (hnoReturn : ∀ i a b, sqNorm a=1 → sqNorm b=1 →
      VoronoiCell centers i a → VoronoiCell centers i b →
      ∀ x, CircularCap a b x → VoronoiCell centers i x)
    (hcenters : Function.Injective centers)
    (hdisks : ∀ i, inUnitDisk (centers i))
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {i : Fin n} (hboundary : i ∈ unitBoundaryCells centers) :
    ∃ lo arcHi, lo < arcHi ∧
      (-(1/10 : ℝ) ≤ lo ∧ arcHi ≤ 11/10) ∧
      arcHi-lo < (boundaryArcTurns : ℝ) ∧
      ∀ u, (0 ≤ u ∧ u ≤ 1) →
        (VoronoiCell centers i (boundaryPoint u) ↔
          ∃ v ∈ Set.Icc lo arcHi, v=u ∨ v=u+1 ∨ v+1=u) := by
  classical
  obtain ⟨lo,hi,hlohi,hbounds,hspan,hchar⟩ :=
    every_boundary_cell_has_cyclic_contact_arc centers hcover hr hnoReturn hboundary
  simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ, true_and] at hboundary
  obtain ⟨p,hp,hcell⟩ := hboundary
  obtain ⟨anchor,hanchorBounds,hanchorPoint⟩ := exists_boundary_turn_param hp
  have hanchor : VoronoiCell centers i (boundaryPoint anchor) := by
    rw [hanchorPoint]
    exact hcell
  obtain ⟨v,_hvsmall,hvpoint,hvcell⟩ :=
    boundary_contact_has_distinct_circle_point centers i anchor (1/4) hcenters
      hdisks hnoBoundary (by norm_num) hanchor
  obtain ⟨w,hwBounds,hpointw⟩ := exists_boundary_turn_param
    (by simpa using boundaryPoint_sqNorm v)
  have hwcell : VoronoiCell centers i (boundaryPoint w) := by
    rw [hpointw]
    exact hvcell
  obtain ⟨x,hxRange,hshiftx⟩ := (hchar anchor hanchorBounds).mp hanchor
  obtain ⟨y,hyRange,hshifty⟩ := (hchar w hwBounds).mp hwcell
  refine ⟨lo,hi,?_,hbounds,hspan,hchar⟩
  by_contra hnot
  have hloEq : lo=hi := le_antisymm hlohi (le_of_not_gt hnot)
  have hxParts := Set.mem_Icc.mp hxRange
  have hyParts := Set.mem_Icc.mp hyRange
  have hxlo : x=lo := by linarith [hxParts.1,hxParts.2,hloEq]
  have hylo : y=lo := by linarith [hyParts.1,hyParts.2,hloEq]
  have hxy : x=y := hxlo.trans hylo.symm
  have hpointx : boundaryPoint x = boundaryPoint anchor :=
    boundaryPoint_eq_of_turn_shift hshiftx
  have hpointy : boundaryPoint y = boundaryPoint w :=
    boundaryPoint_eq_of_turn_shift hshifty
  have hanchorW : boundaryPoint anchor = boundaryPoint w := by
    calc
      boundaryPoint anchor = boundaryPoint x := hpointx.symm
      _ = boundaryPoint y := congrArg boundaryPoint hxy
      _ = boundaryPoint w := hpointy
  apply hvpoint
  calc
    boundaryPoint v = boundaryPoint w := hpointw.symm
    _ = boundaryPoint anchor := hanchorW.symm

private theorem cyclic_contact_arc_positive_of_two_contacts {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) (lo hi : ℝ)
    (hlohi : lo ≤ hi)
    (hchar : ∀ u, u ∈ Set.Icc (0:ℝ) 1 →
      (VoronoiCell centers i (boundaryPoint u) ↔
        ∃ v ∈ Set.Icc lo hi, v=u ∨ v=u+1 ∨ v+1=u))
    {u w : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hcellU : VoronoiCell centers i (boundaryPoint u))
    (hw : w ∈ Set.Icc (0:ℝ) 1)
    (hcellW : VoronoiCell centers i (boundaryPoint w))
    (hpoints : boundaryPoint u ≠ boundaryPoint w) : lo < hi := by
  obtain ⟨x,hxRange,hshiftx⟩ := (hchar u hu).mp hcellU
  obtain ⟨y,hyRange,hshifty⟩ := (hchar w hw).mp hcellW
  by_contra hnot
  have hdeg : lo=hi := le_antisymm hlohi (le_of_not_gt hnot)
  have hxParts := Set.mem_Icc.mp hxRange
  have hyParts := Set.mem_Icc.mp hyRange
  have hxlo : x=lo := by linarith [hxParts.1,hxParts.2,hdeg]
  have hylo : y=lo := by linarith [hyParts.1,hyParts.2,hdeg]
  have hxy : x=y := hxlo.trans hylo.symm
  have hpointx : boundaryPoint x = boundaryPoint u :=
    boundaryPoint_eq_of_turn_shift hshiftx
  have hpointy : boundaryPoint y = boundaryPoint w :=
    boundaryPoint_eq_of_turn_shift hshifty
  apply hpoints
  calc
    boundaryPoint u = boundaryPoint x := hpointx.symm
    _ = boundaryPoint y := congrArg boundaryPoint hxy
    _ = boundaryPoint w := hpointy

/-- In a general-position owner walk, every boundary cell appears in an open
sector. Thus the sector-owner image equals the full set of boundary cells. -/
theorem CyclicBoundaryOwnerWalk.all_boundary_cells_are_positive_arc_owners
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) :
    ∀ i, i ∈ unitBoundaryCells centers →
      ∃ k : Fin (model.cuts.length-1), model.gapOwner k=i := by
  intro i hi
  have hboundary : i ∈ unitBoundaryCells centers := hi
  simp only [unitBoundaryCells,Finset.mem_filter,Finset.mem_univ,true_and] at hboundary
  obtain ⟨p,hp,hcell⟩ := hboundary
  obtain ⟨u,hu,hpoint⟩ := exists_boundary_turn_param hp
  have hcellU : VoronoiCell centers i (boundaryPoint u) := by
    rw [hpoint]
    exact hcell
  obtain ⟨v,_hvsmall,hpointNe,hcellV⟩ :=
    boundary_contact_has_distinct_circle_point centers i u (1/4)
      model.centers_injective model.centers_in_disk hnoBoundary (by norm_num) hcellU
  obtain ⟨w,hw,hpointW⟩ := exists_boundary_turn_param
    (by simpa using boundaryPoint_sqNorm v)
  have hcellW : VoronoiCell centers i (boundaryPoint w) := by
    rw [hpointW]
    exact hcellV
  have hpointsUW : boundaryPoint u ≠ boundaryPoint w := by
    intro heq
    apply hpointNe
    calc
      boundaryPoint v = boundaryPoint w := hpointW.symm
      _ = boundaryPoint u := heq.symm
  have hArc := model.arc_characterization i hi
  have hpositive := cyclic_contact_arc_positive_of_two_contacts centers i
    (model.arcLo i) (model.arcHi i) hArc.1 hArc.2.2 hu hcellU hw hcellW hpointsUW
  have hmemPositive : i ∈ positiveBoundaryCells centers model.arcLo model.arcHi :=
    Finset.mem_filter.mpr ⟨hi,hpositive⟩
  let x : {j : Fin m // j ∈ positiveBoundaryCells centers model.arcLo model.arcHi} :=
    ⟨i,hmemPositive⟩
  refine ⟨model.positive_sector x, ?_⟩
  simpa [x] using model.positive_sector_owner x

/-- The finite owner sequence covers all boundary cells after the generic
perturbation, not just cells already known to have positive arcs. -/
theorem CyclicBoundaryOwnerWalk.gap_owner_image_eq_boundary_cells_of_general_position
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) :
    Finset.univ.image model.gapOwner = unitBoundaryCells centers := by
  classical
  ext i
  constructor
  · intro hi
    rcases Finset.mem_image.mp hi with ⟨k,_,howner⟩
    have hpositive := model.gap_owner_has_positive_arc k (by omega)
    simpa [howner] using (Finset.mem_filter.mp hpositive).1
  · intro hi
    obtain ⟨k,howner⟩ := model.all_boundary_cells_are_positive_arc_owners hnoBoundary i hi
    exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,howner⟩

/-- Every geometric tie in the sorted cut list swaps the two owners. A fixed
owner on both adjacent sectors would contradict the transverse sign change of
the two tied centers' squared-distance difference. -/
theorem CyclicBoundaryOwnerWalk.every_boundary_tie_is_owner_change
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (k : ℕ) (hk : k+2<model.cuts.length)
    (htie : boundaryPoint (model.cuts.get ⟨k+1,by omega⟩) ∈
      boundaryTiePoints centers) :
    model.gapOwner ⟨k,by omega⟩ ≠ model.gapOwner ⟨k+1,by omega⟩ := by
  classical
  let left : Fin (model.cuts.length-1) := ⟨k,by omega⟩
  let right : Fin (model.cuts.length-1) := ⟨k+1,by omega⟩
  let lo := model.cuts.get ⟨k,by omega⟩
  let cut := model.cuts.get ⟨k+1,by omega⟩
  let hi := model.cuts.get ⟨k+2,by omega⟩
  let p := boundaryPoint cut
  have hloCut : lo<cut := by
    have h := model.cuts_sorted.getElem_lt_getElem_of_lt
      (i:=k) (j:=k+1) (hi:=by omega) (hj:=by omega) (by omega)
    simpa [lo,cut] using h
  have hcutHi : cut<hi := by
    have h := model.cuts_sorted.getElem_lt_getElem_of_lt
      (i:=k+1) (j:=k+2) (hi:=by omega) (hj:=by omega) (by omega)
    simpa [cut,hi] using h
  have hleftEnds := model.gap_endpoints left (by omega)
  have hrightEnds := model.gap_endpoints right (by omega)
  have hleftCell : VoronoiCell centers (model.gapOwner left) p := by
    simpa [p,cut] using hleftEnds.2
  obtain ⟨a,b,hab,ha,hb,hall⟩ :=
    boundary_tie_has_exactly_two_owners centers hnoBoundary htie
  have hiOwner : model.gapOwner left = a ∨ model.gapOwner left = b :=
    hall (model.gapOwner left) hleftCell
  intro hsame
  have hrightOwner : model.gapOwner right = model.gapOwner left := hsame.symm
  have hrightCell : VoronoiCell centers (model.gapOwner left) p := by
    rw [← hrightOwner]
    simpa [p,cut] using hrightEnds.1
  let ε : ℝ := min (cut-lo) (hi-cut) / 2
  have hminpos : 0 < min (cut-lo) (hi-cut) :=
    lt_min (sub_pos.mpr hloCut) (sub_pos.mpr hcutHi)
  have hεpos : 0 < ε := by dsimp [ε]; positivity
  have hεleft : ε < cut-lo := by
    dsimp [ε]
    have hmin := min_le_left (cut-lo) (hi-cut)
    nlinarith
  have hεright : ε < hi-cut := by
    dsimp [ε]
    have hmin := min_le_right (cut-lo) (hi-cut)
    nlinarith
  have hcontradiction {j : Fin m} (hij : model.gapOwner left ≠ j)
      (hother : VoronoiCell centers j p) : False := by
    have hdist : sqDist p (centers (model.gapOwner left)) = sqDist p (centers j) :=
      le_antisymm (hleftCell.2 j) (hother.2 (model.gapOwner left))
    have htieDiff : boundaryDistanceDifference centers (model.gapOwner left) j cut = 0 := by
      dsimp [boundaryDistanceDifference, Geometry.UnitDiskVoronoi.boundaryDistanceDifference,p]
      exact sub_eq_zero.mpr (by simpa [p,cut] using hdist)
    obtain ⟨v,hvnear,hvpositive⟩ := exists_positive_side_of_boundary_tie
      centers (model.gapOwner left) j cut hij model.centers_injective
      model.centers_in_disk ε hεpos htieDiff
    have hvne : v ≠ cut := by
      intro hEq
      subst v
      rw [htieDiff] at hvpositive
      linarith
    rcases lt_or_gt_of_ne hvne with hvLeft | hvRight
    · have habs := abs_lt.mp hvnear
      have hloV : lo<v := by linarith [habs.1,hεleft]
      have hcellV : VoronoiCell centers (model.gapOwner left)
          (boundaryPoint v) := by
        apply model.gap_owner left (by omega) v
        change v∈Set.Ioo lo cut
        exact ⟨hloV,hvLeft⟩
      have hle := hcellV.2 j
      dsimp [boundaryDistanceDifference, Geometry.UnitDiskVoronoi.boundaryDistanceDifference] at hvpositive
      linarith
    · have habs := abs_lt.mp hvnear
      have hvHi : v<hi := by linarith [habs.2,hεright]
      have hcellV : VoronoiCell centers (model.gapOwner left)
          (boundaryPoint v) := by
        have hnext := model.gap_owner right (by omega) v (by
          change v∈Set.Ioo cut hi
          exact ⟨hvRight,hvHi⟩)
        simpa only [hrightOwner] using hnext
      have hle := hcellV.2 j
      dsimp [boundaryDistanceDifference, Geometry.UnitDiskVoronoi.boundaryDistanceDifference] at hvpositive
      linarith
  rcases hiOwner with hia | hib
  · have hne : model.gapOwner left ≠ b := by
      intro heq
      exact hab (hia.symm.trans heq)
    exact hcontradiction hne hb
  · have hne : model.gapOwner left ≠ a := by
      intro heq
      exact hab (heq.symm.trans hib)
    exact hcontradiction hne ha

theorem CyclicBoundaryOwnerWalk.owner_change_iff_boundary_tie
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (k : ℕ) (hk : k+2<model.cuts.length) :
    (model.gapOwner ⟨k,by omega⟩ = model.gapOwner ⟨k+1,by omega⟩) ↔
      boundaryPoint (model.cuts.get ⟨k+1,by omega⟩) ∉
        boundaryTiePoints centers := by
  have htransition := model.adjacent_transition k hk
  constructor
  · intro hsame htie
    exact (model.every_boundary_tie_is_owner_change hnoBoundary k hk htie) hsame
  · intro hnotTie
    rcases htransition with hsame | htie
    · exact hsame
    · exact (hnotTie htie).elim

theorem CyclicBoundaryOwnerWalk.wrap_tie_is_owner_change
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (htie : boundaryPoint 0 ∈ boundaryTiePoints centers) :
    model.gapOwner ⟨0,by have hlen := model.cuts_lower; omega⟩ ≠
      model.gapOwner ⟨model.cuts.length-2,by have hlen := model.cuts_lower; omega⟩ := by
  classical
  have hlen : 12≤model.cuts.length := model.cuts_lower
  let first : Fin (model.cuts.length-1) := ⟨0,by omega⟩
  let last : Fin (model.cuts.length-1) := ⟨model.cuts.length-2,by omega⟩
  let cut1 := model.cuts.get ⟨1,by omega⟩
  let cutLast := model.cuts.get ⟨model.cuts.length-2,by omega⟩
  have h01 : model.cuts.get ⟨0,by omega⟩ < cut1 := by
    have h := model.cuts_sorted.getElem_lt_getElem_of_lt
      (i:=0) (j:=1) (hi:=by omega) (hj:=by omega) (by omega)
    simpa [cut1] using h
  have h0 : 0<cut1 := by rw [model.first_cut_zero] at h01; exact h01
  have hlastOne : cutLast<1 := by
    have h := model.cuts_sorted.getElem_lt_getElem_of_lt
      (i:=model.cuts.length-2) (j:=model.cuts.length-1)
      (hi:=by omega) (hj:=by omega) (by omega)
    have hlt : cutLast < model.cuts.get ⟨model.cuts.length-1,by omega⟩ := by
      simpa [cutLast] using h
    rw [model.last_cut_one] at hlt
    exact hlt
  have hfirstEnds := model.gap_endpoints first (by omega)
  have hlastEnds := model.gap_endpoints last (by omega)
  have hp0 : sqNorm (boundaryPoint 0)=1 := boundaryPoint_sqNorm 0
  have hfirstCell : VoronoiCell centers (model.gapOwner first) (boundaryPoint 0) := by
    have hidx : (⟨first.val,by omega⟩ : Fin model.cuts.length) = ⟨0,by omega⟩ :=
      Fin.ext (by simp [first])
    rw [hidx,model.first_cut_zero] at hfirstEnds
    exact hfirstEnds.1
  obtain ⟨a,b,hab,ha,hb,hall⟩ :=
    boundary_tie_has_exactly_two_owners centers hnoBoundary htie
  have hiOwner : model.gapOwner first=a ∨ model.gapOwner first=b :=
    hall (model.gapOwner first) hfirstCell
  intro hsame
  have hlastOwner : model.gapOwner last = model.gapOwner first := by
    simpa [first,last] using hsame.symm
  have hlastCell : VoronoiCell centers (model.gapOwner first) (boundaryPoint 0) := by
    have h : VoronoiCell centers (model.gapOwner last) (boundaryPoint 1) := by
      have hidx : (⟨last.val+1,by omega⟩ : Fin model.cuts.length) =
          ⟨model.cuts.length-1,by omega⟩ := Fin.ext (by simp [last]; omega)
      rw [hidx,model.last_cut_one] at hlastEnds
      exact hlastEnds.2
    have hpoint : boundaryPoint 1=boundaryPoint 0 := by
      simpa using (boundaryPoint_period_one 0)
    have h' : VoronoiCell centers (model.gapOwner last) (boundaryPoint 0) := by
      rw [← hpoint]
      exact h
    simpa [hlastOwner] using h'
  let ε : ℝ := min cut1 (1-cutLast) / 2
  have hminpos : 0<min cut1 (1-cutLast) := lt_min h0 (by linarith [hlastOne])
  have hεpos : 0<ε := by dsimp [ε]; positivity
  have hεfirst : ε<cut1 := by
    dsimp [ε]
    have hmin := min_le_left cut1 (1-cutLast)
    nlinarith
  have hεlast : ε<1-cutLast := by
    dsimp [ε]
    have hmin := min_le_right cut1 (1-cutLast)
    nlinarith
  have hcontradiction {j : Fin m} (hij : model.gapOwner first ≠ j)
      (hother : VoronoiCell centers j (boundaryPoint 0)) : False := by
    have hdist : sqDist (boundaryPoint 0) (centers (model.gapOwner first)) =
        sqDist (boundaryPoint 0) (centers j) :=
      le_antisymm (hfirstCell.2 j) (hother.2 (model.gapOwner first))
    have htieDiff : boundaryDistanceDifference centers (model.gapOwner first) j 0 = 0 := by
      simpa [boundaryDistanceDifference, Geometry.UnitDiskVoronoi.boundaryDistanceDifference] using sub_eq_zero.mpr hdist
    obtain ⟨v,hvnear,hvpositive⟩ := exists_positive_side_of_boundary_tie
      centers (model.gapOwner first) j 0 hij model.centers_injective
      model.centers_in_disk ε hεpos htieDiff
    have hvne : v≠0 := by
      intro heq
      subst v
      rw [htieDiff] at hvpositive
      linarith
    have hvnear' : |v|<ε := by simpa using hvnear
    rcases lt_or_gt_of_ne hvne with hvNeg | hvPos
    · let w := v+1
      have hwlast : cutLast<w := by
        have hbounds := abs_lt.mp hvnear'
        dsimp [w]
        linarith [hεlast]
      have hwone : w<1 := by dsimp [w]; linarith
      have hcellW : VoronoiCell centers (model.gapOwner first) (boundaryPoint v) := by
        have hlastLeft : model.cuts.get ⟨last.val,by omega⟩ = cutLast := by
          simp [last,cutLast]
        have hlastIndexVal : last.val+1=model.cuts.length-1 := by
          simp [last]
          omega
        have hlastIndex : (⟨last.val+1,by omega⟩ : Fin model.cuts.length) =
            ⟨model.cuts.length-1,by omega⟩ := Fin.ext hlastIndexVal
        have hlastRight : model.cuts.get ⟨last.val+1,by omega⟩ = 1 := by
          rw [hlastIndex,model.last_cut_one]
        have hlastRange : w∈Set.Ioo
            (model.cuts.get ⟨last.val,by omega⟩)
            (model.cuts.get ⟨last.val+1,by omega⟩) := by
          rw [hlastLeft,hlastRight]
          exact ⟨hwlast,hwone⟩
        have h := model.gap_owner last (by omega) w hlastRange
        have hpoint : boundaryPoint w=boundaryPoint v := by
          dsimp [w]
          exact boundaryPoint_period_one v
        rw [hpoint] at h
        simpa [hlastOwner] using h
      have hle := hcellW.2 j
      have hpos' := hvpositive
      dsimp [boundaryDistanceDifference, Geometry.UnitDiskVoronoi.boundaryDistanceDifference] at hpos'
      linarith
    · have hvfirst : v<cut1 := by
        have hbounds := abs_lt.mp hvnear'
        linarith [hεfirst]
      have hvfirstRange : v∈Set.Ioo
          (model.cuts.get ⟨0,by omega⟩) (model.cuts.get ⟨1,by omega⟩) := by
        rw [model.first_cut_zero]
        exact ⟨hvPos,by simpa [cut1] using hvfirst⟩
      have hcellV : VoronoiCell centers (model.gapOwner first) (boundaryPoint v) := by
        exact model.gap_owner first (by omega) v (by simpa [first] using hvfirstRange)
      have hle := hcellV.2 j
      have hpos' := hvpositive
      dsimp [boundaryDistanceDifference, Geometry.UnitDiskVoronoi.boundaryDistanceDifference] at hpos'
      linarith
  rcases hiOwner with hia | hib
  · have hne : model.gapOwner first ≠ b := by
      intro heq
      exact hab (hia.symm.trans heq)
    exact hcontradiction hne hb
  · have hne : model.gapOwner first ≠ a := by
      intro heq
      exact hab (heq.symm.trans hib)
    exact hcontradiction hne ha

theorem CyclicBoundaryOwnerWalk.wrap_owner_change_iff_boundary_tie
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) :
    (model.gapOwner ⟨0,by have hlen := model.cuts_lower; omega⟩ =
      model.gapOwner ⟨model.cuts.length-2,by have hlen := model.cuts_lower; omega⟩) ↔
      boundaryPoint 0 ∉ boundaryTiePoints centers := by
  constructor
  · intro hsame htie
    exact (model.wrap_tie_is_owner_change hnoBoundary htie) hsame
  · intro hnotTie
    rcases model.wrap_transition with hsame | htie
    · exact hsame
    · exact (hnotTie htie).elim

/-- Every owner-entry index is a real boundary tie at its cut. Index zero is
the identified 0/1 seam; every other index is an interior sorted cut. -/
theorem CyclicBoundaryOwnerWalk.ownerEntry_is_boundary_tie
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (j : Fin (model.cuts.length-1)) (hj : j ∈ model.ownerEntryGaps) :
    boundaryPoint (model.cuts.get ⟨j.val, by
      have hlen := model.cuts_lower
      omega⟩) ∈ boundaryTiePoints centers := by
  have hentry : model.gapOwner (model.previousGap j) ≠ model.gapOwner j :=
    (Finset.mem_filter.mp hj).2
  have hjcut : j.val < model.cuts.length := by
    have hjlt := j.isLt
    omega
  by_cases hjzero : j.val=0
  · have hprev : model.previousGap j =
        (⟨model.cuts.length-2, by have hlen := model.cuts_lower; omega⟩ :
          Fin (model.cuts.length-1)) := by
      apply Fin.ext
      rw [model.previousGap_val_zero j hjzero]
    have hcurr : j = (⟨0, by have hlen := model.cuts_lower; omega⟩ :
        Fin (model.cuts.length-1)) := Fin.ext hjzero
    have hwrap :
        model.gapOwner ⟨0, by have hlen := model.cuts_lower; omega⟩ ≠
          model.gapOwner ⟨model.cuts.length-2,
            by have hlen := model.cuts_lower; omega⟩ := by
      intro heq
      have hprevOwner := congrArg model.gapOwner hprev
      have hcurrOwner := congrArg model.gapOwner hcurr
      exact hentry (hprevOwner.trans (heq.symm.trans hcurrOwner.symm))
    have htie : boundaryPoint 0 ∈ boundaryTiePoints centers := by
      by_contra hnot
      exact hwrap ((model.wrap_owner_change_iff_boundary_tie hnoBoundary).mpr hnot)
    change boundaryPoint
      (model.cuts.get ⟨j.val, by have hlen := model.cuts_lower; omega⟩) ∈
        boundaryTiePoints centers
    have hidx : (⟨j.val, by have hlen := model.cuts_lower; omega⟩ :
        Fin model.cuts.length) = ⟨0, by have hlen := model.cuts_lower; omega⟩ :=
      Fin.ext hjzero
    rw [hidx,model.first_cut_zero]
    exact htie
  · let k : ℕ := j.val-1
    have hk : k+2<model.cuts.length := by
      dsimp [k]
      have hjlt := j.isLt
      omega
    have hprev : model.previousGap j =
        (⟨k, by dsimp [k]; have hjlt := j.isLt; omega⟩ :
          Fin (model.cuts.length-1)) := by
      apply Fin.ext
      rw [model.previousGap_val_pos j hjzero]
    have hcurr : (⟨k+1, by dsimp [k]; have hjlt := j.isLt; omega⟩ :
        Fin (model.cuts.length-1)) = j := by
      apply Fin.ext
      dsimp [k]
      omega
    have hneq : model.gapOwner ⟨k, by dsimp [k]; have hjlt := j.isLt; omega⟩ ≠
        model.gapOwner ⟨k+1, by dsimp [k]; have hjlt := j.isLt; omega⟩ := by
      intro heq
      have hprevOwner := congrArg model.gapOwner hprev
      have hcurrOwner := congrArg model.gapOwner hcurr
      exact hentry (hprevOwner.trans (heq.trans hcurrOwner))
    have htie :
        boundaryPoint (model.cuts.get ⟨k+1, by dsimp [k]; have hjlt := j.isLt; omega⟩)
          ∈ boundaryTiePoints centers := by
      by_contra hnot
      exact hneq ((model.owner_change_iff_boundary_tie hnoBoundary k hk).mpr hnot)
    have hcut : (⟨k+1, by dsimp [k]; have hjlt := j.isLt; omega⟩ :
        Fin model.cuts.length) = ⟨j.val,hjcut⟩ := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa [hcut] using htie

/-- The tie attached to an owner entry is incident to the old and new center,
and both corresponding auxiliary rods have length at most the model radius. -/
theorem CyclicBoundaryOwnerWalk.ownerEntry_contact_rods_le_radius
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (j : Fin (model.cuts.length-1)) (hj : j ∈ model.ownerEntryGaps) :
    let p := boundaryPoint (model.cuts.get ⟨j.val, by
      have hlen := model.cuts_lower
      omega⟩)
    p ∈ boundaryTiePoints centers ∧
      length (vsub p (centers (model.gapOwner (model.previousGap j)))) ≤ r ∧
      length (vsub p (centers (model.gapOwner j))) ≤ r := by
  have hlen : 12≤model.cuts.length := model.cuts_lower
  have hjcut : j.val < model.cuts.length := by
    have hjlt := j.isLt
    omega
  let p := boundaryPoint (model.cuts.get ⟨j.val,hjcut⟩)
  have htie := model.ownerEntry_is_boundary_tie hnoBoundary j hj
  have hnewCell : VoronoiCell centers (model.gapOwner j) p := by
    have hnew := model.gap_endpoints j (by omega)
    change VoronoiCell centers (model.gapOwner j)
      (boundaryPoint (model.cuts.get ⟨j.val,by omega⟩))
    exact hnew.1
  have holdCell : VoronoiCell centers (model.gapOwner (model.previousGap j)) p := by
    change VoronoiCell centers (model.gapOwner (model.previousGap j))
      (boundaryPoint (model.cuts.get ⟨j.val,hjcut⟩))
    by_cases hjzero : j.val=0
    · have hlast := model.gap_endpoints
        (⟨model.cuts.length-2,by omega⟩ : Fin (model.cuts.length-1)) (by omega)
      have hlastIdx : (⟨model.cuts.length-2+1,by omega⟩ : Fin model.cuts.length) =
          ⟨model.cuts.length-1,by omega⟩ := by
        have hval : model.cuts.length-2+1=model.cuts.length-1 := by omega
        exact Fin.ext hval
      have hlastAtOne : VoronoiCell centers
          (model.gapOwner ⟨model.cuts.length-2,by omega⟩) (boundaryPoint 1) := by
        rw [hlastIdx,model.last_cut_one] at hlast
        exact hlast.2
      have hperiod : boundaryPoint 1=boundaryPoint 0 := by
        simpa using boundaryPoint_period_one 0
      have hcutzero : model.cuts.get ⟨j.val,hjcut⟩=0 := by
        have hidx : (⟨j.val,hjcut⟩ : Fin model.cuts.length) =
            ⟨0,by omega⟩ := Fin.ext hjzero
        rw [hidx,model.first_cut_zero]
      have hprev : model.previousGap j =
          (⟨model.cuts.length-2,by omega⟩ : Fin (model.cuts.length-1)) := by
        apply Fin.ext
        rw [model.previousGap_val_zero j hjzero]
      rw [hcutzero,hprev,←hperiod]
      exact hlastAtOne
    · have hprev : model.previousGap j =
          (⟨j.val-1,by have hjlt := j.isLt; omega⟩ :
            Fin (model.cuts.length-1)) := by
        apply Fin.ext
        rw [model.previousGap_val_pos j hjzero]
      have hrightIdx :
          (⟨(model.previousGap j).val+1,by omega⟩ : Fin model.cuts.length) =
            ⟨j.val,hjcut⟩ := by
        apply Fin.ext
        have hprevVal := model.previousGap_val_pos j hjzero
        change (model.previousGap j).val+1=j.val
        rw [hprevVal]
        omega
      have hold := (model.gap_endpoints (model.previousGap j) (by omega)).2
      rw [hrightIdx] at hold
      exact hold
  refine ⟨htie, model.contact_rod_length_le_radius holdCell,
    model.contact_rod_length_le_radius hnewCell⟩

/-- The sorted boundary-entry list carries its actual tie point and both
radius-bounded rods at every index. -/
theorem CyclicBoundaryOwnerWalk.ownerEntrySequence_contact_rods
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (j : Fin (model.cuts.length-1)) (hj : j ∈ model.ownerEntrySequence) :
    let p := boundaryPoint (model.cuts.get ⟨j.val, by
      have hlen := model.cuts_lower
      omega⟩)
    p ∈ boundaryTiePoints centers ∧
      length (vsub p (centers (model.gapOwner (model.previousGap j)))) ≤ r ∧
      length (vsub p (centers (model.gapOwner j))) ≤ r := by
  exact model.ownerEntry_contact_rods_le_radius hnoBoundary j
    ((model.ownerEntrySequence_mem j).mp hj)

/-- Every strict interior sorted cut is an owner-entry cut. The only possible
extra entry is the identified 0/1 seam. -/
theorem CyclicBoundaryOwnerWalk.ownerEntry_interior_cut_mem
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (j : Fin (model.cuts.length-1)) (hjzero : j.val≠0) :
    j ∈ model.ownerEntryGaps := by
  have hlen : 12≤model.cuts.length := model.cuts_lower
  have hjlt : j.val<model.cuts.length-1 := j.isLt
  have hjlen : j.val<model.cuts.length := by omega
  have hcutPos : 0 < model.cuts.get ⟨j.val,hjlen⟩ := by
    have hlt := model.cuts_sorted.getElem_lt_getElem_of_lt
      (i:=0) (j:=j.val) (hi:=by omega) (hj:=hjlen) (by omega)
    have hfirst : model.cuts[0]=0 := by simpa using model.first_cut_zero
    rw [hfirst] at hlt
    exact hlt
  have hcutLtOne : model.cuts.get ⟨j.val,hjlen⟩<1 := by
    have hlt := model.cuts_sorted.getElem_lt_getElem_of_lt
      (i:=j.val) (j:=model.cuts.length-1) (hi:=hjlen)
      (hj:=by omega) (by omega)
    have hlastBounds := model.cut_get_bounds (model.cuts.length-1) (by omega)
    exact hlt.trans_le hlastBounds.2
  have htie : boundaryPoint (model.cuts.get ⟨j.val,hjlen⟩) ∈
      boundaryTiePoints centers := by
    have hmem : model.cuts.get ⟨j.val,hjlen⟩∈model.cuts := List.get_mem _ _
    rcases (model.cuts_exact _).mp hmem with hzero | hone | htie
    · rw [hzero] at hcutPos
      exact (lt_irrefl _ hcutPos).elim
    · rw [hone] at hcutLtOne
      exact (lt_irrefl _ hcutLtOne).elim
    · exact htie.2
  let k : ℕ := j.val-1
  have hk : k+2<model.cuts.length := by dsimp [k]; omega
  have hcutIdx : (⟨k+1,by dsimp [k]; omega⟩ : Fin model.cuts.length) =
      ⟨j.val,hjlen⟩ := by
    apply Fin.ext
    dsimp [k]
    omega
  have htransition :
      model.gapOwner ⟨k,by dsimp [k]; omega⟩ ≠
        model.gapOwner ⟨k+1,by dsimp [k]; omega⟩ := by
    intro heq
    have hnot :=
      (model.owner_change_iff_boundary_tie hnoBoundary k hk).mp heq
    have htie' : boundaryPoint
        (model.cuts.get ⟨k+1,by dsimp [k]; omega⟩)∈boundaryTiePoints centers := by
      rw [hcutIdx]
      exact htie
    exact hnot htie'
  have hprev : model.previousGap j =
      (⟨k,by dsimp [k]; omega⟩ : Fin (model.cuts.length-1)) := by
    apply Fin.ext
    rw [model.previousGap_val_pos j hjzero]
  have hcurr : (⟨k+1,by dsimp [k]; omega⟩ : Fin (model.cuts.length-1))=j := by
    apply Fin.ext
    dsimp [k]
    omega
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro heq
  have hprevOwner := congrArg model.gapOwner hprev
  have hcurrOwner := congrArg model.gapOwner hcurr
  have heq' : model.gapOwner ⟨k,by dsimp [k]; omega⟩ =
      model.gapOwner ⟨k+1,by dsimp [k]; omega⟩ :=
    hprevOwner.symm.trans (heq.trans hcurrOwner.symm)
  exact htransition heq'

/-- The sorted cut list has at most B+2 entries: all interior cuts are owner
entries, and the 0/1 seam contributes at most one more. -/
theorem CyclicBoundaryOwnerWalk.cuts_length_le_boundary_cells_add_two
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) :
    model.cuts.length ≤
      (positiveBoundaryCells centers model.arcLo model.arcHi).card+2 := by
  classical
  let entries := model.ownerEntryGaps
  let shift : Fin (model.cuts.length-2) → Fin (model.cuts.length-1) :=
    fun i => ⟨i.val+1,by have hlen := model.cuts_lower; omega⟩
  let f : Fin (model.cuts.length-2) → {j : Fin (model.cuts.length-1) //
      j∈entries} := fun i => ⟨shift i, by
        apply model.ownerEntry_interior_cut_mem hnoBoundary
        simp [shift]⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hval := congrArg (fun x : {j : Fin (model.cuts.length-1) //
      j∈entries} => x.val) hab
    apply Fin.ext
    have hshift := congrArg Fin.val hval
    have hvalue : a.val+1=b.val+1 := by simpa [f,shift] using hshift
    omega
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin,Fintype.card_coe] at hcard
  have hbound : model.cuts.length-2≤entries.card := by simpa [entries] using hcard
  rw [model.ownerEntry_count_eq_positive_cells] at hbound
  omega

theorem CyclicBoundaryOwnerWalk.boundary_cells_add_one_le_cuts_length
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) :
    (positiveBoundaryCells centers model.arcLo model.arcHi).card+1 ≤
      model.cuts.length := by
  classical
  let entries := model.ownerEntryGaps
  have hcard : entries.card ≤ model.cuts.length-1 := by
    have h := Finset.card_le_card (Finset.subset_univ entries)
    simpa [entries,Fintype.card_fin] using h
  change model.ownerEntryGaps.card ≤ model.cuts.length-1 at hcard
  rw [model.ownerEntry_count_eq_positive_cells] at hcard
  have hlenPos : 0<model.cuts.length := by
    have hlen := model.cuts_lower
    omega
  have hsub : model.cuts.length-1<model.cuts.length :=
    Nat.sub_lt hlenPos (by decide)
  exact Nat.succ_le_of_lt (lt_of_le_of_lt hcard hsub)

private theorem CyclicBoundaryOwnerWalk.owner_gap_equal_at_nonentry
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (j : Fin (model.cuts.length-1)) (hj : j∉model.ownerEntryGaps) :
    model.gapOwner (model.previousGap j)=model.gapOwner j := by
  have hmem : j∈model.ownerEntryGaps ↔
      model.gapOwner (model.previousGap j)≠model.gapOwner j := by
    simp [ownerEntryGaps]
  exact not_ne_iff.mp (fun hne => hj (hmem.mpr hne))

/-- On an entry-free interval, every open gap keeps the owner at the first
index. For consecutive entries, apply this through the gap immediately before
the second entry. -/
theorem CyclicBoundaryOwnerWalk.owner_gap_constant_on_entry_free_interval
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    {a b : Fin (model.cuts.length-1)}
    (hfree : ∀ j : Fin (model.cuts.length-1),
      a.val<j.val ∧ j.val≤b.val → j∉model.ownerEntryGaps)
    (k : Fin (model.cuts.length-1))
    (hleft : a.val≤k.val) (hright : k.val≤b.val) :
    model.gapOwner k=model.gapOwner a := by
  have hconst : ∀ n, a.val≤n → ∀ hnB : n≤b.val,
      model.gapOwner ⟨n,Nat.lt_of_le_of_lt hnB b.isLt⟩=model.gapOwner a := by
    intro n hstart
    induction n, hstart using Nat.le_induction with
    | base =>
      intro hnB
      have hidx : (⟨a.val,Nat.lt_of_le_of_lt hnB b.isLt⟩ :
          Fin (model.cuts.length-1))=a := Fin.ext rfl
      exact congrArg model.gapOwner hidx
    | succ n hn ih =>
      intro hnB
      have hnB' : n≤b.val := by omega
      have hprevOwner := ih hnB'
      let j : Fin (model.cuts.length-1) :=
        ⟨n+1,Nat.lt_of_le_of_lt hnB b.isLt⟩
      have hjfree : j∉model.ownerEntryGaps := by
        apply hfree j
        dsimp [j]
        exact ⟨by omega,hnB⟩
      have hstep := model.owner_gap_equal_at_nonentry j hjfree
      have hprev : model.previousGap j=
          (⟨n,Nat.lt_of_le_of_lt hnB' b.isLt⟩ : Fin (model.cuts.length-1)) := by
        apply Fin.ext
        rw [model.previousGap_val_pos j (by dsimp [j]; omega)]
        rfl
      have hcurrent : j=
          (⟨n+1,Nat.lt_of_le_of_lt hnB b.isLt⟩ : Fin (model.cuts.length-1)) :=
        Fin.ext rfl
      have hstepVal : model.gapOwner ⟨n,Nat.lt_of_le_of_lt hnB' b.isLt⟩=
          model.gapOwner ⟨n+1,Nat.lt_of_le_of_lt hnB b.isLt⟩ := by
        have hprevOwner' := congrArg model.gapOwner hprev
        have hcurrentOwner := congrArg model.gapOwner hcurrent
        exact hprevOwner'.symm.trans (hstep.trans hcurrentOwner)
      exact hstepVal.symm.trans hprevOwner
  have hresult := hconst k.val hleft hright
  simpa using hresult

/-- In the sorted entry sequence, the old owner at the next boundary tie is
the new owner at the current tie. Thus each listed tie joins consecutive
boundary cells in the cyclic order. -/
theorem CyclicBoundaryOwnerWalk.ownerEntrySequence_adjacent_transition
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin (model.ownerEntrySequence.length-1)) :
    model.gapOwner (model.previousGap
      (model.ownerEntrySequence.get ⟨i.val+1,by omega⟩)) =
    model.gapOwner (model.ownerEntrySequence.get ⟨i.val,by omega⟩) := by
  let a : Fin (model.cuts.length-1) :=
    model.ownerEntrySequence.get ⟨i.val,by omega⟩
  let b : Fin (model.cuts.length-1) :=
    model.ownerEntrySequence.get ⟨i.val+1,by omega⟩
  have hpos : (⟨i.val,by omega⟩ : Fin model.ownerEntrySequence.length) <
      ⟨i.val+1,by omega⟩ := by
    apply Fin.lt_def.mpr
    simp
  have hsorted := model.ownerEntrySequence_sorted.strictMono_get hpos
  have hab : a.val < b.val := by
    have hfin : a < b := by simpa [a,b] using hsorted
    exact Fin.lt_def.mp hfin
  have haSeq : a∈model.ownerEntrySequence := by
    simp [a]
  have hbSeq : b∈model.ownerEntrySequence := by
    simp [b]
  have ha : a∈model.ownerEntryGaps :=
    (model.ownerEntrySequence_mem a).mp haSeq
  have hb : b∈model.ownerEntryGaps :=
    (model.ownerEntrySequence_mem b).mp hbSeq
  have hbpos : b.val≠0 := by omega
  have hfree : ∀ j : Fin (model.cuts.length-1),
      a.val<j.val ∧ j.val≤(model.previousGap b).val →
        j∉model.ownerEntryGaps := by
    intro j ⟨haj,hjp⟩ hj
    have hprevVal := model.previousGap_val_pos b hbpos
    have hjBeforeB : j.val<b.val := by rw [hprevVal] at hjp; omega
    have hnot := model.ownerEntrySequence_no_entry_between i j hj
    have hbetween :
        (model.ownerEntrySequence.get ⟨i.val,by omega⟩).val<j.val ∧
          j.val<(model.ownerEntrySequence.get ⟨i.val+1,by omega⟩).val := by
      simpa [a,b] using ⟨haj,hjBeforeB⟩
    exact hnot hbetween
  have hleft : a.val≤(model.previousGap b).val := by
    have hprevVal := model.previousGap_val_pos b hbpos
    rw [hprevVal]
    omega
  have hconst := model.owner_gap_constant_on_entry_free_interval
    (a:=a) (b:=model.previousGap b) hfree (model.previousGap b) hleft le_rfl
  simpa [a,b] using hconst

/-- The cyclic entry sequence has at least eleven positions, matching the
proved lower bound on positive-width boundary cells. -/
theorem CyclicBoundaryOwnerWalk.ownerEntrySequence_length_ge_eleven
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) :
    11≤model.ownerEntrySequence.length := by
  calc
    11≤(Finset.univ.image model.gapOwner).card :=
      model.gap_owner_label_count_bounds.1
    _=(positiveBoundaryCells centers model.arcLo model.arcHi).card :=
      congrArg Finset.card model.gap_owner_image_eq_positive_cells
    _=model.ownerEntrySequence.length :=
      model.ownerEntrySequence_length.symm

private theorem CyclicBoundaryOwnerWalk.ownerEntrySequence_entry_bounds
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (j : Fin (model.cuts.length-1)) (hj : j∈model.ownerEntryGaps) :
    (model.ownerEntrySequence.get ⟨0, by
      have h := model.ownerEntrySequence_length_ge_eleven
      exact lt_of_lt_of_le (by decide : 0<11) h⟩).val ≤ j.val ∧
      j.val ≤ (model.ownerEntrySequence.get ⟨
        model.ownerEntrySequence.length-1, by
          have hlen := model.ownerEntrySequence_length_ge_eleven
          exact Nat.sub_lt (by omega) (by decide)⟩).val := by
  have hlen := model.ownerEntrySequence_length_ge_eleven
  let firstIdx : Fin model.ownerEntrySequence.length := ⟨0, by omega⟩
  let lastIdx : Fin model.ownerEntrySequence.length :=
    ⟨model.ownerEntrySequence.length-1, by omega⟩
  let firstEntry := model.ownerEntrySequence.get firstIdx
  let lastEntry := model.ownerEntrySequence.get lastIdx
  have hjSeq : j∈model.ownerEntrySequence :=
    (model.ownerEntrySequence_mem j).2 hj
  obtain ⟨q,hq⟩ :=
    (List.exists_mem_iff_get
      (p:=fun x : Fin (model.cuts.length-1) => x=j)).mp
      ⟨j,hjSeq,rfl⟩
  have hfirst : firstEntry.val≤j.val := by
    by_cases hq0 : q.val=0
    · have hqfirst : q=firstIdx := Fin.ext hq0
      have heq : j=firstEntry := by
        calc
          j=model.ownerEntrySequence.get q := hq.symm
          _=model.ownerEntrySequence.get firstIdx := congrArg
            model.ownerEntrySequence.get hqfirst
          _=firstEntry := rfl
      exact le_of_eq (congrArg Fin.val heq).symm
    · have hqpos : firstIdx<q := Fin.lt_def.mpr (by
        dsimp [firstIdx]
        exact Nat.pos_of_ne_zero hq0)
      have hsort := model.ownerEntrySequence_sorted.strictMono_get hqpos
      have hlt := Fin.lt_def.mp hsort
      exact Nat.le_of_lt (calc
        firstEntry.val<(model.ownerEntrySequence.get q).val := by
          simpa [firstEntry] using hlt
        _=j.val := congrArg Fin.val hq)
  have hlast : j.val≤lastEntry.val := by
    by_cases hqLast : q.val=lastIdx.val
    · have hqeq : q=lastIdx := Fin.ext hqLast
      have heq : j=lastEntry := by
        calc
          j=model.ownerEntrySequence.get q := hq.symm
          _=model.ownerEntrySequence.get lastIdx := congrArg
            model.ownerEntrySequence.get hqeq
          _=lastEntry := rfl
      exact le_of_eq (congrArg Fin.val heq)
    · have hqLt : q<lastIdx := Fin.lt_def.mpr (by
        have hqbound : q.val≤lastIdx.val := by
          dsimp [lastIdx]
          omega
        omega)
      have hsort := model.ownerEntrySequence_sorted.strictMono_get hqLt
      have hlt := Fin.lt_def.mp hsort
      exact Nat.le_of_lt (calc
        j.val=(model.ownerEntrySequence.get q).val := (congrArg Fin.val hq).symm
        _<lastEntry.val := by simpa [lastEntry] using hlt)
  simpa [firstIdx,lastIdx,firstEntry,lastEntry] using ⟨hfirst,hlast⟩

/-- Under the no-boundary-circumcenter condition, every interior cut is an
entry. Therefore consecutive entries in angular order use consecutive cut
indices; no empty index can be skipped between them. -/
theorem CyclicBoundaryOwnerWalk.ownerEntrySequence_adjacent_indices
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (i : Fin (model.ownerEntrySequence.length-1)) :
    (model.ownerEntrySequence.get ⟨i.val+1,by omega⟩).val =
      (model.ownerEntrySequence.get ⟨i.val,by omega⟩).val+1 := by
  let a : Fin (model.cuts.length-1) :=
    model.ownerEntrySequence.get ⟨i.val,by omega⟩
  let b : Fin (model.cuts.length-1) :=
    model.ownerEntrySequence.get ⟨i.val+1,by omega⟩
  have hab : a.val<b.val := by
    have hnext : i.val+1<model.ownerEntrySequence.length := by
      have hi := i.isLt
      omega
    have hi : (⟨i.val,by omega⟩ : Fin model.ownerEntrySequence.length) <
        ⟨i.val+1,hnext⟩ := Fin.lt_def.mpr (Nat.lt_succ_self i.val)
    have hs := model.ownerEntrySequence_sorted.strictMono_get hi
    have hv : a<b := by simpa [a,b] using hs
    exact Fin.lt_def.mp hv
  have hstep : b.val≤a.val+1 := by
    by_contra h
    have hskip : a.val+1<b.val := by omega
    let j : Fin (model.cuts.length-1) := ⟨a.val+1,by omega⟩
    have hjzero : j.val≠0 := by dsimp [j]; omega
    have hjEntry := model.ownerEntry_interior_cut_mem hnoBoundary j hjzero
    have hbetween : a.val<j.val∧j.val<b.val := by
      dsimp [j]
      omega
    exact model.ownerEntrySequence_no_entry_between i j hjEntry hbetween
  omega

/-- Every non-wrap boundary-cell arc between consecutive owner entries is one
cut gap, so its turn width is strictly below the exact `9974/100000` cap. -/
theorem CyclicBoundaryOwnerWalk.ownerEntrySequence_adjacent_turn_gap_lt_cap
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (i : Fin (model.ownerEntrySequence.length-1)) :
    model.cuts.get ⟨(model.ownerEntrySequence.get
      ⟨i.val+1,by omega⟩).val,by omega⟩ -
      model.cuts.get ⟨(model.ownerEntrySequence.get
        ⟨i.val,by omega⟩).val,by omega⟩ < (boundaryArcTurns : ℝ) := by
  let a : Fin (model.cuts.length-1) :=
    model.ownerEntrySequence.get ⟨i.val,by omega⟩
  let b : Fin (model.cuts.length-1) :=
    model.ownerEntrySequence.get ⟨i.val+1,by omega⟩
  have hindices := model.ownerEntrySequence_adjacent_indices hnoBoundary i
  have hstep : b.val=a.val+1 := by simpa [a,b] using hindices
  have hgap := model.gap_turn_width_lt_cap a (by omega)
  have hpoint : model.cuts.get ⟨b.val,by omega⟩ =
      model.cuts.get ⟨a.val+1,by omega⟩ := by
    congr 1
    exact Fin.ext hstep
  calc
    model.cuts.get ⟨b.val,by omega⟩ - model.cuts.get ⟨a.val,by omega⟩ =
        model.cuts.get ⟨a.val+1,by omega⟩ - model.cuts.get ⟨a.val,by omega⟩ := by
      rw [hpoint]
    _ < (boundaryArcTurns : ℝ) := hgap

/-- Under the no-boundary-circumcenter condition, the last owner entry is the
last interior cut immediately before turn 1. -/
theorem CyclicBoundaryOwnerWalk.ownerEntrySequence_last_index
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) :
    (model.ownerEntrySequence.get ⟨
      model.ownerEntrySequence.length-1, by
        have h := model.ownerEntrySequence_length_ge_eleven
        exact Nat.sub_lt (by omega) (by decide)⟩).val =
      model.cuts.length-2 := by
  let lastIdx : Fin model.ownerEntrySequence.length :=
    ⟨model.ownerEntrySequence.length-1, by
      have h := model.ownerEntrySequence_length_ge_eleven
      exact Nat.sub_lt (by omega) (by decide)⟩
  let lastEntry := model.ownerEntrySequence.get lastIdx
  let lastGap : Fin (model.cuts.length-1) :=
    ⟨model.cuts.length-2, by have h := model.cuts_lower; omega⟩
  have hlastMem : lastGap∈model.ownerEntryGaps :=
    model.ownerEntry_interior_cut_mem hnoBoundary lastGap (by
      dsimp [lastGap]
      have h := model.cuts_lower
      omega)
  have hbounds := model.ownerEntrySequence_entry_bounds lastGap hlastMem
  have hupper : lastEntry.val≤model.cuts.length-2 := by
    have hlt := lastEntry.isLt
    dsimp [lastEntry,lastIdx] at hlt
    omega
  have hlower : model.cuts.length-2≤lastEntry.val := by
    have h := hbounds.2
    dsimp [lastGap] at h
    exact h
  exact le_antisymm hupper hlower

/-- The first entry is at the 0/1 seam exactly when the seam is a geometric
boundary tie. Otherwise the first entry is the first interior cut. -/
theorem CyclicBoundaryOwnerWalk.ownerEntrySequence_first_index_zero_iff_seam_tie
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) :
    (model.ownerEntrySequence.get ⟨0, by
      have h := model.ownerEntrySequence_length_ge_eleven
      exact lt_of_lt_of_le (by decide : 0<11) h⟩).val=0 ↔
      boundaryPoint 0∈boundaryTiePoints centers := by
  let firstIdx : Fin model.ownerEntrySequence.length :=
    ⟨0, by have h := model.ownerEntrySequence_length_ge_eleven; omega⟩
  let firstEntry := model.ownerEntrySequence.get firstIdx
  let firstGap : Fin (model.cuts.length-1) :=
    ⟨0, by have h := model.cuts_lower; omega⟩
  have hfirstMem : firstEntry∈model.ownerEntryGaps := by
    exact (model.ownerEntrySequence_mem firstEntry).mp (by
      simp [firstEntry, firstIdx])
  have hprev : model.previousGap firstGap=
      (⟨model.cuts.length-2,by have h := model.cuts_lower; omega⟩ :
        Fin (model.cuts.length-1)) := by
    apply Fin.ext
    rw [model.previousGap_val_zero firstGap rfl]
  constructor
  · intro hzero
    have hfirstEq : firstEntry=firstGap := by
      apply Fin.ext
      simpa [firstEntry,firstIdx,firstGap] using hzero
    have hzeroMem : firstGap∈model.ownerEntryGaps := by
      simpa [hfirstEq] using hfirstMem
    have htie := model.ownerEntry_is_boundary_tie hnoBoundary firstGap hzeroMem
    have hcut : model.cuts.get ⟨firstGap.val,by omega⟩=0 := by
      simpa [firstGap] using model.first_cut_zero
    rw [hcut] at htie
    exact htie
  · intro htie
    have hwrapNe : model.gapOwner firstGap ≠
        model.gapOwner (model.previousGap firstGap) :=
      model.wrap_tie_is_owner_change hnoBoundary htie
    have hzeroMem : firstGap∈model.ownerEntryGaps := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [hprev]
      exact hwrapNe.symm
    have hbounds := model.ownerEntrySequence_entry_bounds firstGap hzeroMem
    have hval : firstEntry.val=0 := by
      simpa [firstEntry,firstIdx,firstGap] using hbounds.1
    have hfirstEq : firstEntry=firstGap := by
      apply Fin.ext
      simpa [firstGap] using hval
    simpa [firstEntry,firstIdx] using hval

/-- If the chosen origin is not a boundary tie, the wraparound boundary arc
from the final entry to the first is also shorter than the exact case cap.
The cell crossing the seam has both lifted endpoint representatives in its
single contact interval. -/
theorem CyclicBoundaryOwnerWalk.ownerEntrySequence_wrap_turn_gap_lt_cap
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (hnoSeam : boundaryPoint 0∉boundaryTiePoints centers) :
    model.cuts.get ⟨(model.ownerEntrySequence.get ⟨0,by
      have h := model.ownerEntrySequence_length_ge_eleven
      exact lt_of_lt_of_le (by decide : 0<11) h⟩).val,by omega⟩+1 -
    model.cuts.get ⟨(model.ownerEntrySequence.get ⟨
      model.ownerEntrySequence.length-1,by
        have h := model.ownerEntrySequence_length_ge_eleven
        exact Nat.sub_lt (by omega) (by decide)⟩).val,by omega⟩ <
      (boundaryArcTurns : ℝ) := by
  have hlenSeq := model.ownerEntrySequence_length_ge_eleven
  let firstIdx : Fin model.ownerEntrySequence.length := ⟨0,by omega⟩
  let lastIdx : Fin model.ownerEntrySequence.length :=
    ⟨model.ownerEntrySequence.length-1,by omega⟩
  let first : Fin (model.cuts.length-1) := model.ownerEntrySequence.get firstIdx
  let last : Fin (model.cuts.length-1) := model.ownerEntrySequence.get lastIdx
  let firstGap : Fin (model.cuts.length-1) := ⟨0,by have h := model.cuts_lower; omega⟩
  let gapOne : Fin (model.cuts.length-1) := ⟨1,by have h := model.cuts_lower; omega⟩
  let lastGap : Fin (model.cuts.length-1) :=
    ⟨model.cuts.length-2,by have h := model.cuts_lower; omega⟩
  let firstTurn : ℝ := model.cuts.get ⟨first.val,by omega⟩
  let lastTurn : ℝ := model.cuts.get ⟨last.val,by omega⟩
  have hfirstZeroIff : first.val=0 ↔
      boundaryPoint 0∈boundaryTiePoints centers := by
    simpa [first,firstIdx] using
      model.ownerEntrySequence_first_index_zero_iff_seam_tie hnoBoundary
  have hfirstNe : first.val≠0 := by
    intro hz
    exact hnoSeam (hfirstZeroIff.mp hz)
  have hgapOne : gapOne∈model.ownerEntryGaps :=
    model.ownerEntry_interior_cut_mem hnoBoundary gapOne (by
      dsimp [gapOne]
      norm_num)
  have hfirstLe : first.val≤1 := by
    have h := (model.ownerEntrySequence_entry_bounds gapOne hgapOne).1
    simpa [first,firstIdx,gapOne] using h
  have hfirstVal : first.val=1 := by omega
  have hlastVal : last.val=model.cuts.length-2 := by
    simpa [last,lastIdx] using model.ownerEntrySequence_last_index hnoBoundary
  have hfirstEq : first=gapOne := by
    apply Fin.ext
    simpa [gapOne] using hfirstVal
  have hlastEq : last=lastGap := by
    apply Fin.ext
    simpa [lastGap] using hlastVal
  have hprevFirst : model.previousGap first=firstGap := by
    apply Fin.ext
    rw [model.previousGap_val_pos first hfirstNe]
    simp [firstGap,hfirstVal]
  have howner : model.gapOwner lastGap=model.gapOwner firstGap := by
    rcases model.wrap_transition with hsame | htie
    · exact hsame.symm
    · exact (hnoSeam htie).elim
  have hfirstTurnEq : firstTurn=model.cuts.get ⟨1,by omega⟩ := by
    have hidx : (⟨first.val,by omega⟩ : Fin model.cuts.length)=⟨1,by omega⟩ :=
      Fin.ext hfirstVal
    simpa [firstTurn] using congrArg model.cuts.get hidx
  have hlastTurnEq : lastTurn=
      model.cuts.get ⟨model.cuts.length-2,by omega⟩ := by
    have hidx : (⟨last.val,by omega⟩ : Fin model.cuts.length)=
        ⟨model.cuts.length-2,by omega⟩ := Fin.ext hlastVal
    simpa [lastTurn] using congrArg model.cuts.get hidx
  have hfirstTurnBounds : firstTurn∈Set.Icc (0:ℝ) 1 := by
    have h := model.cut_get_bounds 1 (by have hc := model.cuts_lower; omega)
    rw [hfirstTurnEq]
    exact h
  have hlastTurnBounds : lastTurn∈Set.Icc (0:ℝ) 1 := by
    have h := model.cut_get_bounds (model.cuts.length-2)
      (by have hc := model.cuts_lower; omega)
    rw [hlastTurnEq]
    exact h
  have hfirstPos : 0<firstTurn := by
    have hlt := model.cuts_sorted.getElem_lt_getElem_of_lt
      (i:=0) (j:=1) (hi:=by have hc := model.cuts_lower; omega)
      (hj:=by have hc := model.cuts_lower; omega) (by omega)
    have hlt' : model.cuts.get ⟨0,by omega⟩<
        model.cuts.get ⟨1,by omega⟩ := by simpa using hlt
    rw [model.first_cut_zero] at hlt'
    rw [hfirstTurnEq]
    exact hlt'
  have hlastLtOne : lastTurn<1 := by
    have hlt := model.cuts_sorted.getElem_lt_getElem_of_lt
      (i:=model.cuts.length-2) (j:=model.cuts.length-1)
      (hi:=by have hc := model.cuts_lower; omega)
      (hj:=by have hc := model.cuts_lower; omega) (by omega)
    have hlt' : model.cuts.get ⟨model.cuts.length-2,by omega⟩<
        model.cuts.get ⟨model.cuts.length-1,by omega⟩ := by simpa using hlt
    rw [model.last_cut_one] at hlt'
    rw [hlastTurnEq]
    exact hlt'
  have hfirstSmall : firstTurn<(boundaryArcTurns : ℝ) := by
    have hgap := model.gap_turn_width_lt_cap firstGap
      (by have hc := model.cuts_lower; omega)
    have hstart : model.cuts.get ⟨firstGap.val,by omega⟩=0 := by
      have hidx : (⟨firstGap.val,by omega⟩ : Fin model.cuts.length)=⟨0,by omega⟩ :=
        Fin.ext (by simp [firstGap])
      rw [hidx,model.first_cut_zero]
    have hnext : model.cuts.get ⟨firstGap.val+1,by omega⟩=firstTurn := by
      have hidx : (⟨firstGap.val+1,by omega⟩ : Fin model.cuts.length)=⟨1,by omega⟩ :=
        Fin.ext (by simp [firstGap])
      rw [hidx]
      exact hfirstTurnEq.symm
    rw [hstart,hnext] at hgap
    linarith
  have hlastSmall : 1-lastTurn<(boundaryArcTurns : ℝ) := by
    have hgap := model.gap_turn_width_lt_cap lastGap
      (by have hc := model.cuts_lower; omega)
    have hstart : model.cuts.get ⟨lastGap.val,by omega⟩=lastTurn := by
      have hidx : (⟨lastGap.val,by omega⟩ : Fin model.cuts.length)=
          ⟨last.val,by omega⟩ := Fin.ext (by simpa [lastGap] using hlastVal.symm)
      rw [hidx]
    have hnext : model.cuts.get ⟨lastGap.val+1,by omega⟩=1 := by
      have hidx : (⟨lastGap.val+1,by omega⟩ : Fin model.cuts.length)=
          ⟨model.cuts.length-1,by omega⟩ := Fin.ext (by
            dsimp [lastGap]
            omega)
      rw [hidx,model.last_cut_one]
    rw [hstart,hnext] at hgap
    linarith
  have hcapHalf : (boundaryArcTurns : ℝ)<1/2 := by
    norm_num [boundaryArcTurns]
  have hlastGtCap : (boundaryArcTurns : ℝ)<lastTurn := by
    linarith [hlastSmall,hcapHalf]
  have hfirstBounds : 0≤firstTurn ∧ firstTurn≤1 := hfirstTurnBounds
  have hlastBounds : 0≤lastTurn ∧ lastTurn≤1 := hlastTurnBounds
  have hlastOwnerEnds := model.gap_endpoints lastGap
    (by have hc := model.cuts_lower; omega)
  have hfirstOwnerEnds := model.gap_endpoints firstGap
    (by have hc := model.cuts_lower; omega)
  have hcellZero : VoronoiCell centers (model.gapOwner lastGap)
      (boundaryPoint 0) := by
    have hcut : model.cuts.get ⟨firstGap.val,by omega⟩=0 := by
      have hidx : (⟨firstGap.val,by omega⟩ : Fin model.cuts.length)=⟨0,by omega⟩ :=
        Fin.ext (by simp [firstGap])
      rw [hidx,model.first_cut_zero]
    have h := hfirstOwnerEnds.1
    rw [←howner,hcut] at h
    exact h
  have hcellFirst : VoronoiCell centers (model.gapOwner lastGap)
      (boundaryPoint firstTurn) := by
    have h := hfirstOwnerEnds.2
    rw [←howner,←hfirstTurnEq] at h
    exact h
  have hcellLast : VoronoiCell centers (model.gapOwner lastGap)
      (boundaryPoint lastTurn) := by
    have h := hlastOwnerEnds.1
    rw [←hlastTurnEq] at h
    exact h
  have hcellBoundary : model.gapOwner lastGap∈unitBoundaryCells centers := by
    simp only [unitBoundaryCells,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨boundaryPoint 0,boundaryPoint_sqNorm 0,hcellZero⟩
  have hArc := model.arc_characterization (model.gapOwner lastGap) hcellBoundary
  obtain ⟨v0,hv0Interval,hv0Shift⟩ :=
    (hArc.2.2 0 ⟨by norm_num,by norm_num⟩).mp hcellZero
  obtain ⟨vF,hvFInterval,hvFShift⟩ :=
    (hArc.2.2 firstTurn hfirstBounds).mp hcellFirst
  obtain ⟨vL,hvLInterval,hvLShift⟩ :=
    (hArc.2.2 lastTurn hlastBounds).mp hcellLast
  have hcloseL : -(boundaryArcTurns:ℝ)<vL-v0 ∧
      vL-v0<(boundaryArcTurns:ℝ) := by
    constructor <;> rcases hvLInterval with ⟨hLlo,hLhi⟩ <;>
      rcases hv0Interval with ⟨h0lo,h0hi⟩ <;>
      linarith [hArc.1,hArc.2.1]
  have hcloseF : -(boundaryArcTurns:ℝ)<vF-v0 ∧
      vF-v0<(boundaryArcTurns:ℝ) := by
    constructor <;> rcases hvFInterval with ⟨hFlo,hFhi⟩ <;>
      rcases hv0Interval with ⟨h0lo,h0hi⟩ <;>
      linarith [hArc.1,hArc.2.1]
  have hzeroCases : v0=0 ∨ v0=1 ∨ v0=-1 := by
    rcases hv0Shift with h|h|h
    · exact Or.inl h
    · right
      left
      have h' : v0=1 := by linarith [h]
      exact h'
    · right
      right
      linarith
  have hzeroOrOne : v0=0 ∨ v0=1 := by
    rcases hzeroCases with h0|h1|hm
    · exact Or.inl h0
    · exact Or.inr h1
    · have hupper := hcloseL.2
      rw [hm] at hupper
      rcases hvLShift with h|h|h
      · have hbad : (boundaryArcTurns:ℝ)<vL+1 := by rw [h]; linarith [hlastGtCap]
        linarith
      · have hbad : (boundaryArcTurns:ℝ)<vL+1 := by rw [h]; linarith [hlastGtCap]
        linarith
      · have hbad : (boundaryArcTurns:ℝ)<vL+1 := by linarith [h,hlastGtCap]
        linarith
  have hL : vL=lastTurn+v0-1 := by
    rcases hzeroOrOne with h0|h1
    · rw [h0]
      rcases hvLShift with h|h|h
      · have hbad : (boundaryArcTurns:ℝ)<vL := by rw [h]; exact hlastGtCap
        have hupper := hcloseL.2
        rw [h0] at hupper
        linarith
      · have hbad : (boundaryArcTurns:ℝ)<vL := by rw [h]; linarith [hlastGtCap]
        have hupper := hcloseL.2
        rw [h0] at hupper
        linarith
      · linarith
    · rw [h1]
      rcases hvLShift with h|h|h
      · simpa using h
      · have hbad : (boundaryArcTurns:ℝ)<vL-1 := by rw [h]; linarith [hlastGtCap]
        have hupper := hcloseL.2
        rw [h1] at hupper
        linarith
      · have hlower := hcloseL.1
        rw [h1] at hlower
        linarith [h,hlastLtOne,hcapHalf]
  have hF : vF=firstTurn+v0 := by
    rcases hzeroOrOne with h0|h1
    · rw [h0]
      rcases hvFShift with h|h|h
      · simpa using h
      · have hbad : (boundaryArcTurns:ℝ)<vF := by rw [h]; linarith [hfirstPos]
        have hupper := hcloseF.2
        rw [h0] at hupper
        linarith
      · have hlower := hcloseF.1
        rw [h0] at hlower
        linarith [h,hfirstSmall,hcapHalf]
    · rw [h1]
      rcases hvFShift with h|h|h
      · have hlower := hcloseF.1
        rw [h1] at hlower
        linarith [h,hfirstSmall,hcapHalf]
      · simpa using h
      · have hlower := hcloseF.1
        rw [h1] at hlower
        linarith [h,hfirstSmall,hcapHalf]
  have hgap : vF-vL=firstTurn+1-lastTurn := by
    rw [hF,hL]
    ring
  have hwidth : vF-vL≤
      model.arcHi (model.gapOwner lastGap)-model.arcLo (model.gapOwner lastGap) := by
    rcases hvFInterval with ⟨_,hFhi⟩
    rcases hvLInterval with ⟨hLlo,_⟩
    linarith
  change firstTurn+1-lastTurn<(boundaryArcTurns:ℝ)
  rw [←hgap]
  exact lt_of_le_of_lt hwidth hArc.2.1

/-- The wraparound angle gap satisfies the same cap whether or not turn zero
is a genuine tie. A seam tie leaves only the final cut gap; otherwise the
single-cell lifted-arc argument applies. -/
theorem CyclicBoundaryOwnerWalk.ownerEntrySequence_cyclic_turn_gap_lt_cap
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) :
    model.cuts.get ⟨(model.ownerEntrySequence.get ⟨0,by
      have h := model.ownerEntrySequence_length_ge_eleven
      exact lt_of_lt_of_le (by decide : 0<11) h⟩).val,by omega⟩+1 -
    model.cuts.get ⟨(model.ownerEntrySequence.get ⟨
      model.ownerEntrySequence.length-1,by
        have h := model.ownerEntrySequence_length_ge_eleven
        exact Nat.sub_lt (by omega) (by decide)⟩).val,by omega⟩ <
      (boundaryArcTurns : ℝ) := by
  have hlenSeq := model.ownerEntrySequence_length_ge_eleven
  let firstIdx : Fin model.ownerEntrySequence.length := ⟨0,by omega⟩
  let lastIdx : Fin model.ownerEntrySequence.length :=
    ⟨model.ownerEntrySequence.length-1,by omega⟩
  let first : Fin (model.cuts.length-1) := model.ownerEntrySequence.get firstIdx
  let last : Fin (model.cuts.length-1) := model.ownerEntrySequence.get lastIdx
  let firstTurn : ℝ := model.cuts.get ⟨first.val,by omega⟩
  let lastTurn : ℝ := model.cuts.get ⟨last.val,by omega⟩
  have hfirstZeroIff : first.val=0 ↔
      boundaryPoint 0∈boundaryTiePoints centers := by
    simpa [first,firstIdx] using
      model.ownerEntrySequence_first_index_zero_iff_seam_tie hnoBoundary
  by_cases hseam : boundaryPoint 0∈boundaryTiePoints centers
  · have hfirstZero := hfirstZeroIff.mpr hseam
    have hfirstCut : firstTurn=0 := by
      have hidx : (⟨first.val,by omega⟩ : Fin model.cuts.length)=⟨0,by omega⟩ :=
        Fin.ext hfirstZero
      have hget := congrArg model.cuts.get hidx
      simpa [firstTurn] using hget.trans model.first_cut_zero
    have hlastVal : last.val=model.cuts.length-2 := by
      simpa [last,lastIdx] using model.ownerEntrySequence_last_index hnoBoundary
    let lastGap : Fin (model.cuts.length-1) :=
      ⟨model.cuts.length-2,by have h := model.cuts_lower; omega⟩
    have hlastTurnEq : lastTurn=model.cuts.get
        ⟨model.cuts.length-2,by omega⟩ := by
      have hidx : (⟨last.val,by omega⟩ : Fin model.cuts.length)=
          ⟨model.cuts.length-2,by omega⟩ := Fin.ext hlastVal
      simpa [lastTurn] using congrArg model.cuts.get hidx
    have hgap := model.gap_turn_width_lt_cap lastGap
      (by have h := model.cuts_lower; omega)
    have hstart : model.cuts.get ⟨lastGap.val,by omega⟩=lastTurn := by
      have hidx : (⟨lastGap.val,by omega⟩ : Fin model.cuts.length)=
          ⟨last.val,by omega⟩ := Fin.ext (by simpa [lastGap] using hlastVal.symm)
      simpa [lastTurn] using congrArg model.cuts.get hidx
    have hnext : model.cuts.get ⟨lastGap.val+1,by omega⟩=1 := by
      have hidx : (⟨lastGap.val+1,by omega⟩ : Fin model.cuts.length)=
          ⟨model.cuts.length-1,by omega⟩ := Fin.ext (by
            dsimp [lastGap]
            omega)
      rw [hidx,model.last_cut_one]
    rw [hstart,hnext] at hgap
    change firstTurn+1-lastTurn<(boundaryArcTurns:ℝ)
    rw [hfirstCut]
    simpa using hgap
  · exact model.ownerEntrySequence_wrap_turn_gap_lt_cap hnoBoundary hseam

/-- Boundary tie parameters in the order of the finite owner-entry sequence. -/
noncomputable def CyclicBoundaryOwnerWalk.entryTurn
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) : ℝ :=
  model.cuts.get ⟨(model.ownerEntrySequence.get i).val,by
    have h := (model.ownerEntrySequence.get i).isLt
    omega⟩

theorem CyclicBoundaryOwnerWalk.entryTurn_mem_Icc
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) :
    model.entryTurn i∈Set.Icc (0:ℝ) 1 := by
  have h := model.cut_get_bounds (model.ownerEntrySequence.get i).val (by
    have hi := (model.ownerEntrySequence.get i).isLt
    omega)
  simpa [entryTurn] using h

theorem CyclicBoundaryOwnerWalk.entryTurn_strictMono
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) :
    StrictMono model.entryTurn := by
  intro i j hij
  have hseq := model.ownerEntrySequence_sorted.strictMono_get hij
  have hval := Fin.lt_def.mp hseq
  have hi : (model.ownerEntrySequence.get i).val<model.cuts.length := by
    have h := (model.ownerEntrySequence.get i).isLt
    omega
  have hj : (model.ownerEntrySequence.get j).val<model.cuts.length := by
    have h := (model.ownerEntrySequence.get j).isLt
    omega
  have hcut := model.cuts_sorted.getElem_lt_getElem_of_lt
    (i:=(model.ownerEntrySequence.get i).val)
    (j:=(model.ownerEntrySequence.get j).val)
    (hi:=hi) (hj:=hj) hval
  simpa [entryTurn] using hcut

/-- Rotate the ordered contact parameters so the first tie is the origin. -/
noncomputable def CyclicBoundaryOwnerWalk.normalizedEntryTurn
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) : ℝ :=
  model.entryTurn i-model.entryTurn ⟨0,by
    have h := model.ownerEntrySequence_length_ge_eleven
    omega⟩

theorem CyclicBoundaryOwnerWalk.normalizedEntryTurn_first_zero
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) :
    model.normalizedEntryTurn ⟨0,by
      have h := model.ownerEntrySequence_length_ge_eleven
      omega⟩=0 := by
  simp [normalizedEntryTurn]

theorem CyclicBoundaryOwnerWalk.normalizedEntryTurn_mem_Icc
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) :
    model.normalizedEntryTurn i∈Set.Icc (0:ℝ) 1 := by
  have hlen := model.ownerEntrySequence_length_ge_eleven
  let first : Fin model.ownerEntrySequence.length := ⟨0,by omega⟩
  have hstart : model.entryTurn first≤model.entryTurn i := by
    by_cases hizero : i.val=0
    · have heq : i=first := Fin.ext hizero
      rw [heq]
    · have hval : first.val < i.val := by
        dsimp [first]
        exact Nat.pos_of_ne_zero hizero
      have hlt : first < i := Fin.lt_def.mpr hval
      exact (model.entryTurn_strictMono hlt).le
  have hi := model.entryTurn_mem_Icc i
  have hfirst := model.entryTurn_mem_Icc first
  change 0≤model.entryTurn i-model.entryTurn first ∧
    model.entryTurn i-model.entryTurn first≤1
  constructor
  · linarith
  · have hiUpper := hi.2
    have hfirstLower := hfirst.1
    linarith

theorem CyclicBoundaryOwnerWalk.normalizedEntryTurn_strictMono
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) :
    StrictMono model.normalizedEntryTurn := by
  intro i j hij
  have h := model.entryTurn_strictMono hij
  change model.entryTurn i-model.entryTurn
      ⟨0,by have hn := model.ownerEntrySequence_length_ge_eleven; omega⟩ <
    model.entryTurn j-model.entryTurn
      ⟨0,by have hn := model.ownerEntrySequence_length_ge_eleven; omega⟩
  linarith

theorem CyclicBoundaryOwnerWalk.normalizedEntryTurn_adjacent_gap_lt_cap
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (i : Fin (model.ownerEntrySequence.length-1)) :
    model.normalizedEntryTurn ⟨i.val+1,by omega⟩-
      model.normalizedEntryTurn ⟨i.val,by omega⟩ <
        (boundaryArcTurns : ℝ) := by
  have hgap := model.ownerEntrySequence_adjacent_turn_gap_lt_cap hnoBoundary i
  have hgapEntry : model.entryTurn ⟨i.val+1,by omega⟩-
      model.entryTurn ⟨i.val,by omega⟩ < (boundaryArcTurns:ℝ) := by
    simpa [entryTurn] using hgap
  calc
    model.normalizedEntryTurn ⟨i.val+1,by omega⟩-
        model.normalizedEntryTurn ⟨i.val,by omega⟩ =
        model.entryTurn ⟨i.val+1,by omega⟩-
          model.entryTurn ⟨i.val,by omega⟩ := by
      simp [normalizedEntryTurn]
    _ < (boundaryArcTurns:ℝ) := hgapEntry

theorem CyclicBoundaryOwnerWalk.normalizedEntryTurn_wrap_gap_lt_cap
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) :
    1-model.normalizedEntryTurn ⟨model.ownerEntrySequence.length-1,by
      have h := model.ownerEntrySequence_length_ge_eleven
      exact Nat.sub_lt (by omega) (by decide)⟩ <
      (boundaryArcTurns : ℝ) := by
  have hgap := model.ownerEntrySequence_cyclic_turn_gap_lt_cap hnoBoundary
  have hlen := model.ownerEntrySequence_length_ge_eleven
  let firstIdx : Fin model.ownerEntrySequence.length := ⟨0,by omega⟩
  let lastIdx : Fin model.ownerEntrySequence.length :=
    ⟨model.ownerEntrySequence.length-1,by omega⟩
  let firstTurn := model.entryTurn firstIdx
  let lastTurn := model.entryTurn lastIdx
  have hgapEntry : firstTurn+1-lastTurn<(boundaryArcTurns:ℝ) := by
    simpa [firstTurn,lastTurn,entryTurn,firstIdx,lastIdx] using hgap
  have hidentity : 1-(lastTurn-firstTurn)=firstTurn+1-lastTurn := by ring
  change 1-(model.entryTurn lastIdx-model.entryTurn firstIdx) <
    (boundaryArcTurns:ℝ)
  rw [hidentity]
  simpa [firstTurn,lastTurn] using hgapEntry

theorem CyclicBoundaryOwnerWalk.normalizedEntryTurn_wrap_gap_pos
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) :
    0 < 1-model.normalizedEntryTurn ⟨model.ownerEntrySequence.length-1,by
      have h := model.ownerEntrySequence_length_ge_eleven
      exact Nat.sub_lt (by omega) (by decide)⟩ := by
  have hlen := model.ownerEntrySequence_length_ge_eleven
  let firstIdx : Fin model.ownerEntrySequence.length := ⟨0,by omega⟩
  let lastIdx : Fin model.ownerEntrySequence.length :=
    ⟨model.ownerEntrySequence.length-1,by omega⟩
  have hlastVal : (model.ownerEntrySequence.get lastIdx).val=
      model.cuts.length-2 := by
    simpa [lastIdx] using model.ownerEntrySequence_last_index hnoBoundary
  have hlastIdx : (⟨(model.ownerEntrySequence.get lastIdx).val,by omega⟩ :
      Fin model.cuts.length)=⟨model.cuts.length-2,by omega⟩ :=
    Fin.ext hlastVal
  have hlastTurn : model.entryTurn lastIdx < 1 := by
    have hsorted := model.cuts_sorted.getElem_lt_getElem_of_lt
      (i:=model.cuts.length-2) (j:=model.cuts.length-1)
      (hi:=by have hc := model.cuts_lower; omega)
      (hj:=by have hc := model.cuts_lower; omega) (by omega)
    have hsorted' : model.cuts.get ⟨model.cuts.length-2,by omega⟩ <
        model.cuts.get ⟨model.cuts.length-1,by omega⟩ := by simpa using hsorted
    rw [model.last_cut_one] at hsorted'
    have hturn : model.entryTurn lastIdx=
        model.cuts.get ⟨model.cuts.length-2,by omega⟩ := by
      dsimp [entryTurn]
      exact congrArg model.cuts.get hlastIdx
    rw [hturn]
    exact hsorted'
  have hfirstNonneg := (model.entryTurn_mem_Icc firstIdx).1
  change 0 < 1-(model.entryTurn lastIdx-model.entryTurn firstIdx)
  linarith

/-- The final boundary owner-entry closes back to the old owner at the first
entry. The only wrap between the two linear ends is the 0/1 seam, and it is
itself an entry exactly when the first entry is at gap zero. -/
theorem CyclicBoundaryOwnerWalk.ownerEntrySequence_wrap_transition
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) :
    model.gapOwner (model.ownerEntrySequence.get ⟨
      model.ownerEntrySequence.length-1, by
        have h := model.ownerEntrySequence_length_ge_eleven
        exact Nat.sub_lt (by omega) (by decide)⟩) =
      model.gapOwner (model.previousGap
        (model.ownerEntrySequence.get ⟨0, by
          have h := model.ownerEntrySequence_length_ge_eleven
          exact lt_of_lt_of_le (by decide : 0<11) h⟩)) := by
  have hlenSeq := model.ownerEntrySequence_length_ge_eleven
  let first : Fin (model.cuts.length-1) :=
    model.ownerEntrySequence.get ⟨0, by omega⟩
  let lastEntry : Fin (model.cuts.length-1) :=
    model.ownerEntrySequence.get ⟨model.ownerEntrySequence.length-1, by omega⟩
  let firstGap : Fin (model.cuts.length-1) :=
    ⟨0, by have h := model.cuts_lower; omega⟩
  let lastGap : Fin (model.cuts.length-1) :=
    ⟨model.cuts.length-2, by have h := model.cuts_lower; omega⟩
  have hfirstEntry : first∈model.ownerEntryGaps := by
    exact (model.ownerEntrySequence_mem first).mp (by simp [first])
  have hlastEntry : lastEntry∈model.ownerEntryGaps := by
    exact (model.ownerEntrySequence_mem lastEntry).mp (by
      simp [lastEntry])
  have hentryBounds : ∀ j : Fin (model.cuts.length-1),
      j∈model.ownerEntryGaps → first.val≤j.val∧j.val≤lastEntry.val := by
    intro j hj
    simpa [first,lastEntry] using model.ownerEntrySequence_entry_bounds j hj
  have htailFree : ∀ j : Fin (model.cuts.length-1),
      lastEntry.val<j.val∧j.val≤lastGap.val → j∉model.ownerEntryGaps := by
    intro j hj hjEntry
    have hb := hentryBounds j hjEntry
    omega
  have htail : model.gapOwner lastGap=model.gapOwner lastEntry := by
    have hle : lastEntry.val≤lastGap.val := by
      have hlt := lastEntry.isLt
      dsimp [lastEntry,lastGap] at hlt ⊢
      omega
    have hconst := model.owner_gap_constant_on_entry_free_interval
      (a:=lastEntry) (b:=lastGap) htailFree lastGap hle le_rfl
    exact hconst
  by_cases hfirstZero : first.val=0
  · have hprev : model.previousGap first=lastGap := by
      apply Fin.ext
      rw [model.previousGap_val_zero first hfirstZero]
    simpa [first,lastEntry] using htail.symm.trans
      (congrArg model.gapOwner hprev).symm
  · have hfirstPos : 0<first.val := Nat.pos_of_ne_zero hfirstZero
    have hprevVal := model.previousGap_val_pos first hfirstZero
    have hprefixFree : ∀ j : Fin (model.cuts.length-1),
        firstGap.val<j.val∧j.val≤(model.previousGap first).val →
          j∉model.ownerEntryGaps := by
      intro j hj hjEntry
      have hb := hentryBounds j hjEntry
      omega
    have hprefix : model.gapOwner (model.previousGap first)=
        model.gapOwner firstGap := by
      have hple : firstGap.val≤(model.previousGap first).val := by
        rw [hprevVal]
        simp [firstGap]
      have hconst := model.owner_gap_constant_on_entry_free_interval
        (a:=firstGap) (b:=model.previousGap first) hprefixFree
        (model.previousGap first) hple le_rfl
      exact hconst
    have hzeroFree : firstGap∉model.ownerEntryGaps := by
      intro hz
      have hb := hentryBounds firstGap hz
      simp [firstGap] at hb
      omega
    have hseam := model.owner_gap_equal_at_nonentry firstGap hzeroFree
    have hseam' : model.gapOwner lastGap=model.gapOwner firstGap := by
      have hprev : model.previousGap firstGap=lastGap := by
        apply Fin.ext
        rw [model.previousGap_val_zero firstGap rfl]
      calc
        model.gapOwner lastGap=model.gapOwner (model.previousGap firstGap) :=
          (congrArg model.gapOwner hprev).symm
        _=model.gapOwner firstGap := hseam
    calc
      model.gapOwner lastEntry=model.gapOwner lastGap := htail.symm
      _=model.gapOwner firstGap := hseam'
      _=model.gapOwner (model.previousGap first) := hprefix.symm


end DiskCovering.N16.Lower.Classification
