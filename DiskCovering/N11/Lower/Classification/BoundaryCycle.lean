module

public import DiskCovering.N11.Lower.Classification.VoronoiSupport
public import DiskCovering.Geometry.UnitDiskVoronoi.OwnerIntervals

@[expose] public section

set_option maxHeartbeats 1000000

namespace DiskCovering.N11.ProofTasks

open DiskCovering
open DiskCovering.N11
open DiskCovering.N11.Classification11
open DiskCovering.N11.FrontierSupport11
open DiskCovering.UnitDiskVoronoi
open scoped Topology

noncomputable section

/-! The boundary cycle used by the public realization.  The shared unit-circle
sorted-cut lemmas below are radius independent; this local record keeps the
N11-specific lower and upper boundary counts and the sharper N11 arc cap. -/

private theorem boundaryPoint11_period_one (u : ℝ) :
    boundaryPoint11 (u + 1) = boundaryPoint11 u := by
  exact DiskCovering.UnitDiskVoronoi.boundaryPoint_period_one u

private theorem boundaryOwner_owns_sorted_gap11
    {centers : Fin 11 → Point}
    (cuts : List ℝ) (hsorted : cuts.SortedLT)
    (hcuts : ∀ u, u ∈ cuts ↔
      u = 0 ∨ u = 1 ∨ u ∈ DiskCovering.UnitDiskVoronoi.boundaryTieTurns centers)
    {i : Fin 11} (arc : BoundaryArcWitness11 centers i) :
    ∃ k, ∃ hk : k + 1 < cuts.length,
      ∀ u, u ∈ Set.Ioo (cuts.get ⟨k, by omega⟩)
          (cuts.get ⟨k + 1, hk⟩) →
        VoronoiCell centers i (DiskCovering.UnitDiskVoronoi.boundaryPoint u) := by
  classical
  have hcap1 : (boundaryTurnCap11 : ℝ) < 1 := by
    norm_num [boundaryTurnCap11]
  have hanchor := boundaryArcWitness11_anchor_mem arc
  have hloBand : -(boundaryTurnCap11 : ℝ) ≤ arc.lo := by
    have hmem : arc.lo ∈ Set.Icc
        (arc.anchor - (boundaryTurnCap11 : ℝ))
        (arc.anchor + (boundaryTurnCap11 : ℝ)) := by
      have : arc.lo ∈ boundaryCellLiftedTurns11 centers i arc.anchor := by
        rw [arc.interval_eq]
        exact ⟨le_rfl, arc.lo_lt_hi.le⟩
      exact this.1
    linarith [hmem.1, arc.anchor_range.1]
  have hhiBand : arc.hi ≤ 1 + (boundaryTurnCap11 : ℝ) := by
    have hmem : arc.hi ∈ Set.Icc
        (arc.anchor - (boundaryTurnCap11 : ℝ))
        (arc.anchor + (boundaryTurnCap11 : ℝ)) := by
      have : arc.hi ∈ boundaryCellLiftedTurns11 centers i arc.anchor := by
        rw [arc.interval_eq]
        exact ⟨arc.lo_lt_hi.le, le_rfl⟩
      exact this.1
    linarith [hmem.2, arc.anchor_range.2]
  obtain ⟨a, b, ha0, hab, hb1, hsubArc⟩ :=
    exists_canonical_open_turn_subinterval arc.lo_lt_hi arc.span_lt
      hcap1 hloBand hhiBand
  have hsubContact : Set.Ioo a b ⊆
      DiskCovering.UnitDiskVoronoi.boundaryCellContactTurns centers i := by
    intro u hu
    have huBounds : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨ha0.trans hu.1.le, hu.2.le.trans hb1⟩
    obtain ⟨v, hv, hshift⟩ := hsubArc u hu
    have hvLift : v ∈ boundaryCellLiftedTurns11 centers i arc.anchor := by
      rw [arc.interval_eq]
      exact hv
    have hvCell : VoronoiCell centers i (boundaryPoint11 v) := by
      simpa [boundaryCellLiftedTurns11, boundaryCellParamSet11] using hvLift.2
    have huCell : VoronoiCell centers i (boundaryPoint11 u) := by
      rcases hshift with rfl | hplus | hplus
      · exact hvCell
      · rw [hplus, boundaryPoint11_period_one] at hvCell
        exact hvCell
      · have hp := boundaryPoint11_period_one v
        rw [hplus] at hp
        rw [hp]
        exact hvCell
    change u ∈ Set.Icc (0 : ℝ) 1 ∩
      DiskCovering.UnitDiskVoronoi.boundaryCellParamSet centers i
    refine ⟨huBounds, ?_⟩
    change VoronoiCell centers i (DiskCovering.UnitDiskVoronoi.boundaryPoint u)
    rw [← boundaryPoint11_eq_sharedBoundaryPoint]
    exact huCell
  have hInfinite :
      (DiskCovering.UnitDiskVoronoi.boundaryCellContactTurns centers i).Infinite :=
    Set.Infinite.mono hsubContact (Set.Ioo_infinite hab)
  obtain ⟨u, huContact, huNotCutSet⟩ :=
    hInfinite.exists_notMem_finite cuts.toFinset.finite_toSet
  have huNotCut : u ∉ cuts := by
    intro hu
    apply huNotCutSet
    simpa using hu
  have huParts : u ∈ Set.Icc (0 : ℝ) 1 ∧
      u ∈ DiskCovering.UnitDiskVoronoi.boundaryCellParamSet centers i := by
    simpa [DiskCovering.UnitDiskVoronoi.boundaryCellContactTurns] using huContact
  have huCell : VoronoiCell centers i
      (DiskCovering.UnitDiskVoronoi.boundaryPoint u) := by
    simpa [DiskCovering.UnitDiskVoronoi.boundaryCellParamSet] using huParts.2
  rcases DiskCovering.UnitDiskVoronoi.boundary_turn_is_cut_or_constant_owner_gap
      centers cuts hcuts huParts.1 with hcut |
        ⟨a', b', j, ha', hb', _hnotcut, hau, hub, hgap', howner⟩
  · exact False.elim (huNotCut hcut)
  · have hnotTie : DiskCovering.UnitDiskVoronoi.boundaryPoint u ∉
        DiskCovering.UnitDiskVoronoi.boundaryTiePoints centers := by
      intro htie
      apply huNotCut
      exact (hcuts u).2 (Or.inr (Or.inr ⟨huParts.1, htie⟩))
    obtain ⟨owner, _howner, hunique⟩ :=
      DiskCovering.UnitDiskVoronoi.boundary_cell_unique_off_ties centers
        (DiskCovering.UnitDiskVoronoi.boundaryPoint_sqNorm u) hnotTie
    have hiOwner := hunique i huCell
    have hjOwner := hunique j (howner u ⟨hau, hub⟩)
    have hji : j = i := hjOwner.trans hiOwner.symm
    have hab' : a' < b' := hau.trans hub
    obtain ⟨k, hk, hka, hkb⟩ :=
      sorted_cut_pair_is_consecutive hsorted ha' hb' hab' hgap'
    refine ⟨k, hk, ?_⟩
    intro v hv
    have hv' : v ∈ Set.Ioo a' b' := by
      constructor
      · rw [← hka]
        exact hv.1
      · rw [← hkb]
        exact hv.2
    simpa [hji] using howner v hv'

structure BoundaryCycle11 (centers : Fin 11 → Point) (ρ : ℝ) where
  cover : covers 11 centers ρ
  radius_below_candidate : ρ < radius
  centers_injective : Function.Injective centers
  centers_in_disk : ∀ i, inUnitDisk (centers i)
  wall_radius : ∀ i, sqNorm (centers i) < 1 - ρ ^ 2
  general_position : GeneralPosition11 centers
  no_return : ∀ i A C, sqNorm A = 1 → sqNorm C = 1 →
    VoronoiCell centers i A → VoronoiCell centers i C →
    ∀ x, CircularCap A C x → VoronoiCell centers i x
  boundary_cells_lower : 9 ≤ (unitBoundaryCells centers).card
  boundary_cells_upper : (unitBoundaryCells centers).card ≤ 10
  cuts : List ℝ
  cuts_sorted : cuts.SortedLT
  cuts_exact : ∀ u, u ∈ cuts ↔
    u = 0 ∨ u = 1 ∨ u ∈ DiskCovering.UnitDiskVoronoi.boundaryTieTurns centers
  cuts_lower : 10 ≤ cuts.length
  first_cut_zero : cuts.get ⟨0, by omega⟩ = 0
  last_cut_one : cuts.get ⟨cuts.length - 1, by omega⟩ = 1
  gapOwner : Fin (cuts.length - 1) → Fin 11
  gap_owner : ∀ (k : Fin (cuts.length - 1))
      (hk : k.val + 1 < cuts.length) u,
    u ∈ Set.Ioo (cuts.get ⟨k.val, by omega⟩)
      (cuts.get ⟨k.val + 1, by omega⟩) →
      VoronoiCell centers (gapOwner k) (DiskCovering.UnitDiskVoronoi.boundaryPoint u)
  gap_owner_unique : ∀ (k : Fin (cuts.length - 1))
      (hk : k.val + 1 < cuts.length) {i j : Fin 11},
    (∀ u, u ∈ Set.Ioo (cuts.get ⟨k.val, by omega⟩)
        (cuts.get ⟨k.val + 1, by omega⟩) →
      VoronoiCell centers i (DiskCovering.UnitDiskVoronoi.boundaryPoint u)) →
    (∀ u, u ∈ Set.Ioo (cuts.get ⟨k.val, by omega⟩)
        (cuts.get ⟨k.val + 1, by omega⟩) →
      VoronoiCell centers j (DiskCovering.UnitDiskVoronoi.boundaryPoint u)) → i = j
  gap_endpoints : ∀ (k : Fin (cuts.length - 1))
      (hk : k.val + 1 < cuts.length),
    VoronoiCell centers (gapOwner k)
      (DiskCovering.UnitDiskVoronoi.boundaryPoint (cuts.get ⟨k.val, by omega⟩)) ∧
    VoronoiCell centers (gapOwner k)
      (DiskCovering.UnitDiskVoronoi.boundaryPoint (cuts.get ⟨k.val + 1, by omega⟩))
  adjacent_transition : ∀ k (hk : k + 2 < cuts.length),
    gapOwner ⟨k, by omega⟩ = gapOwner ⟨k + 1, by omega⟩ ∨
      DiskCovering.UnitDiskVoronoi.boundaryPoint (cuts.get ⟨k + 1, by omega⟩) ∈
        DiskCovering.UnitDiskVoronoi.boundaryTiePoints centers
  wrap_transition :
    gapOwner ⟨0, by omega⟩ = gapOwner ⟨cuts.length - 2, by omega⟩ ∨
      DiskCovering.UnitDiskVoronoi.boundaryPoint 0 ∈
        DiskCovering.UnitDiskVoronoi.boundaryTiePoints centers
  boundarySector : BoundaryOwner11 centers → Fin (cuts.length - 1)
  boundarySector_injective : Function.Injective boundarySector
  boundarySector_owner : ∀ i, gapOwner (boundarySector i) = i.val

theorem boundaryCycle11_exists
    {centers : Fin 11 → Point} {ρ : ℝ}
    (hcover : covers 11 centers ρ) (hρ : ρ < radius)
    (hgp : GeneralPosition11 centers)
    (hwall : ∀ k, sqNorm (centers k) < 1 - ρ ^ 2)
    (hnoReturn : ∀ i A C, sqNorm A = 1 → sqNorm C = 1 →
      VoronoiCell centers i A → VoronoiCell centers i C →
      ∀ x, CircularCap A C x → VoronoiCell centers i x)
    (hBLower : 9 ≤ (unitBoundaryCells centers).card)
    (hBUpper : (unitBoundaryCells centers).card ≤ 10) :
    Nonempty (BoundaryCycle11 centers ρ) := by
  classical
  let arc : ∀ i : BoundaryOwner11 centers,
      BoundaryArcWitness11 centers i.val := fun i =>
    boundaryArcWitness11 hcover hρ hgp hwall hnoReturn i
  obtain ⟨cuts, hsorted, hcuts, _hcutUpper⟩ :=
    DiskCovering.UnitDiskVoronoi.boundaryTieTurns_sorted_cuts centers hgp.1
  have hfindSector (i : BoundaryOwner11 centers) :
      ∃ k, ∃ hk : k + 1 < cuts.length,
        ∀ u, u ∈ Set.Ioo (cuts.get ⟨k, by omega⟩)
            (cuts.get ⟨k + 1, hk⟩) →
          VoronoiCell centers i.val (DiskCovering.UnitDiskVoronoi.boundaryPoint u) :=
    boundaryOwner_owns_sorted_gap11 cuts hsorted hcuts (arc i)
  let sector : BoundaryOwner11 centers → Fin (cuts.length - 1) := fun i =>
    ⟨Classical.choose (hfindSector i), by
      obtain ⟨hk, _⟩ := Classical.choose_spec (hfindSector i)
      omega⟩
  have hsectorNext : ∀ i : BoundaryOwner11 centers,
      (sector i).val + 1 < cuts.length := by
    intro i
    obtain ⟨hk, _⟩ := Classical.choose_spec (hfindSector i)
    simpa [sector] using hk
  have hsectorOwner : ∀ (i : BoundaryOwner11 centers) u,
      u ∈ Set.Ioo (cuts.get ⟨(sector i).val, by omega⟩)
          (cuts.get ⟨(sector i).val + 1, hsectorNext i⟩) →
        VoronoiCell centers i.val (DiskCovering.UnitDiskVoronoi.boundaryPoint u) := by
    intro i u hu
    obtain ⟨_hk, hown⟩ := Classical.choose_spec (hfindSector i)
    exact hown u (by simpa [sector] using hu)
  have hsectorInj : Function.Injective sector := by
    intro i j hij
    apply Subtype.ext
    have hjOwner : ∀ u, u ∈ Set.Ioo
        (cuts.get ⟨(sector i).val, by omega⟩)
        (cuts.get ⟨(sector i).val + 1, hsectorNext i⟩) →
        VoronoiCell centers j.val (DiskCovering.UnitDiskVoronoi.boundaryPoint u) := by
      intro u hu
      apply hsectorOwner j u
      simpa [hij] using hu
    exact DiskCovering.UnitDiskVoronoi.boundary_sorted_cut_gap_owner_unique
      centers cuts hsorted hcuts (sector i).val (hsectorNext i)
        (hsectorOwner i) hjOwner
  have hcardBound : (unitBoundaryCells centers).card ≤ cuts.length - 1 := by
    have hc := Fintype.card_le_of_injective sector hsectorInj
    simpa [BoundaryOwner11] using hc
  have hcutLower : 10 ≤ cuts.length := by
    have hsubLower : 9 ≤ cuts.length - 1 := hBLower.trans hcardBound
    omega
  have hgapOwner : ∀ k (hk : k + 1 < cuts.length),
      ∃ i, ∀ u, u ∈ Set.Ioo (cuts.get ⟨k, by omega⟩)
          (cuts.get ⟨k + 1, hk⟩) →
        VoronoiCell centers i (DiskCovering.UnitDiskVoronoi.boundaryPoint u) := by
    intro k hk
    exact DiskCovering.UnitDiskVoronoi.boundary_sorted_cut_gap_owner
      centers cuts hsorted hcuts k hk
  let owner : Fin (cuts.length - 1) → Fin 11 := fun k =>
    Classical.choose (hgapOwner k.val (by omega))
  have howner : ∀ (k : Fin (cuts.length - 1))
      (hk : k.val + 1 < cuts.length) u,
      u ∈ Set.Ioo (cuts.get ⟨k.val, by omega⟩)
        (cuts.get ⟨k.val + 1, by omega⟩) →
        VoronoiCell centers (owner k)
          (DiskCovering.UnitDiskVoronoi.boundaryPoint u) := by
    intro k hk u hu
    have hs := Classical.choose_spec (hgapOwner k.val hk)
    simpa [owner] using hs u (by simpa using hu)
  have hownerUnique : ∀ (k : Fin (cuts.length - 1))
      (hk : k.val + 1 < cuts.length) {i j : Fin 11},
      (∀ u, u ∈ Set.Ioo (cuts.get ⟨k.val, by omega⟩)
        (cuts.get ⟨k.val + 1, by omega⟩) →
        VoronoiCell centers i (DiskCovering.UnitDiskVoronoi.boundaryPoint u)) →
      (∀ u, u ∈ Set.Ioo (cuts.get ⟨k.val, by omega⟩)
        (cuts.get ⟨k.val + 1, by omega⟩) →
        VoronoiCell centers j (DiskCovering.UnitDiskVoronoi.boundaryPoint u)) → i = j := by
    intro k hk i j hi hj
    exact DiskCovering.UnitDiskVoronoi.boundary_sorted_cut_gap_owner_unique
      centers cuts hsorted hcuts k.val hk (by simpa using hi) (by simpa using hj)
  have hownerEnds : ∀ (k : Fin (cuts.length - 1))
      (hk : k.val + 1 < cuts.length),
      VoronoiCell centers (owner k)
          (DiskCovering.UnitDiskVoronoi.boundaryPoint
            (cuts.get ⟨k.val, by omega⟩)) ∧
        VoronoiCell centers (owner k)
          (DiskCovering.UnitDiskVoronoi.boundaryPoint
            (cuts.get ⟨k.val + 1, by omega⟩)) := by
    intro k hk
    have hab : cuts.get ⟨k.val, by omega⟩ <
        cuts.get ⟨k.val + 1, by omega⟩ := by
      let ka : Fin cuts.length := ⟨k.val, by omega⟩
      let kb : Fin cuts.length := ⟨k.val + 1, hk⟩
      have hkab : ka < kb := Fin.lt_def.mpr (Nat.lt_succ_self k.val)
      simpa [ka, kb] using hsorted.strictMono_get hkab
    exact DiskCovering.UnitDiskVoronoi.boundary_gap_owner_touches_endpoints
      centers hab (owner k) (by simpa using howner k hk)
  have hfirstCut : cuts.get ⟨0, by omega⟩ = 0 := by
    have hzero : (0 : ℝ) ∈ cuts := (hcuts 0).2 (Or.inl rfl)
    obtain ⟨j, hj⟩ := (List.exists_mem_iff_get
      (p := fun x : ℝ => x = 0)).mp ⟨0, hzero, rfl⟩
    have hfirstMem : cuts.get ⟨0, by omega⟩ ∈ cuts := List.get_mem cuts _
    have hfirstBounds : cuts.get ⟨0, by omega⟩ ∈ Set.Icc (0 : ℝ) 1 := by
      rcases (hcuts _).mp hfirstMem with h0 | h1 | ht
      · rw [h0]; norm_num
      · rw [h1]; norm_num
      · exact ht.1
    by_cases hj0 : j.val = 0
    · have hidx : (⟨0, by omega⟩ : Fin cuts.length) = j := Fin.ext hj0.symm
      simpa [hidx] using hj
    · have hlt := hsorted.strictMono_get
        (show (⟨0, by omega⟩ : Fin cuts.length) < j from
          Fin.lt_def.mpr (Nat.pos_of_ne_zero hj0))
      have : cuts.get ⟨0, by omega⟩ < 0 := by
        have hlt' := hlt
        rw [hj] at hlt'
        exact hlt'
      linarith [hfirstBounds.1]
  have hlastCut : cuts.get ⟨cuts.length - 1, by omega⟩ = 1 := by
    have hone : (1 : ℝ) ∈ cuts := (hcuts 1).2 (Or.inr (Or.inl rfl))
    obtain ⟨j, hj⟩ := (List.exists_mem_iff_get
      (p := fun x : ℝ => x = 1)).mp ⟨1, hone, rfl⟩
    have hlastMem : cuts.get ⟨cuts.length - 1, by omega⟩ ∈ cuts :=
      List.get_mem cuts _
    have hlastBounds : cuts.get ⟨cuts.length - 1, by omega⟩ ∈
        Set.Icc (0 : ℝ) 1 := by
      rcases (hcuts _).mp hlastMem with h0 | h1 | ht
      · rw [h0]; norm_num
      · rw [h1]; norm_num
      · exact ht.1
    by_cases hjlast : j.val = cuts.length - 1
    · have hidx : (⟨cuts.length - 1, by omega⟩ : Fin cuts.length) = j :=
        Fin.ext hjlast.symm
      simpa [hidx] using hj
    · have hjlt : j.val < cuts.length - 1 := by omega
      have hlt := hsorted.strictMono_get
        (show j < (⟨cuts.length - 1, by omega⟩ : Fin cuts.length) from
          Fin.lt_def.mpr hjlt)
      have : 1 < cuts.get ⟨cuts.length - 1, by omega⟩ := by
        have hlt' := hlt
        rw [hj] at hlt'
        exact hlt'
      linarith [hlastBounds.2]
  have hadjacent : ∀ k (hk : k + 2 < cuts.length),
      owner ⟨k, by omega⟩ = owner ⟨k + 1, by omega⟩ ∨
        DiskCovering.UnitDiskVoronoi.boundaryPoint
          (cuts.get ⟨k + 1, by omega⟩) ∈
          DiskCovering.UnitDiskVoronoi.boundaryTiePoints centers := by
    intro k hk
    have hleft := hownerEnds
      (⟨k, by omega⟩ : Fin (cuts.length - 1)) (by omega)
    have hright := hownerEnds
      (⟨k + 1, by omega⟩ : Fin (cuts.length - 1)) (by omega)
    by_cases heq : owner ⟨k, by omega⟩ = owner ⟨k + 1, by omega⟩
    · exact Or.inl heq
    · exact Or.inr (DiskCovering.UnitDiskVoronoi.boundaryTiePoints_of_two_cells
        centers heq (DiskCovering.UnitDiskVoronoi.boundaryPoint_sqNorm _)
          hleft.2 hright.1)
  have hwrap : owner ⟨0, by omega⟩ =
        owner ⟨cuts.length - 2, by omega⟩ ∨
      DiskCovering.UnitDiskVoronoi.boundaryPoint 0 ∈
        DiskCovering.UnitDiskVoronoi.boundaryTiePoints centers := by
    have hfirst := hownerEnds
      (⟨0, by omega⟩ : Fin (cuts.length - 1)) (by omega)
    have hlast := hownerEnds
      (⟨cuts.length - 2, by omega⟩ : Fin (cuts.length - 1)) (by omega)
    by_cases heq : owner ⟨0, by omega⟩ = owner ⟨cuts.length - 2, by omega⟩
    · exact Or.inl heq
    · have hlastAtZero : VoronoiCell centers
          (owner ⟨cuts.length - 2, by omega⟩)
            (DiskCovering.UnitDiskVoronoi.boundaryPoint 0) := by
        have h := hlast.2
        have hidxValue : cuts.length - 2 + 1 = cuts.length - 1 := by omega
        have hidx : (⟨cuts.length - 2 + 1, by omega⟩ : Fin cuts.length) =
            ⟨cuts.length - 1, by omega⟩ := Fin.ext hidxValue
        rw [hidx, hlastCut] at h
        have hperiod : DiskCovering.UnitDiskVoronoi.boundaryPoint 1 =
            DiskCovering.UnitDiskVoronoi.boundaryPoint 0 := by
          simpa using DiskCovering.UnitDiskVoronoi.boundaryPoint_period_one 0
        rwa [hperiod] at h
      have hfirstAtZero : VoronoiCell centers (owner ⟨0, by omega⟩)
          (DiskCovering.UnitDiskVoronoi.boundaryPoint 0) := by
        have h := hfirst.1
        rw [hfirstCut] at h
        exact h
      exact Or.inr (DiskCovering.UnitDiskVoronoi.boundaryTiePoints_of_two_cells
        centers (Ne.symm heq) (DiskCovering.UnitDiskVoronoi.boundaryPoint_sqNorm 0)
          hlastAtZero hfirstAtZero)
  have hsectorOwn : ∀ i, owner (sector i) = i.val := by
    intro i
    exact (hownerUnique (sector i) (hsectorNext i)
      (hsectorOwner i) (howner (sector i) (hsectorNext i))).symm
  have hcentersDisk : ∀ i, inUnitDisk (centers i) := by
    intro i
    apply (unitDisk_iff _).2
    nlinarith [hwall i, sq_nonneg ρ]
  exact ⟨{
    cover := hcover
    radius_below_candidate := hρ
    centers_injective := hgp.1
    centers_in_disk := hcentersDisk
    wall_radius := hwall
    general_position := hgp
    no_return := hnoReturn
    boundary_cells_lower := hBLower
    boundary_cells_upper := hBUpper
    cuts := cuts
    cuts_sorted := hsorted
    cuts_exact := hcuts
    cuts_lower := hcutLower
    first_cut_zero := hfirstCut
    last_cut_one := hlastCut
    gapOwner := owner
    gap_owner := howner
    gap_owner_unique := hownerUnique
    gap_endpoints := hownerEnds
    adjacent_transition := hadjacent
    wrap_transition := hwrap
    boundarySector := sector
    boundarySector_injective := hsectorInj
    boundarySector_owner := hsectorOwn
  }⟩

private noncomputable def boundaryCycle11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (hcover : covers 11 centers ρ) (hρ : ρ < radius)
    (hgp : GeneralPosition11 centers)
    (hwall : ∀ k, sqNorm (centers k) < 1 - ρ ^ 2)
    (hnoReturn : ∀ i A C, sqNorm A = 1 → sqNorm C = 1 →
      VoronoiCell centers i A → VoronoiCell centers i C →
      ∀ x, CircularCap A C x → VoronoiCell centers i x)
    (hBLower : 9 ≤ (unitBoundaryCells centers).card)
    (hBUpper : (unitBoundaryCells centers).card ≤ 10) :
    BoundaryCycle11 centers ρ :=
  Classical.choice (boundaryCycle11_exists hcover hρ hgp hwall hnoReturn
    hBLower hBUpper)

private theorem BoundaryCycle11.cell_on_short_turn_interval
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (i : Fin 11) {u v : ℝ} (hspan : v - u ≤ 1 / 2)
    (hcellU : VoronoiCell centers i (DiskCovering.UnitDiskVoronoi.boundaryPoint u))
    (hcellV : VoronoiCell centers i (DiskCovering.UnitDiskVoronoi.boundaryPoint v)) :
    ∀ x, x ∈ Set.Icc u v →
      VoronoiCell centers i (DiskCovering.UnitDiskVoronoi.boundaryPoint x) := by
  intro x hx
  exact model.no_return i (DiskCovering.UnitDiskVoronoi.boundaryPoint u)
    (DiskCovering.UnitDiskVoronoi.boundaryPoint v)
    (DiskCovering.UnitDiskVoronoi.boundaryPoint_sqNorm u)
    (DiskCovering.UnitDiskVoronoi.boundaryPoint_sqNorm v) hcellU hcellV
    (DiskCovering.UnitDiskVoronoi.boundaryPoint x)
    (DiskCovering.UnitDiskVoronoi.boundaryPoint_short_arc_cap hx.1 hx.2 hspan)

private theorem BoundaryCycle11.cut_get_le
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    {j k : ℕ} (hj : j < model.cuts.length) (hk : k < model.cuts.length)
    (hjk : j ≤ k) :
    model.cuts.get ⟨j, hj⟩ ≤ model.cuts.get ⟨k, hk⟩ := by
  by_cases heq : j = k
  · subst k
    rfl
  · have hlt : j < k := lt_of_le_of_ne hjk heq
    have hstrict := model.cuts_sorted.getElem_lt_getElem_of_lt
      (i := j) (j := k) (hi := hj) (hj := hk) hlt
    exact le_of_lt (by simpa using hstrict)

theorem BoundaryCycle11.cut_get_bounds
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (j : ℕ) (hj : j < model.cuts.length) :
    model.cuts.get ⟨j, hj⟩ ∈ Set.Icc (0 : ℝ) 1 := by
  have hmem : model.cuts.get ⟨j, hj⟩ ∈ model.cuts := List.get_mem _ _
  rcases (model.cuts_exact _).mp hmem with heq | heq | hturn
  · rw [heq]
    norm_num
  · rw [heq]
    norm_num
  · exact hturn.1

private theorem BoundaryCycle11.same_owner_gaps_form_cyclic_interval
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (k l : ℕ) (hk : k + 1 < model.cuts.length)
    (hl : l + 1 < model.cuts.length) (hkl : k < l)
    (i : Fin 11)
    (hki : model.gapOwner ⟨k, by omega⟩ = i)
    (hli : model.gapOwner ⟨l, by omega⟩ = i) :
    (∀ j (_hkj : k < j) (_hjl : j < l)
        (hjvalid : j + 1 < model.cuts.length),
      model.gapOwner ⟨j, by omega⟩ = i) ∨
    ((∀ j (_hjk : j < k) (hjvalid : j + 1 < model.cuts.length),
        model.gapOwner ⟨j, by omega⟩ = i) ∧
      (∀ j (_hlj : l < j) (hjvalid : j + 1 < model.cuts.length),
        model.gapOwner ⟨j, by omega⟩ = i)) :=
  DiskCovering.UnitDiskVoronoi.same_owner_gaps_form_cyclic_interval
    model.cuts model.cuts_sorted model.cut_get_bounds model.gapOwner
    model.gap_owner model.gap_owner_unique (model.cell_on_short_turn_interval)
    k l hk hl hkl i hki hli

def BoundaryCycle11.previousGap
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (j : Fin (model.cuts.length - 1)) : Fin (model.cuts.length - 1) :=
  if hj : j.val = 0 then
    ⟨model.cuts.length - 2, by have h := model.cuts_lower; omega⟩
  else ⟨j.val - 1, by omega⟩

private theorem BoundaryCycle11.previousGap_val_zero
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (j : Fin (model.cuts.length - 1)) (hj : j.val = 0) :
    (model.previousGap j).val = model.cuts.length - 2 := by
  simp [BoundaryCycle11.previousGap, hj]

private theorem BoundaryCycle11.previousGap_val_pos
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (j : Fin (model.cuts.length - 1)) (hj : j.val ≠ 0) :
    (model.previousGap j).val = j.val - 1 := by
  simp [BoundaryCycle11.previousGap, hj]

noncomputable def BoundaryCycle11.ownerEntryGaps
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ) :
    Finset (Fin (model.cuts.length - 1)) :=
  Finset.univ.filter fun j =>
    model.gapOwner (model.previousGap j) ≠ model.gapOwner j

private theorem BoundaryCycle11.ownerEntry_target_injective
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ) :
    Function.Injective
      (fun j : {j : Fin (model.cuts.length - 1) //
          j ∈ model.ownerEntryGaps} => model.gapOwner j.1) := by
  classical
  intro a b hab
  by_contra hne
  have hlen : 10 ≤ model.cuts.length := model.cuts_lower
  have hvalne : a.1.val ≠ b.1.val := by
    intro hval
    apply hne
    exact Subtype.ext (Fin.ext hval)
  have hordered (x y : {j : Fin (model.cuts.length - 1) //
      j ∈ model.ownerEntryGaps}) (hxy : x.1.val < y.1.val)
      (howner : model.gapOwner x.1 = model.gapOwner y.1) : False := by
    have hxentry : model.gapOwner (model.previousGap x.1) ≠
        model.gapOwner x.1 := (Finset.mem_filter.mp x.2).2
    have hyentry : model.gapOwner (model.previousGap y.1) ≠
        model.gapOwner y.1 := (Finset.mem_filter.mp y.2).2
    have hinterval := model.same_owner_gaps_form_cyclic_interval
      x.1.val y.1.val (by omega) (by omega) hxy (model.gapOwner x.1)
      (by simp) howner.symm
    rcases hinterval with hbetween | ⟨hbefore, hafter⟩
    · by_cases hconsecutive : y.1.val = x.1.val + 1
      · have hprev : model.previousGap y.1 = x.1 := by
          apply Fin.ext
          have hypos : y.1.val ≠ 0 := by omega
          rw [model.previousGap_val_pos y.1 hypos]
          omega
        exact hyentry (by rw [hprev]; exact howner)
      · have hypos : y.1.val ≠ 0 := by omega
        have hprevIndex :
            (⟨y.1.val - 1, by omega⟩ : Fin (model.cuts.length - 1)) =
              model.previousGap y.1 := by
          apply Fin.ext
          rw [model.previousGap_val_pos y.1 hypos]
        have hmid := hbetween (y.1.val - 1) (by omega) (by omega) (by omega)
        have hprevOwner : model.gapOwner (model.previousGap y.1) =
            model.gapOwner x.1 := by
          rw [← hprevIndex]
          exact hmid
        exact hyentry (hprevOwner.trans howner)
    · by_cases hxpos : x.1.val ≠ 0
      · have hprevIndex :
            (⟨x.1.val - 1, by omega⟩ : Fin (model.cuts.length - 1)) =
              model.previousGap x.1 := by
          apply Fin.ext
          rw [model.previousGap_val_pos x.1 hxpos]
        have hprev := hbefore (x.1.val - 1) (by omega) (by omega)
        have hprevOwner : model.gapOwner (model.previousGap x.1) =
            model.gapOwner x.1 := by
          rw [← hprevIndex]
          exact hprev
        exact hxentry hprevOwner
      · have hxzero : x.1.val = 0 := by omega
        by_cases hylast : y.1.val = model.cuts.length - 2
        · have hprev : model.previousGap x.1 = y.1 := by
            apply Fin.ext
            rw [model.previousGap_val_zero x.1 hxzero]
            exact hylast.symm
          exact hxentry (by rw [hprev]; exact howner.symm)
        · have hlastAfter : y.1.val < model.cuts.length - 2 := by omega
          have hlast := hafter (model.cuts.length - 2) hlastAfter (by omega)
          have hlastIndex :
              (⟨model.cuts.length - 2, by omega⟩ :
                Fin (model.cuts.length - 1)) = model.previousGap x.1 := by
            apply Fin.ext
            rw [model.previousGap_val_zero x.1 hxzero]
          have hprevOwner : model.gapOwner (model.previousGap x.1) =
              model.gapOwner x.1 := by
            rw [← hlastIndex]
            exact hlast
          exact hxentry hprevOwner
  rcases lt_or_gt_of_ne hvalne with hablt | habgt
  · exact hordered a b hablt hab
  · exact hordered b a habgt hab.symm

private theorem BoundaryCycle11.gapOwner_mem_boundaryCells
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (k : Fin (model.cuts.length - 1)) :
    model.gapOwner k ∈ unitBoundaryCells centers := by
  let a := model.cuts.get ⟨k.val, by omega⟩
  let b := model.cuts.get ⟨k.val + 1, by omega⟩
  have hab : a < b := by
    have h := model.cuts_sorted.getElem_lt_getElem_of_lt
      (i := k.val) (j := k.val + 1) (hi := by omega) (hj := by omega)
      (Nat.lt_succ_self k.val)
    simpa [a, b] using h
  let u := (a + b) / 2
  have hu : u ∈ Set.Ioo a b := by
    constructor <;> dsimp [u] <;> linarith
  have hcell := model.gap_owner k (by omega) u (by simpa [a, b] using hu)
  simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨DiskCovering.UnitDiskVoronoi.boundaryPoint u,
    DiskCovering.UnitDiskVoronoi.boundaryPoint_sqNorm u, hcell⟩

private theorem BoundaryCycle11.gap_owner_image_eq_boundaryCells
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ) :
    Finset.univ.image model.gapOwner = unitBoundaryCells centers := by
  classical
  ext i
  constructor
  · intro hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact model.gapOwner_mem_boundaryCells k
  · intro hi
    let x : BoundaryOwner11 centers := ⟨i, hi⟩
    apply Finset.mem_image.mpr
    refine ⟨model.boundarySector x, Finset.mem_univ _, ?_⟩
    simpa [x] using model.boundarySector_owner x

private theorem BoundaryCycle11.ownerEntry_target_surjective
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (i : Fin 11) (hi : i ∈ Finset.univ.image model.gapOwner) :
    ∃ j, j ∈ model.ownerEntryGaps ∧ model.gapOwner j = i := by
  classical
  have hlen : 10 ≤ model.cuts.length := model.cuts_lower
  obtain ⟨j0, hj0, hjOwner⟩ := Finset.mem_image.mp hi
  have hother : ∃ k : Fin (model.cuts.length - 1), model.gapOwner k ≠ i := by
    by_contra hnone
    have hall : ∀ k : Fin (model.cuts.length - 1), model.gapOwner k = i := by
      intro k
      by_contra hne
      exact hnone ⟨k, hne⟩
    have hsubset : unitBoundaryCells centers ⊆ {i} := by
      intro x hx
      let y : BoundaryOwner11 centers := ⟨x, hx⟩
      have hy := model.boundarySector_owner y
      have hxEq : x = i := by
        calc
          x = y.val := rfl
          _ = model.gapOwner (model.boundarySector y) := hy.symm
          _ = i := hall _
      exact Finset.mem_singleton.mpr hxEq
    have hcard : (unitBoundaryCells centers).card ≤ 1 := by
      simpa using Finset.card_le_card hsubset
    have hlower := model.boundary_cells_lower
    omega
  obtain ⟨k, hkOwner⟩ := hother
  let after : Finset (Fin (model.cuts.length - 1)) :=
    Finset.univ.filter fun j => k.val < j.val ∧ model.gapOwner j = i
  by_cases hAfter : after.Nonempty
  · let q := after.min' hAfter
    have hqmem : q ∈ after := Finset.min'_mem _ _
    have hqprops : k.val < q.val ∧ model.gapOwner q = i :=
      (Finset.mem_filter.mp hqmem).2
    have hqpos : q.val ≠ 0 := by omega
    have hprevNe : model.gapOwner (model.previousGap q) ≠ i := by
      intro hprevEq
      have hprevVal := model.previousGap_val_pos q hqpos
      by_cases hprevK : (model.previousGap q).val = k.val
      · have hprevIdx : model.previousGap q = k := Fin.ext hprevK
        exact hkOwner (by rw [← hprevIdx]; exact hprevEq)
      · have hprevAfter : k.val < (model.previousGap q).val := by omega
        have hprevMem : model.previousGap q ∈ after := by
          simp only [after, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hprevAfter, hprevEq⟩
        have hminle := Finset.min'_le after (model.previousGap q) hprevMem
        have hvalle := Fin.le_iff_val_le_val.mp hminle
        omega
    refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hqprops.2⟩
    intro heq
    exact hprevNe (by rw [heq]; exact hqprops.2)
  · let occ : Finset (Fin (model.cuts.length - 1)) :=
      Finset.univ.filter fun q => model.gapOwner q = i
    have hocc : occ.Nonempty := ⟨j0, by simp [occ, hjOwner]⟩
    let q := occ.min' hocc
    have hqmem : q ∈ occ := Finset.min'_mem _ _
    have hqOwner : model.gapOwner q = i := (Finset.mem_filter.mp hqmem).2
    have hprevNe : model.gapOwner (model.previousGap q) ≠ i := by
      intro hprevEq
      by_cases hqzero : q.val = 0
      · let last : Fin (model.cuts.length - 1) :=
          ⟨model.cuts.length - 2, by omega⟩
        have hlastIdx : model.previousGap q = last := by
          apply Fin.ext
          simpa [last] using model.previousGap_val_zero q hqzero
        have hlastOwner : model.gapOwner last = i := by
          rw [← hlastIdx]
          exact hprevEq
        have hlastNe : model.gapOwner last ≠ i := by
          intro hlastEq
          by_cases hklast : k = last
          · exact hkOwner (by rw [hklast]; exact hlastEq)
          · have hle : k.val ≤ last.val := by
              have hkvalid := k.isLt
              dsimp [last] at *
              omega
            have hvalne : k.val ≠ last.val := by
              intro hval
              apply hklast
              exact Fin.ext hval
            have hklastVal : k.val < last.val := lt_of_le_of_ne hle hvalne
            have hlastAfter : last ∈ after := by
              simp only [after, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hklastVal, hlastEq⟩
            exact hAfter ⟨last, hlastAfter⟩
        exact hlastNe hlastOwner
      · have hprevVal := model.previousGap_val_pos q hqzero
        have hprevMem : model.previousGap q ∈ occ := by
          simp [occ, hprevEq]
        have hminle := Finset.min'_le occ (model.previousGap q) hprevMem
        have hvalle := Fin.le_iff_val_le_val.mp hminle
        omega
    refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hqOwner⟩
    intro heq
    exact hprevNe (by rw [heq]; exact hqOwner)

private theorem BoundaryCycle11.ownerEntry_count_eq_boundaryCells
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ) :
    model.ownerEntryGaps.card = (unitBoundaryCells centers).card := by
  classical
  let E := model.ownerEntryGaps
  let B := unitBoundaryCells centers
  let f : {j : Fin (model.cuts.length - 1) // j ∈ E} →
      {i : Fin 11 // i ∈ B} := fun j =>
    ⟨model.gapOwner j.1, model.gapOwner_mem_boundaryCells j.1⟩
  have hf : Function.Injective f := by
    intro j k hjk
    apply Subtype.ext
    exact congrArg Subtype.val
      (model.ownerEntry_target_injective (congrArg Subtype.val hjk))
  have hs : Function.Surjective f := by
    intro i
    have hiImage : i.1 ∈ Finset.univ.image model.gapOwner := by
      rw [model.gap_owner_image_eq_boundaryCells]
      exact i.2
    obtain ⟨j, hj, hji⟩ := model.ownerEntry_target_surjective i.1 hiImage
    refine ⟨⟨j, hj⟩, ?_⟩
    apply Subtype.ext
    exact hji
  have hcard : Fintype.card {j : Fin (model.cuts.length - 1) // j ∈ E} =
      Fintype.card {i : Fin 11 // i ∈ B} :=
    Fintype.card_congr (Equiv.ofBijective f ⟨hf, hs⟩)
  simpa [E, B] using hcard

noncomputable def BoundaryCycle11.ownerEntrySequence
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ) :
    List (Fin (model.cuts.length - 1)) := model.ownerEntryGaps.sort

theorem BoundaryCycle11.ownerEntrySequence_length
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ) :
    model.ownerEntrySequence.length = (unitBoundaryCells centers).card := by
  rw [BoundaryCycle11.ownerEntrySequence, Finset.length_sort,
    model.ownerEntry_count_eq_boundaryCells]

theorem BoundaryCycle11.ownerEntrySequence_length_bounds
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ) :
    9 ≤ model.ownerEntrySequence.length ∧
      model.ownerEntrySequence.length ≤ 10 := by
  rw [model.ownerEntrySequence_length]
  exact ⟨model.boundary_cells_lower, model.boundary_cells_upper⟩

private theorem BoundaryCycle11.ownerEntrySequence_sorted
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ) :
    model.ownerEntrySequence.SortedLT := by
  simpa [BoundaryCycle11.ownerEntrySequence] using
    Finset.sortedLT_sort model.ownerEntryGaps

theorem BoundaryCycle11.ownerEntrySequence_mem
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (j : Fin (model.cuts.length - 1)) :
    j ∈ model.ownerEntrySequence ↔ j ∈ model.ownerEntryGaps := by
  simp [BoundaryCycle11.ownerEntrySequence]

private theorem BoundaryCycle11.ownerEntrySequence_labels_nodup
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ) :
    (model.ownerEntrySequence.map model.gapOwner).Nodup := by
  have hnd : model.ownerEntrySequence.Nodup := by
    simp [BoundaryCycle11.ownerEntrySequence]
  apply hnd.map_on
  intro a ha b hb hab
  have hma : a ∈ model.ownerEntryGaps :=
    (model.ownerEntrySequence_mem a).mp ha
  have hmb : b ∈ model.ownerEntryGaps :=
    (model.ownerEntrySequence_mem b).mp hb
  have hsub : (⟨a, hma⟩ : {j : Fin (model.cuts.length - 1) //
      j ∈ model.ownerEntryGaps}) = ⟨b, hmb⟩ := by
    apply model.ownerEntry_target_injective
    exact hab
  exact congrArg Subtype.val hsub

theorem BoundaryCycle11.ownerEntry_is_boundary_tie
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (j : Fin (model.cuts.length - 1)) (hj : j ∈ model.ownerEntryGaps) :
    DiskCovering.UnitDiskVoronoi.boundaryPoint
        (model.cuts.get ⟨j.val, by omega⟩) ∈
      DiskCovering.UnitDiskVoronoi.boundaryTiePoints centers := by
  have hentry : model.gapOwner (model.previousGap j) ≠ model.gapOwner j :=
    (Finset.mem_filter.mp hj).2
  by_cases hjzero : j.val = 0
  · have hprev : model.previousGap j =
        (⟨model.cuts.length - 2, by omega⟩ :
          Fin (model.cuts.length - 1)) := by
      apply Fin.ext
      rw [model.previousGap_val_zero j hjzero]
    have hcurr : j = (⟨0, by omega⟩ : Fin (model.cuts.length - 1)) :=
      Fin.ext hjzero
    have hneq : model.gapOwner ⟨0, by omega⟩ ≠
        model.gapOwner ⟨model.cuts.length - 2, by omega⟩ := by
      intro heq
      have hp := congrArg model.gapOwner hprev
      have hc := congrArg model.gapOwner hcurr
      exact hentry (hp.trans (heq.symm.trans hc.symm))
    have htie : DiskCovering.UnitDiskVoronoi.boundaryPoint 0 ∈
        DiskCovering.UnitDiskVoronoi.boundaryTiePoints centers := by
      rcases model.wrap_transition with heq | htie
      · exact False.elim (hneq heq)
      · exact htie
    have hidx : (⟨j.val, by omega⟩ : Fin model.cuts.length) =
        ⟨0, by omega⟩ := Fin.ext hjzero
    rw [hidx, model.first_cut_zero]
    exact htie
  · let k : ℕ := j.val - 1
    have hk : k + 2 < model.cuts.length := by
      dsimp [k]
      have hjlt := j.isLt
      omega
    have hprev : model.previousGap j =
        (⟨k, by dsimp [k]; omega⟩ : Fin (model.cuts.length - 1)) := by
      apply Fin.ext
      rw [model.previousGap_val_pos j hjzero]
    have hcurr :
        (⟨k + 1, by dsimp [k]; omega⟩ : Fin (model.cuts.length - 1)) = j := by
      apply Fin.ext
      dsimp [k]
      omega
    have hneq : model.gapOwner ⟨k, by dsimp [k]; omega⟩ ≠
        model.gapOwner ⟨k + 1, by dsimp [k]; omega⟩ := by
      intro heq
      have hp := congrArg model.gapOwner hprev
      have hc := congrArg model.gapOwner hcurr
      exact hentry (hp.trans (heq.trans hc))
    have htie : DiskCovering.UnitDiskVoronoi.boundaryPoint
        (model.cuts.get ⟨k + 1, by dsimp [k]; omega⟩) ∈
        DiskCovering.UnitDiskVoronoi.boundaryTiePoints centers := by
      rcases model.adjacent_transition k hk with heq | htie
      · exact False.elim (hneq heq)
      · exact htie
    have hidx : (⟨k + 1, by dsimp [k]; omega⟩ : Fin model.cuts.length) =
        ⟨j.val, by omega⟩ := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa [hidx] using htie

theorem BoundaryCycle11.ownerEntry_cells
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (j : Fin (model.cuts.length - 1)) (_hj : j ∈ model.ownerEntryGaps) :
    let p := DiskCovering.UnitDiskVoronoi.boundaryPoint
      (model.cuts.get ⟨j.val, by omega⟩)
    VoronoiCell centers (model.gapOwner (model.previousGap j)) p ∧
      VoronoiCell centers (model.gapOwner j) p := by
  let p := DiskCovering.UnitDiskVoronoi.boundaryPoint
    (model.cuts.get ⟨j.val, by omega⟩)
  have hnew : VoronoiCell centers (model.gapOwner j) p := by
    exact (model.gap_endpoints j (by omega)).1
  have hold : VoronoiCell centers (model.gapOwner (model.previousGap j)) p := by
    by_cases hjzero : j.val = 0
    · have hlast := model.gap_endpoints
        (⟨model.cuts.length - 2, by omega⟩ :
          Fin (model.cuts.length - 1)) (by omega)
      have hlastValue : model.cuts.length - 2 + 1 =
          model.cuts.length - 1 := by omega
      have hlastIdx :
          (⟨model.cuts.length - 2 + 1, by omega⟩ : Fin model.cuts.length) =
            ⟨model.cuts.length - 1, by omega⟩ := Fin.ext hlastValue
      have hlastAtOne : VoronoiCell centers
          (model.gapOwner ⟨model.cuts.length - 2, by omega⟩)
          (DiskCovering.UnitDiskVoronoi.boundaryPoint 1) := by
        rw [hlastIdx, model.last_cut_one] at hlast
        exact hlast.2
      have hperiod : DiskCovering.UnitDiskVoronoi.boundaryPoint 1 =
          DiskCovering.UnitDiskVoronoi.boundaryPoint 0 := by
        simpa using DiskCovering.UnitDiskVoronoi.boundaryPoint_period_one 0
      have hcutzero : model.cuts.get ⟨j.val, by omega⟩ = 0 := by
        have hidx : (⟨j.val, by omega⟩ : Fin model.cuts.length) =
            ⟨0, by omega⟩ := Fin.ext hjzero
        rw [hidx, model.first_cut_zero]
      have hprev : model.previousGap j =
          (⟨model.cuts.length - 2, by omega⟩ :
            Fin (model.cuts.length - 1)) := by
        apply Fin.ext
        rw [model.previousGap_val_zero j hjzero]
      have hlastAtZero : VoronoiCell centers
          (model.gapOwner ⟨model.cuts.length - 2, by omega⟩)
          (DiskCovering.UnitDiskVoronoi.boundaryPoint 0) := by
        rw [← hperiod]
        exact hlastAtOne
      have hpPoint : p = DiskCovering.UnitDiskVoronoi.boundaryPoint 0 := by
        dsimp [p]
        exact congrArg DiskCovering.UnitDiskVoronoi.boundaryPoint hcutzero
      have hownerEq : model.gapOwner (model.previousGap j) =
          model.gapOwner ⟨model.cuts.length - 2, by omega⟩ :=
        congrArg model.gapOwner hprev
      rw [hpPoint, hownerEq]
      exact hlastAtZero
    · have hrightIdx :
          (⟨(model.previousGap j).val + 1, by omega⟩ : Fin model.cuts.length) =
            ⟨j.val, by omega⟩ := by
        have hp := model.previousGap_val_pos j hjzero
        have hval : (model.previousGap j).val + 1 = j.val := by
          rw [hp]
          omega
        exact Fin.ext hval
      have h := (model.gap_endpoints (model.previousGap j) (by omega)).2
      rw [hrightIdx] at h
      exact h
  exact ⟨hold, hnew⟩

private theorem BoundaryCycle11.cell_rod_length_le_radius
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    {i : Fin 11} {p : Point} (hcell : VoronoiCell centers i p) :
    length (vsub p (centers i)) ≤ ρ := by
  have hsq : sqDist p (centers i) ≤ ρ ^ 2 := cell_distance_le model.cover hcell
  have hlength : length (vsub p (centers i)) ^ 2 = sqDist p (centers i) := by
    rw [length_sq]
    rfl
  nlinarith [length_nonneg (vsub p (centers i)), model.cover.1]

theorem BoundaryCycle11.ownerEntry_contact_rods
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (j : Fin (model.cuts.length - 1)) (hj : j ∈ model.ownerEntryGaps) :
    let p := DiskCovering.UnitDiskVoronoi.boundaryPoint
      (model.cuts.get ⟨j.val, by omega⟩)
    p ∈ DiskCovering.UnitDiskVoronoi.boundaryTiePoints centers ∧
      length (vsub p (centers (model.gapOwner (model.previousGap j)))) ≤ ρ ∧
      length (vsub p (centers (model.gapOwner j))) ≤ ρ := by
  have hcells := model.ownerEntry_cells j hj
  exact ⟨model.ownerEntry_is_boundary_tie j hj,
    model.cell_rod_length_le_radius hcells.1,
    model.cell_rod_length_le_radius hcells.2⟩

noncomputable def BoundaryCycle11.entryTurn
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (i : Fin model.ownerEntrySequence.length) : ℝ :=
  model.cuts.get ⟨(model.ownerEntrySequence.get i).val, by omega⟩

theorem BoundaryCycle11.entryTurn_strictMono
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ) : StrictMono model.entryTurn := by
  intro i j hij
  have hseq := model.ownerEntrySequence_sorted.strictMono_get hij
  have hval := Fin.lt_def.mp hseq
  have hcut := model.cuts_sorted.getElem_lt_getElem_of_lt
    (i := (model.ownerEntrySequence.get i).val)
    (j := (model.ownerEntrySequence.get j).val)
    (hi := by omega) (hj := by omega) hval
  simpa [BoundaryCycle11.entryTurn] using hcut

noncomputable def BoundaryCycle11.entryOwner
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (i : Fin model.ownerEntrySequence.length) : Fin 11 :=
  model.gapOwner (model.ownerEntrySequence.get i)

private theorem BoundaryCycle11.entryOwner_injective
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ) : Function.Injective model.entryOwner := by
  let mapIdx : Fin model.ownerEntrySequence.length →
      Fin (model.ownerEntrySequence.map model.gapOwner).length :=
    fun i => ⟨i.val, by simp⟩
  intro i j hij
  have hget : (model.ownerEntrySequence.map model.gapOwner).get (mapIdx i) =
      (model.ownerEntrySequence.map model.gapOwner).get (mapIdx j) := by
    simpa [mapIdx, BoundaryCycle11.entryOwner] using hij
  have hidx :=
    (List.nodup_iff_injective_get.mp model.ownerEntrySequence_labels_nodup) hget
  exact Fin.ext (by simpa [mapIdx] using congrArg Fin.val hidx)

theorem BoundaryCycle11.entryOwner_surjective_boundary
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ) :
    ∀ i, i ∈ unitBoundaryCells centers →
      ∃ k, model.entryOwner k = i := by
  intro i hi
  have hiImage : i ∈ Finset.univ.image model.gapOwner := by
    rw [model.gap_owner_image_eq_boundaryCells]
    exact hi
  obtain ⟨j, hj, hji⟩ := model.ownerEntry_target_surjective i hiImage
  have hjSeq : j ∈ model.ownerEntrySequence :=
    (model.ownerEntrySequence_mem j).2 hj
  obtain ⟨k, hk⟩ := (List.exists_mem_iff_get
    (p := fun x : Fin (model.cuts.length - 1) => x = j)).mp
      ⟨j, hjSeq, rfl⟩
  refine ⟨k, ?_⟩
  change model.gapOwner (model.ownerEntrySequence.get k) = i
  exact (congrArg model.gapOwner hk).trans hji

noncomputable def BoundaryCycle11.nextEntryIndex
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (i : Fin model.ownerEntrySequence.length) :
    Fin model.ownerEntrySequence.length :=
  ⟨(i.val + 1) % model.ownerEntrySequence.length,
    Nat.mod_lt _ (by have h := model.ownerEntrySequence_length_bounds; omega)⟩

noncomputable def BoundaryCycle11.previousEntryIndex
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (i : Fin model.ownerEntrySequence.length) :
    Fin model.ownerEntrySequence.length :=
  if hi : i.val = 0 then
    ⟨model.ownerEntrySequence.length - 1,
      by have h := model.ownerEntrySequence_length_bounds; omega⟩
  else ⟨i.val - 1, by omega⟩

private theorem BoundaryCycle11.previousEntryIndex_nextEntryIndex
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (i : Fin model.ownerEntrySequence.length) :
    model.previousEntryIndex (model.nextEntryIndex i) = i := by
  have hB := model.ownerEntrySequence_length_bounds.1
  by_cases hlast : i.val + 1 = model.ownerEntrySequence.length
  · have hnext : (model.nextEntryIndex i).val = 0 := by
      simp [BoundaryCycle11.nextEntryIndex, hlast]
    apply Fin.ext
    simp [BoundaryCycle11.previousEntryIndex, hnext]
    omega
  · have hnextVal : (model.nextEntryIndex i).val = i.val + 1 := by
      dsimp [BoundaryCycle11.nextEntryIndex]
      rw [Nat.mod_eq_of_lt (by omega)]
    apply Fin.ext
    simp [BoundaryCycle11.previousEntryIndex, hnextVal]

private theorem BoundaryCycle11.nextEntryIndex_previousEntryIndex
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (i : Fin model.ownerEntrySequence.length) :
    model.nextEntryIndex (model.previousEntryIndex i) = i := by
  have hB := model.ownerEntrySequence_length_bounds.1
  apply Fin.ext
  change ((model.previousEntryIndex i).val + 1) %
      model.ownerEntrySequence.length = i.val
  by_cases hzero : i.val = 0
  · have hprev : (model.previousEntryIndex i).val =
        model.ownerEntrySequence.length - 1 := by
      simp [BoundaryCycle11.previousEntryIndex, hzero]
    rw [hprev, hzero]
    have hone : 1 ≤ model.ownerEntrySequence.length := by omega
    rw [Nat.sub_add_cancel hone, Nat.mod_self]
  · have hprev : (model.previousEntryIndex i).val = i.val - 1 := by
      simp [BoundaryCycle11.previousEntryIndex, hzero]
    rw [hprev]
    have hlt : i.val < model.ownerEntrySequence.length := i.isLt
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem BoundaryCycle11.nextEntryIndex_no_two_cycle11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    {a b : Fin model.ownerEntrySequence.length}
    (hB : 3 ≤ model.ownerEntrySequence.length)
    (hab : a = model.nextEntryIndex b)
    (hba : model.nextEntryIndex a = b) : False := by
  have h1 : a.val = (b.val + 1) % model.ownerEntrySequence.length := by
    exact congrArg Fin.val hab
  have h2 : b.val = (a.val + 1) % model.ownerEntrySequence.length := by
    symm
    simpa [BoundaryCycle11.nextEntryIndex] using congrArg Fin.val hba
  by_cases hb : b.val + 1 < model.ownerEntrySequence.length
  · have h1' : a.val = b.val + 1 := by
      simpa [BoundaryCycle11.nextEntryIndex, Nat.mod_eq_of_lt hb] using h1
    by_cases ha : a.val + 1 < model.ownerEntrySequence.length
    · have h2' : b.val = a.val + 1 := by
        simpa [BoundaryCycle11.nextEntryIndex, Nat.mod_eq_of_lt ha] using h2
      omega
    · have ha' : a.val + 1 = model.ownerEntrySequence.length := by omega
      have h2' : b.val = 0 := by
        simpa [BoundaryCycle11.nextEntryIndex, ha', Nat.mod_self] using h2
      omega
  · have hb' : b.val + 1 = model.ownerEntrySequence.length := by omega
    have h1' : a.val = 0 := by
      simpa [BoundaryCycle11.nextEntryIndex, hb', Nat.mod_self] using h1
    have ha : a.val + 1 < model.ownerEntrySequence.length := by omega
    have h2' : b.val = a.val + 1 := by
      simpa [BoundaryCycle11.nextEntryIndex, Nat.mod_eq_of_lt ha] using h2
    omega

noncomputable def BoundaryCycle11.boundarySite
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (i : Fin model.ownerEntrySequence.length) : Fin 11 :=
  model.entryOwner (model.previousEntryIndex i)

theorem BoundaryCycle11.boundarySite_injective
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ) :
    Function.Injective model.boundarySite := by
  intro i j hij
  have hprev : model.previousEntryIndex i = model.previousEntryIndex j :=
    model.entryOwner_injective hij
  have hnext := congrArg model.nextEntryIndex hprev
  calc
    i = model.nextEntryIndex (model.previousEntryIndex i) :=
      (model.nextEntryIndex_previousEntryIndex i).symm
    _ = model.nextEntryIndex (model.previousEntryIndex j) := hnext
    _ = j := model.nextEntryIndex_previousEntryIndex j

private theorem BoundaryCycle11.boundarySite_surjective_boundary
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ) :
    ∀ i, i ∈ unitBoundaryCells centers →
      ∃ k, model.boundarySite k = i := by
  intro i hi
  obtain ⟨j, hj⟩ := model.entryOwner_surjective_boundary i hi
  refine ⟨model.nextEntryIndex j, ?_⟩
  simp only [BoundaryCycle11.boundarySite,
    model.previousEntryIndex_nextEntryIndex]
  exact hj

private theorem BoundaryCycle11.ownerEntrySequence_no_entry_between
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (i : Fin (model.ownerEntrySequence.length - 1)) :
    ∀ j : Fin (model.cuts.length - 1), j ∈ model.ownerEntryGaps →
      ¬ ((model.ownerEntrySequence.get ⟨i.val, by omega⟩).val < j.val ∧
        j.val < (model.ownerEntrySequence.get ⟨i.val + 1, by omega⟩).val) := by
  let ia : Fin model.ownerEntrySequence.length := ⟨i.val, by omega⟩
  let ib : Fin model.ownerEntrySequence.length := ⟨i.val + 1, by omega⟩
  let a : Fin (model.cuts.length - 1) := model.ownerEntrySequence.get ia
  let b : Fin (model.cuts.length - 1) := model.ownerEntrySequence.get ib
  have habFin : a < b := by
    have hi : ia < ib := Fin.lt_def.mpr (by
      dsimp [ia, ib]
      exact Nat.lt_succ_self i.val)
    simpa [a, b, ia, ib] using model.ownerEntrySequence_sorted.strictMono_get hi
  intro j hjEntry hjBetween
  have hjSeq : j ∈ model.ownerEntrySequence :=
    (model.ownerEntrySequence_mem j).2 hjEntry
  obtain ⟨q, hq⟩ := (List.exists_mem_iff_get
    (p := fun x : Fin (model.cuts.length - 1) => x = j)).mp
      ⟨j, hjSeq, rfl⟩
  have hposition : q.val ≤ i.val ∨ i.val + 1 ≤ q.val := by omega
  rcases hposition with hleft | hright
  · by_cases heq : q.val = i.val
    · have hqia : q = ia := Fin.ext heq
      have hEq : j = a := by
        calc
          j = model.ownerEntrySequence.get q := hq.symm
          _ = model.ownerEntrySequence.get ia := by rw [hqia]
          _ = a := rfl
      have hval := congrArg Fin.val hEq
      have hval' : j.val = (model.ownerEntrySequence.get
          ⟨i.val, by omega⟩).val := by simpa [a, ia] using hval
      omega
    · have hqLt : q.val < i.val := lt_of_le_of_ne hleft heq
      have hlt : q < ia := Fin.lt_def.mpr (by simpa [ia] using hqLt)
      have hsort := model.ownerEntrySequence_sorted.strictMono_get hlt
      rw [hq] at hsort
      have hjltA : j < a := by simpa [a, ia] using hsort
      have hjltAval := Fin.lt_def.mp hjltA
      have hjltAval' : j.val < (model.ownerEntrySequence.get
          ⟨i.val, by omega⟩).val := by simpa [a, ia] using hjltAval
      omega
  · by_cases heq : q.val = i.val + 1
    · have hqib : q = ib := Fin.ext heq
      have hEq : j = b := by
        calc
          j = model.ownerEntrySequence.get q := hq.symm
          _ = model.ownerEntrySequence.get ib := by rw [hqib]
          _ = b := rfl
      have hval := congrArg Fin.val hEq
      have hval' : j.val = (model.ownerEntrySequence.get
          ⟨i.val + 1, by omega⟩).val := by simpa [b, ib] using hval
      omega
    · have hqGt : i.val + 1 < q.val :=
        lt_of_le_of_ne hright (Ne.symm heq)
      have hlt : ib < q := Fin.lt_def.mpr (by simpa [ib] using hqGt)
      have hsort := model.ownerEntrySequence_sorted.strictMono_get hlt
      rw [hq] at hsort
      have hbltJ : b < j := by simpa [b, ib] using hsort
      have hbltJval := Fin.lt_def.mp hbltJ
      have hbltJval' : (model.ownerEntrySequence.get
          ⟨i.val + 1, by omega⟩).val < j.val := by
        simpa [b, ib] using hbltJval
      omega

private theorem BoundaryCycle11.owner_gap_equal_at_nonentry
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (j : Fin (model.cuts.length - 1)) (hj : j ∉ model.ownerEntryGaps) :
    model.gapOwner (model.previousGap j) = model.gapOwner j := by
  have hmem : j ∈ model.ownerEntryGaps ↔
      model.gapOwner (model.previousGap j) ≠ model.gapOwner j := by
    simp [BoundaryCycle11.ownerEntryGaps]
  exact not_ne_iff.mp (fun hne => hj (hmem.mpr hne))

private theorem BoundaryCycle11.owner_gap_constant_on_entry_free_interval
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    {a b : Fin (model.cuts.length - 1)}
    (hfree : ∀ j : Fin (model.cuts.length - 1),
      a.val < j.val ∧ j.val ≤ b.val → j ∉ model.ownerEntryGaps)
    (k : Fin (model.cuts.length - 1))
    (hleft : a.val ≤ k.val) (hright : k.val ≤ b.val) :
    model.gapOwner k = model.gapOwner a := by
  have hconst : ∀ n, a.val ≤ n → ∀ hnB : n ≤ b.val,
      model.gapOwner ⟨n, Nat.lt_of_le_of_lt hnB b.isLt⟩ =
        model.gapOwner a := by
    intro n hstart
    induction n, hstart using Nat.le_induction with
    | base =>
      intro hnB
      have hidx : (⟨a.val, Nat.lt_of_le_of_lt hnB b.isLt⟩ :
          Fin (model.cuts.length - 1)) = a := Fin.ext rfl
      exact congrArg model.gapOwner hidx
    | succ n hn ih =>
      intro hnB
      have hnB' : n ≤ b.val := by omega
      have hprevOwner := ih hnB'
      let j : Fin (model.cuts.length - 1) :=
        ⟨n + 1, Nat.lt_of_le_of_lt hnB b.isLt⟩
      have hjfree : j ∉ model.ownerEntryGaps := by
        apply hfree j
        dsimp [j]
        exact ⟨by omega, hnB⟩
      have hstep := model.owner_gap_equal_at_nonentry j hjfree
      have hprev : model.previousGap j =
          (⟨n, Nat.lt_of_le_of_lt hnB' b.isLt⟩ :
            Fin (model.cuts.length - 1)) := by
        apply Fin.ext
        rw [model.previousGap_val_pos j (by dsimp [j]; omega)]
        rfl
      have hstepVal : model.gapOwner
          ⟨n, Nat.lt_of_le_of_lt hnB' b.isLt⟩ =
          model.gapOwner ⟨n + 1, Nat.lt_of_le_of_lt hnB b.isLt⟩ := by
        have hp := congrArg model.gapOwner hprev
        exact hp.symm.trans hstep
      exact hstepVal.symm.trans hprevOwner
  simpa using hconst k.val hleft hright

private theorem BoundaryCycle11.ownerEntrySequence_adjacent_transition
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (i : Fin (model.ownerEntrySequence.length - 1)) :
    model.gapOwner (model.previousGap
      (model.ownerEntrySequence.get ⟨i.val + 1, by omega⟩)) =
      model.gapOwner (model.ownerEntrySequence.get ⟨i.val, by omega⟩) := by
  let a : Fin (model.cuts.length - 1) :=
    model.ownerEntrySequence.get ⟨i.val, by omega⟩
  let b : Fin (model.cuts.length - 1) :=
    model.ownerEntrySequence.get ⟨i.val + 1, by omega⟩
  have hpos : (⟨i.val, by omega⟩ : Fin model.ownerEntrySequence.length) <
      ⟨i.val + 1, by omega⟩ := Fin.lt_def.mpr (Nat.lt_succ_self i.val)
  have hsorted := model.ownerEntrySequence_sorted.strictMono_get hpos
  have hab : a.val < b.val := Fin.lt_def.mp (by simpa [a, b] using hsorted)
  have hbSeq : b ∈ model.ownerEntrySequence := by
    simp [b]
  have hb : b ∈ model.ownerEntryGaps := (model.ownerEntrySequence_mem b).mp hbSeq
  have hbpos : b.val ≠ 0 := by omega
  have hfree : ∀ j : Fin (model.cuts.length - 1),
      a.val < j.val ∧ j.val ≤ (model.previousGap b).val →
        j ∉ model.ownerEntryGaps := by
    intro j ⟨haj, hjp⟩ hj
    have hprevVal := model.previousGap_val_pos b hbpos
    have hjBeforeB : j.val < b.val := by rw [hprevVal] at hjp; omega
    exact model.ownerEntrySequence_no_entry_between i j hj
      (by simpa [a, b] using ⟨haj, hjBeforeB⟩)
  have hleft : a.val ≤ (model.previousGap b).val := by
    rw [model.previousGap_val_pos b hbpos]
    omega
  have hconst := model.owner_gap_constant_on_entry_free_interval
    (a := a) (b := model.previousGap b) hfree (model.previousGap b)
      hleft le_rfl
  simpa [a, b] using hconst

private theorem BoundaryCycle11.ownerEntrySequence_entry_bounds
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (j : Fin (model.cuts.length - 1)) (hj : j ∈ model.ownerEntryGaps) :
    (model.ownerEntrySequence.get ⟨0, by
      have h := model.ownerEntrySequence_length_bounds; omega⟩).val ≤ j.val ∧
      j.val ≤ (model.ownerEntrySequence.get ⟨
        model.ownerEntrySequence.length - 1, by
          have h := model.ownerEntrySequence_length_bounds; omega⟩).val := by
  have hlen := model.ownerEntrySequence_length_bounds.1
  let firstIdx : Fin model.ownerEntrySequence.length := ⟨0, by omega⟩
  let lastIdx : Fin model.ownerEntrySequence.length :=
    ⟨model.ownerEntrySequence.length - 1, by omega⟩
  let firstEntry := model.ownerEntrySequence.get firstIdx
  let lastEntry := model.ownerEntrySequence.get lastIdx
  have hjSeq : j ∈ model.ownerEntrySequence :=
    (model.ownerEntrySequence_mem j).2 hj
  obtain ⟨q, hq⟩ := (List.exists_mem_iff_get
    (p := fun x : Fin (model.cuts.length - 1) => x = j)).mp
      ⟨j, hjSeq, rfl⟩
  have hfirst : firstEntry.val ≤ j.val := by
    by_cases hq0 : q.val = 0
    · have hqfirst : q = firstIdx := Fin.ext hq0
      have heq : j = firstEntry := by
        calc
          j = model.ownerEntrySequence.get q := hq.symm
          _ = model.ownerEntrySequence.get firstIdx :=
            congrArg model.ownerEntrySequence.get hqfirst
          _ = firstEntry := rfl
      exact le_of_eq (congrArg Fin.val heq).symm
    · have hqpos : firstIdx < q := Fin.lt_def.mpr (Nat.pos_of_ne_zero hq0)
      have hsort := model.ownerEntrySequence_sorted.strictMono_get hqpos
      have hlt := Fin.lt_def.mp hsort
      exact Nat.le_of_lt (calc
        firstEntry.val < (model.ownerEntrySequence.get q).val := by
          simpa [firstEntry] using hlt
        _ = j.val := congrArg Fin.val hq)
  have hlast : j.val ≤ lastEntry.val := by
    by_cases hqLast : q.val = lastIdx.val
    · have hqeq : q = lastIdx := Fin.ext hqLast
      have heq : j = lastEntry := by
        calc
          j = model.ownerEntrySequence.get q := hq.symm
          _ = model.ownerEntrySequence.get lastIdx :=
            congrArg model.ownerEntrySequence.get hqeq
          _ = lastEntry := rfl
      exact le_of_eq (congrArg Fin.val heq)
    · have hqLt : q < lastIdx := Fin.lt_def.mpr (by
        have hqbound : q.val ≤ lastIdx.val := by dsimp [lastIdx]; omega
        omega)
      have hsort := model.ownerEntrySequence_sorted.strictMono_get hqLt
      have hlt := Fin.lt_def.mp hsort
      exact Nat.le_of_lt (calc
        j.val = (model.ownerEntrySequence.get q).val := (congrArg Fin.val hq).symm
        _ < lastEntry.val := by simpa [lastEntry] using hlt)
  simpa [firstIdx, lastIdx, firstEntry, lastEntry] using ⟨hfirst, hlast⟩

private theorem BoundaryCycle11.ownerEntrySequence_wrap_transition
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ) :
    model.gapOwner (model.ownerEntrySequence.get ⟨
      model.ownerEntrySequence.length - 1, by
        have h := model.ownerEntrySequence_length_bounds; omega⟩) =
      model.gapOwner (model.previousGap
        (model.ownerEntrySequence.get ⟨0, by
          have h := model.ownerEntrySequence_length_bounds; omega⟩)) := by
  have hlenSeq := model.ownerEntrySequence_length_bounds.1
  let first : Fin (model.cuts.length - 1) :=
    model.ownerEntrySequence.get ⟨0, by omega⟩
  let lastEntry : Fin (model.cuts.length - 1) :=
    model.ownerEntrySequence.get ⟨model.ownerEntrySequence.length - 1, by omega⟩
  let firstGap : Fin (model.cuts.length - 1) :=
    ⟨0, by have hc := model.cuts_lower; omega⟩
  let lastGap : Fin (model.cuts.length - 1) :=
    ⟨model.cuts.length - 2, by have hc := model.cuts_lower; omega⟩
  have hentryBounds : ∀ j : Fin (model.cuts.length - 1),
      j ∈ model.ownerEntryGaps →
        first.val ≤ j.val ∧ j.val ≤ lastEntry.val := by
    intro j hj
    simpa [first, lastEntry] using model.ownerEntrySequence_entry_bounds j hj
  have htailFree : ∀ j : Fin (model.cuts.length - 1),
      lastEntry.val < j.val ∧ j.val ≤ lastGap.val →
        j ∉ model.ownerEntryGaps := by
    intro j hj hjEntry
    have hb := hentryBounds j hjEntry
    omega
  have htail : model.gapOwner lastGap = model.gapOwner lastEntry := by
    have hle : lastEntry.val ≤ lastGap.val := by
      have hlt := lastEntry.isLt
      dsimp [lastEntry, lastGap] at hlt ⊢
      omega
    exact model.owner_gap_constant_on_entry_free_interval
      (a := lastEntry) (b := lastGap) htailFree lastGap hle le_rfl
  by_cases hfirstZero : first.val = 0
  · have hprev : model.previousGap first = lastGap := by
      apply Fin.ext
      rw [model.previousGap_val_zero first hfirstZero]
    simpa [first, lastEntry] using htail.symm.trans
      (congrArg model.gapOwner hprev).symm
  · have hprevVal := model.previousGap_val_pos first hfirstZero
    have hprefixFree : ∀ j : Fin (model.cuts.length - 1),
        firstGap.val < j.val ∧ j.val ≤ (model.previousGap first).val →
          j ∉ model.ownerEntryGaps := by
      intro j hj hjEntry
      have hb := hentryBounds j hjEntry
      omega
    have hprefix : model.gapOwner (model.previousGap first) =
        model.gapOwner firstGap := by
      have hple : firstGap.val ≤ (model.previousGap first).val := by
        rw [hprevVal]
        simp [firstGap]
      exact model.owner_gap_constant_on_entry_free_interval
        (a := firstGap) (b := model.previousGap first) hprefixFree
          (model.previousGap first) hple le_rfl
    have hzeroFree : firstGap ∉ model.ownerEntryGaps := by
      intro hz
      have hb := hentryBounds firstGap hz
      simp [firstGap] at hb
      omega
    have hseam := model.owner_gap_equal_at_nonentry firstGap hzeroFree
    have hseam' : model.gapOwner lastGap = model.gapOwner firstGap := by
      have hprev : model.previousGap firstGap = lastGap := by
        apply Fin.ext
        rw [model.previousGap_val_zero firstGap rfl]
      calc
        model.gapOwner lastGap = model.gapOwner (model.previousGap firstGap) :=
          (congrArg model.gapOwner hprev).symm
        _ = model.gapOwner firstGap := hseam
    calc
      model.gapOwner lastEntry = model.gapOwner lastGap := htail.symm
      _ = model.gapOwner firstGap := hseam'
      _ = model.gapOwner (model.previousGap first) := hprefix.symm

private theorem BoundaryCycle11.ownerEntrySequence_previous_owner
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (i : Fin model.ownerEntrySequence.length) :
    model.gapOwner (model.previousGap (model.ownerEntrySequence.get i)) =
      model.gapOwner (model.ownerEntrySequence.get
        (model.previousEntryIndex i)) := by
  by_cases hzero : i.val = 0
  · have hi : i = ⟨0, by
        have h := model.ownerEntrySequence_length_bounds; omega⟩ := Fin.ext hzero
    rw [hi]
    simpa [BoundaryCycle11.previousEntryIndex] using
      model.ownerEntrySequence_wrap_transition.symm
  · let k : Fin (model.ownerEntrySequence.length - 1) :=
      ⟨i.val - 1, by omega⟩
    let prevIdx : Fin model.ownerEntrySequence.length := ⟨k.val, by omega⟩
    let nextIdx : Fin model.ownerEntrySequence.length := ⟨k.val + 1, by omega⟩
    have hnextIdx : nextIdx = i := by
      apply Fin.ext
      dsimp [nextIdx, k]
      omega
    have hprevIdx : prevIdx = model.previousEntryIndex i := by
      apply Fin.ext
      simp [prevIdx, k, BoundaryCycle11.previousEntryIndex, hzero]
    have hadj := model.ownerEntrySequence_adjacent_transition k
    calc
      model.gapOwner (model.previousGap (model.ownerEntrySequence.get i)) =
          model.gapOwner (model.previousGap
            (model.ownerEntrySequence.get nextIdx)) := by rw [hnextIdx]
      _ = model.gapOwner (model.ownerEntrySequence.get prevIdx) := by
        simpa [nextIdx, prevIdx] using hadj
      _ = model.gapOwner (model.ownerEntrySequence.get
          (model.previousEntryIndex i)) := by rw [hprevIdx]

theorem BoundaryCycle11.entry_old_new
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (i : Fin model.ownerEntrySequence.length) :
    model.gapOwner (model.previousGap (model.ownerEntrySequence.get i)) =
        model.boundarySite i ∧
      model.gapOwner (model.ownerEntrySequence.get i) =
        model.boundarySite (model.nextEntryIndex i) := by
  constructor
  · simpa [BoundaryCycle11.boundarySite, BoundaryCycle11.entryOwner] using
      model.ownerEntrySequence_previous_owner i
  · simp [BoundaryCycle11.boundarySite, BoundaryCycle11.entryOwner,
      model.previousEntryIndex_nextEntryIndex]

private theorem BoundaryCycle11.every_boundary_tie_is_owner_change
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (k : ℕ) (hk : k + 2 < model.cuts.length)
    (htie : boundaryPoint (model.cuts.get ⟨k + 1, by omega⟩) ∈
      boundaryTiePoints centers) :
    model.gapOwner ⟨k, by omega⟩ ≠
      model.gapOwner ⟨k + 1, by omega⟩ := by
  classical
  let left : Fin (model.cuts.length - 1) := ⟨k, by omega⟩
  let right : Fin (model.cuts.length - 1) := ⟨k + 1, by omega⟩
  let lo := model.cuts.get ⟨k, by omega⟩
  let cut := model.cuts.get ⟨k + 1, by omega⟩
  let hi := model.cuts.get ⟨k + 2, by omega⟩
  let p := boundaryPoint cut
  have hloCut : lo < cut := by
    have h := model.cuts_sorted.getElem_lt_getElem_of_lt
      (i := k) (j := k + 1) (hi := by omega) (hj := by omega) (by omega)
    simpa [lo, cut] using h
  have hcutHi : cut < hi := by
    have h := model.cuts_sorted.getElem_lt_getElem_of_lt
      (i := k + 1) (j := k + 2) (hi := by omega) (hj := by omega) (by omega)
    simpa [cut, hi] using h
  have hleftEnds := model.gap_endpoints left (by omega)
  have hrightEnds := model.gap_endpoints right (by omega)
  have hleftCell : VoronoiCell centers (model.gapOwner left) p := by
    simpa [p, cut] using hleftEnds.2
  obtain ⟨a, b, hab, ha, hb, hall⟩ :=
    boundary_tie_has_exactly_two_owners centers
      model.general_position.2.2.2 htie
  have hiOwner : model.gapOwner left = a ∨ model.gapOwner left = b :=
    hall (model.gapOwner left) hleftCell
  intro hsame
  have hrightOwner : model.gapOwner right = model.gapOwner left := hsame.symm
  let ε : ℝ := min (cut - lo) (hi - cut) / 2
  have hεpos : 0 < ε := by
    dsimp [ε]
    have : 0 < min (cut - lo) (hi - cut) :=
      lt_min (sub_pos.mpr hloCut) (sub_pos.mpr hcutHi)
    positivity
  have hεleft : ε < cut - lo := by
    dsimp [ε]
    have hmin := min_le_left (cut - lo) (hi - cut)
    nlinarith [hloCut]
  have hεright : ε < hi - cut := by
    dsimp [ε]
    have hmin := min_le_right (cut - lo) (hi - cut)
    nlinarith [hcutHi]
  have hcontradiction {j : Fin 11} (hij : model.gapOwner left ≠ j)
      (hother : VoronoiCell centers j p) : False := by
    have hdist : sqDist p (centers (model.gapOwner left)) =
        sqDist p (centers j) :=
      le_antisymm (hleftCell.2 j) (hother.2 (model.gapOwner left))
    have htieDiff : boundaryDistanceDifference centers
        (model.gapOwner left) j cut = 0 := by
      dsimp [boundaryDistanceDifference, p]
      exact sub_eq_zero.mpr (by simpa [p, cut] using hdist)
    obtain ⟨v, hvnear, hvpositive⟩ := exists_positive_side_of_boundary_tie
      centers (model.gapOwner left) j cut hij model.centers_injective
      model.centers_in_disk ε hεpos htieDiff
    have hvne : v ≠ cut := by
      intro hEq
      subst v
      rw [htieDiff] at hvpositive
      linarith
    rcases lt_or_gt_of_ne hvne with hvLeft | hvRight
    · have habs := abs_lt.mp hvnear
      have hloV : lo < v := by linarith [habs.1, hεleft]
      have hcellV : VoronoiCell centers (model.gapOwner left)
          (boundaryPoint v) := by
        apply model.gap_owner left (by omega) v
        exact ⟨hloV, hvLeft⟩
      have hle := hcellV.2 j
      dsimp [boundaryDistanceDifference] at hvpositive
      linarith
    · have habs := abs_lt.mp hvnear
      have hvHi : v < hi := by linarith [habs.2, hεright]
      have hcellV : VoronoiCell centers (model.gapOwner left)
          (boundaryPoint v) := by
        have hnext := model.gap_owner right (by omega) v ⟨hvRight, hvHi⟩
        simpa only [hrightOwner] using hnext
      have hle := hcellV.2 j
      dsimp [boundaryDistanceDifference] at hvpositive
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

private theorem BoundaryCycle11.wrap_tie_is_owner_change
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (htie : boundaryPoint 0 ∈ boundaryTiePoints centers) :
    model.gapOwner ⟨0, by have h := model.cuts_lower; omega⟩ ≠
      model.gapOwner ⟨model.cuts.length - 2,
        by have h := model.cuts_lower; omega⟩ := by
  classical
  have hlen : 10 ≤ model.cuts.length := model.cuts_lower
  let first : Fin (model.cuts.length - 1) := ⟨0, by omega⟩
  let last : Fin (model.cuts.length - 1) :=
    ⟨model.cuts.length - 2, by omega⟩
  let cut1 := model.cuts.get ⟨1, by omega⟩
  let cutLast := model.cuts.get ⟨model.cuts.length - 2, by omega⟩
  have h01 : model.cuts.get ⟨0, by omega⟩ < cut1 := by
    have h := model.cuts_sorted.getElem_lt_getElem_of_lt
      (i := 0) (j := 1) (hi := by omega) (hj := by omega) (by omega)
    simpa [cut1] using h
  have h0 : 0 < cut1 := by rw [model.first_cut_zero] at h01; exact h01
  have hlastOne : cutLast < 1 := by
    have h := model.cuts_sorted.getElem_lt_getElem_of_lt
      (i := model.cuts.length - 2) (j := model.cuts.length - 1)
      (hi := by omega) (hj := by omega) (by omega)
    have hlt : cutLast < model.cuts.get ⟨model.cuts.length - 1, by omega⟩ := by
      simpa [cutLast] using h
    rw [model.last_cut_one] at hlt
    exact hlt
  have hfirstEnds := model.gap_endpoints first (by omega)
  have hlastEnds := model.gap_endpoints last (by omega)
  have hfirstCell : VoronoiCell centers (model.gapOwner first)
      (boundaryPoint 0) := by
    have hidx : (⟨first.val, by omega⟩ : Fin model.cuts.length) =
        ⟨0, by omega⟩ := Fin.ext (by simp [first])
    rw [hidx, model.first_cut_zero] at hfirstEnds
    exact hfirstEnds.1
  obtain ⟨a, b, hab, ha, hb, hall⟩ :=
    boundary_tie_has_exactly_two_owners centers
      model.general_position.2.2.2 htie
  have hiOwner : model.gapOwner first = a ∨ model.gapOwner first = b :=
    hall (model.gapOwner first) hfirstCell
  intro hsame
  have hlastOwner : model.gapOwner last = model.gapOwner first := by
    simpa [first, last] using hsame.symm
  let ε : ℝ := min cut1 (1 - cutLast) / 2
  have hεpos : 0 < ε := by
    dsimp [ε]
    have : 0 < min cut1 (1 - cutLast) := lt_min h0 (by linarith)
    positivity
  have hεfirst : ε < cut1 := by
    dsimp [ε]
    have hmin := min_le_left cut1 (1 - cutLast)
    nlinarith [h0]
  have hεlast : ε < 1 - cutLast := by
    dsimp [ε]
    have hmin := min_le_right cut1 (1 - cutLast)
    nlinarith [hlastOne]
  have hcontradiction {j : Fin 11} (hij : model.gapOwner first ≠ j)
      (hother : VoronoiCell centers j (boundaryPoint 0)) : False := by
    have hdist : sqDist (boundaryPoint 0) (centers (model.gapOwner first)) =
        sqDist (boundaryPoint 0) (centers j) :=
      le_antisymm (hfirstCell.2 j) (hother.2 (model.gapOwner first))
    have htieDiff : boundaryDistanceDifference centers
        (model.gapOwner first) j 0 = 0 := by
      simpa [boundaryDistanceDifference] using sub_eq_zero.mpr hdist
    obtain ⟨v, hvnear, hvpositive⟩ := exists_positive_side_of_boundary_tie
      centers (model.gapOwner first) j 0 hij model.centers_injective
      model.centers_in_disk ε hεpos htieDiff
    have hvne : v ≠ 0 := by
      intro heq
      subst v
      rw [htieDiff] at hvpositive
      linarith
    have hvnear' : |v| < ε := by simpa using hvnear
    rcases lt_or_gt_of_ne hvne with hvNeg | hvPos
    · let w := v + 1
      have hwlast : cutLast < w := by
        have hbounds := abs_lt.mp hvnear'
        dsimp [w]
        linarith [hεlast]
      have hwone : w < 1 := by dsimp [w]; linarith
      have hcellW : VoronoiCell centers (model.gapOwner first)
          (boundaryPoint v) := by
        have hlastRange : w ∈ Set.Ioo
            (model.cuts.get ⟨last.val, by omega⟩)
            (model.cuts.get ⟨last.val + 1, by omega⟩) := by
          have hleft : model.cuts.get ⟨last.val, by omega⟩ = cutLast := by
            simp [last, cutLast]
          have hidx : (⟨last.val + 1, by omega⟩ : Fin model.cuts.length) =
              ⟨model.cuts.length - 1, by omega⟩ := Fin.ext (by simp [last]; omega)
          rw [hleft, hidx, model.last_cut_one]
          exact ⟨hwlast, hwone⟩
        have h := model.gap_owner last (by omega) w hlastRange
        rw [boundaryPoint_period_one v] at h
        simpa [hlastOwner] using h
      have hle := hcellW.2 j
      dsimp [boundaryDistanceDifference] at hvpositive
      linarith
    · have hvfirst : v < cut1 := by
        have hbounds := abs_lt.mp hvnear'
        linarith [hεfirst]
      have hcellV : VoronoiCell centers (model.gapOwner first)
          (boundaryPoint v) := by
        apply model.gap_owner first (by omega) v
        have hleft : model.cuts.get ⟨first.val, by omega⟩ = 0 := by
          have hidx : (⟨first.val, by omega⟩ : Fin model.cuts.length) =
              ⟨0, by omega⟩ := Fin.ext (by simp [first])
          rw [hidx, model.first_cut_zero]
        have hright : model.cuts.get ⟨first.val + 1, by omega⟩ = cut1 := by
          have hidx : (⟨first.val + 1, by omega⟩ : Fin model.cuts.length) =
              ⟨1, by omega⟩ := Fin.ext (by simp [first])
          exact congrArg model.cuts.get hidx
        rw [hleft, hright]
        exact ⟨hvPos, hvfirst⟩
      have hle := hcellV.2 j
      dsimp [boundaryDistanceDifference] at hvpositive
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

private theorem BoundaryCycle11.ownerEntry_interior_cut_mem
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (j : Fin (model.cuts.length - 1)) (hjzero : j.val ≠ 0) :
    j ∈ model.ownerEntryGaps := by
  have hlen : 10 ≤ model.cuts.length := model.cuts_lower
  have hjlen : j.val < model.cuts.length := by omega
  have hcutPos : 0 < model.cuts.get ⟨j.val, hjlen⟩ := by
    have hlt := model.cuts_sorted.getElem_lt_getElem_of_lt
      (i := 0) (j := j.val) (hi := by omega) (hj := hjlen) (by omega)
    have hfirst : model.cuts[0] = 0 := by simpa using model.first_cut_zero
    rw [hfirst] at hlt
    simpa using hlt
  have hcutLtOne : model.cuts.get ⟨j.val, hjlen⟩ < 1 := by
    have hlt := model.cuts_sorted.getElem_lt_getElem_of_lt
      (i := j.val) (j := model.cuts.length - 1) (hi := hjlen)
      (hj := by omega) (by omega)
    have hlast : model.cuts[model.cuts.length - 1] = 1 := by
      simpa using model.last_cut_one
    rw [hlast] at hlt
    simpa using hlt
  have htie : boundaryPoint (model.cuts.get ⟨j.val, hjlen⟩) ∈
      boundaryTiePoints centers := by
    have hmem : model.cuts.get ⟨j.val, hjlen⟩ ∈ model.cuts := List.get_mem _ _
    rcases (model.cuts_exact _).mp hmem with hzero | hone | htie
    · rw [hzero] at hcutPos
      exact (lt_irrefl _ hcutPos).elim
    · rw [hone] at hcutLtOne
      exact (lt_irrefl _ hcutLtOne).elim
    · exact htie.2
  let k : ℕ := j.val - 1
  have hk : k + 2 < model.cuts.length := by dsimp [k]; omega
  have htransition : model.gapOwner ⟨k, by dsimp [k]; omega⟩ ≠
      model.gapOwner ⟨k + 1, by dsimp [k]; omega⟩ := by
    have hidx : (⟨k + 1, by dsimp [k]; omega⟩ : Fin model.cuts.length) =
        ⟨j.val, hjlen⟩ := Fin.ext (by dsimp [k]; omega)
    apply model.every_boundary_tie_is_owner_change k hk
    simpa [hidx] using htie
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  have hprev : model.previousGap j =
      (⟨k, by dsimp [k]; omega⟩ : Fin (model.cuts.length - 1)) := by
    apply Fin.ext
    rw [model.previousGap_val_pos j hjzero]
  have hcurr : j =
      (⟨k + 1, by dsimp [k]; omega⟩ : Fin (model.cuts.length - 1)) := by
    apply Fin.ext
    dsimp [k]
    omega
  intro heq
  apply htransition
  calc
    model.gapOwner ⟨k, by dsimp [k]; omega⟩ =
        model.gapOwner (model.previousGap j) :=
      (congrArg model.gapOwner hprev).symm
    _ = model.gapOwner j := heq
    _ = model.gapOwner ⟨k + 1, by dsimp [k]; omega⟩ :=
      congrArg model.gapOwner hcurr

theorem BoundaryCycle11.boundary_tie_is_owner_entry
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    {p : Point} (hp : p ∈ boundaryTiePoints centers) :
    ∃ j, j ∈ model.ownerEntryGaps ∧
      boundaryPoint (model.cuts.get ⟨j.val,
        by have h := model.cuts_lower; omega⟩) = p := by
  have hlen : 10 ≤ model.cuts.length := model.cuts_lower
  obtain ⟨u, hu, hpoint⟩ := exists_boundary_turn_param
    (boundaryTiePoints_unit hp)
  have hturn : u ∈ boundaryTieTurns centers := ⟨hu, by rwa [hpoint]⟩
  have hcutmem : u ∈ model.cuts :=
    (model.cuts_exact u).2 (Or.inr (Or.inr hturn))
  let first : Fin (model.cuts.length - 1) := ⟨0, by omega⟩
  have seam_entry (hzero : boundaryPoint 0 ∈ boundaryTiePoints centers) :
      first ∈ model.ownerEntryGaps := by
    have hchange := model.wrap_tie_is_owner_change hzero
    have hprev : model.previousGap first =
        (⟨model.cuts.length - 2, by omega⟩ :
          Fin (model.cuts.length - 1)) := by
      apply Fin.ext
      rw [model.previousGap_val_zero first rfl]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hprev]
    exact hchange.symm
  by_cases hu0 : u = 0
  · have hzero : boundaryPoint 0 ∈ boundaryTiePoints centers := by
      simpa [hu0] using hturn.2
    refine ⟨first, seam_entry hzero, ?_⟩
    change boundaryPoint (model.cuts.get ⟨0, by omega⟩) = p
    rw [model.first_cut_zero]
    simpa [hu0] using hpoint
  · by_cases hu1 : u = 1
    · have hperiod : boundaryPoint 1 = boundaryPoint 0 := by
        simpa using boundaryPoint_period_one 0
      have hzero : boundaryPoint 0 ∈ boundaryTiePoints centers := by
        rw [← hperiod, ← hu1, hpoint]
        exact hp
      refine ⟨first, seam_entry hzero, ?_⟩
      change boundaryPoint (model.cuts.get ⟨0, by omega⟩) = p
      rw [model.first_cut_zero, ← hperiod, ← hu1]
      exact hpoint
    · obtain ⟨idx, hidx⟩ := (List.exists_mem_iff_get
        (p := fun x : ℝ => x = u)).mp ⟨u, hcutmem, rfl⟩
      have hidxNotZero : idx.val ≠ 0 := by
        intro hz
        have heq : idx = (⟨0, by omega⟩ : Fin model.cuts.length) := Fin.ext hz
        have : model.cuts.get idx = 0 := by rw [heq, model.first_cut_zero]
        exact hu0 (hidx.symm.trans this)
      have hidxNotLast : idx.val ≠ model.cuts.length - 1 := by
        intro hz
        have heq : idx = (⟨model.cuts.length - 1, by omega⟩ :
          Fin model.cuts.length) := Fin.ext hz
        have : model.cuts.get idx = 1 := by rw [heq, model.last_cut_one]
        exact hu1 (hidx.symm.trans this)
      let j : Fin (model.cuts.length - 1) := ⟨idx.val, by omega⟩
      have hjzero : j.val ≠ 0 := by simpa [j] using hidxNotZero
      have hjEntry := model.ownerEntry_interior_cut_mem j hjzero
      have hcut : model.cuts.get ⟨j.val, by omega⟩ = u := by
        simpa [j] using hidx
      refine ⟨j, hjEntry, ?_⟩
      rw [hcut]
      exact hpoint

private theorem BoundaryCycle11.gap_turn_width_lt_cap
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (k : Fin (model.cuts.length - 1)) :
    model.cuts.get ⟨k.val + 1, by omega⟩ -
      model.cuts.get ⟨k.val, by omega⟩ < (boundaryTurnCap11 : ℝ) := by
  let a := model.cuts.get ⟨k.val, by omega⟩
  let b := model.cuts.get ⟨k.val + 1, by omega⟩
  have hab : a < b := by
    have h := model.cuts_sorted.getElem_lt_getElem_of_lt
      (i := k.val) (j := k.val + 1) (hi := by omega) (hj := by omega)
      (Nat.lt_succ_self k.val)
    simpa [a, b] using h
  have haBounds := model.cut_get_bounds k.val (by omega)
  have hbBounds := model.cut_get_bounds (k.val + 1) (by omega)
  change a ∈ Set.Icc (0 : ℝ) 1 at haBounds
  change b ∈ Set.Icc (0 : ℝ) 1 at hbBounds
  have hends := model.gap_endpoints k (by omega)
  have hcapPos : 0 < (boundaryTurnCap11 : ℝ) := by
    norm_num [boundaryTurnCap11]
  have hcapHalf : (boundaryTurnCap11 : ℝ) < 1 / 2 := by
    norm_num [boundaryTurnCap11]
  by_contra hnot
  have hcapLe : (boundaryTurnCap11 : ℝ) ≤ b - a := le_of_not_gt hnot
  by_cases hshort : b - a ≤ 1 / 2
  · have hdiam := boundary_cell_turn_diameter11 model.cover
      model.radius_below_candidate (model.gapOwner k) a b haBounds hbBounds
      hends.1 hends.2
    have habs : |a - b| = b - a := by
      rw [abs_of_nonpos (by linarith [hab])]
      ring
    have hmin : min |a - b| (1 - |a - b|) = b - a := by
      rw [habs]
      exact min_eq_left (by linarith [hshort])
    rw [hmin] at hdiam
    exact (not_lt_of_ge hcapLe) hdiam
  · have hlong : 1 / 2 < b - a := lt_of_not_ge hshort
    let d := ((boundaryTurnCap11 : ℝ) + 1 / 2) / 2
    have hdLo : (boundaryTurnCap11 : ℝ) < d := by
      dsimp [d]
      linarith [hcapHalf]
    have hdHalf : d < 1 / 2 := by
      dsimp [d]
      linarith [hcapHalf]
    have hdSpan : d < b - a := hdHalf.trans hlong
    let δ := (b - a - d) / 2
    let u := a + δ
    let v := b - δ
    have hδPos : 0 < δ := by dsimp [δ]; linarith
    have huLeft : a < u := by dsimp [u]; linarith
    have huv : u < v := by dsimp [u, v, δ]; linarith
    have hvRight : v < b := by dsimp [v]; linarith
    have huBounds : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨haBounds.1.trans huLeft.le,
        huv.le.trans (hvRight.le.trans hbBounds.2)⟩
    have hvBounds : v ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨haBounds.1.trans (huLeft.le.trans huv.le), hvRight.le.trans hbBounds.2⟩
    have hdiff : v - u = d := by dsimp [u, v, δ]; ring
    have hucell := model.gap_owner k (by omega) u
      (by simpa [a, b] using ⟨huLeft, huv.trans hvRight⟩)
    have hvcell := model.gap_owner k (by omega) v
      (by simpa [a, b] using ⟨huLeft.trans huv, hvRight⟩)
    have hdistance : |u - v| = d := by
      rw [abs_of_nonpos (by linarith [huv])]
      linarith
    have hmin : min |u - v| (1 - |u - v|) = d := by
      rw [hdistance]
      exact min_eq_left (by linarith [hdHalf])
    have hdiam := boundary_cell_turn_diameter11 model.cover
      model.radius_below_candidate (model.gapOwner k) u v huBounds hvBounds
      hucell hvcell
    rw [hmin] at hdiam
    linarith [hdLo]

private theorem BoundaryCycle11.ownerEntrySequence_adjacent_indices
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (i : Fin (model.ownerEntrySequence.length - 1)) :
    (model.ownerEntrySequence.get ⟨i.val + 1, by omega⟩).val =
      (model.ownerEntrySequence.get ⟨i.val, by omega⟩).val + 1 := by
  let a : Fin (model.cuts.length - 1) :=
    model.ownerEntrySequence.get ⟨i.val, by omega⟩
  let b : Fin (model.cuts.length - 1) :=
    model.ownerEntrySequence.get ⟨i.val + 1, by omega⟩
  have hab : a.val < b.val := by
    have hi : (⟨i.val, by omega⟩ : Fin model.ownerEntrySequence.length) <
        ⟨i.val + 1, by omega⟩ := Fin.lt_def.mpr (Nat.lt_succ_self i.val)
    exact Fin.lt_def.mp (by
      simpa [a, b] using model.ownerEntrySequence_sorted.strictMono_get hi)
  have hstep : b.val ≤ a.val + 1 := by
    by_contra h
    let j : Fin (model.cuts.length - 1) := ⟨a.val + 1, by omega⟩
    have hjEntry := model.ownerEntry_interior_cut_mem j (by dsimp [j]; omega)
    exact model.ownerEntrySequence_no_entry_between i j hjEntry
      (by dsimp [j]; simpa [a, b] using (show a.val < a.val + 1 ∧
        a.val + 1 < b.val by omega))
  simpa [a, b] using le_antisymm hstep (Nat.succ_le_of_lt hab)

theorem BoundaryCycle11.ownerEntrySequence_adjacent_turn_gap_lt_cap
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ)
    (i : Fin (model.ownerEntrySequence.length - 1)) :
    model.entryTurn ⟨i.val + 1, by omega⟩ -
      model.entryTurn ⟨i.val, by omega⟩ < (boundaryTurnCap11 : ℝ) := by
  let a : Fin (model.cuts.length - 1) :=
    model.ownerEntrySequence.get ⟨i.val, by omega⟩
  let b : Fin (model.cuts.length - 1) :=
    model.ownerEntrySequence.get ⟨i.val + 1, by omega⟩
  have hstep : b.val = a.val + 1 := by
    simpa [a, b] using model.ownerEntrySequence_adjacent_indices i
  have hgap := model.gap_turn_width_lt_cap a
  have hpoint : model.cuts.get ⟨b.val, by omega⟩ =
      model.cuts.get ⟨a.val + 1, by omega⟩ := by
    congr 1
    exact Fin.ext hstep
  change model.cuts.get ⟨b.val, by omega⟩ -
      model.cuts.get ⟨a.val, by omega⟩ < (boundaryTurnCap11 : ℝ)
  rw [hpoint]
  exact hgap

theorem BoundaryCycle11.ownerEntrySequence_last_index
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ) :
    (model.ownerEntrySequence.get ⟨model.ownerEntrySequence.length - 1,
      by have h := model.ownerEntrySequence_length_bounds; omega⟩).val =
      model.cuts.length - 2 := by
  let lastGap : Fin (model.cuts.length - 1) :=
    ⟨model.cuts.length - 2, by have h := model.cuts_lower; omega⟩
  have hlastMem : lastGap ∈ model.ownerEntryGaps :=
    model.ownerEntry_interior_cut_mem lastGap (by
      dsimp [lastGap]
      have h := model.cuts_lower
      omega)
  have hbounds := model.ownerEntrySequence_entry_bounds lastGap hlastMem
  let lastEntry := model.ownerEntrySequence.get
    ⟨model.ownerEntrySequence.length - 1,
      by have h := model.ownerEntrySequence_length_bounds; omega⟩
  have hupper : lastEntry.val ≤ model.cuts.length - 2 := by
    have hlt := lastEntry.isLt
    dsimp [lastEntry] at hlt
    omega
  have hlower : model.cuts.length - 2 ≤ lastEntry.val := by
    simpa [lastEntry, lastGap] using hbounds.2
  exact le_antisymm hupper hlower

private theorem BoundaryCycle11.ownerEntrySequence_first_zero_iff_seam_tie
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ) :
    (model.ownerEntrySequence.get ⟨0,
      by have h := model.ownerEntrySequence_length_bounds; omega⟩).val = 0 ↔
      boundaryPoint 0 ∈ boundaryTiePoints centers := by
  let firstIdx : Fin model.ownerEntrySequence.length :=
    ⟨0, by have h := model.ownerEntrySequence_length_bounds; omega⟩
  let firstEntry := model.ownerEntrySequence.get firstIdx
  let firstGap : Fin (model.cuts.length - 1) :=
    ⟨0, by have h := model.cuts_lower; omega⟩
  have hfirstMem : firstEntry ∈ model.ownerEntryGaps := by
    exact (model.ownerEntrySequence_mem firstEntry).mp (by
      simp [firstEntry])
  constructor
  · intro hzero
    have hfirstEq : firstEntry = firstGap := Fin.ext (by
      simpa [firstEntry, firstIdx, firstGap] using hzero)
    have htie := model.ownerEntry_is_boundary_tie firstEntry hfirstMem
    have hcut : model.cuts.get ⟨firstEntry.val, by omega⟩ = 0 := by
      have hidx : (⟨firstEntry.val, by omega⟩ : Fin model.cuts.length) =
          ⟨0, by omega⟩ := Fin.ext (by
            simpa [firstGap] using congrArg Fin.val hfirstEq)
      rw [hidx, model.first_cut_zero]
    rwa [hcut] at htie
  · intro htie
    have hzeroMem : firstGap ∈ model.ownerEntryGaps := by
      have hchange := model.wrap_tie_is_owner_change htie
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hprev : model.previousGap firstGap =
          (⟨model.cuts.length - 2,
            by have h := model.cuts_lower; omega⟩ :
            Fin (model.cuts.length - 1)) := by
        apply Fin.ext
        rw [model.previousGap_val_zero firstGap rfl]
      rw [hprev]
      exact hchange.symm
    have hbounds := model.ownerEntrySequence_entry_bounds firstGap hzeroMem
    simpa [firstEntry, firstIdx, firstGap] using hbounds.1

private theorem boundaryPoint_eq_lift_shift11 {u v c : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (-c) (1 + c)) (hc : c < 1)
    (heq : boundaryPoint v = boundaryPoint u) :
    v = u ∨ v = u + 1 ∨ v + 1 = u := by
  let α := 2 * Real.pi * v
  let β := 2 * Real.pi * u
  have hcomponents : Real.cos α = Real.cos β ∧ Real.sin α = Real.sin β := by
    change (Real.cos α, Real.sin α) = (Real.cos β, Real.sin β) at heq
    exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  have hcosdiff : Real.cos (α - β) = 1 := by
    rw [Real.cos_sub, hcomponents.1, hcomponents.2]
    nlinarith [Real.sin_sq_add_cos_sq β]
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (α - β)).mp hcosdiff
  have hperiod : (k : ℝ) = v - u := by
    dsimp [α, β] at hk
    have hnonzero : 2 * Real.pi ≠ 0 := by positivity
    calc
      (k : ℝ) = ((k : ℝ) * (2 * Real.pi)) / (2 * Real.pi) := by
        field_simp [hnonzero]
      _ = (2 * Real.pi * v - 2 * Real.pi * u) / (2 * Real.pi) := by
        rw [hk]
      _ = v - u := by field_simp [hnonzero]
  have hklo : (-2 : ℝ) < (k : ℝ) := by
    rw [hperiod]
    linarith [hv.1, hu.2, hc]
  have hkhi : (k : ℝ) < 2 := by
    rw [hperiod]
    linarith [hv.2, hu.1, hc]
  have hkint : (-2 : ℤ) < k ∧ k < 2 := by
    constructor
    · exact_mod_cast hklo
    · exact_mod_cast hkhi
  have hkCases : k = (-1 : ℤ) ∨ k = 0 ∨ k = 1 := by omega
  rcases hkCases with hk | hk | hk
  · right
    right
    have : v - u = -1 := by rw [← hperiod]; exact_mod_cast hk
    nlinarith [this]
  · left
    have : v - u = 0 := by rw [← hperiod]; exact_mod_cast hk
    nlinarith [this]
  · right
    left
    have : v - u = 1 := by rw [← hperiod]; exact_mod_cast hk
    nlinarith [this]

theorem BoundaryCycle11.ownerEntrySequence_wrap_turn_gap_lt_cap
    {centers : Fin 11 → Point} {ρ : ℝ}
    (model : BoundaryCycle11 centers ρ) :
    model.entryTurn ⟨0, by
      have h := model.ownerEntrySequence_length_bounds
      omega⟩ + 1 - model.entryTurn ⟨
        model.ownerEntrySequence.length - 1, by
          have h := model.ownerEntrySequence_length_bounds
          omega⟩ < (boundaryTurnCap11 : ℝ) := by
  have hlenSeq := model.ownerEntrySequence_length_bounds
  let firstIdx : Fin model.ownerEntrySequence.length := ⟨0, by omega⟩
  let lastIdx : Fin model.ownerEntrySequence.length :=
    ⟨model.ownerEntrySequence.length - 1, by omega⟩
  let first : Fin (model.cuts.length - 1) := model.ownerEntrySequence.get firstIdx
  let last : Fin (model.cuts.length - 1) := model.ownerEntrySequence.get lastIdx
  let firstTurn : ℝ := model.cuts.get ⟨first.val, by omega⟩
  let lastTurn : ℝ := model.cuts.get ⟨last.val, by omega⟩
  have hfirstZeroIff : first.val = 0 ↔
      boundaryPoint 0 ∈ boundaryTiePoints centers := by
    simpa [first, firstIdx] using model.ownerEntrySequence_first_zero_iff_seam_tie
  by_cases hseam : boundaryPoint 0 ∈ boundaryTiePoints centers
  · have hfirstZero := hfirstZeroIff.mpr hseam
    have hfirstTurn : firstTurn = 0 := by
      have hidx : (⟨first.val, by omega⟩ : Fin model.cuts.length) =
          ⟨0, by omega⟩ := Fin.ext hfirstZero
      simpa [firstTurn] using
        (congrArg model.cuts.get hidx).trans model.first_cut_zero
    have hlastVal : last.val = model.cuts.length - 2 := by
      simpa [last, lastIdx] using model.ownerEntrySequence_last_index
    have hlastTurnEq : lastTurn =
        model.cuts.get ⟨model.cuts.length - 2, by omega⟩ := by
      have hidx : (⟨last.val, by omega⟩ : Fin model.cuts.length) =
          ⟨model.cuts.length - 2, by omega⟩ := Fin.ext hlastVal
      simpa [lastTurn] using congrArg model.cuts.get hidx
    let lastGap : Fin (model.cuts.length - 1) :=
      ⟨model.cuts.length - 2, by omega⟩
    have hgap := model.gap_turn_width_lt_cap lastGap
    have hstart : model.cuts.get ⟨lastGap.val, by omega⟩ = lastTurn := by
      have hidx : (⟨lastGap.val, by omega⟩ : Fin model.cuts.length) =
          ⟨last.val, by omega⟩ := Fin.ext (by simpa [lastGap] using hlastVal.symm)
      simpa [lastTurn] using congrArg model.cuts.get hidx
    have hnext : model.cuts.get ⟨lastGap.val + 1, by omega⟩ = 1 := by
      have hidx : (⟨lastGap.val + 1, by omega⟩ : Fin model.cuts.length) =
          ⟨model.cuts.length - 1, by omega⟩ := Fin.ext (by
            dsimp [lastGap]
            omega)
      rw [hidx, model.last_cut_one]
    rw [hstart, hnext] at hgap
    change firstTurn + 1 - lastTurn < (boundaryTurnCap11 : ℝ)
    rw [hfirstTurn]
    simpa using hgap
  · have hfirstNe : first.val ≠ 0 := by
      intro hz
      exact hseam (hfirstZeroIff.mp hz)
    let gapOne : Fin (model.cuts.length - 1) := ⟨1, by omega⟩
    have hgapOne : gapOne ∈ model.ownerEntryGaps :=
      model.ownerEntry_interior_cut_mem gapOne (by simp [gapOne])
    have hfirstLe : first.val ≤ 1 := by
      have h := (model.ownerEntrySequence_entry_bounds gapOne hgapOne).1
      simpa [first, firstIdx, gapOne] using h
    have hfirstVal : first.val = 1 := by omega
    have hlastVal : last.val = model.cuts.length - 2 := by
      simpa [last, lastIdx] using model.ownerEntrySequence_last_index
    have hfirstEq : first = gapOne := by
      apply Fin.ext
      simpa [gapOne] using hfirstVal
    let hlastGap : Fin (model.cuts.length - 1) :=
      ⟨model.cuts.length - 2, by omega⟩
    have hlastEq : last = hlastGap := by
      apply Fin.ext
      simpa [hlastGap] using hlastVal
    have hprevFirst : model.previousGap first =
        (⟨0, by omega⟩ : Fin (model.cuts.length - 1)) := by
      apply Fin.ext
      rw [model.previousGap_val_pos first hfirstNe]
      simp [hfirstVal]
    have howner : model.gapOwner hlastGap =
        model.gapOwner (⟨0, by omega⟩ : Fin (model.cuts.length - 1)) := by
      rcases model.wrap_transition with hsame | htie
      · have hsame' : model.gapOwner hlastGap =
            model.gapOwner (⟨0, by omega⟩ : Fin (model.cuts.length - 1)) := by
          simpa [hlastGap] using hsame.symm
        exact hsame'
      · exact (hseam htie).elim
    have hfirstTurnEq : firstTurn = model.cuts.get ⟨1, by omega⟩ := by
      have hidx : (⟨first.val, by omega⟩ : Fin model.cuts.length) =
          ⟨1, by omega⟩ := Fin.ext hfirstVal
      simpa [firstTurn] using congrArg model.cuts.get hidx
    have hlastTurnEq : lastTurn =
        model.cuts.get ⟨model.cuts.length - 2, by omega⟩ := by
      have hidx : (⟨last.val, by omega⟩ : Fin model.cuts.length) =
          ⟨model.cuts.length - 2, by omega⟩ := Fin.ext hlastVal
      simpa [lastTurn] using congrArg model.cuts.get hidx
    have hfirstBounds : firstTurn ∈ Set.Icc (0 : ℝ) 1 := by
      rw [hfirstTurnEq]
      exact model.cut_get_bounds 1 (by omega)
    have hlastBounds : lastTurn ∈ Set.Icc (0 : ℝ) 1 := by
      rw [hlastTurnEq]
      exact model.cut_get_bounds (model.cuts.length - 2) (by omega)
    have hfirstPos : 0 < firstTurn := by
      have h := model.cuts_sorted.getElem_lt_getElem_of_lt
        (i := 0) (j := 1) (hi := by omega) (hj := by omega) (by omega)
      have h' : model.cuts.get ⟨0, by omega⟩ <
          model.cuts.get ⟨1, by omega⟩ := by simpa using h
      rw [model.first_cut_zero] at h'
      rw [hfirstTurnEq]
      exact h'
    have hlastLtOne : lastTurn < 1 := by
      have h := model.cuts_sorted.getElem_lt_getElem_of_lt
        (i := model.cuts.length - 2) (j := model.cuts.length - 1)
        (hi := by omega) (hj := by omega) (by omega)
      have h' : model.cuts.get ⟨model.cuts.length - 2, by omega⟩ <
          model.cuts.get ⟨model.cuts.length - 1, by omega⟩ := by simpa using h
      rw [model.last_cut_one] at h'
      rw [hlastTurnEq]
      exact h'
    have hfirstSmall : firstTurn < (boundaryTurnCap11 : ℝ) := by
      let firstGap : Fin (model.cuts.length - 1) := ⟨0, by omega⟩
      have hgap := model.gap_turn_width_lt_cap firstGap
      have hstart : model.cuts.get ⟨firstGap.val, by omega⟩ = 0 := by
        have hidx : (⟨firstGap.val, by omega⟩ : Fin model.cuts.length) =
            ⟨0, by omega⟩ := Fin.ext (by simp [firstGap])
        rw [hidx, model.first_cut_zero]
      have hnext : model.cuts.get ⟨firstGap.val + 1, by omega⟩ = firstTurn := by
        have hidx : (⟨firstGap.val + 1, by omega⟩ : Fin model.cuts.length) =
            ⟨1, by omega⟩ := Fin.ext (by simp [firstGap])
        rw [hidx]
        exact hfirstTurnEq.symm
      rw [hstart, hnext] at hgap
      linarith
    have hlastSmall : 1 - lastTurn < (boundaryTurnCap11 : ℝ) := by
      have hgap := model.gap_turn_width_lt_cap hlastGap
      have hstart : model.cuts.get ⟨hlastGap.val, by omega⟩ = lastTurn := by
        have hidx : (⟨hlastGap.val, by omega⟩ : Fin model.cuts.length) =
            ⟨last.val, by omega⟩ := Fin.ext (by simpa [hlastGap] using hlastVal.symm)
        simpa [lastTurn] using congrArg model.cuts.get hidx
      have hnext : model.cuts.get ⟨hlastGap.val + 1, by omega⟩ = 1 := by
        have hidx : (⟨hlastGap.val + 1, by omega⟩ : Fin model.cuts.length) =
            ⟨model.cuts.length - 1, by omega⟩ := Fin.ext (by
              dsimp [hlastGap]
              omega)
        rw [hidx, model.last_cut_one]
      rw [hstart, hnext] at hgap
      linarith
    have hcellZero : VoronoiCell centers (model.gapOwner hlastGap)
        (boundaryPoint 0) := by
      let firstGap : Fin (model.cuts.length - 1) := ⟨0, by omega⟩
      have h := (model.gap_endpoints firstGap (by omega)).1
      have hcut : model.cuts.get ⟨firstGap.val, by omega⟩ = 0 := by
        have hidx : (⟨firstGap.val, by omega⟩ : Fin model.cuts.length) =
            ⟨0, by omega⟩ := Fin.ext (by simp [firstGap])
        rw [hidx, model.first_cut_zero]
      rw [← howner, hcut] at h
      exact h
    have hcellFirst : VoronoiCell centers (model.gapOwner hlastGap)
        (boundaryPoint firstTurn) := by
      let firstGap : Fin (model.cuts.length - 1) := ⟨0, by omega⟩
      have h := (model.gap_endpoints firstGap (by omega)).2
      have hidx : (⟨firstGap.val + 1, by omega⟩ : Fin model.cuts.length) =
          ⟨1, by omega⟩ := Fin.ext (by simp [firstGap])
      rw [← howner, hidx, ← hfirstTurnEq] at h
      exact h
    have hcellLast : VoronoiCell centers (model.gapOwner hlastGap)
        (boundaryPoint lastTurn) := by
      have h := (model.gap_endpoints hlastGap (by omega)).1
      have hidx : (⟨hlastGap.val, by omega⟩ : Fin model.cuts.length) =
          ⟨model.cuts.length - 2, by omega⟩ := Fin.ext (by
            dsimp [hlastGap])
      rw [hidx, ← hlastTurnEq] at h
      exact h
    have hboundary : model.gapOwner hlastGap ∈ unitBoundaryCells centers := by
      simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨boundaryPoint 0, boundaryPoint_sqNorm 0, hcellZero⟩
    let owner : BoundaryOwner11 centers := ⟨model.gapOwner hlastGap, hboundary⟩
    let arc := boundaryArcWitness11 model.cover model.radius_below_candidate
      model.general_position model.wall_radius model.no_return owner
    have hcap := (boundaryTurnCap11 : ℝ)
    have hArcBandLo : -(boundaryTurnCap11 : ℝ) ≤ arc.lo := by
      have hm := boundaryArcWitness11_anchor_mem arc
      have hband : arc.lo ∈ Set.Icc
          (arc.anchor - (boundaryTurnCap11 : ℝ))
          (arc.anchor + (boundaryTurnCap11 : ℝ)) := by
        have hv : arc.lo ∈ boundaryCellLiftedTurns11 centers owner.val arc.anchor := by
          rw [arc.interval_eq]
          exact ⟨le_rfl, arc.lo_lt_hi.le⟩
        exact hv.1
      linarith [hband.1, arc.anchor_range.1]
    have hArcBandHi : arc.hi ≤ 1 + (boundaryTurnCap11 : ℝ) := by
      have hband : arc.hi ∈ Set.Icc
          (arc.anchor - (boundaryTurnCap11 : ℝ))
          (arc.anchor + (boundaryTurnCap11 : ℝ)) := by
        have hv : arc.hi ∈ boundaryCellLiftedTurns11 centers owner.val arc.anchor := by
          rw [arc.interval_eq]
          exact ⟨arc.lo_lt_hi.le, le_rfl⟩
        exact hv.1
      linarith [hband.2, arc.anchor_range.2]
    obtain ⟨v0, hv0, hv0eq⟩ := arc.contact_representative 0 ⟨by norm_num, by norm_num⟩ hcellZero
    obtain ⟨vF, hvF, hvFeq⟩ := arc.contact_representative firstTurn hfirstBounds hcellFirst
    obtain ⟨vL, hvL, hvLeq⟩ := arc.contact_representative lastTurn hlastBounds hcellLast
    have hv0Bounds : v0 ∈ Set.Icc (-(boundaryTurnCap11 : ℝ))
        (1 + (boundaryTurnCap11 : ℝ)) := by
      exact ⟨hArcBandLo.trans hv0.1, hv0.2.trans hArcBandHi⟩
    have hvFBounds : vF ∈ Set.Icc (-(boundaryTurnCap11 : ℝ))
        (1 + (boundaryTurnCap11 : ℝ)) := by
      exact ⟨hArcBandLo.trans hvF.1, hvF.2.trans hArcBandHi⟩
    have hvLBounds : vL ∈ Set.Icc (-(boundaryTurnCap11 : ℝ))
        (1 + (boundaryTurnCap11 : ℝ)) := by
      exact ⟨hArcBandLo.trans hvL.1, hvL.2.trans hArcBandHi⟩
    have hcloseL : -(boundaryTurnCap11 : ℝ) < vL - v0 ∧
        vL - v0 < (boundaryTurnCap11 : ℝ) := by
      constructor <;> rcases hvL with ⟨hLlo, hLhi⟩ <;>
        rcases hv0 with ⟨h0lo, h0hi⟩ <;>
        linarith [arc.span_lt]
    have hcloseF : -(boundaryTurnCap11 : ℝ) < vF - v0 ∧
        vF - v0 < (boundaryTurnCap11 : ℝ) := by
      constructor <;> rcases hvF with ⟨hFlo, hFhi⟩ <;>
        rcases hv0 with ⟨h0lo, h0hi⟩ <;>
        linarith [arc.span_lt]
    have h0shift := boundaryPoint_eq_lift_shift11
      (u := 0) (v := v0) (c := (boundaryTurnCap11 : ℝ))
      ⟨by norm_num, by norm_num⟩ hv0Bounds
      (by norm_num [boundaryTurnCap11])
      (by simpa [boundaryPoint11_eq_sharedBoundaryPoint] using hv0eq)
    have hzeroCases : v0 = 0 ∨ v0 = 1 ∨ v0 = -1 := by
      rcases h0shift with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by simpa using h))
      · right
        right
        linarith
    have hlastGtCap : (boundaryTurnCap11 : ℝ) < lastTurn := by
      have hcapHalf : (boundaryTurnCap11 : ℝ) < 1 / 2 := by
        norm_num [boundaryTurnCap11]
      linarith [hlastSmall, hcapHalf]
    have hzeroOrOne : v0 = 0 ∨ v0 = 1 := by
      rcases hzeroCases with h0 | h1 | hm
      · exact Or.inl h0
      · exact Or.inr h1
      · have hupper := hcloseL.2
        rw [hm] at hupper
        have hLshift := boundaryPoint_eq_lift_shift11
          (u := lastTurn) (v := vL) (c := (boundaryTurnCap11 : ℝ))
          hlastBounds hvLBounds (by norm_num [boundaryTurnCap11])
          (by simpa [boundaryPoint11_eq_sharedBoundaryPoint] using hvLeq)
        rcases hLshift with h | h | h
        · linarith [hlastGtCap]
        · linarith [hlastGtCap]
        · linarith [h, hlastGtCap]
    have hLshift := boundaryPoint_eq_lift_shift11
      (u := lastTurn) (v := vL) (c := (boundaryTurnCap11 : ℝ))
      hlastBounds hvLBounds (by norm_num [boundaryTurnCap11])
      (by simpa [boundaryPoint11_eq_sharedBoundaryPoint] using hvLeq)
    have hFshift := boundaryPoint_eq_lift_shift11
      (u := firstTurn) (v := vF) (c := (boundaryTurnCap11 : ℝ))
      hfirstBounds hvFBounds (by norm_num [boundaryTurnCap11])
      (by simpa [boundaryPoint11_eq_sharedBoundaryPoint] using hvFeq)
    have hL : vL = lastTurn + v0 - 1 := by
      rcases hzeroOrOne with h0 | h1
      · rw [h0]
        rcases hLshift with h | h | h
        · have hbad : (boundaryTurnCap11 : ℝ) < vL := by
            rw [h]
            linarith [hlastGtCap]
          linarith [hcloseL.2]
        · have hbad : (boundaryTurnCap11 : ℝ) < vL := by
            rw [h]
            linarith [hlastGtCap]
          linarith [hcloseL.2]
        · linarith
      · rw [h1]
        rcases hLshift with h | h | h
        · linarith
        · have hbad : (boundaryTurnCap11 : ℝ) < vL - 1 := by
            rw [h]
            linarith [hlastGtCap]
          linarith [hcloseL.2]
        · have hlower := hcloseL.1
          linarith [h, hlastLtOne]
    have hF : vF = firstTurn + v0 := by
      have hcapHalf : (boundaryTurnCap11 : ℝ) < 1 / 2 := by
        norm_num [boundaryTurnCap11]
      rcases hzeroOrOne with h0 | h1
      · rw [h0]
        rcases hFshift with h | h | h
        · linarith
        · have hbad : (boundaryTurnCap11 : ℝ) < vF := by
            rw [h]
            linarith [hfirstPos]
          linarith [hcloseF.2]
        · have hlower := hcloseF.1
          linarith [h, hfirstSmall, hcapHalf]
      · rw [h1]
        rcases hFshift with h | h | h
        · have hlower := hcloseF.1
          linarith [h, hfirstSmall, hcapHalf]
        · linarith
        · have hlower := hcloseF.1
          linarith [h, hfirstSmall, hcapHalf]
    have hgap : vF - vL = firstTurn + 1 - lastTurn := by
      rw [hF, hL]
      ring
    have hwidth : vF - vL ≤ arc.hi - arc.lo := by
      rcases hvF with ⟨_, hFhi⟩
      rcases hvL with ⟨hLlo, _⟩
      linarith
    change firstTurn + 1 - lastTurn < (boundaryTurnCap11 : ℝ)
    rw [← hgap]
    exact lt_of_le_of_lt hwidth arc.span_lt

end
end DiskCovering.N11.ProofTasks
