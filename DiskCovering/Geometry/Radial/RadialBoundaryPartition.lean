module

public import DiskCovering.Geometry.Radial.RadialBoundaryVertices
public import DiskCovering.Geometry.UnitDiskVoronoi.OwnerIntervals

@[expose] public section

/-!
finite circle partition extracted from an actual cover.

Sort the cut parameters and assign the owner of each open gap. Every cell
that meets the boundary has a positive arc and therefore occurs among these
constant-owner gaps. This constructs the partition for any finite cover
satisfying the stated geometric hypotheses.
-/

namespace DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryPartition
open DiskCovering.Geometry.UnitDiskVoronoi (boundaryCellContactTurns boundaryCellParamSet boundaryPoint boundaryPoint_period_one boundaryPoint_short_arc_cap boundaryPoint_sqNorm boundaryTiePoints boundaryTiePoints_of_two_cells boundaryTieTurns boundaryTieTurns_sorted_cuts boundary_cell_unique_off_ties boundary_gap_owner_touches_endpoints boundary_sorted_cut_gap_owner boundary_sorted_cut_gap_owner_unique boundary_turn_is_cut_or_constant_owner_gap exists_canonical_open_turn_subinterval same_owner_gaps_form_cyclic_interval sorted_cut_pair_is_consecutive)
open DiskCovering.Geometry.Circle (CircularCap)
open DiskCovering.Geometry.Basic (length sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryArc
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryRegularity
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices

noncomputable section

abbrev BoundaryOwner {n : ℕ} (centers : Fin n → Point) :=
  {i : Fin n // i ∈ unitBoundaryCells centers}

private structure BoundaryArcWitness {n : ℕ} (centers : Fin n → Point) (η : ℝ)
    (i : Fin n) where
  anchor : ℝ
  lo : ℝ
  hi : ℝ
  anchor_range : anchor ∈ Set.Icc (0 : ℝ) 1
  anchor_cell : VoronoiCell centers i (boundaryPoint anchor)
  lo_lt_hi : lo < hi
  span_lt : hi-lo < η
  interval_eq : liftedCellTurns centers i anchor η = Set.Icc lo hi

private theorem boundaryArcWitness_exists
    {n : ℕ} {centers : Fin n → Point} {R η : ℝ}
    (h : NormalizedCover centers R) (hηpos : 0 < η) (hηQuarter : η < 1/4)
    (hsin : R < Real.sin (Real.pi * η))
    (i : Fin n) (hi : i ∈ unitBoundaryCells centers) :
    Nonempty (BoundaryArcWitness centers η i) := by
  obtain ⟨anchor, lo, upper, ha, hc, hlt, hspan, heq, _⟩ :=
    single_positive_boundary_arc h hηpos hηQuarter hsin i hi
  exact ⟨⟨anchor, lo, upper, ha, hc, hlt, hspan, heq⟩⟩

private theorem boundaryOwner_owns_sorted_gap
    {n : ℕ} [NeZero n] {centers : Fin n → Point} {η : ℝ}
    (hηQuarter : η < 1/4)
    (cuts : List ℝ) (hsorted : cuts.SortedLT)
    (hcuts : ∀ u, u ∈ cuts ↔
      u = 0 ∨ u = 1 ∨ u ∈ DiskCovering.Geometry.UnitDiskVoronoi.boundaryTieTurns centers)
    {i : Fin n} (arc : BoundaryArcWitness centers η i) :
    ∃ k, ∃ hk : k + 1 < cuts.length,
      ∀ u, u ∈ Set.Ioo (cuts.get ⟨k, by omega⟩)
          (cuts.get ⟨k + 1, hk⟩) →
        VoronoiCell centers i (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint u) := by
  classical
  have hcap1 : η < 1 := by linarith
  have hloBand : -η ≤ arc.lo := by
    have hmem : arc.lo ∈ Set.Icc
        (arc.anchor - η)
        (arc.anchor + η) := by
      have : arc.lo ∈ liftedCellTurns centers i arc.anchor η := by
        rw [arc.interval_eq]
        exact ⟨le_rfl, arc.lo_lt_hi.le⟩
      exact this.1
    linarith [hmem.1, arc.anchor_range.1]
  have hhiBand : arc.hi ≤ 1 + η := by
    have hmem : arc.hi ∈ Set.Icc
        (arc.anchor - η)
        (arc.anchor + η) := by
      have : arc.hi ∈ liftedCellTurns centers i arc.anchor η := by
        rw [arc.interval_eq]
        exact ⟨arc.lo_lt_hi.le, le_rfl⟩
      exact this.1
    linarith [hmem.2, arc.anchor_range.2]
  obtain ⟨a, b, ha0, hab, hb1, hsubArc⟩ :=
    exists_canonical_open_turn_subinterval arc.lo_lt_hi arc.span_lt
      hcap1 hloBand hhiBand
  have hsubContact : Set.Ioo a b ⊆
      DiskCovering.Geometry.UnitDiskVoronoi.boundaryCellContactTurns centers i := by
    intro u hu
    have huBounds : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨ha0.trans hu.1.le, hu.2.le.trans hb1⟩
    obtain ⟨v, hv, hshift⟩ := hsubArc u hu
    have hvLift : v ∈ liftedCellTurns centers i arc.anchor η := by
      rw [arc.interval_eq]
      exact hv
    have hvCell : VoronoiCell centers i (boundaryPoint v) := by
      simpa [liftedCellTurns, boundaryCellParamSet] using hvLift.2
    have huCell : VoronoiCell centers i (boundaryPoint u) := by
      rcases hshift with rfl | hplus | hplus
      · exact hvCell
      · rw [hplus, boundaryPoint_period_one] at hvCell
        exact hvCell
      · have hp := boundaryPoint_period_one v
        rw [hplus] at hp
        rw [hp]
        exact hvCell
    change u ∈ Set.Icc (0 : ℝ) 1 ∩
      DiskCovering.Geometry.UnitDiskVoronoi.boundaryCellParamSet centers i
    refine ⟨huBounds, ?_⟩
    change VoronoiCell centers i (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint u)
    exact huCell
  have hInfinite :
      (DiskCovering.Geometry.UnitDiskVoronoi.boundaryCellContactTurns centers i).Infinite :=
    Set.Infinite.mono hsubContact (Set.Ioo_infinite hab)
  obtain ⟨u, huContact, huNotCutSet⟩ :=
    hInfinite.exists_notMem_finite cuts.toFinset.finite_toSet
  have huNotCut : u ∉ cuts := by
    intro hu
    apply huNotCutSet
    simpa using hu
  have huParts : u ∈ Set.Icc (0 : ℝ) 1 ∧
      u ∈ DiskCovering.Geometry.UnitDiskVoronoi.boundaryCellParamSet centers i := by
    simpa [DiskCovering.Geometry.UnitDiskVoronoi.boundaryCellContactTurns] using huContact
  have huCell : VoronoiCell centers i
      (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint u) := by
    simpa [DiskCovering.Geometry.UnitDiskVoronoi.boundaryCellParamSet] using huParts.2
  rcases DiskCovering.Geometry.UnitDiskVoronoi.boundary_turn_is_cut_or_constant_owner_gap
      centers cuts hcuts huParts.1 with hcut |
        ⟨a', b', j, ha', hb', _hnotcut, hau, hub, hgap', howner⟩
  · exact False.elim (huNotCut hcut)
  · have hnotTie : DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint u ∉
        DiskCovering.Geometry.UnitDiskVoronoi.boundaryTiePoints centers := by
      intro htie
      apply huNotCut
      exact (hcuts u).2 (Or.inr (Or.inr ⟨huParts.1, htie⟩))
    obtain ⟨owner, _howner, hunique⟩ :=
      DiskCovering.Geometry.UnitDiskVoronoi.boundary_cell_unique_off_ties centers
        (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint_sqNorm u) hnotTie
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

structure BoundaryPartition {n : ℕ} (centers : Fin n → Point) where
  cuts : List ℝ
  cuts_sorted : cuts.SortedLT
  cuts_exact : ∀ u, u ∈ cuts ↔
    u = 0 ∨ u = 1 ∨ u ∈ DiskCovering.Geometry.UnitDiskVoronoi.boundaryTieTurns centers
  cuts_lower : 2 ≤ cuts.length
  first_cut_zero : cuts.get ⟨0, by omega⟩ = 0
  last_cut_one : cuts.get ⟨cuts.length - 1, by omega⟩ = 1
  gapOwner : Fin (cuts.length - 1) → Fin n
  gap_owner : ∀ (k : Fin (cuts.length - 1))
      (hk : k.val + 1 < cuts.length) u,
    u ∈ Set.Ioo (cuts.get ⟨k.val, by omega⟩)
      (cuts.get ⟨k.val + 1, by omega⟩) →
      VoronoiCell centers (gapOwner k) (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint u)
  gap_owner_unique : ∀ (k : Fin (cuts.length - 1))
      (hk : k.val + 1 < cuts.length) {i j : Fin n},
    (∀ u, u ∈ Set.Ioo (cuts.get ⟨k.val, by omega⟩)
        (cuts.get ⟨k.val + 1, by omega⟩) →
      VoronoiCell centers i (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint u)) →
    (∀ u, u ∈ Set.Ioo (cuts.get ⟨k.val, by omega⟩)
        (cuts.get ⟨k.val + 1, by omega⟩) →
      VoronoiCell centers j (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint u)) → i = j
  gap_endpoints : ∀ (k : Fin (cuts.length - 1))
      (hk : k.val + 1 < cuts.length),
    VoronoiCell centers (gapOwner k)
      (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint (cuts.get ⟨k.val, by omega⟩)) ∧
    VoronoiCell centers (gapOwner k)
      (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint (cuts.get ⟨k.val + 1, by omega⟩))
  adjacent_transition : ∀ k (hk : k + 2 < cuts.length),
    gapOwner ⟨k, by omega⟩ = gapOwner ⟨k + 1, by omega⟩ ∨
      DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint (cuts.get ⟨k + 1, by omega⟩) ∈
        DiskCovering.Geometry.UnitDiskVoronoi.boundaryTiePoints centers
  wrap_transition :
    gapOwner ⟨0, by omega⟩ = gapOwner ⟨cuts.length - 2, by omega⟩ ∨
      DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint 0 ∈
        DiskCovering.Geometry.UnitDiskVoronoi.boundaryTiePoints centers
  boundarySector : BoundaryOwner centers → Fin (cuts.length - 1)
  boundarySector_injective : Function.Injective boundarySector
  boundarySector_owner : ∀ i, gapOwner (boundarySector i) = i.val

/-- The partition is derived from the actual finite cover and GP geometry.
Every exterior cell is represented by at least one gap.  Equal first/last
owners are retained until the cyclic seam is merged explicitly. -/
theorem boundaryPartition_exists_of_sin_bound
    {n : ℕ} {centers : Fin n → Point} {R η : ℝ}
    (h : NormalizedCover centers R) (hηpos : 0 < η) (hηQuarter : η < 1/4)
    (hsin : R < Real.sin (Real.pi * η)) :
    Nonempty (BoundaryPartition centers) := by
  have hn : n ≠ 0 := by
    intro hz
    subst n
    obtain ⟨i, _⟩ := h.covering.2 (0, 0) (by norm_num [inUnitDisk, sqDist])
    exact Fin.elim0 i
  let : NeZero n := ⟨hn⟩
  classical
  let arc : ∀ i : BoundaryOwner centers,
      BoundaryArcWitness centers η i.val := fun i =>
    Classical.choice (boundaryArcWitness_exists h hηpos hηQuarter hsin i.val i.prop)
  obtain ⟨cuts, hsorted, hcuts, _hcutUpper⟩ :=
    DiskCovering.Geometry.UnitDiskVoronoi.boundaryTieTurns_sorted_cuts centers h.distinct
  have hfindSector (i : BoundaryOwner centers) :
      ∃ k, ∃ hk : k + 1 < cuts.length,
        ∀ u, u ∈ Set.Ioo (cuts.get ⟨k, by omega⟩)
            (cuts.get ⟨k + 1, hk⟩) →
          VoronoiCell centers i.val (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint u) :=
    boundaryOwner_owns_sorted_gap hηQuarter cuts hsorted hcuts (arc i)
  let sector : BoundaryOwner centers → Fin (cuts.length - 1) := fun i =>
    ⟨Classical.choose (hfindSector i), by
      obtain ⟨hk, _⟩ := Classical.choose_spec (hfindSector i)
      omega⟩
  have hsectorNext : ∀ i : BoundaryOwner centers,
      (sector i).val + 1 < cuts.length := by
    intro i
    obtain ⟨hk, _⟩ := Classical.choose_spec (hfindSector i)
    simpa [sector] using hk
  have hsectorOwner : ∀ (i : BoundaryOwner centers) u,
      u ∈ Set.Ioo (cuts.get ⟨(sector i).val, by omega⟩)
          (cuts.get ⟨(sector i).val + 1, hsectorNext i⟩) →
        VoronoiCell centers i.val (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint u) := by
    intro i u hu
    obtain ⟨_hk, hown⟩ := Classical.choose_spec (hfindSector i)
    exact hown u (by simpa [sector] using hu)
  have hsectorInj : Function.Injective sector := by
    intro i j hij
    apply Subtype.ext
    have hjOwner : ∀ u, u ∈ Set.Ioo
        (cuts.get ⟨(sector i).val, by omega⟩)
        (cuts.get ⟨(sector i).val + 1, hsectorNext i⟩) →
        VoronoiCell centers j.val (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint u) := by
      intro u hu
      apply hsectorOwner j u
      simpa [hij] using hu
    exact DiskCovering.Geometry.UnitDiskVoronoi.boundary_sorted_cut_gap_owner_unique
      centers cuts hsorted hcuts (sector i).val (hsectorNext i)
        (hsectorOwner i) hjOwner
  have hcardBound : (unitBoundaryCells centers).card ≤ cuts.length - 1 := by
    have hc := Fintype.card_le_of_injective sector hsectorInj
    simpa [BoundaryOwner] using hc
  have hcutLower : 2 ≤ cuts.length := by
    have hz : (0 : ℝ) ∈ cuts := (hcuts 0).2 (Or.inl rfl)
    have ho : (1 : ℝ) ∈ cuts := (hcuts 1).2 (Or.inr (Or.inl rfl))
    obtain ⟨iz, hiz⟩ := (List.exists_mem_iff_get
      (p := fun x : ℝ => x = 0)).mp ⟨0, hz, rfl⟩
    obtain ⟨io, hio⟩ := (List.exists_mem_iff_get
      (p := fun x : ℝ => x = 1)).mp ⟨1, ho, rfl⟩
    have hne : iz.val ≠ io.val := by
      intro heq
      have hidx : iz = io := Fin.ext heq
      rw [hidx] at hiz
      linarith
    have hzlt := iz.isLt
    have holt := io.isLt
    omega
  have hgapOwner : ∀ k (hk : k + 1 < cuts.length),
      ∃ i, ∀ u, u ∈ Set.Ioo (cuts.get ⟨k, by omega⟩)
          (cuts.get ⟨k + 1, hk⟩) →
        VoronoiCell centers i (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint u) := by
    intro k hk
    exact DiskCovering.Geometry.UnitDiskVoronoi.boundary_sorted_cut_gap_owner
      centers cuts hsorted hcuts k hk
  let owner : Fin (cuts.length - 1) → Fin n := fun k =>
    Classical.choose (hgapOwner k.val (by omega))
  have howner : ∀ (k : Fin (cuts.length - 1))
      (hk : k.val + 1 < cuts.length) u,
      u ∈ Set.Ioo (cuts.get ⟨k.val, by omega⟩)
        (cuts.get ⟨k.val + 1, by omega⟩) →
        VoronoiCell centers (owner k)
          (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint u) := by
    intro k hk u hu
    have hs := Classical.choose_spec (hgapOwner k.val hk)
    simpa [owner] using hs u (by simpa using hu)
  have hownerUnique : ∀ (k : Fin (cuts.length - 1))
      (hk : k.val + 1 < cuts.length) {i j : Fin n},
      (∀ u, u ∈ Set.Ioo (cuts.get ⟨k.val, by omega⟩)
        (cuts.get ⟨k.val + 1, by omega⟩) →
        VoronoiCell centers i (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint u)) →
      (∀ u, u ∈ Set.Ioo (cuts.get ⟨k.val, by omega⟩)
        (cuts.get ⟨k.val + 1, by omega⟩) →
        VoronoiCell centers j (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint u)) → i = j := by
    intro k hk i j hi hj
    exact DiskCovering.Geometry.UnitDiskVoronoi.boundary_sorted_cut_gap_owner_unique
      centers cuts hsorted hcuts k.val hk (by simpa using hi) (by simpa using hj)
  have hownerEnds : ∀ (k : Fin (cuts.length - 1))
      (hk : k.val + 1 < cuts.length),
      VoronoiCell centers (owner k)
          (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint
            (cuts.get ⟨k.val, by omega⟩)) ∧
        VoronoiCell centers (owner k)
          (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint
            (cuts.get ⟨k.val + 1, by omega⟩)) := by
    intro k hk
    have hab : cuts.get ⟨k.val, by omega⟩ <
        cuts.get ⟨k.val + 1, by omega⟩ := by
      let ka : Fin cuts.length := ⟨k.val, by omega⟩
      let kb : Fin cuts.length := ⟨k.val + 1, hk⟩
      have hkab : ka < kb := Fin.lt_def.mpr (Nat.lt_succ_self k.val)
      simpa [ka, kb] using hsorted.strictMono_get hkab
    exact DiskCovering.Geometry.UnitDiskVoronoi.boundary_gap_owner_touches_endpoints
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
        DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint
          (cuts.get ⟨k + 1, by omega⟩) ∈
          DiskCovering.Geometry.UnitDiskVoronoi.boundaryTiePoints centers := by
    intro k hk
    have hleft := hownerEnds
      (⟨k, by omega⟩ : Fin (cuts.length - 1)) (by omega)
    have hright := hownerEnds
      (⟨k + 1, by omega⟩ : Fin (cuts.length - 1)) (by omega)
    by_cases heq : owner ⟨k, by omega⟩ = owner ⟨k + 1, by omega⟩
    · exact Or.inl heq
    · exact Or.inr (DiskCovering.Geometry.UnitDiskVoronoi.boundaryTiePoints_of_two_cells
        centers heq (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint_sqNorm _)
          hleft.2 hright.1)
  have hwrap : owner ⟨0, by omega⟩ =
        owner ⟨cuts.length - 2, by omega⟩ ∨
      DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint 0 ∈
        DiskCovering.Geometry.UnitDiskVoronoi.boundaryTiePoints centers := by
    have hfirst := hownerEnds
      (⟨0, by omega⟩ : Fin (cuts.length - 1)) (by omega)
    have hlast := hownerEnds
      (⟨cuts.length - 2, by omega⟩ : Fin (cuts.length - 1)) (by omega)
    by_cases heq : owner ⟨0, by omega⟩ = owner ⟨cuts.length - 2, by omega⟩
    · exact Or.inl heq
    · have hlastAtZero : VoronoiCell centers
          (owner ⟨cuts.length - 2, by omega⟩)
            (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint 0) := by
        have h := hlast.2
        have hidxValue : cuts.length - 2 + 1 = cuts.length - 1 := by omega
        have hidx : (⟨cuts.length - 2 + 1, by omega⟩ : Fin cuts.length) =
            ⟨cuts.length - 1, by omega⟩ := Fin.ext hidxValue
        rw [hidx, hlastCut] at h
        have hperiod : DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint 1 =
            DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint 0 := by
          simpa using DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint_period_one 0
        rwa [hperiod] at h
      have hfirstAtZero : VoronoiCell centers (owner ⟨0, by omega⟩)
          (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint 0) := by
        have h := hfirst.1
        rw [hfirstCut] at h
        exact h
      exact Or.inr (DiskCovering.Geometry.UnitDiskVoronoi.boundaryTiePoints_of_two_cells
        centers (Ne.symm heq) (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint_sqNorm 0)
          hlastAtZero hfirstAtZero)
  have hsectorOwn : ∀ i, owner (sector i) = i.val := by
    intro i
    exact (hownerUnique (sector i) (hsectorNext i)
      (hsectorOwner i) (howner (sector i) (hsectorNext i))).symm
  exact ⟨{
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

/-- The original small-radius interface is the one-sixth specialization. -/
theorem boundaryPartition_exists
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (h : NormalizedCover centers R) (hR : R < 1/2) :
    Nonempty (BoundaryPartition centers) := by
  apply boundaryPartition_exists_of_sin_bound h (η := 1/6) (by norm_num) (by norm_num)
  simpa only [show Real.pi * (1/6 : ℝ) = Real.pi/6 by ring,
    Real.sin_pi_div_six] using hR

private theorem no_return_all
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (h : NormalizedCover centers R) :
    ∀ i A C, sqNorm A = 1 → sqNorm C = 1 →
      VoronoiCell centers i A → VoronoiCell centers i C →
      ∀ x, CircularCap A C x → VoronoiCell centers i x := by
  intro i A C hA hC hiA hiC x hx
  exact h.no_return i hA hC hiA hiC hx

theorem BoundaryPartition.cell_on_short_turn_interval
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (_model : BoundaryPartition centers) (h : NormalizedCover centers R)
    (i : Fin n) {u v : ℝ} (hspan : v - u ≤ 1 / 2)
    (hcellU : VoronoiCell centers i (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint u))
    (hcellV : VoronoiCell centers i (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint v)) :
    ∀ x, x ∈ Set.Icc u v →
      VoronoiCell centers i (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint x) := by
  intro x hx
  exact (no_return_all h) i (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint u)
    (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint v)
    (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint_sqNorm u)
    (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint_sqNorm v) hcellU hcellV
    (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint x)
    (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint_short_arc_cap hx.1 hx.2 hspan)

theorem BoundaryPartition.cut_get_le
    {n : ℕ} {centers : Fin n → Point}
    (model : BoundaryPartition centers)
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

theorem BoundaryPartition.cut_get_bounds
    {n : ℕ} {centers : Fin n → Point}
    (model : BoundaryPartition centers)
    (j : ℕ) (hj : j < model.cuts.length) :
    model.cuts.get ⟨j, hj⟩ ∈ Set.Icc (0 : ℝ) 1 := by
  have hmem : model.cuts.get ⟨j, hj⟩ ∈ model.cuts := List.get_mem _ _
  rcases (model.cuts_exact _).mp hmem with heq | heq | hturn
  · rw [heq]
    norm_num
  · rw [heq]
    norm_num
  · exact hturn.1

theorem BoundaryPartition.same_owner_gaps_form_cyclic_interval
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (model : BoundaryPartition centers) (h : NormalizedCover centers R)
    (k l : ℕ) (hk : k + 1 < model.cuts.length)
    (hl : l + 1 < model.cuts.length) (hkl : k < l)
    (i : Fin n)
    (hki : model.gapOwner ⟨k, by omega⟩ = i)
    (hli : model.gapOwner ⟨l, by omega⟩ = i) :
    (∀ j (_hkj : k < j) (_hjl : j < l)
        (hjvalid : j + 1 < model.cuts.length),
      model.gapOwner ⟨j, by omega⟩ = i) ∨
    ((∀ j (_hjk : j < k) (hjvalid : j + 1 < model.cuts.length),
        model.gapOwner ⟨j, by omega⟩ = i) ∧
      (∀ j (_hlj : l < j) (hjvalid : j + 1 < model.cuts.length),
        model.gapOwner ⟨j, by omega⟩ = i)) :=
  DiskCovering.Geometry.UnitDiskVoronoi.same_owner_gaps_form_cyclic_interval
    model.cuts model.cuts_sorted model.cut_get_bounds model.gapOwner
    model.gap_owner model.gap_owner_unique (model.cell_on_short_turn_interval h)
    k l hk hl hkl i hki hli

end
end DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryPartition
