module

public import DiskCovering.Geometry.Radial.RadialBoundaryPartition

@[expose] public section

/-!
removal of the artificial circle seam.

The input partition is the actual partition constructed in
RadialBoundaryPartition.  Interior cuts necessarily switch owners by the
existing common transverse-bisector theorem.  No-return then shows that an
owner can repeat only in the first and last gaps.  Joining these two gaps
produces one cyclic arc per actual boundary cell.
-/

namespace DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.UnitDiskVoronoi (boundaryDistanceDifference boundaryPoint boundaryPoint_period_one boundaryPoint_sqNorm boundaryTiePoints boundary_tie_has_exactly_two_owners exists_positive_side_of_boundary_tie same_owner_gaps_form_cyclic_interval)
open DiskCovering.Geometry.Basic (length unitDisk_iff)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryRegularity
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryPartition

open scoped BigOperators

noncomputable section

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryPartition.BoundaryPartition.closed_gap_owner
    {n : ℕ} {centers : Fin n → Point} (P : BoundaryPartition centers)
    (k : Fin (P.cuts.length-1)) (hk : k.val+1 < P.cuts.length)
    {u : ℝ}
    (hu : u ∈ Set.Icc (P.cuts.get ⟨k.val, by omega⟩)
      (P.cuts.get ⟨k.val+1, hk⟩)) :
    VoronoiCell centers (P.gapOwner k) (boundaryPoint u) := by
  by_cases hleft : u = P.cuts.get ⟨k.val, by omega⟩
  · rw [hleft]
    exact (P.gap_endpoints k hk).1
  by_cases hright : u = P.cuts.get ⟨k.val+1, hk⟩
  · rw [hright]
    exact (P.gap_endpoints k hk).2
  apply P.gap_owner k hk u
  exact ⟨lt_of_le_of_ne hu.1 (Ne.symm hleft), lt_of_le_of_ne hu.2 hright⟩

private theorem boundary_tie_has_other_owner
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (h : NormalizedCover centers R) {i : Fin n} {p : Point}
    (htie : p ∈ boundaryTiePoints centers) :
    ∃ j, j ≠ i ∧ VoronoiCell centers j p := by
  obtain ⟨a, b, hab, ha, hb, _⟩ :=
    boundary_tie_has_exactly_two_owners centers h.no_boundary_circumcenter htie
  by_cases hai : a = i
  · exact ⟨b, by intro hbi; exact hab (hai.trans hbi.symm), hb⟩
  · exact ⟨a, hai, ha⟩

/-- Every interior cut is a genuine change of owner.  A tangential touch
by a second cell is excluded from the real center geometry, not assumed. -/
theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryPartition.BoundaryPartition.adjacent_owners_ne
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (P : BoundaryPartition centers) (h : NormalizedCover centers R)
    (k : ℕ) (hk : k+2 < P.cuts.length) :
    P.gapOwner ⟨k, by omega⟩ ≠ P.gapOwner ⟨k+1, by omega⟩ := by
  let a := P.cuts.get ⟨k, by omega⟩
  let u := P.cuts.get ⟨k+1, by omega⟩
  let b := P.cuts.get ⟨k+2, hk⟩
  let i := P.gapOwner (⟨k, by omega⟩ : Fin (P.cuts.length-1))
  have hau : a < u := by
    exact P.cuts_sorted.strictMono_get (show
      (⟨k, by omega⟩ : Fin P.cuts.length) < ⟨k+1, by omega⟩ by
        apply Fin.lt_def.mpr
        dsimp only
        omega)
  have hub : u < b := by
    exact P.cuts_sorted.strictMono_get (show
      (⟨k+1, by omega⟩ : Fin P.cuts.length) < ⟨k+2, hk⟩ by
        apply Fin.lt_def.mpr
        dsimp only
        omega)
  have ha0 : 0 ≤ a := (P.cut_get_bounds k (by omega)).1
  have hb1 : b ≤ 1 := (P.cut_get_bounds (k+2) hk).2
  have hucut : u ∈ P.cuts := List.get_mem P.cuts _
  have hutie : boundaryPoint u ∈ boundaryTiePoints centers := by
    rcases (P.cuts_exact u).mp hucut with hzero | hone | htie
    · linarith
    · linarith
    · exact htie.2
  intro heq
  have hiu : VoronoiCell centers i (boundaryPoint u) :=
    (P.gap_endpoints (⟨k, by omega⟩ : Fin (P.cuts.length-1)) (by omega)).2
  obtain ⟨j, hji, hju⟩ := boundary_tie_has_other_owner h (i := i) hutie
  have htie0 : boundaryDistanceDifference centers i j u = 0 := by
    exact sub_eq_zero.mpr (le_antisymm (hiu.2 j) (hju.2 i))
  have hunit : ∀ l, inUnitDisk (centers l) := by
    intro l
    apply (unitDisk_iff (centers l)).mpr
    nlinarith [h.radial_wall l, sq_nonneg R]
  let ε := min (u-a) (b-u)
  have hε : 0 < ε := lt_min (sub_pos.mpr hau) (sub_pos.mpr hub)
  obtain ⟨v, hvnear, hvpos⟩ := exists_positive_side_of_boundary_tie
    centers i j u (Ne.symm hji) h.distinct hunit ε hε htie0
  have habs := abs_lt.mp hvnear
  have hεa : ε ≤ u-a := min_le_left _ _
  have hεb : ε ≤ b-u := min_le_right _ _
  have hav : a < v := by linarith [habs.1]
  have hvb : v < b := by linarith [habs.2]
  have hvu : v ≠ u := by
    intro hequal
    rw [hequal, htie0] at hvpos
    linarith
  have hiv : VoronoiCell centers i (boundaryPoint v) := by
    by_cases hleft : v < u
    · exact P.gap_owner (⟨k, by omega⟩ : Fin (P.cuts.length-1))
        (by omega) v ⟨hav, hleft⟩
    · have hright : u < v := lt_of_le_of_ne (le_of_not_gt hleft) (Ne.symm hvu)
      have hown := P.gap_owner (⟨k+1, by omega⟩ : Fin (P.cuts.length-1))
        (by omega) v ⟨hright, hvb⟩
      simpa only [← heq] using hown
  have hnonpos : boundaryDistanceDifference centers i j v ≤ 0 :=
    sub_nonpos.mpr (hiv.2 j)
  linarith

/-- A repeated owner can occur only on the two pieces split by the
artificial parameter seam at zero. -/
theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryPartition.BoundaryPartition.owner_repeat_only_at_seam
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (P : BoundaryPartition centers) (h : NormalizedCover centers R)
    (k l : ℕ) (hk : k+1 < P.cuts.length) (hl : l+1 < P.cuts.length)
    (hkl : k < l)
    (heq : P.gapOwner ⟨k, by omega⟩ = P.gapOwner ⟨l, by omega⟩) :
    k = 0 ∧ l+2 = P.cuts.length := by
  have hnotAdjacent : l ≠ k+1 := by
    intro hnext
    subst l
    exact P.adjacent_owners_ne h k (by omega) heq
  have hgap : k+1 < l := by omega
  rcases P.same_owner_gaps_form_cyclic_interval h k l hk hl hkl
      (P.gapOwner ⟨k, by omega⟩) rfl heq.symm with hmiddle | ⟨hbefore, hafter⟩
  · have hnext := hmiddle (k+1) (by omega) hgap (by omega)
    exact False.elim (P.adjacent_owners_ne h k (by omega) hnext.symm)
  · constructor
    · by_contra hk0
      have hprev := hbefore (k-1) (by omega) (by omega)
      have hind : (⟨k-1+1, by omega⟩ : Fin (P.cuts.length-1)) =
          ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hne := P.adjacent_owners_ne h (k-1) (by omega)
      rw [hind] at hne
      exact hne hprev
    · by_contra hlast
      have hnext := hafter (l+1) (by omega) (by omega)
      have hnextEq : P.gapOwner (⟨l, by omega⟩ : Fin (P.cuts.length-1)) =
          P.gapOwner ⟨l+1, by omega⟩ := heq.symm.trans hnext.symm
      exact P.adjacent_owners_ne h l (by omega) hnextEq

/-- A whole owned interval cannot contain a sixth of the circle when the
actual covering radius is below 1/2.  This also controls an interval crossing
the chosen parameter seam, without a pairwise-angle-diameter inference. -/
theorem owned_interval_span_lt_one_sixth
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (hc : covers n centers R) (hR : R < 1/2) (i : Fin n)
    {a b : ℝ} (hab : a ≤ b)
    (hown : ∀ u ∈ Set.Icc a b, VoronoiCell centers i (boundaryPoint u)) :
    b-a < 1/6 := by
  by_contra hnot
  have hlong : a+1/6 ≤ b := by linarith
  have ha := hown a ⟨le_rfl, hab⟩
  have hv := hown (a+1/6) ⟨by linarith, hlong⟩
  have hsin := boundary_arc_sine_le hc i (u := a) (v := a+1/6)
    (by linarith) (by linarith) ha hv
  have heq : Real.pi * (a+1/6-a) = Real.pi/6 := by ring
  rw [heq, Real.sin_pi_div_six] at hsin
  linarith

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryPartition.BoundaryPartition.gap_span_lt_one_sixth
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (P : BoundaryPartition centers) (h : NormalizedCover centers R) (hR : R < 1/2)
    (k : Fin (P.cuts.length-1)) (hk : k.val+1 < P.cuts.length) :
    P.cuts.get ⟨k.val+1, hk⟩ - P.cuts.get ⟨k.val, by omega⟩ < 1/6 := by
  apply owned_interval_span_lt_one_sixth h.covering hR (P.gapOwner k)
  · exact P.cut_get_le (by omega) hk (by omega)
  · intro u hu
    exact P.closed_gap_owner k hk hu

/-- One cyclic closed arc per actual boundary cell, with a common unwrapped
turn sequence.  This is the same geometric indexing needed by the finite
wheel area reduction; angles at interior centers are not included here. -/
structure BoundaryCycle {n : ℕ} (centers : Fin n → Point) where
  count : ℕ
  count_pos : 0 < count
  turns : Fin (count+1) → ℝ
  turns_strict : StrictMono turns
  period : turns (Fin.last count) = turns ⟨0, by omega⟩ + 1
  owner : Fin count → Fin n
  owner_injective : Function.Injective owner
  owner_range : ∀ i, i ∈ unitBoundaryCells centers ↔ ∃ k, owner k = i
  owns_arc : ∀ k u, u ∈ Set.Icc (turns k.castSucc) (turns k.succ) →
    VoronoiCell centers (owner k) (boundaryPoint u)

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryPartition.BoundaryPartition.gapOwner_mem_boundary
    {n : ℕ} {centers : Fin n → Point} (P : BoundaryPartition centers)
    (k : Fin (P.cuts.length-1)) : P.gapOwner k ∈ unitBoundaryCells centers := by
  classical
  have hk : k.val+1 < P.cuts.length := by omega
  simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨boundaryPoint (P.cuts.get ⟨k.val, by omega⟩), boundaryPoint_sqNorm _,
    (P.gap_endpoints k hk).1⟩

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryPartition.BoundaryPartition.owner_injective_of_seam_ne
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (P : BoundaryPartition centers) (h : NormalizedCover centers R)
    (hseam : P.gapOwner ⟨0, by have := P.cuts_lower; omega⟩ ≠
      P.gapOwner ⟨P.cuts.length-2, by have := P.cuts_lower; omega⟩) :
    Function.Injective P.gapOwner := by
  intro i j heq
  have hi := i.isLt
  have hj := j.isLt
  have ordered {a b : Fin (P.cuts.length-1)} (hab : a.val < b.val)
      (habOwner : P.gapOwner a = P.gapOwner b) : False := by
    obtain ⟨ha0, hblast⟩ := P.owner_repeat_only_at_seam h a.val b.val
      (by omega) (by omega) hab habOwner
    have ha : a = ⟨0, by have := P.cuts_lower; omega⟩ := Fin.ext ha0
    have hb : b = ⟨P.cuts.length-2, by have := P.cuts_lower; omega⟩ :=
      Fin.ext (by dsimp only; omega)
    exact hseam (by simpa only [ha, hb] using habOwner)
  by_cases hij : i.val < j.val
  · exact False.elim (ordered hij heq)
  by_cases hji : j.val < i.val
  · exact False.elim (ordered hji heq.symm)
  exact Fin.ext (by omega)

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryPartition.BoundaryPartition.owner_injective_on_positive_indices
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (P : BoundaryPartition centers) (h : NormalizedCover centers R)
    {i j : Fin (P.cuts.length-1)} (hi : 0 < i.val) (hj : 0 < j.val)
    (heq : P.gapOwner i = P.gapOwner j) : i = j := by
  by_cases hij : i.val < j.val
  · have hf := P.owner_repeat_only_at_seam h i.val j.val
      (by omega) (by omega) hij heq
    omega
  by_cases hji : j.val < i.val
  · have hf := P.owner_repeat_only_at_seam h j.val i.val
      (by omega) (by omega) hji heq.symm
    omega
  exact Fin.ext (by omega)

/-- A real normalized cover cannot have a single whole-circle owner gap. -/
theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryPartition.BoundaryPartition.three_le_cuts
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (P : BoundaryPartition centers) (h : NormalizedCover centers R) (hR : R < 1/2) :
    3 ≤ P.cuts.length := by
  have htwo := P.cuts_lower
  by_contra hnot
  have hlen : P.cuts.length = 2 := by omega
  have hspan := P.gap_span_lt_one_sixth h hR
    (⟨0, by omega⟩ : Fin (P.cuts.length-1)) (by omega)
  have hfirst : P.cuts.get ⟨0, by omega⟩ = 0 := P.first_cut_zero
  have hlast : P.cuts.get ⟨1, by omega⟩ = 1 := by
    have hidx : (⟨1, by omega⟩ : Fin P.cuts.length) =
        ⟨P.cuts.length-1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx]
    exact P.last_cut_one
  have hbad : (1 : ℝ) < 1/6 := by
    simpa only [Fin.val_mk, zero_add, hfirst, hlast, sub_zero] using hspan
  norm_num at hbad

/-- Cyclic boundary arcs are derived from the actual normalized cover.
The sole possible repeated owner is merged at the parameter seam. -/
theorem boundaryCycle_of_partition
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (h : NormalizedCover centers R) (P : BoundaryPartition centers)
    (hlen : 3 ≤ P.cuts.length) : Nonempty (BoundaryCycle centers) := by
  classical
  by_cases hseam :
      P.gapOwner (⟨0, by omega⟩ : Fin (P.cuts.length-1)) =
        P.gapOwner ⟨P.cuts.length-2, by omega⟩
  · let k := P.cuts.length-2
    have hk : 0 < k := by dsimp [k]; omega
    let turns : Fin (k+1) → ℝ := fun z =>
      if hz : z.val < k then P.cuts.get ⟨z.val+1, by dsimp [k] at hz; omega⟩
      else P.cuts.get ⟨1, by omega⟩ + 1
    let owner : Fin k → Fin n := fun z =>
      P.gapOwner ⟨z.val+1, by have hz := z.isLt; dsimp [k] at hz; omega⟩
    have hfirstPos : 0 < P.cuts.get ⟨1, by omega⟩ := by
      have hs := P.cuts_sorted.strictMono_get (show
        (⟨0, by omega⟩ : Fin P.cuts.length) < ⟨1, by omega⟩ by
          apply Fin.lt_def.mpr
          dsimp only
          omega)
      rwa [P.first_cut_zero] at hs
    have hmono : StrictMono turns := by
      intro a b hab
      have habv : a.val < b.val := hab
      by_cases hb : b.val < k
      · have ha : a.val < k := by omega
        simp only [turns, dite_eq_left ha, dite_eq_left hb]
        apply P.cuts_sorted.strictMono_get
        apply Fin.lt_def.mpr
        dsimp only
        omega
      · have ha : a.val < k := by have hbLt := b.isLt; omega
        simp only [turns, dite_eq_left ha, dite_eq_right hb]
        have haBound := (P.cut_get_bounds (a.val+1) (by dsimp [k] at ha; omega)).2
        linarith
    have hperiod : turns (Fin.last k) = turns ⟨0, by omega⟩ + 1 := by
      simp only [turns, Fin.val_last, lt_self_iff_false, dite_false,
        hk, dite_true, zero_add]
    have hinjective : Function.Injective owner := by
      intro a b hab
      have heq := P.owner_injective_on_positive_indices h
        (i := ⟨a.val+1, by have ha := a.isLt; dsimp [k] at ha; omega⟩)
        (j := ⟨b.val+1, by have hb := b.isLt; dsimp [k] at hb; omega⟩)
        (by dsimp only; omega) (by dsimp only; omega) hab
      apply Fin.ext
      have hv := congrArg Fin.val heq
      simpa using hv
    have hrange : ∀ i, i ∈ unitBoundaryCells centers ↔ ∃ j, owner j = i := by
      intro i
      constructor
      · intro hi
        let s := P.boundarySector ⟨i, hi⟩
        have hsOwner : P.gapOwner s = i := P.boundarySector_owner ⟨i, hi⟩
        by_cases hs0 : s.val = 0
        · let j : Fin k := ⟨k-1, by omega⟩
          have hsFirst : s = (⟨0, by omega⟩ : Fin (P.cuts.length-1)) :=
            Fin.ext hs0
          have hjLast : (⟨j.val+1, by have hj := j.isLt; dsimp [k] at hj; omega⟩ :
              Fin (P.cuts.length-1)) = ⟨P.cuts.length-2, by omega⟩ := by
            apply Fin.ext
            dsimp [j, k]
            omega
          refine ⟨j, ?_⟩
          change P.gapOwner ⟨j.val+1, _⟩ = i
          rw [hjLast, ← hseam, ← hsFirst]
          exact hsOwner
        · let j : Fin k := ⟨s.val-1, by have hs := s.isLt; dsimp [k]; omega⟩
          have hjEq : (⟨j.val+1, by have hj := j.isLt; dsimp [k] at hj; omega⟩ :
              Fin (P.cuts.length-1)) = s := by
            apply Fin.ext
            dsimp [j]
            omega
          refine ⟨j, ?_⟩
          change P.gapOwner ⟨j.val+1, _⟩ = i
          rw [hjEq]
          exact hsOwner
      · rintro ⟨j, rfl⟩
        exact P.gapOwner_mem_boundary _
    have hown : ∀ (j : Fin k) u, u ∈ Set.Icc (turns j.castSucc) (turns j.succ) →
        VoronoiCell centers (owner j) (boundaryPoint u) := by
      intro j u hu
      have hj : j.val < k := j.isLt
      have hleft : turns j.castSucc = P.cuts.get ⟨j.val+1, by dsimp [k] at hj; omega⟩ := by
        simp only [turns, Fin.val_castSucc, dite_eq_left hj]
      by_cases hnext : j.val+1 < k
      · have hright : turns j.succ = P.cuts.get ⟨j.val+2, by dsimp [k] at hnext; omega⟩ := by
          simp only [turns, Fin.val_succ, dite_eq_left hnext]
        rw [hleft, hright] at hu
        exact P.closed_gap_owner ⟨j.val+1, by dsimp [k] at hj; omega⟩
          (by dsimp [k] at hnext; omega) hu
      · have hlast : j.val+1 = k := by omega
        have hright : turns j.succ = P.cuts.get ⟨1, by omega⟩ + 1 := by
          simp only [turns, Fin.val_succ, dite_eq_right hnext]
        rw [hleft, hright] at hu
        have hgapLast : (⟨j.val+1, by dsimp [k] at hj; omega⟩ :
            Fin (P.cuts.length-1)) = ⟨P.cuts.length-2, by omega⟩ := by
          apply Fin.ext
          simpa only [k] using hlast
        by_cases hu1 : u ≤ 1
        · apply P.closed_gap_owner ⟨j.val+1, by dsimp [k] at hj; omega⟩
            (by dsimp [k] at hlast; omega)
          refine ⟨hu.1, ?_⟩
          have hlastCut : P.cuts.get ⟨j.val+1+1, by dsimp [k] at hlast; omega⟩ = 1 := by
            have hidx : (⟨j.val+1+1, by dsimp [k] at hlast; omega⟩ : Fin P.cuts.length) =
                ⟨P.cuts.length-1, by omega⟩ := Fin.ext (by
                  dsimp [k] at hlast
                  dsimp only
                  omega)
            rw [hidx]
            exact P.last_cut_one
          rwa [hlastCut]
        · have hv : u-1 ∈ Set.Icc (P.cuts.get ⟨0, by omega⟩)
              (P.cuts.get ⟨1, by omega⟩) := by
            rw [P.first_cut_zero]
            constructor <;> linarith [hu.2]
          have hfirst := P.closed_gap_owner
            (⟨0, by omega⟩ : Fin (P.cuts.length-1)) (by omega) hv
          have hpoint : boundaryPoint u = boundaryPoint (u-1) := by
            simpa using boundaryPoint_period_one (u-1)
          have hownerEq : owner j = P.gapOwner ⟨0, by omega⟩ := by
            change P.gapOwner ⟨j.val+1, _⟩ = P.gapOwner ⟨0, by omega⟩
            rw [hgapLast]
            exact hseam.symm
          rw [hownerEq, hpoint]
          exact hfirst
    exact ⟨⟨k, hk, turns, hmono, hperiod, owner, hinjective, hrange, hown⟩⟩
  · let k := P.cuts.length-1
    have hk : 0 < k := by dsimp [k]; omega
    let turns : Fin (k+1) → ℝ := fun z =>
      P.cuts.get ⟨z.val, by have hz := z.isLt; dsimp [k] at hz; omega⟩
    have hmono : StrictMono turns := by
      intro a b hab
      exact P.cuts_sorted.strictMono_get (show
        (⟨a.val, by have ha := a.isLt; dsimp [k] at ha; omega⟩ : Fin P.cuts.length) <
          ⟨b.val, by have hb := b.isLt; dsimp [k] at hb; omega⟩ from hab)
    have hperiod : turns (Fin.last k) = turns ⟨0, by omega⟩ + 1 := by
      simp only [turns, Fin.val_last, k, P.first_cut_zero,
        P.last_cut_one, zero_add]
    have hrange : ∀ i, i ∈ unitBoundaryCells centers ↔ ∃ j, P.gapOwner j = i := by
      intro i
      constructor
      · intro hi
        exact ⟨P.boundarySector ⟨i, hi⟩, P.boundarySector_owner ⟨i, hi⟩⟩
      · rintro ⟨j, rfl⟩
        exact P.gapOwner_mem_boundary j
    have hown : ∀ (j : Fin k) u, u ∈ Set.Icc (turns j.castSucc) (turns j.succ) →
        VoronoiCell centers (P.gapOwner j) (boundaryPoint u) := by
      intro j u hu
      exact P.closed_gap_owner j (by have hj := j.isLt; dsimp [k] at hj; omega) hu
    exact ⟨⟨k, hk, turns, hmono, hperiod, P.gapOwner,
      P.owner_injective_of_seam_ne h hseam, hrange, hown⟩⟩

/-- Cyclic boundary arcs for the original small-radius bound. -/
theorem boundaryCycle_exists
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (h : NormalizedCover centers R) (hR : R < 1/2) :
    Nonempty (BoundaryCycle centers) := by
  obtain ⟨P⟩ := boundaryPartition_exists h hR
  exact boundaryCycle_of_partition h P (P.three_le_cuts h hR)

def BoundaryCycle.halfArc {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) (i : Fin C.count) : ℝ :=
  Real.pi * (C.turns i.succ - C.turns i.castSucc)

theorem BoundaryCycle.count_eq_boundary_card
    {n : ℕ} {centers : Fin n → Point} (C : BoundaryCycle centers) :
    C.count = (unitBoundaryCells centers).card := by
  classical
  let f : Fin C.count → BoundaryOwner centers := fun i =>
    ⟨C.owner i, (C.owner_range (C.owner i)).2 ⟨i, rfl⟩⟩
  have hinj : Function.Injective f := by
    intro a b hab
    exact C.owner_injective (congrArg Subtype.val hab)
  have hsurj : Function.Surjective f := by
    intro i
    obtain ⟨k, hk⟩ := (C.owner_range i.val).1 i.prop
    exact ⟨k, Subtype.ext hk⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
  simpa only [Fintype.card_fin, Fintype.card_coe] using hcard

theorem BoundaryCycle.arc_endpoints
    {n : ℕ} {centers : Fin n → Point} (C : BoundaryCycle centers)
    (i : Fin C.count) :
    VoronoiCell centers (C.owner i) (boundaryPoint (C.turns i.castSucc)) ∧
      VoronoiCell centers (C.owner i) (boundaryPoint (C.turns i.succ)) := by
  have hle : C.turns i.castSucc ≤ C.turns i.succ :=
    (C.turns_strict (show i.castSucc < i.succ by
      apply Fin.lt_def.mpr
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega)).le
  exact ⟨C.owns_arc i _ ⟨le_rfl, hle⟩, C.owns_arc i _ ⟨hle, le_rfl⟩⟩

theorem BoundaryCycle.arc_span_pos
    {n : ℕ} {centers : Fin n → Point} (C : BoundaryCycle centers)
    (i : Fin C.count) : 0 < C.turns i.succ - C.turns i.castSucc := by
  exact sub_pos.mpr (C.turns_strict (show i.castSucc < i.succ by
      apply Fin.lt_def.mpr
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega))

theorem BoundaryCycle.arc_span_lt_one_sixth
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R < 1/2)
    (i : Fin C.count) : C.turns i.succ - C.turns i.castSucc < 1/6 := by
  exact owned_interval_span_lt_one_sixth h.covering hR (C.owner i)
    (sub_nonneg.mp (C.arc_span_pos i).le) (C.owns_arc i)

theorem BoundaryCycle.halfArc_pos
    {n : ℕ} {centers : Fin n → Point} (C : BoundaryCycle centers)
    (i : Fin C.count) : 0 < C.halfArc i :=
  mul_pos Real.pi_pos (C.arc_span_pos i)

theorem BoundaryCycle.halfArc_lt_pi_div_six
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R < 1/2)
    (i : Fin C.count) : C.halfArc i < Real.pi/6 := by
  have hs := mul_lt_mul_of_pos_left (C.arc_span_lt_one_sixth h hR i) Real.pi_pos
  simpa only [BoundaryCycle.halfArc, mul_one_div] using hs

/-- The actual arc lengths sum to one full turn; no measure theorem or
coverage-length assumption occurs in this finite telescoping identity. -/
theorem BoundaryCycle.turn_gap_sum
    {n : ℕ} {centers : Fin n → Point} (C : BoundaryCycle centers) :
    (∑ i : Fin C.count, (C.turns i.succ - C.turns i.castSucc)) = 1 := by
  let f : ℕ → ℝ := fun j =>
    if hj : j < C.count+1 then C.turns ⟨j, hj⟩ else 0
  have hterm (i : Fin C.count) :
      C.turns i.succ - C.turns i.castSucc = f (i.val+1) - f i.val := by
    have hi : i.val < C.count+1 := by omega
    have hiNext : i.val+1 < C.count+1 := by omega
    have hsucc : i.succ = (⟨i.val+1, hiNext⟩ : Fin (C.count+1)) := Fin.ext (by simp)
    have hcast : i.castSucc = (⟨i.val, hi⟩ : Fin (C.count+1)) := Fin.ext (by simp)
    simp only [f, dite_eq_left hiNext, dite_eq_left hi, ← hsucc, ← hcast]
  have hconvert :
      (∑ i : Fin C.count, (C.turns i.succ - C.turns i.castSucc)) =
        ∑ j ∈ Finset.range C.count, (f (j+1)-f j) := by
    calc
      _ = ∑ i : Fin C.count, (f (i.val+1)-f i.val) :=
        Finset.sum_congr rfl (fun i _ => hterm i)
      _ = _ := Fin.sum_univ_eq_sum_range (fun j => f (j+1)-f j) C.count
  rw [hconvert, Finset.sum_range_sub]
  have hzero : f 0 = C.turns ⟨0, by omega⟩ := by simp [f]
  have hlast : f C.count = C.turns (Fin.last C.count) := by
    dsimp only [f]
    rw [dite_eq_left (show C.count < C.count + 1 by omega)]
    congr 1
  rw [hzero, hlast, C.period]
  ring

theorem BoundaryCycle.halfArc_sum
    {n : ℕ} {centers : Fin n → Point} (C : BoundaryCycle centers) :
    (∑ i : Fin C.count, C.halfArc i) = Real.pi := by
  simp only [BoundaryCycle.halfArc, ← Finset.mul_sum, C.turn_gap_sum, mul_one]

/-- The endpoints of each actual arc are measured against the radius σ of
the supplied cover, even when C was normalized at a larger fixed R. -/
theorem BoundaryCycle.halfArc_sine_le
    {n : ℕ} {centers : Fin n → Point} {σ R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R < 1/2)
    (hσ : covers n centers σ) (i : Fin C.count) :
    Real.sin (C.halfArc i) ≤ σ := by
  exact boundary_arc_sine_le hσ (C.owner i)
    (sub_nonneg.mp (C.arc_span_pos i).le)
    (by linarith [C.arc_span_lt_one_sixth h hR i])
    (C.arc_endpoints i).1 (C.arc_endpoints i).2

private theorem BoundaryCycle.open_arc_global_bounds
    {n : ℕ} {centers : Fin n → Point} (C : BoundaryCycle centers)
    {i : Fin C.count} {u : ℝ}
    (hu : u ∈ Set.Ioo (C.turns i.castSucc) (C.turns i.succ)) :
    C.turns ⟨0, by omega⟩ < u ∧ u < C.turns (Fin.last C.count) := by
  have hlo := C.turns_strict.monotone
    (show (⟨0, by omega⟩ : Fin (C.count+1)) ≤ i.castSucc by
      apply Fin.le_def.mpr
      simp only [Fin.val_castSucc]
      omega)
  have hhi := C.turns_strict.monotone
    (show i.succ ≤ Fin.last C.count by
      apply Fin.le_def.mpr
      simp only [Fin.val_succ, Fin.val_last]
      omega)
  exact ⟨hlo.trans_lt hu.1, hu.2.trans_le hhi⟩

/-- Two distinct actual open boundary arcs contain no common circle point.
This is a geometric-point statement, so it remains valid after each arc is
translated by a different integer turn to a common-cap coordinate frame. -/
theorem BoundaryCycle.open_arcs_point_disjoint
    {n : ℕ} {centers : Fin n → Point} (C : BoundaryCycle centers)
    {i j : Fin C.count} (hij : i ≠ j) {u v : ℝ}
    (hu : u ∈ Set.Ioo (C.turns i.castSucc) (C.turns i.succ))
    (hv : v ∈ Set.Ioo (C.turns j.castSucc) (C.turns j.succ)) :
    boundaryPoint u ≠ boundaryPoint v := by
  have huGlobal := C.open_arc_global_bounds hu
  have hvGlobal := C.open_arc_global_bounds hv
  have ordered {a b : Fin C.count} {s t : ℝ} (hab : a.val < b.val)
      (hs : s ∈ Set.Ioo (C.turns a.castSucc) (C.turns a.succ))
      (ht : t ∈ Set.Ioo (C.turns b.castSucc) (C.turns b.succ)) :
      boundaryPoint s ≠ boundaryPoint t := by
    have hbetween := C.turns_strict.monotone
      (show a.succ ≤ b.castSucc by
        apply Fin.le_def.mpr
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega)
    have hst : s < t := hs.2.trans_le hbetween |>.trans ht.1
    have hsGlobal := C.open_arc_global_bounds hs
    have htGlobal := C.open_arc_global_bounds ht
    have hspan : t-s < 1 := by linarith [C.period]
    exact boundaryPoint_ne_of_lt_of_lt_one hst hspan
  by_cases hlt : i.val < j.val
  · exact ordered hlt hu hv
  · have hgt : j.val < i.val := by
      have hne : i.val ≠ j.val := fun heq => hij (Fin.ext heq)
      omega
    exact Ne.symm (ordered hgt hv hu)

end
end DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
