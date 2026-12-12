module

public import DiskCovering.Geometry.Radial.RadialBoundaryCycle
public import DiskCovering.Geometry.Radial.BoundaryArcCapacity

@[expose] public section

/-!
capacity bounds on the same actual boundary arcs.

The cyclic arcs are extracted from a genuine cover in RadialBoundaryCycle.
This file transports their endpoints and geometric disjointness to the
common-point cap theorem, derives the boundary-cell count, and excludes
three actual outer disks with a common point.  No grid, pairwise angular
diameter surrogate, or supplied scalar arc budget replaces those transports.
-/

namespace DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialArcCapacity
open DiskCovering.Geometry.UnitDiskVoronoi (boundaryPoint)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le exists_voronoi_cell_missing_unit_boundary unitBoundaryCells unitBoundaryCells_card_lt)

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.Radial.BoundaryArcCapacity
open scoped BigOperators

noncomputable section

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc_le_arcsin
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R < 1/2)
    (i : Fin C.count) : C.halfArc i ≤ Real.arcsin R := by
  have hs := C.halfArc_sine_le h hR h.covering i
  have ha := Real.arcsin_le_arcsin hs
  rw [Real.arcsin_sin (by linarith [C.halfArc_pos i, Real.pi_pos])
    (by linarith [C.halfArc_lt_pi_div_six h hR i, Real.pi_pos])] at ha
  exact ha

theorem boundary_count_gt
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R < 1/2)
    (m : ℕ) (hbudget : (m : ℝ) * Real.arcsin R < Real.pi) : m < C.count := by
  have ha0 : 0 ≤ Real.arcsin R := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin h.covering.1
  have hsum : Real.pi ≤ (C.count : ℝ) * Real.arcsin R := by
    calc
      Real.pi = ∑ i, C.halfArc i := C.halfArc_sum.symm
      _ ≤ ∑ _i : Fin C.count, Real.arcsin R :=
        Finset.sum_le_sum (fun i _ => C.halfArc_le_arcsin h hR i)
      _ = (C.count : ℝ) * Real.arcsin R := by simp
  by_contra hnot
  have hnat : C.count ≤ m := by omega
  have hreal : (C.count : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
  have hbound := mul_le_mul_of_nonneg_right hreal ha0
  linarith

theorem boundary_count_lt_center_count
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R < 1/2) :
    C.count < n := by
  have hn : n ≠ 0 := by
    intro hz
    subst n
    exact Fin.elim0 (C.owner ⟨0, C.count_pos⟩)
  let : NeZero n := ⟨hn⟩
  rw [C.count_eq_boundary_card]
  exact unitBoundaryCells_card_lt centers h.covering (by linarith)

theorem boundary_count_eq_pred
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (hn : 2 ≤ n) (C : BoundaryCycle centers)
    (h : NormalizedCover centers R) (hR : R < 1/2)
    (hbudget : ((n-2 : ℕ) : ℝ) * Real.arcsin R < Real.pi) :
    C.count = n-1 := by
  have hl := boundary_count_gt C h hR (n-2) hbudget
  have hu := boundary_count_lt_center_count C h hR
  omega

/-- The unique nonboundary label is extracted from the actual cell at the
origin and the exact boundary-cell count. -/
theorem exists_unique_interior_label
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (hn : 2 ≤ n) (C : BoundaryCycle centers)
    (h : NormalizedCover centers R) (hR : R < 1/2)
    (hcount : C.count = n-1) :
    ∃ central : Fin n,
      ∀ i, i ∈ unitBoundaryCells centers ↔ i ≠ central := by
  classical
  let : NeZero n := ⟨by omega⟩
  obtain ⟨central, hcentral⟩ :=
    exists_voronoi_cell_missing_unit_boundary centers h.covering (by linarith)
  have hcNot : central ∉ unitBoundaryCells centers := by
    intro hmem
    simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ,
      true_and] at hmem
    obtain ⟨p, hp, hc⟩ := hmem
    exact hcentral p hp hc
  have hsub : unitBoundaryCells centers ⊆ (Finset.univ : Finset (Fin n)).erase central := by
    intro i hi
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    intro hic
    subst i
    exact hcNot hi
  have hcard : (unitBoundaryCells centers).card = n-1 :=
    C.count_eq_boundary_card.symm.trans hcount
  have hsame : unitBoundaryCells centers =
      (Finset.univ : Finset (Fin n)).erase central := by
    apply Finset.eq_of_subset_of_card_le hsub
    simp only [Finset.card_erase_of_mem (Finset.mem_univ central),
      Finset.card_univ, Fintype.card_fin, hcard]
    exact le_rfl
  refine ⟨central, ?_⟩
  intro i
  rw [hsame]
  simp

theorem unitPoint_two_pi_turn (t : ℝ) :
    Wheel.RelativeBoundaryAngle.unitPoint (2*Real.pi*t) = boundaryPoint t := by
  simp [Wheel.RelativeBoundaryAngle.unitPoint, Wheel.PolarChordDistance.polarPoint, boundaryPoint]

theorem boundaryPoint_div_two_pi (t : ℝ) :
    boundaryPoint (t/(2*Real.pi)) = Wheel.RelativeBoundaryAngle.unitPoint t := by
  have hne : 2*Real.pi ≠ 0 := by positivity
  have heq : 2*Real.pi*(t/(2*Real.pi)) = t := by field_simp [hne]
  simp only [boundaryPoint, Wheel.RelativeBoundaryAngle.unitPoint,
    Wheel.PolarChordDistance.polarPoint, one_mul, heq]

/-- Three chosen actual outer arcs inherit the common-point cap bound.
Their lengths and their disjointness refer to the same boundary cycle. -/
theorem actual_three_arc_cluster_bound
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R < 1/2)
    (pick : Fin 3 → Fin C.count) (hpick : Function.Injective pick)
    {p : Point} (hp : ∀ i, sqDist p (centers (C.owner (pick i))) ≤ R^2) :
    C.halfArc (pick 0) + C.halfArc (pick 1) + C.halfArc (pick 2) ≤
      Real.arcsin (2*R) := by
  let lo : Fin 3 → ℝ := fun i => 2*Real.pi*C.turns (pick i).castSucc
  let hi : Fin 3 → ℝ := fun i => 2*Real.pi*C.turns (pick i).succ
  let selected : Fin 3 → Point := fun i => centers (C.owner (pick i))
  have hpi : 0 < 2*Real.pi := by positivity
  have hord : ∀ i, lo i < hi i := by
    intro i
    exact mul_lt_mul_of_pos_left
      (C.turns_strict (pick i).castSucc_lt_succ) hpi
  have hshort : ∀ i, hi i-lo i ≤ Real.pi/3 := by
    intro i
    have hs := C.halfArc_lt_pi_div_six h hR (pick i)
    dsimp [hi, lo, RadialBoundaryCycle.BoundaryCycle.halfArc] at hs ⊢
    nlinarith
  have hlow : ∀ i, sqDist (Wheel.RelativeBoundaryAngle.unitPoint (lo i)) (selected i) ≤ R^2 := by
    intro i
    dsimp [lo, selected]
    rw [unitPoint_two_pi_turn]
    exact cell_distance_le h.covering (C.arc_endpoints (pick i)).1
  have hhigh : ∀ i, sqDist (Wheel.RelativeBoundaryAngle.unitPoint (hi i)) (selected i) ≤ R^2 := by
    intro i
    dsimp [hi, selected]
    rw [unitPoint_two_pi_turn]
    exact cell_distance_le h.covering (C.arc_endpoints (pick i)).2
  have hdisjoint : ∀ i j, i ≠ j → CircleInteriorsDisjoint (lo i) (hi i) (lo j) (hi j) := by
    intro i j hij u hu v hv
    have hu' : u/(2*Real.pi) ∈
        Set.Ioo (C.turns (pick i).castSucc) (C.turns (pick i).succ) := by
      constructor
      · apply (lt_div_iff₀ hpi).mpr
        simpa [lo, mul_comm] using hu.1
      · apply (div_lt_iff₀ hpi).mpr
        simpa [hi, mul_comm] using hu.2
    have hv' : v/(2*Real.pi) ∈
        Set.Ioo (C.turns (pick j).castSucc) (C.turns (pick j).succ) := by
      constructor
      · apply (lt_div_iff₀ hpi).mpr
        simpa [lo, mul_comm] using hv.1
      · apply (div_lt_iff₀ hpi).mpr
        simpa [hi, mul_comm] using hv.2
    simpa only [boundaryPoint_div_two_pi] using
      C.open_arcs_point_disjoint (hpick.ne hij) hu' hv'
  have hpacked := three_disk_cluster_half_lengths_le selected lo hi
    h.covering.1 hR hord hshort hp hlow hhigh hdisjoint
  have hid : ((hi 0-lo 0)+(hi 1-lo 1)+(hi 2-lo 2))/2 =
      C.halfArc (pick 0)+C.halfArc (pick 1)+C.halfArc (pick 2) := by
    dsimp [hi, lo, RadialBoundaryCycle.BoundaryCycle.halfArc]
    ring
  rwa [hid] at hpacked

private theorem sum_le_three_and_rest {m : ℕ}
    (f : Fin m → ℝ) {a : ℝ} (hf : ∀ i, f i ≤ a)
    (i j k : Fin m) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∑ l, f l) ≤ f i+f j+f k+((m : ℝ)-3)*a := by
  have hpoint (l : Fin m) : f l ≤ a +
      (if l=i then f i-a else 0) + (if l=j then f j-a else 0) +
      (if l=k then f k-a else 0) := by
    by_cases hli : l=i
    · subst l
      simp only [ite_true, ite_eq_right hij, ite_eq_right hik]
      linarith
    by_cases hlj : l=j
    · subst l
      simp only [ite_eq_right (Ne.symm hij), ite_true, ite_eq_right hjk]
      linarith
    by_cases hlk : l=k
    · subst l
      simp only [ite_eq_right (Ne.symm hik), ite_eq_right (Ne.symm hjk), ite_true]
      linarith
    · simpa only [ite_eq_right hli, ite_eq_right hlj, ite_eq_right hlk, add_zero] using hf l
  calc
    _ ≤ ∑ l : Fin m, (a + (if l=i then f i-a else 0) +
        (if l=j then f j-a else 0) + (if l=k then f k-a else 0)) :=
      Finset.sum_le_sum (fun l _ => hpoint l)
    _ = (m : ℝ)*a + (f i-a) + (f j-a) + (f k-a) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp
    _ = _ := by ring

/-- The actual physical outer-triple exclusion follows from the capacity
inequality.  Its input indices are arbitrary members of the full boundary
cell set, not selected entries of a candidate face table. -/
theorem boundary_triple_impossible
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R < 1/2)
    (hbudget : ((C.count : ℝ)-3)*Real.arcsin R + Real.arcsin (2*R) < Real.pi)
    (i j k : Fin n) (hi : i ∈ unitBoundaryCells centers)
    (hj : j ∈ unitBoundaryCells centers) (hk : k ∈ unitBoundaryCells centers)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (p : Point) :
    ¬ (sqDist p (centers i) ≤ R^2 ∧ sqDist p (centers j) ≤ R^2 ∧
      sqDist p (centers k) ≤ R^2) := by
  intro hp
  obtain ⟨a, ha⟩ := (C.owner_range i).1 hi
  obtain ⟨b, hb⟩ := (C.owner_range j).1 hj
  obtain ⟨c, hc⟩ := (C.owner_range k).1 hk
  have hab : a ≠ b := by intro heq; exact hij (ha.symm.trans ((congrArg C.owner heq).trans hb))
  have hbc : b ≠ c := by intro heq; exact hjk (hb.symm.trans ((congrArg C.owner heq).trans hc))
  have hac : a ≠ c := by intro heq; exact hik (ha.symm.trans ((congrArg C.owner heq).trans hc))
  let pick : Fin 3 → Fin C.count := ![a,b,c]
  have hpick : Function.Injective pick := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [pick]
  have hpoint : ∀ x, sqDist p (centers (C.owner (pick x))) ≤ R^2 := by
    intro x
    fin_cases x
    · simpa [pick, ha] using hp.1
    · simpa [pick, hb] using hp.2.1
    · simpa [pick, hc] using hp.2.2
  have hcluster := actual_three_arc_cluster_bound C h hR pick hpick hpoint
  have hrest := sum_le_three_and_rest C.halfArc
    (C.halfArc_le_arcsin h hR) a b c hab hac hbc
  rw [C.halfArc_sum] at hrest
  have hcluster' : C.halfArc a+C.halfArc b+C.halfArc c ≤ Real.arcsin (2*R) := by
    simpa [pick] using hcluster
  linarith

theorem no_triple_away_from_unique_interior
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R < 1/2)
    (central : Fin n) (houter : ∀ i, i ≠ central → i ∈ unitBoundaryCells centers)
    (hbudget : ((C.count : ℝ)-3)*Real.arcsin R + Real.arcsin (2*R) < Real.pi) :
    NoTripleAwayFrom centers R central := by
  intro i j k hij hjk hik hic hjc hkc p
  exact boundary_triple_impossible C h hR hbudget i j k
    (houter i hic) (houter j hjc) (houter k hkc) hij hjk hik p

/-- The verified arc budgets give the real wheel class of any smaller cover,
including its original unique interior label and absence of exterior triples. -/
theorem strict_cover_normalized_wheel_class
    {n : ℕ} (hn : 2 ≤ n) {centers : Fin n → Point} {r R : ℝ}
    (hc : covers n centers r) (hr : r < R) (hR : R < 1 / 2)
    (countBudget : ((n-2 : ℕ) : ℝ) * Real.arcsin R < Real.pi)
    (tripleBudget : (((n-1 : ℕ) : ℝ)-3)*Real.arcsin R + Real.arcsin (2*R) < Real.pi) :
    ∃ (σ : ℝ) (moved : Fin n → Point) (C : BoundaryCycle moved) (central : Fin n),
      r < σ ∧ σ < R ∧ covers n moved σ ∧ NormalizedCover moved R ∧
      C.count = n-1 ∧
      (∀ i, i ∈ unitBoundaryCells moved ↔ i ≠ central) ∧
      NoTripleAwayFrom moved R central := by
  obtain ⟨σ, moved, hrσ, hσR, hcover, hnorm⟩ :=
    strict_cover_has_fixed_radial_general_position hc hr (by linarith [hR])
  obtain ⟨C⟩ := boundaryCycle_exists hnorm hR
  have hcount := boundary_count_eq_pred hn C hnorm hR countBudget
  obtain ⟨central, hlabels⟩ := exists_unique_interior_label hn C hnorm hR hcount
  have htriple := no_triple_away_from_unique_interior C hnorm hR central
    (fun i hi => (hlabels i).2 hi) (by simpa only [hcount] using tripleBudget)
  exact ⟨σ, moved, C, central, hrσ, hσR, hcover, hnorm, hcount, hlabels, htriple⟩

end
end DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialArcCapacity
