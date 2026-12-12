module

public import DiskCovering.N23.Lower.Classification.BoundaryWindows
public import DiskCovering.Geometry.Circle.UnitCircleCover

@[expose] public section

/-! A group of actual boundary owners can be paid by one larger disk.
The groups need not be consecutive, and may overlap: their union is removed
only once.  This is a geometric replacement on the original unit circle,
not a replacement of the original Voronoi diagram or its face witnesses. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (gapCap gapCap_pos)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm unitDisk_iff vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le closest_cell_exists unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem unit_circle_owner (q : Point) (hq : sqNorm q = 1) :
    ∃ i : Fin D.B, sqDist q (D.center (D.boundary.owner i)) ≤ D.rho ^ 2 := by
  let : NeZero D.m := ⟨Nat.ne_of_gt D.positive⟩
  have hunit : inUnitDisk q := (unitDisk_iff q).mpr hq.le
  obtain ⟨a, ha⟩ := closest_cell_exists D.center q hunit
  have hb : a ∈ D.boundaryOwners := by
    change a ∈ unitBoundaryCells D.center
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hq, ha⟩
  obtain ⟨i, hi⟩ := (D.owner_iff a).mp hb
  refine ⟨i, ?_⟩
  rw [hi]
  exact cell_distance_le D.covering ha

def clusterUnion {k : ℕ} (S : Fin k → Finset (Fin D.B)) : Finset (Fin D.B) :=
  Finset.univ.biUnion S

theorem mem_clusterUnion {k : ℕ} (S : Fin k → Finset (Fin D.B)) (j : Fin D.B) :
    j ∈ D.clusterUnion S ↔ ∃ i, j ∈ S i := by
  simp only [clusterUnion, Finset.mem_biUnion, Finset.mem_univ, true_and]

/-- Exact union accounting for arbitrary fixed groups of physical owners. -/
theorem cluster_budget {k : ℕ} (S : Fin k → Finset (Fin D.B))
    (p : Fin k → Point) (R : Fin k → ℝ)
    (hR0 : ∀ i, 0 ≤ R i) (hR1 : ∀ i, R i < 1)
    (hclose : ∀ i j, j ∈ S i →
      length (vsub (D.center (D.boundary.owner j)) (p i)) + D.rho ≤ R i) :
    1 ≤ (∑ i, Real.arcsin (R i) / Real.pi) +
      ((D.B - (D.clusterUnion S).card : ℕ) : ℝ) *
        (Real.arcsin D.rho / Real.pi) := by
  let remaining := (Finset.univ : Finset (Fin D.B)) \ D.clusterUnion S
  let J := Fin k ⊕ {j // j ∈ remaining}
  let c : J → Point := Sum.elim p (fun j => D.center (D.boundary.owner j.val))
  let r : J → ℝ := Sum.elim R (fun _ => D.rho)
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j; cases j with
    | inl i => exact hR0 i
    | inr i => exact D.radius_nonneg
  have hr1 : ∀ j, r j < 1 := by
    intro j; cases j with
    | inl i => exact hR1 i
    | inr i => change D.rho < 1; linarith [D.rho_half]
  have hcover : ∀ q, sqNorm q = 1 → ∃ j, sqDist q (c j) ≤ (r j)^2 := by
    intro q hq
    obtain ⟨j, hj⟩ := D.unit_circle_owner q hq
    by_cases hmem : j ∈ D.clusterUnion S
    · obtain ⟨i, hi⟩ := (D.mem_clusterUnion S j).mp hmem
      refine ⟨Sum.inl i, ?_⟩
      change sqDist q (p i) ≤ (R i)^2
      have hjlen : length (vsub q (D.center (D.boundary.owner j))) ≤ D.rho :=
        length_le_of_sq_le D.radius_nonneg hj
      have ht := length_vsub_triangle q (D.center (D.boundary.owner j)) (p i)
      have he : length (vsub q (p i))^2 = sqDist q (p i) := length_sq _
      have hn := length_nonneg (vsub q (p i))
      have hh := hclose i j hi
      nlinarith [hR0 i]
    · refine ⟨Sum.inr ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmem⟩⟩, hj⟩
  have h := DiskCovering.Geometry.Circle.UnitCircleCover.one_le_sum_arcsin c r hr0 hr1 hcover
  have hcard : remaining.card = D.B - (D.clusterUnion S).card := by
    dsimp only [remaining]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
  simpa only [J, c, r, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, hcard] using h

theorem arcsin_radius_lt_cap : Real.arcsin D.rho / Real.pi < (gapCap : ℝ) := by
  apply (div_lt_iff₀ Real.pi_pos).2
  rw [mul_comm]
  apply (Real.arcsin_lt_iff_lt_sin
    (show D.rho ∈ Set.Icc (-1 : ℝ) 1 by
      constructor <;> linarith [D.radius_nonneg, D.rho_half])
    (show Real.pi * (gapCap : ℝ) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by
      have hc : (gapCap : ℝ) < 1/2 := by norm_num [gapCap]
      constructor <;> nlinarith [gapCap_pos, Real.pi_pos])).2
  exact D.rho_lt.trans U_lt_boundary_sine

theorem arcsin_two_radius_lt : Real.arcsin (2 * D.rho) / Real.pi < 1 / 6 := by
  apply (div_lt_iff₀ Real.pi_pos).2
  rw [mul_comm (1 / 6 : ℝ) Real.pi]
  apply (Real.arcsin_lt_iff_lt_sin
    (show 2 * D.rho ∈ Set.Icc (-1 : ℝ) 1 by
      constructor <;> linarith [D.radius_nonneg, D.rho_quarter])
    (show Real.pi * (1/6) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by
      constructor <;> nlinarith [Real.pi_pos])).2
  rw [show Real.pi * (1/6) = Real.pi/6 by ring, Real.sin_pi_div_six]
  linarith [D.rho_quarter]

theorem arcsin_three_radius_lt :
    Real.arcsin (3 * D.rho) / Real.pi < 27 / 100 := by
  apply (div_lt_iff₀ Real.pi_pos).2
  rw [mul_comm (27 / 100 : ℝ) Real.pi]
  apply (Real.arcsin_lt_iff_lt_sin
    (show 3 * D.rho ∈ Set.Icc (-1 : ℝ) 1 by
      constructor <;> linarith [D.radius_nonneg, D.rho_quarter])
    (show Real.pi * (27/100) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by
      constructor <;> nlinarith [Real.pi_pos])).2
  have h := six_rod_window_sine
  rw [show (2 * Real.pi * (27/100))/2 = Real.pi*(27/100) by ring] at h
  linarith [D.rho_lt]

theorem single_cluster_budget (S : Finset (Fin D.B)) (p : Point) (R : ℝ)
    (hR0 : 0 ≤ R) (hR1 : R < 1)
    (hclose : ∀ j ∈ S, length (vsub (D.center (D.boundary.owner j)) p) + D.rho ≤ R) :
    1 ≤ Real.arcsin R / Real.pi +
      ((D.B - S.card : ℕ) : ℝ) * (Real.arcsin D.rho / Real.pi) := by
  have h := D.cluster_budget (k := 1) (fun _ => S) (fun _ => p) (fun _ => R)
    (fun _ => hR0) (fun _ => hR1) (fun _ => hclose)
  simpa [clusterUnion] using h

theorem pair_cluster_budget (S T : Finset (Fin D.B)) (p q : Point) (R : ℝ)
    (hR0 : 0 ≤ R) (hR1 : R < 1)
    (hS : ∀ j ∈ S, length (vsub (D.center (D.boundary.owner j)) p) + D.rho ≤ R)
    (hT : ∀ j ∈ T, length (vsub (D.center (D.boundary.owner j)) q) + D.rho ≤ R) :
    1 ≤ 2 * (Real.arcsin R / Real.pi) +
      ((D.B - (S ∪ T).card : ℕ) : ℝ) * (Real.arcsin D.rho / Real.pi) := by
  have h := D.cluster_budget (k := 2) ![S,T] ![p,q] (fun _ => R)
    (fun _ => hR0) (fun _ => hR1) (by
      intro i; fin_cases i
      · exact hS
      · exact hT)
  have hu : D.clusterUnion ![S,T] = S ∪ T := by
    ext j
    rw [D.mem_clusterUnion, Finset.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (hj | hj)
      · exact ⟨0, hj⟩
      · exact ⟨1, hj⟩
  rw [hu] at h
  simpa [Fin.sum_univ_two, two_mul] using h

/-- Two disjoint actual OOO witnesses cannot occur at B=14. -/
theorem b14_no_disjoint_triples (hB : D.B = 14)
    (S T : Finset (Fin D.B)) (hS : S.card = 3) (hT : T.card = 3)
    (hdisj : Disjoint S T) (p q : Point)
    (hp : ∀ j ∈ S, length (vsub (D.center (D.boundary.owner j)) p) ≤ D.rho)
    (hq : ∀ j ∈ T, length (vsub (D.center (D.boundary.owner j)) q) ≤ D.rho) : False := by
  have h := D.pair_cluster_budget S T p q (2 * D.rho)
    (by linarith [D.radius_nonneg]) (by linarith [D.rho_quarter])
    (by intro j hj; linarith [hp j hj]) (by intro j hj; linarith [hq j hj])
  have hu : (S ∪ T).card = 6 := by rw [Finset.card_union_of_disjoint hdisj, hS, hT]
  rw [hu, hB] at h
  norm_num at h
  have h1 := D.arcsin_radius_lt_cap
  have h2 := D.arcsin_two_radius_lt
  norm_num [gapCap] at h1
  linarith

/-- A shared owner joins two OOO faces into five owners paid by radius 3ρ. -/
theorem b14_no_five_cluster (hB : D.B = 14) (S : Finset (Fin D.B))
    (hS : S.card = 5) (p : Point)
    (hp : ∀ j ∈ S, length (vsub (D.center (D.boundary.owner j)) p) ≤ 2 * D.rho) : False := by
  have h := D.single_cluster_budget S p (3 * D.rho)
    (by linarith [D.radius_nonneg]) (by linarith [D.rho_quarter])
    (by intro j hj; linarith [hp j hj])
  rw [hS, hB] at h
  norm_num at h
  have h1 := D.arcsin_radius_lt_cap
  have h3 := D.arcsin_three_radius_lt
  norm_num [gapCap] at h1
  linarith

/-- In B=15 two disjoint five-owner fans are impossible.  Overlapping fans
are deliberately not included in this statement. -/
theorem b15_no_disjoint_five_clusters (hB : D.B = 15)
    (S T : Finset (Fin D.B)) (hS : S.card = 5) (hT : T.card = 5)
    (hdisj : Disjoint S T) (p q : Point)
    (hp : ∀ j ∈ S, length (vsub (D.center (D.boundary.owner j)) p) ≤ 2 * D.rho)
    (hq : ∀ j ∈ T, length (vsub (D.center (D.boundary.owner j)) q) ≤ 2 * D.rho) : False := by
  have h := D.pair_cluster_budget S T p q (3 * D.rho)
    (by linarith [D.radius_nonneg]) (by linarith [D.rho_quarter])
    (by intro j hj; linarith [hp j hj]) (by intro j hj; linarith [hq j hj])
  have hu : (S ∪ T).card = 10 := by rw [Finset.card_union_of_disjoint hdisj, hS, hT]
  rw [hu, hB] at h
  norm_num at h
  have h1 := D.arcsin_radius_lt_cap
  have h3 := D.arcsin_three_radius_lt
  norm_num [gapCap] at h1
  linarith

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
