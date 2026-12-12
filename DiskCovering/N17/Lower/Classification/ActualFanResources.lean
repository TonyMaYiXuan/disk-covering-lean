module

public import DiskCovering.N17.Lower.Classification.ActualGuardCount
public import DiskCovering.N17.Lower.Classification.RodSemantics
public import DiskCovering.Geometry.FiniteComplex.FiniteIntervalPacking

@[expose] public section

/-! Genuine boundary resources for arbitrary mixed fans.

All selected responsibility arcs belong to the same actual boundary
partition. A common inner neighbour supplies one common short footprint;
finite interval packing, rather than pairwise diameter, bounds the sum.
This theorem is valid before positive fan lengths or an ear count have
been established.
-/

namespace DiskCovering.N17.Lower.Classification
open DiskCovering.Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.AngleIncrement
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialArcCapacity
open DiskCovering.Geometry.Radial.BoundaryArcCapacity DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
open DiskCovering.Geometry.Radial.BoundaryDirectionCap
open DiskCovering.Geometry.Wheel.PolarChordDistance
open scoped BigOperators

noncomputable section

namespace ActualFanResources
open DiskCovering.Geometry.Basic (length)

private theorem unitPoint_eq_of_polar_eq {p : Point} {R φ ψ : ℝ}
    (hR : R ≠ 0) (hp : p = polarPoint R φ) (hq : p = polarPoint R ψ) :
    unitPoint φ = unitPoint ψ := by
  have h := hp.symm.trans hq
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change R * Real.cos φ = R * Real.cos ψ at hx
  change R * Real.sin φ = R * Real.sin ψ at hy
  have hx' := mul_left_cancel₀ hR hx
  have hy' := mul_left_cancel₀ hR hy
  apply Prod.ext
  · simpa [unitPoint, polarPoint] using hx'
  · simpa [unitPoint, polarPoint] using hy'

private theorem unitPoint_add_eq {φ ψ : ℝ}
    (h : unitPoint φ = unitPoint ψ) (x : ℝ) :
    unitPoint (x + φ) = unitPoint (x + ψ) := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [unitPoint, polarPoint, one_mul] at hx hy
  apply Prod.ext <;> simp [unitPoint, polarPoint, Real.cos_add, Real.sin_add, hx, hy]

/-- Arbitrarily many genuine disjoint short circular arcs in one disk
have total half-length at most its angular half-width. -/
theorem finite_arc_half_lengths_le {ι : Type*} (S : Finset ι) {p : Point} {r : ℝ}
    (lo hi : ι → ℝ) (hr0 : 0 ≤ r) (hrhalf : r < 1 / 2)
    (hord : ∀ i ∈ S, lo i < hi i)
    (hshort : ∀ i ∈ S, hi i - lo i ≤ Real.pi / 3)
    (hlo : ∀ i ∈ S, sqDist p (unitPoint (lo i)) ≤ 4 * r^2)
    (hhi : ∀ i ∈ S, sqDist p (unitPoint (hi i)) ≤ 4 * r^2)
    (hdisjoint : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      CircleInteriorsDisjoint (lo i) (hi i) (lo j) (hi j)) :
    (∑ i ∈ S, (hi i - lo i)) / 2 ≤ Real.arcsin (2 * r) := by
  classical
  have hb0 : 0 ≤ Real.arcsin (2 * r) := by
    have h := Real.arcsin_le_arcsin (show 0 ≤ 2 * r by positivity)
    simpa only [Real.arcsin_zero] using h
  by_cases hempty : S = ∅
  · simp [hempty, hb0]
  obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  let φ : ι → ℝ := fun i => angleLift p (lo i)
  let l : ι → ℝ := fun i => lo i - φ i
  let h : ι → ℝ := fun i => hi i - φ i
  have hR : 0 < length p :=
    length_pos_of_projection (projection_pos_of_close hr0 hrhalf (hlo i₀ hi₀))
  have hrep (i : ι) (hiS : i ∈ S) : p = polarPoint (length p) (φ i) :=
    angleLift_represents (projection_pos_of_close hr0 hrhalf (hlo i hiS))
  have hcap (i : ι) (hiS : i ∈ S) :
      -Real.arcsin (2 * r) ≤ l i ∧ l i < h i ∧ h i ≤ Real.arcsin (2 * r) := by
    obtain ⟨hL, hH⟩ := endpoint_cap_same_lift hr0 hrhalf (hord i hiS).le
      (hshort i hiS) (hlo i hiS) (hhi i hiS)
    exact ⟨hL, by dsimp [l, h]; linarith [hord i hiS], hH⟩
  have horder (i : ι) (hiS : i ∈ S) (j : ι) (hjS : j ∈ S) (hij : i ≠ j) :
      h i ≤ l j ∨ h j ≤ l i := by
    apply DiskCovering.Geometry.FiniteComplex.FiniteIntervalPacking.interval_order_of_disjoint
      (hcap i hiS).2.1 (hcap j hjS).2.1
    intro x hxi hxj
    have heq := unitPoint_eq_of_polar_eq (ne_of_gt hR) (hrep i hiS) (hrep j hjS)
    have hpEq := unitPoint_add_eq heq x
    apply hdisjoint i hiS j hjS hij (x + φ i) ?_ (x + φ j) ?_ hpEq
    · rcases hxi with ⟨hL, hH⟩
      constructor <;> dsimp [l, h] at hL hH <;> linarith
    · rcases hxj with ⟨hL, hH⟩
      constructor <;> dsimp [l, h] at hL hH <;> linarith
  have hpacked := DiskCovering.Geometry.FiniteComplex.FiniteIntervalPacking.sum_positive_lengths_le S l h
    (show -Real.arcsin (2 * r) ≤ Real.arcsin (2 * r) by linarith) hcap horder
  have he : (∑ i ∈ S, (h i - l i)) = ∑ i ∈ S, (hi i - lo i) := by
    apply Finset.sum_congr rfl
    intro i hiS
    dsimp [h, l]
    ring
  rw [he] at hpacked
  linarith

/-- The same footprint budget also admits zero responsibility arcs. -/
theorem finite_arc_half_lengths_le_nonneg {ι : Type*} (S : Finset ι)
    {p : Point} {r : ℝ} (lo hi : ι → ℝ) (hr0 : 0 ≤ r) (hrhalf : r < 1 / 2)
    (hord : ∀ i ∈ S, lo i ≤ hi i)
    (hshort : ∀ i ∈ S, hi i - lo i ≤ Real.pi / 3)
    (hlo : ∀ i ∈ S, sqDist p (unitPoint (lo i)) ≤ 4 * r^2)
    (hhi : ∀ i ∈ S, sqDist p (unitPoint (hi i)) ≤ 4 * r^2)
    (hdisjoint : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      CircleInteriorsDisjoint (lo i) (hi i) (lo j) (hi j)) :
    (∑ i ∈ S, (hi i - lo i)) / 2 ≤ Real.arcsin (2 * r) := by
  classical
  let P := S.filter (fun i => lo i < hi i)
  have hsub : P ⊆ S := Finset.filter_subset _ _
  have hp := finite_arc_half_lengths_le P lo hi hr0 hrhalf
    (fun i hi => (Finset.mem_filter.mp hi).2)
    (fun i hi => hshort i (hsub hi))
    (fun i hi => hlo i (hsub hi)) (fun i hi => hhi i (hsub hi))
    (fun i hi j hj hij => hdisjoint i (hsub hi) j (hsub hj) hij)
  have he : (∑ i ∈ P, (hi i - lo i)) = ∑ i ∈ S, (hi i - lo i) := by
    apply Finset.sum_subset hsub
    intro i hiS hiP
    have hn : ¬lo i < hi i := by
      intro hlt
      exact hiP (Finset.mem_filter.mpr ⟨hiS, hlt⟩)
    linarith [hord i hiS]
  rwa [he] at hp

theorem three_radius_arcsin_lt {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ structuralUpper) :
    Real.arcsin (3 * ρ) < Real.pi * (3533 / 10000 : ℝ) := by
  have hsin : 3 * structuralUpper < Real.sin (Real.pi * (3533 / 10000 : ℝ)) := by
    have h := DiskCovering.N17.Lower.Classification.DirectCertificate.six_sine_margin
    norm_num at h ⊢
    linarith
  have hdom : 3 * ρ ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith [structuralUpper_lt_third]
  have harg : Real.pi * (3533 / 10000 : ℝ) ∈
      Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> nlinarith [Real.pi_pos]
  apply (Real.arcsin_lt_iff_lt_sin hdom harg).mpr
  linarith

end ActualFanResources

namespace PreparedCover
open DiskCovering.Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle vsub)

open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialArcCapacity
open DiskCovering.N17.Lower.Classification.ActualFanResources

variable {ρ : ℝ} (G : PreparedCover ρ)

/-- A subset of actual boundary owners adjacent to one common inner
point consumes less than C6 of the actual boundary partition. -/
theorem common_neighbor_arc_budget (S : Finset (Fin G.boundary.count)) (v : Point)
    (hclose : ∀ i ∈ S, length (vsub v (G.centers (G.boundary.owner i))) ≤ 2 * ρ) :
    (∑ i ∈ S, G.arc i) < (3533 / 10000 : ℝ) := by
  have hρ0 := G.radius_nonneg
  let lo : Fin G.boundary.count → ℝ := fun i => 2 * Real.pi * G.boundary.turns i.castSucc
  let hi : Fin G.boundary.count → ℝ := fun i => 2 * Real.pi * G.boundary.turns i.succ
  have hπ : 0 < 2 * Real.pi := by positivity
  have hr0 : 0 ≤ 3 * ρ / 2 := by positivity
  have hrhalf : 3 * ρ / 2 < 1 / 2 := by
    have hu := G.radius_upper.trans structuralUpper_lt_third
    linarith
  have hord (i : Fin G.boundary.count) (hiS : i ∈ S) : lo i < hi i := by
    exact mul_lt_mul_of_pos_left (G.boundary.turns_strict i.castSucc_lt_succ) hπ
  have hshort (i : Fin G.boundary.count) (hiS : i ∈ S) : hi i - lo i ≤ Real.pi / 3 := by
    have ha := G.arc_lt_cap i
    dsimp [lo, hi, arc] at *
    norm_num [arcTurnCap] at ha
    nlinarith [Real.pi_pos]
  have hanchor (i : Fin G.boundary.count) (hiS : i ∈ S) (a : Point)
      (ha : length (vsub a (G.centers (G.boundary.owner i))) ≤ ρ) :
      sqDist v a ≤ 4 * (3 * ρ / 2)^2 := by
    have ht := length_vsub_triangle v (G.centers (G.boundary.owner i)) a
    rw [length_vsub_swap (G.centers (G.boundary.owner i)) a] at ht
    have hh : length (vsub v a) ≤ 3 * ρ := by linarith [hclose i hiS]
    have hsq := length_sq (vsub v a)
    change length (vsub v a)^2 = sqDist v a at hsq
    nlinarith [length_nonneg (vsub v a), G.radius_nonneg]
  have hlo (i : Fin G.boundary.count) (hiS : i ∈ S) :
      sqDist v (unitPoint (lo i)) ≤ 4 * (3 * ρ / 2)^2 := by
    dsimp [lo]
    rw [unitPoint_two_pi_turn]
    exact hanchor i hiS _ (G.cell_rod (G.boundary.arc_endpoints i).1)
  have hhi (i : Fin G.boundary.count) (hiS : i ∈ S) :
      sqDist v (unitPoint (hi i)) ≤ 4 * (3 * ρ / 2)^2 := by
    dsimp [hi]
    rw [unitPoint_two_pi_turn]
    exact hanchor i hiS _ (G.cell_rod (G.boundary.arc_endpoints i).2)
  have hdisjoint (i : Fin G.boundary.count) (hiS : i ∈ S)
      (j : Fin G.boundary.count) (hjS : j ∈ S) (hij : i ≠ j) :
      CircleInteriorsDisjoint (lo i) (hi i) (lo j) (hi j) := by
    intro u hu w hw
    have hu' : u / (2 * Real.pi) ∈
        Set.Ioo (G.boundary.turns i.castSucc) (G.boundary.turns i.succ) := by
      constructor
      · apply (lt_div_iff₀ hπ).mpr
        simpa [lo, mul_comm] using hu.1
      · apply (div_lt_iff₀ hπ).mpr
        simpa [hi, mul_comm] using hu.2
    have hw' : w / (2 * Real.pi) ∈
        Set.Ioo (G.boundary.turns j.castSucc) (G.boundary.turns j.succ) := by
      constructor
      · apply (lt_div_iff₀ hπ).mpr
        simpa [lo, mul_comm] using hw.1
      · apply (div_lt_iff₀ hπ).mpr
        simpa [hi, mul_comm] using hw.2
    simpa only [boundaryPoint_div_two_pi] using
      G.boundary.open_arcs_point_disjoint hij hu' hw'
  have hcap := finite_arc_half_lengths_le S lo hi hr0 hrhalf hord hshort hlo hhi hdisjoint
  have he : (∑ i ∈ S, (hi i - lo i)) = 2 * Real.pi * (∑ i ∈ S, G.arc i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hiS
    dsimp [hi, lo, arc]
    ring
  rw [he, show 2 * (3 * ρ / 2) = 3 * ρ by ring] at hcap
  have hasin := three_radius_arcsin_lt G.radius_nonneg G.radius_upper.le
  nlinarith [hcap, hasin, Real.pi_pos]

/-- Six different boundary neighbours already exhaust too much of the
remaining twelve-owner circle. This proves a geometric degree bound
before any fan parametrization. -/
theorem common_neighbor_card_le_five (hB : G.boundary.count = 12)
    (S : Finset (Fin G.boundary.count)) (v : Point)
    (hclose : ∀ i ∈ S, length (vsub v (G.centers (G.boundary.owner i))) ≤ 2 * ρ) :
    S.card ≤ 5 := by
  classical
  by_contra hn
  have hS : 6 ≤ S.card := by omega
  let other := (Finset.univ : Finset (Fin G.boundary.count)) \ S
  have hcard : other.card ≤ 6 := by
    dsimp [other]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
    simp only [Finset.card_univ, Fintype.card_fin, hB]
    omega
  have hother : (∑ i ∈ other, G.arc i) ≤ 6 * arcTurnCap := by
    calc
      _ ≤ ∑ _i ∈ other, arcTurnCap := Finset.sum_le_sum (fun i _ => (G.arc_lt_cap i).le)
      _ = (other.card : ℝ) * arcTurnCap := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num [arcTurnCap])
  have hsum : (∑ i ∈ other, G.arc i) + (∑ i ∈ S, G.arc i) = 1 := by
    dsimp [other]
    rw [Finset.sum_sdiff (Finset.subset_univ S)]
    exact G.arc_sum
  have hcap := G.common_neighbor_arc_budget S v hclose
  norm_num [arcTurnCap] at hother
  linarith

end PreparedCover
end
end DiskCovering.N17.Lower.Classification
