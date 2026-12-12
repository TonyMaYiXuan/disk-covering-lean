module

public import DiskCovering.N30.Lower.Classification.SwitchAngle
public import DiskCovering.N30.Lower.Classification.AngleSupport
public import DiskCovering.N30.Lower.Classification.FaceArea

@[expose] public section

namespace DiskCovering.N30.Lower.Classification
open Root (upperRadius upperRadiusQ)
open Geometry.Radial (RadialStrictVoronoiCover reduce_strict_radial_voronoi_cover)
open Geometry.Basic (cross)
open DiskCovering.Proof (NoStrictCover lower_bound_of_no_strict_cover)

open scoped BigOperators

/-- Sum a rational affine support on the actual owner cycle and the area cap on its true faces. -/
theorem priced_boundary_flux {m q : ℚ} {d : ℕ} (hc : AngleSupport.check m q d 0 (1/2) = true)
    (hm : 1 ≤ m) (hq : 0 ≤ q) {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) :
    (m : ℝ) * (2 * Real.pi) ≤
      (∑ i, cross (D.center (D.boundary.owner i))
        (D.center (D.boundary.owner (D.boundary.next i)))) + (D.B : ℝ)*(q : ℝ) := by
  let p := fun i : Fin D.B => D.center (D.boundary.owner i)
  let g := fun i : Fin D.B => Geometry.Basic.SignedAngle.value (p i) (p (D.boundary.next i))
  have localBound (i : Fin D.B) : (m : ℝ) * g i ≤
      cross (p i) (p (D.boundary.next i)) + (q : ℝ) := by
    obtain ⟨hg, hh, h1, hgeo, hcross⟩ := switch_angle_budget D hU i
    exact (AngleSupport.affine_support hc hm hq hg hh h1 hgeo).trans_eq
      (congrArg (fun x : ℝ => x + (q : ℝ)) hcross.symm)
  have hturn := Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one D.boundary D.normalizedCover D.rho_half
  change (∑ i : Fin D.B, g i / (2*Real.pi)) = 1 at hturn
  rw [← Finset.sum_div] at hturn
  have hsum : ∑ i, g i = 2*Real.pi := by
    simpa only [one_mul] using (div_eq_iff (by positivity : 2*Real.pi ≠ 0)).mp hturn
  have hfloor := Finset.sum_le_sum (s := Finset.univ) (fun i _ => localBound i)
  rw [← Finset.mul_sum, hsum, Finset.sum_add_distrib] at hfloor
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hfloor
  exact hfloor

theorem priced_raw_diagram_area {m q : ℚ} {d : ℕ} (hc : AngleSupport.check m q d 0 (1/2) = true)
    (hm : 1 ≤ m) (hq : 0 ≤ q) {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) :
    (m : ℝ) * (2 * Real.pi) ≤
      (D.faces.card : ℝ) * ((13/5 : ℝ)*D.rho^2) + (D.B : ℝ)*(q : ℝ) :=
  (priced_boundary_flux hc hm hq D hU).trans (add_le_add (outer_area_cap D) le_rfl)

theorem priced_diagram_area {m q : ℚ} {d : ℕ} (hc : AngleSupport.check m q d 0 (1/2) = true)
    (hm : 1 ≤ m) (hq : 0 ≤ q) {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) :
    (m : ℝ) * (2 * Real.pi) ≤
      (D.faces.card : ℝ) * (AngleSupport.charge : ℝ) + (D.B : ℝ)*(q : ℝ) := by
  have hcost : (13/5 : ℝ)*D.rho^2 ≤ (AngleSupport.charge : ℝ) := by
    change _ ≤ ((13/5*upperRadiusQ^2 : ℚ) : ℝ)
    push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ D.radius_nonneg hU.le 2) (by norm_num)
  exact (priced_raw_diagram_area hc hm hq D hU).trans
    (add_le_add (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg D.faces.card)) le_rfl)

theorem diagram_area_budget {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) :
    (AngleSupport.slope : ℝ) * (2 * Real.pi) ≤
      ((D.faces.card : ℝ) + (D.B : ℝ)) * (AngleSupport.charge : ℝ) := by
  rw [add_mul]
  exact priced_diagram_area AngleSupport.checked (by norm_num [AngleSupport.slope])
    (by norm_num [AngleSupport.charge, upperRadiusQ]) D hU

/-- A putative 29-center diagram cannot have precisely fifteen boundary owners. -/
theorem thirty_le_of_fifteen {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (hb : D.B = 15) : 30 ≤ D.m := by
  by_contra! hn
  have he := (diagram_faces D).2
  have hf : D.faces.card ≤ 41 := by omega
  have hf' : (D.faces.card : ℝ) ≤ 41 := by exact_mod_cast hf
  have hp := priced_diagram_area AngleSupport.fifteen_checked
    (by norm_num [AngleSupport.fifteenSlope]) (by norm_num [AngleSupport.fifteenCharge]) D hU
  rw [hb] at hp
  have hcost := mul_le_mul_of_nonneg_right hf'
    (by norm_num [AngleSupport.charge, upperRadiusQ] : 0 ≤ (AngleSupport.charge : ℝ))
  have hpi := Real.pi_gt_d4
  norm_num [AngleSupport.fifteenSlope,AngleSupport.fifteenCharge,AngleSupport.charge,upperRadiusQ] at hp hcost
  linarith only [hp,hcost,hpi]

theorem actual_count_ge_twenty_nine {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) : 29 ≤ D.m := by
  by_contra! hn
  have he := (diagram_faces D).2
  have hN : D.faces.card + D.B ≤ 54 := by omega
  have hcast : (D.faces.card : ℝ)+(D.B : ℝ) ≤ 54 := by exact_mod_cast hN
  have hq : (0 : ℝ) ≤ (AngleSupport.charge : ℝ) := by norm_num [AngleSupport.charge,upperRadiusQ]
  have hprice : 54*(AngleSupport.charge : ℝ) < (AngleSupport.slope : ℝ)*(2*Real.pi) := by
    have hp := Real.pi_gt_d4
    norm_num [AngleSupport.charge,AngleSupport.slope,upperRadiusQ] ; linarith only [hp]
  exact (not_lt_of_ge ((diagram_area_budget D hU).trans (mul_le_mul_of_nonneg_right hcast hq))) hprice

/-- Covers of any cardinality up through 28 are excluded at the common rational
comparison threshold, prior to classification of the two remaining cardinalities. -/
theorem no_strict_cover_le_twenty_eight {n : ℕ} (hn : n ≤ 28) : NoStrictCover n upperRadius := by
  intro c r hc hr
  obtain ⟨D, _⟩ := reduce_strict_radial_voronoi_cover hc hr (by norm_num [upperRadius,upperRadiusQ])
  have hN := actual_count_ge_twenty_nine D D.rho_lt
  have hbudget := D.within_budget
  omega

/-- Absolute radius obstruction on the entire original admissible cardinality interval.
The right side uses the actual radius on every face and charges only boundary arcs at U. -/
theorem no_cover_below_41_200 {n : ℕ} (hn : n ≤ 30) : NoStrictCover n (41/200) := by
  intro c r hc hr
  obtain ⟨D, _⟩ := reduce_strict_radial_voronoi_cover hc hr (by norm_num)
  have hU := D.rho_lt.trans (show (41/200 : ℝ) < upperRadius by norm_num [upperRadius, upperRadiusQ])
  have hp := priced_raw_diagram_area AngleSupport.checked (by norm_num [AngleSupport.slope])
    (by norm_num [AngleSupport.charge,upperRadiusQ]) D hU
  have he := (diagram_faces D).2
  have howners := (owner_budget D hU).2
  have hn' := D.within_budget
  have hb : (D.B : ℝ) ≤ 21 := by exact_mod_cast (show D.B ≤ 21 by omega)
  have hf : (D.faces.card : ℝ) + (D.B : ℝ) ≤ 58 := by
    exact_mod_cast (show D.faces.card + D.B ≤ 58 by omega)
  have hlocal := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ D.radius_nonneg D.rho_lt.le 2) (show (0 : ℝ) ≤ 13/5 by norm_num)
  have hface := mul_le_mul_of_nonneg_left hlocal (Nat.cast_nonneg D.faces.card)
  have hpi := Real.pi_gt_d4
  norm_num [AngleSupport.slope,AngleSupport.charge,upperRadiusQ] at hp
  norm_num at hface
  linarith only [hf,hb,hp,hface,hpi]

theorem fifth_lt_attained_radius {n : ℕ} (hn : n ≤ 30) {c : Fin n → Point}
    (hcov : covers n c (optimalRadius n)) : (1/5 : ℝ) < optimalRadius n :=
  (show (1/5 : ℝ) < 41/200 by norm_num).trans_le
    (lower_bound_of_no_strict_cover (no_cover_below_41_200 hn) ⟨c,hcov⟩)

end DiskCovering.N30.Lower.Classification
