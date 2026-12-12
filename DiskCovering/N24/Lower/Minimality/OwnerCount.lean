module

public import DiskCovering.Energy.Analytic.RadialBoundaryArcBounds
public import DiskCovering.Geometry.Circle.CircleSampleCount
public import DiskCovering.Geometry.Circle.UnitCircleCover
public import DiskCovering.Exact.Interval.InverseTrigUpper
meta import DiskCovering.Energy.Analytic.RadialBoundaryArcBounds
meta import DiskCovering.Geometry.Circle.CircleSampleCount
meta import DiskCovering.Geometry.Circle.UnitCircleCover
meta import DiskCovering.Exact.Interval.InverseTrigUpper

@[expose] public section

/-! Radius and cardinality estimates on the actual normalized N24 competitor.
The radius-1/2 test circle separates both the boundary owners and a disk
serving the origin from the disks needed for the angular capacity estimate. -/
namespace DiskCovering.N24.Lower.Minimality
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (sqNorm)
open Geometry.UnitDiskVoronoi
open scoped BigOperators

def comparisonQ : ℚ := 245301651 / 1000000000
noncomputable def comparisonRadius : ℝ := (comparisonQ : ℝ)

theorem comparison_lt_quarter : comparisonRadius < 1 / 4 := by
  norm_num [comparisonRadius, comparisonQ]

section

theorem asin_comparison_check :
    Exact.Interval.InverseTrigUpper.asinCheck comparisonQ (1/4) = true := by native_decide

theorem thirteen_le_boundary {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hρ : D.rho ≤ comparisonRadius) : 13 ≤ D.B := by
  have ha : Real.arcsin D.rho ≤ 1/4 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      Exact.Interval.InverseTrigUpper.asin_sound asin_comparison_check hρ
  have he (k : Fin D.B) : D.halfArc k ≤ 1/4 := by
    have h := Real.arcsin_le_arcsin (D.halfArc_sine_le k)
    rw [Real.arcsin_sin (by linarith [D.halfArc_pos k, Real.pi_pos])
      (by linarith [D.halfArc_lt_pi_div_six k, Real.pi_pos])] at h
    exact h.trans ha
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun (k : Fin D.B) _ => he k)
  rw [D.halfArc_sum] at hs
  have hp : Real.pi ≤ (D.B : ℝ) * (1/4) := by simpa [nsmul_eq_mul] using hs
  by_contra h
  have hb : D.B ≤ 12 := by omega
  have hb' : (D.B : ℝ) ≤ 12 := by exact_mod_cast hb
  linarith [Real.pi_gt_three]

private theorem separation {p x : Point} (hp : sqNorm p = 1) (hx : sqNorm x = 1/4) :
    1/4 ≤ sqDist p x := by
  dsimp [sqNorm, sqDist] at *
  nlinarith [sq_nonneg (p.1-2*x.1), sq_nonneg (p.2-2*x.2)]

private theorem owner_touches {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {i : Fin D.m} (hi : i ∈ D.boundaryOwners) :
    ∃ p, sqNorm p = 1 ∧ sqDist p (D.center i) ≤ D.rho^2 := by
  obtain ⟨k, hk⟩ := (D.owner_iff i).mp hi
  refine ⟨boundaryPoint (D.boundary.turns k.castSucc), boundaryPoint_sqNorm _, ?_⟩
  rw [← hk]
  exact (D.anchor_rods k).1

theorem eight_le_interior {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hρ : D.rho ≤ comparisonRadius) : 8 ≤ D.interiorSites.card := by
  classical
  have hr := D.radius_nonneg
  have hq := hρ.trans_lt comparison_lt_quarter
  have hs : 4 * D.rho^2 < 1/4 := by
    nlinarith [mul_pos (sub_pos.mpr hq) (by linarith : 0 < (1/4 : ℝ) + D.rho)]
  obtain ⟨i₀, hi₀⟩ := D.covering.2 (0,0) (by norm_num [inUnitDisk,sqDist])
  have hinner : i₀ ∈ D.interiorSites := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hboundary
    obtain ⟨p, hp, hdist⟩ := owner_touches D hboundary
    have h := Geometry.Circle.CircleSampleCount.same_disk_distance hdist hi₀
    have e : sqDist p (0,0) = 1 := by simpa [sqDist,sqNorm] using hp
    linarith
  let T := D.interiorSites.erase i₀
  let c : {i // i ∈ T} → Point := fun i => (2*(D.center i.val).1, 2*(D.center i.val).2)
  have hc (q : Point) (hunit : sqNorm q = 1) :
      ∃ j, sqDist q (c j) ≤ (2*D.rho)^2 := by
    let x : Point := (q.1/2,q.2/2)
    have hx : sqNorm x = 1/4 := by
      dsimp [sqNorm,x] at hunit ⊢
      nlinarith
    have hxD : inUnitDisk x := by
      change sqDist x (0,0) ≤ 1
      simpa [sqDist,sqNorm] using (show sqNorm x ≤ 1 by linarith)
    obtain ⟨j,hj⟩ := D.covering.2 x hxD
    have hji : j ≠ i₀ := by
      intro h
      rw [h] at hj
      have ha := Geometry.Circle.CircleSampleCount.same_disk_distance hj hi₀
      have he : sqDist x (0,0) = 1/4 := by simpa [sqDist,sqNorm] using hx
      linarith
    have hjo : j ∈ D.interiorSites := by
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hb
      obtain ⟨p, hp, hdist⟩ := owner_touches D hb
      have ha := Geometry.Circle.CircleSampleCount.same_disk_distance hdist hj
      linarith [separation hp hx]
    refine ⟨⟨j, Finset.mem_erase.mpr ⟨hji,hjo⟩⟩, ?_⟩
    dsimp [c,x,sqDist] at hj ⊢
    nlinarith
  have hsum := Geometry.Circle.UnitCircleCover.one_le_sum_arcsin c (fun _ => 2*D.rho)
    (fun _ => by linarith) (fun _ => by linarith) hc
  have hcount : 1 ≤ (T.card : ℝ) * (Real.arcsin (2*D.rho)/Real.pi) := by
    simpa [nsmul_eq_mul] using hsum
  have hangle : Real.arcsin (2*D.rho) < Real.pi/6 := by
    by_contra! h
    have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ Real.pi/6)
      (Real.arcsin_le_pi_div_two _) h
    rw [Real.sin_pi_div_six, Real.sin_arcsin (by linarith) (by linarith)] at hsin
    linarith
  have ha0 : 0 ≤ Real.arcsin (2*D.rho) := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin (by linarith : 0 ≤ 2*D.rho)
  have ht : 7 ≤ T.card := by
    by_contra hh
    have ht' : (T.card : ℝ) ≤ 6 := by exact_mod_cast (show T.card ≤ 6 by omega)
    rw [← mul_div_assoc, le_div_iff₀ Real.pi_pos, one_mul] at hcount
    have hle := mul_le_mul_of_nonneg_right ht' ha0
    linarith
  have he : T.card = D.interiorSites.card-1 := Finset.card_erase_of_mem hinner
  omega

theorem boundary_plus_eight_le {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hρ : D.rho ≤ comparisonRadius) : D.B+8 ≤ D.m := by
  have he := eight_le_interior D hρ
  have hc := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  omega

end
end DiskCovering.N24.Lower.Minimality
