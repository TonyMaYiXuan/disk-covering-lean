module

public import DiskCovering.N6.Lower.Classification.Star.StarAngles
public import DiskCovering.N6.Lower.Classification.Star.StarProfile
public import DiskCovering.Geometry.Basic.Plane
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

/-!
Continuous exclusion from a single common point, three alternating central
arc midpoints, and the six actual arc half-widths.  Extracting these data
from a specific Voronoi face and boundary cycle is a separate theorem.
-/

namespace DiskCovering.N6.Lower.Classification.Star.StarObstruction
open Root (radius)
open Geometry.Basic (dot)

open DiskCovering.N6.Lower.Classification.Star.StarScalar DiskCovering.N6.Lower.Classification.Star.StarProfile
open scoped BigOperators
noncomputable section

theorem no_alternating_common_point
    (q e0 e1 e2 : Point) (a0 a1 a2 b0 b1 b2 : ℝ)
    (ha0 : a0 ∈ Set.Icc 0 alphaMax) (ha1 : a1 ∈ Set.Icc 0 alphaMax)
    (ha2 : a2 ∈ Set.Icc 0 alphaMax) (hb0 : b0 ∈ Set.Icc 0 alphaMax)
    (hb1 : b1 ∈ Set.Icc 0 alphaMax) (hb2 : b2 ∈ Set.Icc 0 alphaMax)
    (hsum : a0+a1+a2+b0+b1+b2 = Real.pi)
    (hprojection0 : barrier a0 - radius ≤ dot q e0)
    (hprojection1 : barrier a1 - radius ≤ dot q e1)
    (hprojection2 : barrier a2 - radius ≤ dot q e2)
    (hbalance :
      Real.sin (a1+2*b1+a2)*dot q e0 +
      Real.sin (a2+2*b2+a0)*dot q e1 +
      Real.sin (a0+2*b0+a1)*dot q e2 = 0) : False := by
  let w0 : ℝ := Real.sin (a1+2*b1+a2)
  let w1 : ℝ := Real.sin (a2+2*b2+a0)
  let w2 : ℝ := Real.sin (a0+2*b0+a1)
  let W : ℝ := w0+w1+w2
  have ⟨hw0,hw1,hw2⟩ := midpoint_weights_positive alphaMax a0 a1 a2 b0 b1 b2
    alphaMax_lt_three_fifths.le ha0 ha1 ha2 hb0 hb1 hb2 hsum
  change (2/3 : ℝ) ≤ w0 at hw0
  change (2/3 : ℝ) ≤ w1 at hw1
  change (2/3 : ℝ) ≤ w2 at hw2
  have hW : 0 < W := by dsimp [W]; linarith
  have hweighted := weighted_three_ear_arcs alphaMax a0 a1 a2 b0 b1 b2
    alphaMax_lt_three_fifths.le ha0.2 ha1.2 ha2.2 hb0.2 hb1.2 hb2.2 hsum
  change (Real.pi/3-alphaMax)*W ≤ a0*w0+a1*w1+a2*w2 at hweighted
  let wt : Fin 3 → ℝ := ![w0,w1,w2]
  let av : Fin 3 → ℝ := ![a0,a1,a2]
  have hwtsum : (∑ i : Fin 3, wt i) = W := by
    simp [wt, W, Fin.sum_univ_succ, add_assoc]
  have hwt : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ wt i := by
    intro i _
    fin_cases i <;> simp [wt] <;> linarith
  have hav : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      av i ∈ Set.Icc 0 alphaMax := by
    intro i _
    fin_cases i
    · simpa [av] using ha0
    · simpa [av] using ha1
    · simpa [av] using ha2
  have hj := barrier_convex.map_centerMass_le (t := Finset.univ) (w := wt) (p := av)
    hwt (by simpa only [hwtsum] using hW) hav
  have hjensen : barrier ((w0*a0+w1*a1+w2*a2)/W) ≤
      (w0*barrier a0+w1*barrier a1+w2*barrier a2)/W := by
    simpa [Finset.centerMass, wt, av, W, Fin.sum_univ_succ,
      smul_eq_mul, div_eq_mul_inv, add_assoc,
      mul_comm, mul_left_comm, mul_assoc] using hj
  have hA : Real.pi/3-alphaMax ∈ Set.Icc 0 alphaMax := by
    constructor
    · linarith [alphaMax_lt_three_fifths, Real.pi_gt_d2]
    · linarith [pi_div_six_lt_alphaMax]
  have hmeanlower : Real.pi/3-alphaMax ≤ (w0*a0+w1*a1+w2*a2)/W := by
    apply (le_div_iff₀ hW).mpr
    nlinarith [hweighted]
  have hmean : (w0*a0+w1*a1+w2*a2)/W ∈ Set.Icc 0 alphaMax := by
    constructor
    · apply div_nonneg
      · have hm0 := mul_nonneg (by linarith : 0 ≤ w0) ha0.1
        have hm1 := mul_nonneg (by linarith : 0 ≤ w1) ha1.1
        have hm2 := mul_nonneg (by linarith : 0 ≤ w2) ha2.1
        linarith
      · exact hW.le
    · apply (div_le_iff₀ hW).mpr
      have hm0 := mul_nonneg (by linarith : 0 ≤ w0) (sub_nonneg.mpr ha0.2)
      have hm1 := mul_nonneg (by linarith : 0 ≤ w1) (sub_nonneg.mpr ha1.2)
      have hm2 := mul_nonneg (by linarith : 0 ≤ w2) (sub_nonneg.mpr ha2.2)
      dsimp [W]
      nlinarith
  have hmon := barrier_monotone hA hmean hmeanlower
  have hp0 := mul_le_mul_of_nonneg_left hprojection0 (show 0 ≤ w0 by linarith)
  have hp1 := mul_le_mul_of_nonneg_left hprojection1 (show 0 ≤ w1 by linarith)
  have hp2 := mul_le_mul_of_nonneg_left hprojection2 (show 0 ≤ w2 by linarith)
  change w0*dot q e0 + w1*dot q e1 + w2*dot q e2 = 0 at hbalance
  have hupper : (w0*barrier a0+w1*barrier a1+w2*barrier a2)/W ≤ radius := by
    apply (div_le_iff₀ hW).mpr
    dsimp [W]
    nlinarith [hp0,hp1,hp2,hbalance]
  linarith [barrier_threshold]

end
end DiskCovering.N6.Lower.Classification.Star.StarObstruction
