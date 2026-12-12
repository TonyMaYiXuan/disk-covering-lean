module

public import DiskCovering.N17.Lower.Classification.SmallCyclePriceInput

@[expose] public section

/-! Common origin-free owner windows for the three, four and five cycles.
Repeated supports are handled by the net angle of a whole chain.  No sum
of absolute edge angles is substituted for that net-angle estimate.
-/

namespace DiskCovering.N17.Lower.Classification
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)

open Geometry.Basic.AngleIncrement
open Geometry.UnitDiskVoronoi
open scoped BigOperators RealInnerProductSpace
open InnerProductGeometry

noncomputable section

namespace PreparedCover
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm vsub)

variable {ρ : ℝ} (G : PreparedCover ρ)

theorem owner_norm_lower (j : Fin G.boundary.count) :
    1 - ρ ≤ length (G.centers (G.boundary.owner j)) := by
  have hq : length (G.startAnchor j) = 1 := by
    have hs := length_sq (G.startAnchor j)
    have hu : sqNorm (G.startAnchor j) = 1 := boundaryPoint_sqNorm _
    rw [hu] at hs
    nlinarith [length_nonneg (G.startAnchor j)]
  have hrod := G.cell_rod (G.boundary.arc_endpoints j).1
  change length (vsub (G.startAnchor j) (G.centers (G.boundary.owner j))) ≤ ρ at hrod
  have htri := length_vsub_triangle (G.startAnchor j) (G.centers (G.boundary.owner j)) (0, 0)
  have ht : length (G.startAnchor j) ≤
      length (vsub (G.startAnchor j) (G.centers (G.boundary.owner j))) +
        length (G.centers (G.boundary.owner j)) := by simpa [vsub] using htri
  linarith

def OwnerClose (j : Fin G.boundary.count) (x : Point) : Prop :=
  length (vsub x (G.centers (G.boundary.owner j))) ≤ 2 * ρ

def ownerArg (j : Fin G.boundary.count) (x : Point) : ℝ :=
  Complex.arg (pointComplex x / pointComplex (G.centers (G.boundary.owner j)))

theorem owner_ball_away (j : Fin G.boundary.count) :
    (2 * ρ)^2 < sqNorm (G.centers (G.boundary.owner j)) := by
  have hl := G.owner_norm_lower j
  have hr := G.radius_upper.trans structuralUpper_lt_third
  have hn := length_sq (G.centers (G.boundary.owner j))
  have hpos := length_nonneg (G.centers (G.boundary.owner j))
  nlinarith [G.radius_nonneg]

theorem owner_close_sq {j : Fin G.boundary.count} {x : Point}
    (hx : G.OwnerClose j x) : sqDist x (G.centers (G.boundary.owner j)) ≤ (2 * ρ)^2 := by
  have hl := length_nonneg (vsub x (G.centers (G.boundary.owner j)))
  have hs := length_sq (vsub x (G.centers (G.boundary.owner j)))
  change length (vsub x (G.centers (G.boundary.owner j))) ≤ 2 * ρ at hx
  change length (vsub x (G.centers (G.boundary.owner j)))^2 =
    sqDist x (G.centers (G.boundary.owner j)) at hs
  nlinarith [G.radius_nonneg]

theorem increment_owner_close {j : Fin G.boundary.count} {x y : Point}
    (hx : G.OwnerClose j x) (hy : G.OwnerClose j y) :
    signedIncrement x y = G.ownerArg j y - G.ownerArg j x :=
  signedIncrement_common_disk (G.owner_ball_away j) (G.owner_close_sq hx) (G.owner_close_sq hy)

/-- At U < 3/10 the whole radius-2ρ owner ball has angular half-width
strictly below π/3.  This one coarse bound handles every repeated pattern. -/
theorem ownerArg_abs_lt {j : Fin G.boundary.count} {x : Point}
    (hx : G.OwnerClose j x) : |G.ownerArg j x| < Real.pi / 3 := by
  let b := pointComplex (G.centers (G.boundary.owner j))
  let z := pointComplex x
  have hρ : ρ ≤ 3 / 10 := by
    have hu : structuralUpper < 3 / 10 := by norm_num [structuralUpper]
    exact (G.radius_upper.trans hu).le
  have hb : 1 - ρ ≤ ‖b‖ := by simpa [b, pointComplex_norm] using G.owner_norm_lower j
  have hbn : (7 / 10 : ℝ) ≤ ‖b‖ := by linarith
  have hnorm : 2 * ρ < ‖b‖ := by linarith
  have hdist : ‖z - b‖ ≤ 2 * ρ := by
    dsimp [z, b]
    rwa [pointComplex_sub, pointComplex_norm]
  have hsin : (Real.sin (Real.pi / 3))^2 = 3 / 4 := by
    have ht := Real.sin_sq_add_cos_sq (Real.pi / 3)
    rw [Real.cos_pi_div_three] at ht
    nlinarith
  have hρsq : ρ^2 ≤ (3 / 10 : ℝ)^2 := by
    nlinarith [mul_nonneg G.radius_nonneg (sub_nonneg.mpr hρ)]
  have hbsq : (7 / 10 : ℝ)^2 ≤ ‖b‖^2 := by
    nlinarith [sq_nonneg (‖b‖ - 7 / 10)]
  have hmargin : (2 * ρ)^2 < ‖b‖^2 * (Real.sin (Real.pi / 3))^2 := by
    rw [hsin]
    nlinarith
  have hang := angle_lt_of_close_sine z b (2 * ρ) (Real.pi / 3)
    (mul_nonneg (by norm_num) G.radius_nonneg) hnorm hdist (by positivity)
    (by nlinarith [Real.pi_pos]) hmargin
  have hbne : b ≠ 0 := by intro he; rw [he, norm_zero] at hbn; norm_num at hbn
  have hzne : z ≠ 0 := by
    intro he
    rw [he, zero_sub, norm_neg] at hdist
    linarith
  rw [Complex.angle_eq_abs_arg hzne hbne] at hang
  exact hang

theorem owner_difference_abs_lt {j : Fin G.boundary.count} {x y : Point}
    (hx : G.OwnerClose j x) (hy : G.OwnerClose j y) :
    |G.ownerArg j y - G.ownerArg j x| < 2 * Real.pi / 3 := by
  have hxb := abs_lt.mp (G.ownerArg_abs_lt hx)
  have hyb := abs_lt.mp (G.ownerArg_abs_lt hy)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem owner_two_chain {j : Fin G.boundary.count} {x y z : Point}
    (hx : G.OwnerClose j x) (hy : G.OwnerClose j y) (hz : G.OwnerClose j z) :
    |signedIncrement x y + signedIncrement y z| < 2 * Real.pi / 3 := by
  rw [G.increment_owner_close hx hy, G.increment_owner_close hy hz]
  have he : (G.ownerArg j y - G.ownerArg j x) +
      (G.ownerArg j z - G.ownerArg j y) = G.ownerArg j z - G.ownerArg j x := by ring
  rw [he]
  exact G.owner_difference_abs_lt hx hz

theorem owner_three_chain {j : Fin G.boundary.count} {w x y z : Point}
    (hw : G.OwnerClose j w) (hx : G.OwnerClose j x)
    (hy : G.OwnerClose j y) (hz : G.OwnerClose j z) :
    |signedIncrement w x + signedIncrement x y + signedIncrement y z| < 2 * Real.pi / 3 := by
  rw [G.increment_owner_close hw hx, G.increment_owner_close hx hy,
    G.increment_owner_close hy hz]
  have he : (G.ownerArg j x - G.ownerArg j w) +
      (G.ownerArg j y - G.ownerArg j x) + (G.ownerArg j z - G.ownerArg j y) =
      G.ownerArg j z - G.ownerArg j w := by ring
  rw [he]
  exact G.owner_difference_abs_lt hw hz

end PreparedCover

namespace LocalCycle
open Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)

variable {ρ : ℝ} {G : PreparedCover ρ} {k : ℕ} (L : LocalCycle G k)

def increment (i : Fin k) : ℝ :=
  signedIncrement (L.point i) (L.point (finRotate k i))

def angleSum : ℝ := ∑ i : Fin k, L.increment i

theorem point_close (i : Fin k) : G.OwnerClose (L.support i) (L.point i) := by
  have ht := length_vsub_triangle (L.point i) (L.witness i)
    (G.centers (G.boundary.owner (L.support i)))
  have hf := L.first_rod i
  have ho := L.owner_rod i
  rw [length_vsub_swap (L.point i) (L.witness i)] at ht
  exact ht.trans (by linarith)

theorem next_point_close (i : Fin k) :
    G.OwnerClose (L.support i) (L.point (finRotate k i)) := by
  have ht := length_vsub_triangle (L.point (finRotate k i)) (L.witness i)
    (G.centers (G.boundary.owner (L.support i)))
  have hf := L.second_rod i
  have ho := L.owner_rod i
  rw [length_vsub_swap (L.point (finRotate k i)) (L.witness i)] at ht
  exact ht.trans (by linarith)

theorem witness_norm_lower (i : Fin k) : 1 - 2 * ρ ≤ ‖pointComplex (L.witness i)‖ := by
  have hb := G.owner_norm_lower (L.support i)
  have ht := length_vsub_triangle (G.centers (G.boundary.owner (L.support i)))
    (L.witness i) (0, 0)
  have ht' : length (G.centers (G.boundary.owner (L.support i))) ≤
      length (vsub (L.witness i) (G.centers (G.boundary.owner (L.support i)))) +
        length (L.witness i) := by
    calc
      _ ≤ length (vsub (G.centers (G.boundary.owner (L.support i))) (L.witness i)) +
          length (L.witness i) := by simpa [vsub] using ht
      _ = _ := by rw [length_vsub_swap]
  rw [pointComplex_norm]
  linarith [L.owner_rod i]

theorem increment_abs_lt (i : Fin k) : |L.increment i| < 2 * Real.pi / 3 := by
  let x := pointComplex (L.point i)
  let y := pointComplex (L.point (finRotate k i))
  let p := pointComplex (L.witness i)
  have hx : ‖x - p‖ ≤ ρ := by
    dsimp [x, p]
    rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
    exact L.first_rod i
  have hy : ‖y - p‖ ≤ ρ := by
    dsimp [y, p]
    rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
    exact L.second_rod i
  have hr : ρ ≤ 5 / 16 := by
    have hU : structuralUpper < 5 / 16 := by norm_num [structuralUpper]
    exact (G.radius_upper.trans hU).le
  have hp : 1 - 2 * ρ ≤ ‖p‖ := L.witness_norm_lower i
  have hxp := angle_lt_pi_div_three_of_close x p ρ G.radius_nonneg hr hp hx
  have hyp := angle_lt_pi_div_three_of_close y p ρ G.radius_nonneg hr hp hy
  have htri := angle_le_angle_add_angle y p x
  have hang : angle y x < 2 * Real.pi / 3 := by
    rw [angle_comm p x] at htri
    linarith
  rw [Complex.angle_eq_abs_arg (pointComplex_ne_zero (L.point_nonzero _))
    (pointComplex_ne_zero (L.point_nonzero _))] at hang
  exact hang

theorem unit_price (i : Fin k) : |L.increment i| <
    2 * Real.pi * (149 / 500 - G.arc (L.support i)) := by
  simpa only [increment, DiskCovering.N17.Lower.Classification.SmallCyclePrice.unitSlopePrice, Rat.cast_one, Rat.cast_div,
    Rat.cast_ofNat, one_mul] using SmallCyclePrice.Price.edge_price
      DiskCovering.N17.Lower.Classification.SmallCyclePrice.unitSlopePrice DiskCovering.N17.Lower.Classification.SmallCyclePrice.unitSlopePrice_checked L i

theorem seven_fifths_price (i : Fin k) : |L.increment i| <
    2 * Real.pi * (3177 / 10000 - (7 / 5) * G.arc (L.support i)) := by
  simpa only [increment, DiskCovering.N17.Lower.Classification.SmallCyclePrice.sevenFifthsPrice, Rat.cast_div,
    Rat.cast_ofNat] using SmallCyclePrice.Price.edge_price
      DiskCovering.N17.Lower.Classification.SmallCyclePrice.sevenFifthsPrice DiskCovering.N17.Lower.Classification.SmallCyclePrice.sevenFifthsPrice_checked L i

def reindex (τ : Equiv.Perm (Fin k))
    (hτ : ∀ i, τ (finRotate k i) = finRotate k (τ i)) : LocalCycle G k where
  point := L.point ∘ τ
  point_nonzero := fun i => L.point_nonzero (τ i)
  support := L.support ∘ τ
  witness := L.witness ∘ τ
  first_rod := fun i => L.first_rod (τ i)
  second_rod := fun i => by simpa only [Function.comp_apply, hτ] using L.second_rod (τ i)
  owner_rod := fun i => L.owner_rod (τ i)

theorem angleSum_reindex (τ : Equiv.Perm (Fin k))
    (hτ : ∀ i, τ (finRotate k i) = finRotate k (τ i)) :
    (L.reindex τ hτ).angleSum = L.angleSum := by
  unfold angleSum increment reindex
  simp only [Function.comp_apply, hτ]
  exact Equiv.sum_comp τ (fun i => signedIncrement (L.point i) (L.point (finRotate k i)))

end LocalCycle
end
end DiskCovering.N17.Lower.Classification
