module

public import DiskCovering.Geometry.Basic.Plane

@[expose] public section

/-! The quantitative anchor-only isolation argument. The upper bound is on
the ten anchors alone. The 28 remaining movable vertices are not assumed to
be near the reference configuration.

The theorem below separates the universal scalar argument from the actual
76 by 76 coercivity certificate and the KKT-to-energy identities. Its
coercivity and balance premises are explicit mathematical obligations.
-/

namespace DiskCovering.N15.Lower.Candidate
open Geometry.Basic (dot sqNorm vsub)

open scoped BigOperators

private theorem sum_squares_le_square_sum {n : Nat} (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) : (∑ i, (x i)^2) ≤ (∑ i, x i)^2 := by
  have hi (i : Fin n) : x i ≤ ∑ j, x j :=
    Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)
  calc
    (∑ i, (x i)^2) ≤ ∑ i, x i*(∑ j,x j) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [pow_two] using mul_le_mul_of_nonneg_left (hi i) (hx i)
    _ = (∑ i,x i)^2 := by rw [← Finset.sum_mul,pow_two]

noncomputable def stressValue (w slack displacement : Fin 61 → ℝ)
    (mu anchorSquare : Fin 10 → ℝ) : ℝ :=
  (∑ e, w e*displacement e) + (∑ i, mu i*anchorSquare i) +
  300*((∑ e, (w e*(slack e+displacement e))^2) +
    (1/80 : ℝ)^2*(∑ i, (anchorSquare i)^2)) -
  (9/5000 : ℝ)*(∑ i,anchorSquare i)

theorem isolation_numeric_margin :
    (9/5000 : ℝ)-600*(1/80 : ℝ)^2*(13/100 : ℝ)^2 = 69/320000 := by
  norm_num

/-- The exact scalar argument behind the 13/100 anchor isolation theorem.
`slack` is the nonnegative reference squared rod length minus the competitor
squared rod length. `displacement` and `anchorSquare` are squared differences.
The balance equation is the reference KKT stationarity paired with the same
displacement. `hpositive` is the genuine augmented stress coercivity.
-/
theorem isolated_of_augmented_stress
    (d : Fin 76 → ℝ) (w slack displacement : Fin 61 → ℝ)
    (mu anchorSquare : Fin 10 → ℝ)
    (hw : ∀ e, 0 ≤ w e)
    (hs : ∀ e, 0 ≤ slack e)
    (hv : ∀ e, 0 ≤ displacement e)
    (hu : ∀ i, 0 ≤ anchorSquare i)
    (hmu : ∀ i, -(1/80 : ℝ) ≤ mu i)
    (hbalance : (∑ e,w e*(slack e+displacement e)) =
      ∑ i,(-mu i)*anchorSquare i)
    (hball : (∑ i,anchorSquare i) ≤ (13/100 : ℝ)^2)
    (hpositive : d ≠ 0 → 0 < stressValue w slack displacement mu anchorSquare) :
    d = 0 := by
  by_contra hne
  have hpos := hpositive hne
  let a2 : ℝ := ∑ i,anchorSquare i
  let total : ℝ := ∑ e,w e*(slack e+displacement e)
  have ha : 0 ≤ a2 := Finset.sum_nonneg (fun i _ => hu i)
  have htotal0 : 0 ≤ total := by
    apply Finset.sum_nonneg
    intro e _
    exact mul_nonneg (hw e) (add_nonneg (hs e) (hv e))
  have htotal : total ≤ (1/80 : ℝ)*a2 := by
    dsimp [total,a2]
    rw [hbalance,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (by linarith [hmu i]) (hu i)
  have hrodSq : (∑ e,(w e*(slack e+displacement e))^2) ≤ total^2 := by
    exact sum_squares_le_square_sum _
      (fun e => mul_nonneg (hw e) (add_nonneg (hs e) (hv e)))
  have hanchorSq : (∑ i,(anchorSquare i)^2) ≤ a2^2 :=
    sum_squares_le_square_sum _ hu
  have htotalSq : total^2 ≤ (1/80 : ℝ)^2*a2^2 := by
    nlinarith
  have haugment :
      (∑ e,(w e*(slack e+displacement e))^2) +
        (1/80 : ℝ)^2*(∑ i,(anchorSquare i)^2) ≤
      2*(1/80 : ℝ)^2*a2^2 := by nlinarith
  have hslack : 0 ≤ ∑ e,w e*slack e :=
    Finset.sum_nonneg (fun e _ => mul_nonneg (hw e) (hs e))
  have hdecomp : total = (∑ e,w e*slack e)+(∑ e,w e*displacement e) := by
    simp only [total,mul_add,Finset.sum_add_distrib]
  have hmuTotal : (∑ i,(-mu i)*anchorSquare i) = -(∑ i,mu i*anchorSquare i) := by
    simp only [neg_mul,Finset.sum_neg_distrib]
  have henergy : (∑ e,w e*displacement e)+(∑ i,mu i*anchorSquare i) ≤ 0 := by
    have hb : total = -(∑ i,mu i*anchorSquare i) := hbalance.trans hmuTotal
    linarith
  have haB : a2 ≤ (13/100 : ℝ)^2 := hball
  have haSq : a2^2 ≤ (13/100 : ℝ)^2*a2 := by
    nlinarith [mul_nonneg ha (sub_nonneg.mpr haB)]
  have hstress : stressValue w slack displacement mu anchorSquare ≤ 0 := by
    unfold stressValue
    change (∑ e,w e*displacement e)+(∑ i,mu i*anchorSquare i) +
      300*((∑ e,(w e*(slack e+displacement e))^2)+
        (1/80 : ℝ)^2*(∑ i,(anchorSquare i)^2))-(9/5000 : ℝ)*a2 ≤ 0
    nlinarith
  exact (not_lt_of_ge hstress) hpos

/-- Exact quadratic edge expansion, used to turn the actual rod equations
into the derivative and slack fields of the isolation theorem. -/
theorem rod_displacement_identity (a b z w : Point) :
    2*dot (vsub a b) (vsub (vsub z a) (vsub w b)) =
      sqDist z w-sqDist a b-sqDist (vsub z a) (vsub w b) := by
  dsimp [dot,vsub,sqDist]
  ring

theorem unit_anchor_displacement_identity (a z : Point)
    (ha : sqNorm a = 1) (hz : sqNorm z = 1) :
    2*dot a (vsub z a) = -sqNorm (vsub z a) := by
  dsimp [dot,vsub,sqNorm] at *
  nlinarith

end DiskCovering.N15.Lower.Candidate
