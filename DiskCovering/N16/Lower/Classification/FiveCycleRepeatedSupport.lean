module

public import DiskCovering.N16.Lower.Classification.SmallCycle
public import DiskCovering.N16.Lower.Classification.SmallCycleWinding

@[expose] public section

/-! A repeated nonadjacent support on the actual five-site cycle. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open scoped BigOperators RealInnerProductSpace
open DiskCovering DiskCovering.N16.Lower.Classification.Model
open InnerProductGeometry

noncomputable section

/-- If two nonadjacent five-cycle edges share an actual supporting owner,
four consecutive vertices lie in its common angular window.  The middle
edge need not have the same support. -/
theorem fiveCycle_of_nonadjacent_shared (s : SmallCycleInput 5) (i : Fin 5)
    (hs : s.support i = s.support (next (next i))) :
    |∑ j : Fin 5, signedIncrement (s.point j) (s.point (next j))| < 2*Real.pi := by
  let i1 := next i
  let i2 := next i1
  let i3 := next i2
  let i4 := next i3
  let j := s.support i
  let b := pointComplex (s.owner j)
  let a : Fin 5 → ℝ := fun k => Complex.arg (pointComplex (s.point k) / b)
  let f : Fin 5 → ℝ := fun k => signedIncrement (s.point k) (s.point (next k))
  have hb : b ≠ 0 := by
    have hnorm := smallCycle_owner_norm 5 s j
    have hrad := smallCycle_radius_le_sharp 5 s
    have hbpos : 0 < ‖b‖ := by
      dsimp [b]
      linarith
    exact norm_ne_zero_iff.mp (ne_of_gt hbpos)
  have hnear0 := smallCycle_edge_owner_dist 5 s i
  have hnear2 := smallCycle_edge_owner_dist 5 s i2
  have h0 : |a i| < 2*Real.pi/5 :=
    smallCycle_owner_arg 5 s j (s.point i) (s.point_nonzero i) hnear0.1
  have h1 : |a i1| < 2*Real.pi/5 := by
    exact smallCycle_owner_arg 5 s j (s.point i1) (s.point_nonzero i1) hnear0.2
  have h2 : |a i2| < 2*Real.pi/5 := by
    apply smallCycle_owner_arg 5 s j (s.point i2) (s.point_nonzero i2)
    simpa [j, i2, i1, ← hs] using hnear2.1
  have h3 : |a i3| < 2*Real.pi/5 := by
    apply smallCycle_owner_arg 5 s j (s.point i3) (s.point_nonzero i3)
    simpa [j, i3, i2, i1, ← hs] using hnear2.2
  have h01 : f i = a i1 - a i := by
    exact signedIncrement_eq_arg_sub (pointComplex_ne_zero (s.point_nonzero i))
      (pointComplex_ne_zero (s.point_nonzero i1)) hb h0 h1
  have h12 : f i1 = a i2 - a i1 := by
    exact signedIncrement_eq_arg_sub (pointComplex_ne_zero (s.point_nonzero i1))
      (pointComplex_ne_zero (s.point_nonzero i2)) hb h1 h2
  have h23 : f i2 = a i3 - a i2 := by
    exact signedIncrement_eq_arg_sub (pointComplex_ne_zero (s.point_nonzero i2))
      (pointComplex_ne_zero (s.point_nonzero i3)) hb h2 h3
  have hchain : |f i + f i1 + f i2| < 4*Real.pi/5 := by
    rw [h01, h12, h23]
    have heq : a i1 - a i + (a i2 - a i1) + (a i3 - a i2) = a i3 - a i := by ring
    rw [heq]
    have habs := abs_sub (a i3) (a i)
    linarith
  have hlast3 : |f i3| < 3*Real.pi/5 := smallCycle_edge_increment_sharp 5 s i3
  have hlast4 : |f i4| < 3*Real.pi/5 := smallCycle_edge_increment_sharp 5 s i4
  have hsum : (∑ k : Fin 5, f k) = f i + f i1 + f i2 + f i3 + f i4 := by
    fin_cases i <;> simp [Fin.sum_univ_succ, i1, i2, i3, i4, next] <;> ring
  change |∑ k : Fin 5, f k| < 2*Real.pi
  rw [hsum]
  obtain ⟨hl, hu⟩ := abs_lt.mp hchain
  obtain ⟨hl3, hu3⟩ := abs_lt.mp hlast3
  obtain ⟨hl4, hu4⟩ := abs_lt.mp hlast4
  apply abs_lt.mpr
  constructor <;> linarith

/-- Five principal increments around the same nonzero sites sum to an
integer number of turns. -/
theorem fiveCycle_coe_sum_zero (s : SmallCycleInput 5) :
    ((∑ i : Fin 5, signedIncrement (s.point i) (s.point (next i)) : ℝ) : Real.Angle) = 0 := by
  have hstep (i : Fin 5) :
      (signedIncrement (s.point i) (s.point (next i)) : Real.Angle) =
        (Complex.arg (pointComplex (s.point (next i))) : Real.Angle) -
          (Complex.arg (pointComplex (s.point i)) : Real.Angle) := by
    unfold signedIncrement
    exact Complex.arg_div_coe_angle (pointComplex_ne_zero (s.point_nonzero (next i)))
      (pointComplex_ne_zero (s.point_nonzero i))
  have hsum :
      ((∑ i : Fin 5, signedIncrement (s.point i) (s.point (next i)) : ℝ) : Real.Angle) =
        ∑ i : Fin 5, ((Complex.arg (pointComplex (s.point (next i))) : Real.Angle) -
          (Complex.arg (pointComplex (s.point i)) : Real.Angle)) := by
    change Real.Angle.coeHom (∑ i : Fin 5, signedIncrement (s.point i) (s.point (next i))) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact hstep i
  rw [hsum]
  simp [Fin.sum_univ_succ, next]
  abel

/-- A nonzero five-cycle winding forbids any nonadjacent repeated support. -/
theorem fiveCycle_nonadjacent_support_ne (s : SmallCycleInput 5)
    (hwind : (∑ i : Fin 5, signedIncrement (s.point i) (s.point (next i))) ≠ 0)
    (i : Fin 5) : s.support i ≠ s.support (next (next i)) := by
  intro hs
  apply hwind
  exact angle_zero_of_abs_lt_two_pi (fiveCycle_coe_sum_zero s)
    (fiveCycle_of_nonadjacent_shared s i hs)

end
end DiskCovering.N16.Lower.Classification
