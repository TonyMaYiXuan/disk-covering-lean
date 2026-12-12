module

public import DiskCovering.Geometry.Radial.BoundaryArcCapacity
public import DiskCovering.N10.Lower.Classification.OuterFaceClassification
public import Mathlib.Order.Fin.Basic

@[expose] public section

/-!
Actual common points cannot join nonlocal owners of a
nine-arc boundary cycle. The input uses one real ordered cut sequence, its
exact full turn, the actual centers and their actual endpoint distances.
Both possible circular paths are handled explicitly. The only scalar gate
is asin(2r)+5*asin(r)<pi. The conclusion supplies the cyclic-distance field
of the complete outer-face classifier, rather than assuming that field.
-/

namespace DiskCovering.N10.Lower.Classification.BoundaryNeighborObstruction

open Geometry.Wheel.RelativeBoundaryAngle Geometry.Radial.BoundaryArcCapacity DiskCovering.N10.Lower.Classification.OuterFaceClassification
noncomputable section

/-- Consecutive finite gap bounds imply every contiguous span bound. -/
theorem cuts_span_le {k : ℕ} (Q : Fin (k+1) → ℝ) {M : ℝ}
    (hgap : ∀ i : Fin k, Q i.succ-Q i.castSucc ≤ M)
    (i j : Fin (k+1)) (hij : i ≤ j) :
    Q j-Q i ≤ ((j.val : ℝ)-(i.val : ℝ))*M := by
  let f : Fin (k+1) → ℝ := fun i => (i.val : ℝ)*M-Q i
  have hmono : Monotone f := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have hg := hgap i
    change (i.val : ℝ)*M-Q i.castSucc ≤ ((i.val+1 : ℕ) : ℝ)*M-Q i.succ
    push_cast
    nlinarith
  have hs := hmono hij
  dsimp [f] at hs
  nlinarith

private theorem no_common_ordered {r : ℝ} (centers : Fin 9 → Point)
    (Q : Fin 10 → ℝ) (hr0 : 0 ≤ r) (hrhalf : r < 1/2)
    (hmono : Monotone Q) (hperiod : Q (Fin.last 9) = Q 0+2*Real.pi)
    (hgap : ∀ i : Fin 9, Q i.succ-Q i.castSucc ≤ 2*Real.arcsin r)
    (hleft : ∀ i : Fin 9, sqDist (unitPoint (Q i.castSucc)) (centers i) ≤ r^2)
    (hright : ∀ i : Fin 9, sqDist (unitPoint (Q i.succ)) (centers i) ≤ r^2)
    (hbudget : Real.arcsin (2*r)+5*Real.arcsin r < Real.pi)
    (i j : Fin 9) (hsep : i.val+3 ≤ j.val ∧ j.val ≤ i.val+6)
    {p : Point} (hpi : sqDist p (centers i) ≤ r^2)
    (hpj : sqDist p (centers j) ≤ r^2) : False := by
  let a := Real.arcsin r
  let b := Real.arcsin (2*r)
  have ha0 : 0 ≤ a := Real.arcsin_nonneg.2 hr0
  have hbudget' : b+5*a < Real.pi := hbudget
  have h0i : (0 : Fin 10) ≤ i.castSucc := by omega
  have h0is : (0 : Fin 10) ≤ i.succ := by omega
  have hjLast : j.castSucc ≤ Fin.last 9 := j.castSucc.le_last
  have hjsLast : j.succ ≤ Fin.last 9 := j.succ.le_last
  have hi0 := cuts_span_le Q hgap 0 i.castSucc h0i
  have his0 := cuts_span_le Q hgap 0 i.succ h0is
  have hj9 := cuts_span_le Q hgap j.castSucc (Fin.last 9) hjLast
  have hjs9 := cuts_span_le Q hgap j.succ (Fin.last 9) hjsLast
  have h3 : (i.val : ℝ)+3 ≤ (j.val : ℝ) := by exact_mod_cast hsep.1
  have h6 : (j.val : ℝ) ≤ (i.val : ℝ)+6 := by exact_mod_cast hsep.2
  simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last, Fin.val_zero,
    Nat.cast_zero, Nat.cast_add, Nat.cast_one, sub_zero] at hi0 his0 hj9 hjs9
  change Q i.castSucc-Q 0 ≤ (i.val : ℝ)*(2*a) at hi0
  change Q i.succ-Q 0 ≤ ((i.val : ℝ)+1)*(2*a) at his0
  change Q (Fin.last 9)-Q j.castSucc ≤ (9-(j.val : ℝ))*(2*a) at hj9
  change Q (Fin.last 9)-Q j.succ ≤ (9-((j.val : ℝ)+1))*(2*a) at hjs9
  by_cases hforward : j.val ≤ i.val+4
  · have h4 : (j.val : ℝ) ≤ (i.val : ℝ)+4 := by exact_mod_cast hforward
    have hij : i.castSucc ≤ j.succ := by
      change i.val ≤ j.val+1
      omega
    have hord : Q i.castSucc ≤ Q j.succ := hmono hij
    have hspan0 := cuts_span_le Q hgap i.castSucc j.succ hij
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at hspan0
    change Q j.succ-Q i.castSucc ≤
      ((j.val : ℝ)+1-(i.val : ℝ))*(2*a) at hspan0
    have hspan : Q j.succ-Q i.castSucc ≤ 10*a := by
      have hm := mul_le_mul_of_nonneg_right
        (show (j.val : ℝ)+1-(i.val : ℝ) ≤ 5 by linarith) (by positivity : 0 ≤ 2*a)
      nlinarith [hspan0, hm]
    have hrest : 2*Real.pi-(Q j.succ-Q i.castSucc) ≤ 10*a := by
      have hm := mul_le_mul_of_nonneg_right
        (show 8-(j.val : ℝ)+(i.val : ℝ) ≤ 5 by linarith) (by positivity : 0 ≤ 2*a)
      nlinarith [hi0, hjs9, hperiod, hm]
    have hlo := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hpi (hleft i)
    have hhi := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hpj (hright j)
    have hcap := span_le_cap_of_lt_complement hr0 hrhalf hord
      (by change Q j.succ-Q i.castSucc < 2*Real.pi-2*b; linarith) hlo hhi
    change Q j.succ-Q i.castSucc ≤ 2*b at hcap
    linarith
  · have h5nat : i.val+5 ≤ j.val := by omega
    have h5 : (i.val : ℝ)+5 ≤ (j.val : ℝ) := by exact_mod_cast h5nat
    have hisj : i.succ ≤ j.castSucc := by
      change i.val+1 ≤ j.val
      omega
    have hmiddle := cuts_span_le Q hgap i.succ j.castSucc hisj
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at hmiddle
    change Q j.castSucc-Q i.succ ≤
      ((j.val : ℝ)-((i.val : ℝ)+1))*(2*a) at hmiddle
    have hord : Q j.castSucc ≤ Q i.succ+2*Real.pi := by
      have hbefore := hmono hjLast
      have hafter := hmono h0is
      linarith [hperiod]
    have hspan : Q i.succ+2*Real.pi-Q j.castSucc ≤ 10*a := by
      have hm := mul_le_mul_of_nonneg_right
        (show 10-(j.val : ℝ)+(i.val : ℝ) ≤ 5 by linarith) (by positivity : 0 ≤ 2*a)
      nlinarith [his0, hj9, hperiod, hm]
    have hrest : 2*Real.pi-(Q i.succ+2*Real.pi-Q j.castSucc) ≤ 10*a := by
      have hm := mul_le_mul_of_nonneg_right
        (show (j.val : ℝ)-(i.val : ℝ)-1 ≤ 5 by linarith) (by positivity : 0 ≤ 2*a)
      nlinarith [hmiddle, hm]
    have hlo := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hpj (hleft j)
    have hhi : sqDist p (unitPoint (Q i.succ+2*Real.pi)) ≤ 4*r^2 := by
      rw [unitPoint_add_two_pi]
      exact Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hpi (hright i)
    have hcap := span_le_cap_of_lt_complement hr0 hrhalf hord
      (by change Q i.succ+2*Real.pi-Q j.castSucc < 2*Real.pi-2*b; linarith) hlo hhi
    change Q i.succ+2*Real.pi-Q j.castSucc ≤ 2*b at hcap
    linarith

/-- A finite index identity expresses exactly the two possible orientations
of a nonlocal pair on the genuine nine-cycle. -/
theorem far_pair_index_cases : ∀ i j : Fin 9, 2 < cyclicDistance i j →
    (i.val+3 ≤ j.val ∧ j.val ≤ i.val+6) ∨
    (j.val+3 ≤ i.val ∧ i.val ≤ j.val+6) := by
  decide +kernel

theorem common_point_implies_cyclicDistance_le_two {r : ℝ}
    (centers : Fin 9 → Point) (Q : Fin 10 → ℝ)
    (hr0 : 0 ≤ r) (hrhalf : r < 1/2)
    (hmono : Monotone Q) (hperiod : Q (Fin.last 9) = Q 0+2*Real.pi)
    (hgap : ∀ i : Fin 9, Q i.succ-Q i.castSucc ≤ 2*Real.arcsin r)
    (hleft : ∀ i : Fin 9, sqDist (unitPoint (Q i.castSucc)) (centers i) ≤ r^2)
    (hright : ∀ i : Fin 9, sqDist (unitPoint (Q i.succ)) (centers i) ≤ r^2)
    (hbudget : Real.arcsin (2*r)+5*Real.arcsin r < Real.pi)
    (i j : Fin 9) {p : Point}
    (hpi : sqDist p (centers i) ≤ r^2) (hpj : sqDist p (centers j) ≤ r^2) :
    cyclicDistance i j ≤ 2 := by
  by_contra hnot
  have hfar : 2 < cyclicDistance i j := by omega
  rcases far_pair_index_cases i j hfar with hforward | hreverse
  · exact no_common_ordered centers Q hr0 hrhalf hmono hperiod hgap hleft hright
      hbudget i j hforward hpi hpj
  · exact no_common_ordered centers Q hr0 hrhalf hmono hperiod hgap hleft hright
      hbudget j i hreverse hpj hpi

end
end DiskCovering.N10.Lower.Classification.BoundaryNeighborObstruction
