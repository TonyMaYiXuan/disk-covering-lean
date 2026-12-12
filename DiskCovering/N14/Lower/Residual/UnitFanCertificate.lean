module

public import DiskCovering.Energy.Graph.Force
public import DiskCovering.Geometry.Circle.RationalArcSupport

@[expose] public section

namespace DiskCovering.N14.Lower.Residual.UnitFan
open Energy.Graph (divergence force_work_upper scalarDivergence)
open Geometry.Basic (dot length length_le_of_sq_le vsub)
open scoped BigOperators
open Geometry.UnitDiskVoronoi

/-- The fixed interface has ten anchors, thirteen participating centers,
and five common face witnesses. It does not contain an inner diagonal. -/
structure Certificate where
  edges : Fin 35 → Fin 28 × Fin 28
  force : Fin 35 → ℚ × ℚ
  normUpper : Fin 35 → ℚ
  support : Fin 9 → Geometry.Circle.RationalArcSupport.Certificate
  weight : Fin 9 → ℚ

def anchorIndex (i : Fin 9) : Fin 28 := ⟨i.val+1, by omega⟩

def net (c : Certificate) (v : Fin 28) : ℚ × ℚ :=
  ((∑ e, if (c.edges e).1 = v then (c.force e).1 else 0) -
     ∑ e, if (c.edges e).2 = v then (c.force e).1 else 0,
   (∑ e, if (c.edges e).1 = v then (c.force e).2 else 0) -
     ∑ e, if (c.edges e).2 = v then (c.force e).2 else 0)

def lower (c : Certificate) (v : Fin 28) : ℚ :=
  if v = 0 then (net c 0).1 else
  if h : v.val < 10 then
    let i : Fin 9 := ⟨v.val-1, by omega⟩
    c.weight i * (c.support i).offset
  else 0

def upper : ℚ := 331732034276234123 / 10^18

def numericalCheck (c : Certificate) : Bool := decide (
  (∀ e, 0 ≤ c.normUpper e ∧
    (c.force e).1^2 + (c.force e).2^2 ≤ (c.normUpper e)^2) ∧
  (∀ i, 0 ≤ c.weight i) ∧
  (∀ i, net c (anchorIndex i) =
    (c.weight i*(c.support i).normalX, c.weight i*(c.support i).normalY)) ∧
  (∀ v, 10 ≤ v.val → net c v = (0, 0)) ∧
  upper * (∑ e, c.normUpper e) < ∑ v, lower c v)

def check (c : Certificate) : Bool :=
  numericalCheck c && decide (∀ i, Geometry.Circle.RationalArcSupport.check (c.support i) = true)

noncomputable def forceReal (c : Certificate) (e : Fin 35) : Point :=
  ((c.force e).1, (c.force e).2)

theorem divergence_cast (c : Certificate) (v : Fin 28) :
    divergence (fun e => (c.edges e).1) (fun e => (c.edges e).2)
      (forceReal c) v = (((net c v).1 : ℝ), ((net c v).2 : ℝ)) := by
  apply Prod.ext <;>
    simp [divergence, scalarDivergence, net, forceReal, Rat.cast_sum,
      Rat.cast_sub, apply_ite]

/-- A complete continuous consumer of the checked 35-rod force certificate.
All rod endpoints are the same 28 actual points. Every non-base anchor
may range over its complete closed arc. -/
theorem sound (c : Certificate) (hc : check c = true)
    (point : Fin 28 → Point) (theta : Fin 9 → ℝ) (rho : ℝ)
    (hrho0 : 0 ≤ rho) (hrho : rho ≤ (upper : ℝ))
    (hbase : point 0 = (1, 0))
    (hanchors : ∀ i, point (anchorIndex i) = boundaryPoint (theta i))
    (hangles : ∀ i, |theta i - ((c.support i).midpoint : ℝ)| ≤
      ((c.support i).halfwidth : ℝ))
    (hrods : ∀ e, length (vsub (point (c.edges e).1)
      (point (c.edges e).2)) ≤ rho) : False := by
  obtain ⟨hnum, harc⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hnorm, hweight, hbalance, hfree, hgap⟩ := of_decide_eq_true hnum
  have harcs := of_decide_eq_true harc
  have hnormR (e : Fin 35) : length (forceReal c e) ≤ (c.normUpper e : ℝ) := by
    apply length_le_of_sq_le
    · exact_mod_cast (hnorm e).1
    · change ((c.force e).1 : ℝ)^2 + ((c.force e).2 : ℝ)^2 ≤ (c.normUpper e : ℝ)^2
      exact_mod_cast (hnorm e).2
  have hlower (v : Fin 28) : (lower c v : ℝ) ≤
      dot (divergence (fun e => (c.edges e).1) (fun e => (c.edges e).2)
        (forceReal c) v) (point v) := by
    rw [divergence_cast]
    by_cases hb : v = 0
    · subst v
      simp [lower, hbase, dot]
    · by_cases ha : v.val < 10
      · let i : Fin 9 := ⟨v.val-1, by omega⟩
        have hv : anchorIndex i = v := by
          apply Fin.ext
          dsimp [anchorIndex, i]
          have hv0 : v.val ≠ 0 := by
            intro hh
            apply hb
            exact Fin.ext hh
          omega
        have hbal := hbalance i
        rw [hv] at hbal
        rw [hbal]
        have hsup := Geometry.Circle.RationalArcSupport.sound (c.support i) (harcs i)
          (theta i) (hangles i)
        have hlam : (0 : ℝ) ≤ (c.weight i : ℝ) := by exact_mod_cast hweight i
        have hm := mul_le_mul_of_nonneg_left hsup hlam
        have hpoint : point v = boundaryPoint (theta i) := by
          rw [← hv]
          exact hanchors i
        simp only [lower, hb, ite_false, ha, dite_eq_left]
        rw [hpoint]
        simpa [i, dot, Geometry.Circle.RationalArcSupport.normal, Rat.cast_mul, mul_add,
          mul_assoc] using hm
      · rw [hfree v (by omega)]
        simp [lower, hb, ha, dot]
  have hsum : (∑ v, (lower c v : ℝ)) ≤
      rho * ∑ e, length (forceReal c e) :=
    (Finset.sum_le_sum (fun v _ => hlower v)).trans
      (force_work_upper (fun e => (c.edges e).1) (fun e => (c.edges e).2)
        (forceReal c) point hrods)
  have hnormsum : (∑ e, length (forceReal c e)) ≤
      ∑ e, (c.normUpper e : ℝ) := Finset.sum_le_sum (fun e _ => hnormR e)
  have hnonneg : (0 : ℝ) ≤ ∑ e, (c.normUpper e : ℝ) := by
    apply Finset.sum_nonneg
    intro e _
    exact_mod_cast (hnorm e).1
  have hsumUpper : (∑ v, (lower c v : ℝ)) ≤
      (upper : ℝ) * ∑ e, (c.normUpper e : ℝ) :=
    hsum.trans ((mul_le_mul_of_nonneg_left hnormsum hrho0).trans
      (mul_le_mul_of_nonneg_right hrho hnonneg))
  have hgapR : (upper : ℝ) * ∑ e, (c.normUpper e : ℝ) <
      ∑ v, (lower c v : ℝ) := by exact_mod_cast hgap
  exact (not_lt_of_ge hsumUpper) hgapR

end DiskCovering.N14.Lower.Residual.UnitFan
