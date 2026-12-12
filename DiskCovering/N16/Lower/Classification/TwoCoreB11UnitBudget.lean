module

public import DiskCovering.N16.Lower.Classification.TwoCoreB11UnitPrice
public import DiskCovering.N16.Lower.Classification.TwoCoreArcBudget

@[expose] public section

/-! Apply the original boundary arc budget to the two possible arrangements
of two unit fans on a five-core. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open Root DiskCovering.N16.Lower.Classification.Model
open scoped BigOperators

noncomputable section

private theorem five_sum_from (f : Fin 5 → ℝ) (i : Fin 5) :
    (∑ j : Fin 5, f j) =
      f i + f (next i) + f (next (next i)) + f (next (next (next i))) +
        f (next (next (next (next i)))) := by
  fin_cases i <;> simp [Fin.sum_univ_succ, next] <;> abel

theorem TwoCoreSupportedCycle.B11_unit_unique {ρ : ℝ} {s : TwoCoreInput ρ}
    {hn : 5 = s.I} (c : TwoCoreSupportedCycle ρ s 5 hn) (hB : s.B = 11) (i j : Fin 5)
    (hi : next (c.guardIndex i) = c.guardIndex (next i) ∨
      next (c.guardIndex (next i)) = c.guardIndex i)
    (hj : next (c.guardIndex j) = c.guardIndex (next j) ∨
      next (c.guardIndex (next j)) = c.guardIndex j) : i = j := by
  classical
  let adj := fun t : Fin 5 => next (c.guardIndex t) = c.guardIndex (next t) ∨
    next (c.guardIndex (next t)) = c.guardIndex t
  let inc := fun t : Fin 5 => signedIncrement (c.cycle.point t) (c.cycle.point (next t))
  let arc := fun t : Fin 5 => twoCoreArc ρ s (c.guardIndex t)
  let guards := (Finset.univ : Finset (Fin 5)).image c.guardIndex
  have hcard : guards.card = 5 := by
    dsimp [guards]
    rw [Finset.card_image_of_injective _ c.guardIndex_injective]
    simp
  have harc := twoCore_selected_arc_lower ρ s guards
  have hremaining : s.B-guards.card = 6 := by omega
  rw [hremaining,show guards = Finset.univ.image c.guardIndex by rfl,
    Finset.sum_image c.guardIndex_injective.injOn] at harc
  change 1-6*(9974/100000) ≤ ∑ t : Fin 5, arc t at harc
  have hw := c.five_winding_lower
  change 2*Real.pi ≤ |∑ t : Fin 5, inc t| at hw
  have hp : 0 < 2*Real.pi := by positivity
  have hf (t : Fin 5) : |inc t| < 2*Real.pi*(41/125-(6/5)*arc t) :=
    c.actual_F_six_fifths t
  have hadj (t : Fin 5) (ht : adj t) (ht' : adj (next t)) : False := by
    let a := next t
    let b := next a
    let d := next b
    let e := next d
    have hsum := five_sum_from arc t
    change _ = arc t+arc a+arc b+arc d+arc e at hsum
    have hlow : 1-6*(9974/100000) ≤ arc t+arc a+arc b+arc d+arc e := hsum ▸ harc
    have hmid : arc a ≤ 9974/100000 := (twoCoreArc_bounds ρ s _).2
    have hbudget : (5766/10000 : ℝ)+2*(41/125)-
        (6/5)*(arc t+arc a+arc b+arc d+arc e)+(11/5)*arc a < 1 := by
      linarith
    have hp' := mul_lt_mul_of_pos_left hbudget hp
    have hthree := c.B11_three_guard_price t ht ht'
    change |inc t+inc a+inc b| <
      2*Real.pi*(5766/10000-(6/5)*(arc t+arc b)+arc a) at hthree
    have htotal := five_sum_from inc t
    change _ = inc t+inc a+inc b+inc d+inc e at htotal
    have hwind := htotal ▸ hw
    have htri := abs_add_le (inc t+inc a+inc b+inc d) (inc e)
    have htri' := abs_add_le (inc t+inc a+inc b) (inc d)
    nlinarith only [hwind,htri,htri',hthree,hf d,hf e,hp']
  have hdisj (t : Fin 5) (ht : adj t) (ht' : adj (next (next t))) : False := by
    let a := next t
    let b := next a
    let d := next b
    let e := next d
    have hsum := five_sum_from arc t
    change _ = arc t+arc a+arc b+arc d+arc e at hsum
    have hlow : 1-6*(9974/100000) ≤ arc t+arc a+arc b+arc d+arc e := hsum ▸ harc
    have hbudget : (2*(5766/10000) + 41/125 : ℝ)-
        (6/5)*(arc t+arc a+arc b+arc d+arc e) < 1 := by
      linarith
    have hp' := mul_lt_mul_of_pos_left hbudget hp
    have hab := c.B11_two_guard_price t ht
    change |inc t+inc a| < 2*Real.pi*(5766/10000-(6/5)*(arc t+arc a)) at hab
    have hde := c.B11_two_guard_price b ht'
    change |inc b+inc d| < 2*Real.pi*(5766/10000-(6/5)*(arc b+arc d)) at hde
    have htotal := five_sum_from inc t
    change _ = inc t+inc a+inc b+inc d+inc e at htotal
    have htotal' : (∑ k : Fin 5, inc k) = (inc t+inc a)+(inc b+inc d)+inc e :=
      htotal.trans (by ring)
    have hwind := htotal' ▸ hw
    have htri := abs_add_le ((inc t+inc a)+(inc b+inc d)) (inc e)
    have htri' := abs_add_le (inc t+inc a) (inc b+inc d)
    nlinarith only [hwind,htri,htri',hab,hde,hf e,hp']
  by_contra hne
  have hcases : ∀ t u : Fin 5, t ≠ u → u = next t ∨ t = next u ∨
      u = next (next t) ∨ t = next (next u) := by decide +kernel
  rcases hcases i j hne with h | h | h | h
  · exact hadj i hi (h ▸ hj)
  · exact hadj j hj (h ▸ hi)
  · exact hdisj i hi (h ▸ hj)
  · exact hdisj j hj (h ▸ hi)

end
end DiskCovering.N16.Lower.Classification
