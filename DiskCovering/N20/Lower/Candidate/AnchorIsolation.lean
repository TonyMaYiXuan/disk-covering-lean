module

public import DiskCovering.Energy.Graph.AnchorIsolation
public import Mathlib.Tactic

@[expose] public section

/-!
# Anchor-only stress isolation

Quantitative anchor-only stress isolation, with every nonlinear estimate proved.
The positive augmented form is an explicit hypothesis of the general theorem;
it must be supplied by a matrix certificate for the actual root.  In
particular, this file does not assert that the N20 certificate has been checked.

No assumption is made that the free centers or face witnesses are close to
the reference realization.  Only the anchor displacement is bounded.
-/

namespace DiskCovering.N20.Lower.Candidate.AnchorIsolation
open Geometry.Basic (dot sqNorm vsub)

open scoped BigOperators

section Geometry

variable {V E A : Type*} [Fintype E] [Fintype A]

def displacement (z zStar : V → Point) (v : V) : Point := vsub (z v) (zStar v)

def rodDerivative (tail head : E → V) (zStar d : V → Point) (e : E) : ℝ :=
  2 * dot (vsub (zStar (tail e)) (zStar (head e)))
    (vsub (d (tail e)) (d (head e)))

def anchorDerivative (anchor : A → V) (zStar d : V → Point) (i : A) : ℝ :=
  2 * dot (zStar (anchor i)) (d (anchor i))

noncomputable def anchorSquare (anchor : A → V) (d : V → Point) : ℝ :=
  ∑ i, sqNorm (d (anchor i))

noncomputable def stressForm (tail head : E → V) (anchor : A → V)
    (w : E → ℝ) (mu : A → ℝ) (d : V → Point) : ℝ :=
  (∑ e, w e * sqNorm (vsub (d (tail e)) (d (head e)))) +
    ∑ i, mu i * sqNorm (d (anchor i))

noncomputable def jacobianForm (tail head : E → V) (anchor : A → V)
    (zStar : V → Point) (w : E → ℝ) (nu : ℝ) (d : V → Point) : ℝ :=
  (∑ e, (w e * rodDerivative tail head zStar d e) ^ 2) +
    nu ^ 2 * ∑ i, (anchorDerivative anchor zStar d i) ^ 2

noncomputable def augmentedForm (tail head : E → V) (anchor : A → V)
    (zStar : V → Point) (w : E → ℝ) (mu : A → ℝ)
    (nu gamma lam : ℝ) (d : V → Point) : ℝ :=
  stressForm tail head anchor w mu d +
    gamma * jacobianForm tail head anchor zStar w nu d -
    lam * anchorSquare anchor d

/-- General anchor-only rigidity theorem.  All assumptions have elementary
geometric meanings: reference contacts, unit anchors, force stationarity,
and positivity of one explicitly defined quadratic form on the subspace
with the fixed vertex removed. -/
theorem realization_eq_of_anchor_ball
    (tail head : E → V) (anchor : A → V) (fixed : V)
    (zStar z : V → Point) (w : E → ℝ) (mu : A → ℝ)
    (t nu gamma lam radius : ℝ)
    (hcontact : ∀ e, sqDist (zStar (tail e)) (zStar (head e)) = t)
    (hrod : ∀ e, sqDist (z (tail e)) (z (head e)) ≤ t)
    (hunitStar : ∀ i, sqNorm (zStar (anchor i)) = 1)
    (hunit : ∀ i, sqNorm (z (anchor i)) = 1)
    (hfixed : z fixed = zStar fixed)
    (hw : ∀ e, 0 ≤ w e) (hmu : ∀ i, -nu ≤ mu i)
    (hnu : 0 ≤ nu) (hgamma : 0 ≤ gamma)
    (hstationary : ∀ d : V → Point, d fixed = (0, 0) →
      (∑ e, w e * rodDerivative tail head zStar d e) +
        (∑ i, mu i * anchorDerivative anchor zStar d i) = 0)
    (hpositive : ∀ d : V → Point, d fixed = (0, 0) → d ≠ 0 →
      0 < augmentedForm tail head anchor zStar w mu nu gamma lam d)
    (hball : anchorSquare anchor (displacement z zStar) ≤ radius ^ 2)
    (hconstants : 2 * gamma * nu ^ 2 * radius ^ 2 ≤ lam) :
    z = zStar := by
  let d := displacement z zStar
  have hd0 : d fixed = (0, 0) := by simp [d, displacement, vsub, hfixed]
  apply Energy.Graph.AnchorIsolation.realization_eq_of_augmented_positive
    (fun e => (tail e, head e)) anchor zStar z w mu t gamma nu lam (radius^2)
    hw hmu hgamma hnu hcontact hrod hunitStar hunit (hstationary d hd0) hball hconstants
  intro hz
  have hd : d ≠ 0 := by
    intro h
    apply hz
    funext k
    have hk := congrFun h k
    exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst hk))
      (sub_eq_zero.mp (congrArg Prod.snd hk))
  exact hpositive d hd0 hd

end Geometry

def nu20 : ℚ := 9 / 1000
def gamma20 : ℚ := 200
def lambda20 : ℚ := 11 / 25000
def anchorRadius20 : ℚ := 11 / 100

theorem isolation_margin20 :
    lambda20 - 2 * gamma20 * nu20 ^ 2 * anchorRadius20 ^ 2 = 1199 / 25000000 := by
  norm_num [lambda20, gamma20, nu20, anchorRadius20]

theorem isolation_constants20 :
    (2 : ℝ) * 200 * (9 / 1000 : ℝ) ^ 2 * (11 / 100 : ℝ) ^ 2 < 11 / 25000 := by
  norm_num

end DiskCovering.N20.Lower.Candidate.AnchorIsolation
