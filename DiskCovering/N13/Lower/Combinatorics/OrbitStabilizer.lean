module

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace DiskCovering.N13.Lower.Combinatorics.Orbit

variable {G X : Type*} [Group G] [MulAction G X]

/-- For a chosen labelled object, every coordinate chart producing its same
labelled image is its composite with exactly one stabilizer element.
The chart family only needs to be closed under such changes of labels. -/
def winningChartEquiv (x : X) (chart : G → Prop) (chosen : G) (hc : chart chosen)
    (stable : ∀ g s, chart g → s • x = x → chart (g*s)) :
    {s : G // s • x = x} ≃ {g : G // chart g ∧ g • x = chosen • x} where
  toFun s := ⟨chosen*s.val, stable chosen s.val hc s.property,
    by rw [mul_smul, s.property]⟩
  invFun g := ⟨chosen⁻¹*g.val, by rw [mul_smul, g.property.2, inv_smul_smul]⟩
  left_inv s := by
    apply Subtype.ext
    simp only [inv_mul_cancel_left]
  right_inv g := by
    apply Subtype.ext
    simp only [mul_inv_cancel_left]

theorem winningChart_count (x : X) (chart : G → Prop) (chosen : G) (hc : chart chosen)
    (stable : ∀ g s, chart g → s • x = x → chart (g*s)) :
    Nat.card {s : G // s • x = x} = Nat.card {g : G // chart g ∧ g • x = chosen • x} :=
  Nat.card_congr (winningChartEquiv x chart chosen hc stable)

/-- A fingerprint need only be invariant under changes of labels. Distinct
observed fingerprints even suffice when the function has collisions elsewhere. -/
theorem images_disjoint_of_key {K : Type*} (key : X → K)
    (invariant : ∀ (g : G) (x : X), key (g • x) = key x)
    {x y : X} (different : key x ≠ key y) (g h : G) : g • x ≠ h • y := by
  intro he
  exact different ((invariant g x).symm.trans ((congrArg key he).trans (invariant h y)))

end DiskCovering.N13.Lower.Combinatorics.Orbit
