module

public import DiskCovering.N19.Lower.Residual.HalfInput
public import DiskCovering.N19.Lower.Residual.EmptyHalf
public import DiskCovering.N19.Lower.Residual.BoxPartition

@[expose] public section

/-! The actual three half roles are (r,s,d), (r,s,1-d), and (s,r,1-d).
These transformations retain both their exact rational source boxes and
the corresponding real parameter transformations. -/
namespace DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding
open DiskCovering.Exact.Root (ClosedBox)

open DiskCovering.N19.Lower.Residual.Hexagon.BoxPartition

def roleBox (b : Box) (role : Fin 3) : Box :=
  if role = 0 then b else if role = 1 then
    ⟨![b.lower 0, b.lower 1, 1 - b.upper 2],
      ![b.upper 0, b.upper 1, 1 - b.lower 2]⟩
  else
    ⟨![b.lower 1, b.lower 0, 1 - b.upper 2],
      ![b.upper 1, b.upper 0, 1 - b.lower 2]⟩

def roleParameters (x : Fin 3 → ℝ) (role : Fin 3) : Fin 3 → ℝ :=
  if role = 0 then x else if role = 1 then
    ![x 0, x 1, 1 - x 2]
  else ![x 1, x 0, 1 - x 2]

theorem role_contains (b : Box) (role : Fin 3) (x : Fin 3 → ℝ)
    (hx : b.Contains x) : (roleBox b role).Contains (roleParameters x role) := by
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  change (b.lower 0 : ℝ) ≤ x 0 ∧ x 0 ≤ (b.upper 0 : ℝ) at h₀
  change (b.lower 1 : ℝ) ≤ x 1 ∧ x 1 ≤ (b.upper 1 : ℝ) at h₁
  change (b.lower 2 : ℝ) ≤ x 2 ∧ x 2 ≤ (b.upper 2 : ℝ) at h₂
  fin_cases role
  · simpa [roleBox, roleParameters] using hx
  · intro j
    fin_cases j <;>
      simp [roleBox, roleParameters, BoxPartition.Box.toClosedBox, DiskCovering.Exact.Root.ClosedBox.ofRat, Rat.cast_sub] <;>
      constructor <;> linarith [h₀.1, h₀.2, h₁.1, h₁.2, h₂.1, h₂.2]
  · intro j
    fin_cases j <;>
      simp [roleBox, roleParameters, BoxPartition.Box.toClosedBox, DiskCovering.Exact.Root.ClosedBox.ofRat, Rat.cast_sub] <;>
      constructor <;> linarith [h₀.1, h₀.2, h₁.1, h₁.2, h₂.1, h₂.2]

def checkInput (boxes : Fin 217 → Box) (input : DiskCovering.N19.Lower.Residual.Hexagon.HalfInput.Input) : Bool :=
  decide (∀ j,
    input.boxLower j = (roleBox (boxes input.leaf) input.role).lower j ∧
    input.boxUpper j = (roleBox (boxes input.leaf) input.role).upper j)

def checkEmpty (boxes : Fin 217 → Box) (c : DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalf.Certificate) : Bool :=
  decide (c.rLower = (roleBox (boxes c.leaf) c.role).lower 0 ∧
    c.rUpper = (roleBox (boxes c.leaf) c.role).upper 0 ∧
    c.sLower = (roleBox (boxes c.leaf) c.role).lower 1 ∧
    c.sUpper = (roleBox (boxes c.leaf) c.role).upper 1 ∧
    c.dLower = (roleBox (boxes c.leaf) c.role).lower 2 ∧
    c.dUpper = (roleBox (boxes c.leaf) c.role).upper 2)

theorem input_contains (boxes : Fin 217 → Box) (input : DiskCovering.N19.Lower.Residual.Hexagon.HalfInput.Input)
    (hc : checkInput boxes input = true) (x : Fin 3 → ℝ)
    (hx : (boxes input.leaf).Contains x) :
    ∀ j, (input.boxLower j : ℝ) ≤ roleParameters x input.role j ∧
      roleParameters x input.role j ≤ (input.boxUpper j : ℝ) := by
  have he : ∀ j,
      input.boxLower j = (roleBox (boxes input.leaf) input.role).lower j ∧
      input.boxUpper j = (roleBox (boxes input.leaf) input.role).upper j :=
    of_decide_eq_true hc
  have h := role_contains (boxes input.leaf) input.role x hx
  intro j
  rw [(he j).1, (he j).2]
  exact h j

end DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding
