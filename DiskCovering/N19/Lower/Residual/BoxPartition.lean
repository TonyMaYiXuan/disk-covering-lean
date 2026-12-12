module

public import DiskCovering.Exact.Root.RationalClosedBox

@[expose] public section

/-! A purely rational binary box tree, with real coverage semantics. -/
namespace DiskCovering.N19.Lower.Residual.Hexagon.BoxPartition
open Exact.Root (ClosedBox)

structure Box where
  lower : Fin 3 → ℚ
  upper : Fin 3 → ℚ

def Box.toClosedBox (b : Box) : ClosedBox 3 :=
  Exact.Root.ClosedBox.ofRat b.lower b.upper

def Box.Contains (b : Box) (x : Fin 3 → ℝ) : Prop :=
  b.toClosedBox.Contains x

def Box.left (b : Box) (axis : Fin 3) (cut : ℚ) : Box :=
  ⟨b.lower, Function.update b.upper axis cut⟩

def Box.right (b : Box) (axis : Fin 3) (cut : ℚ) : Box :=
  ⟨Function.update b.lower axis cut, b.upper⟩

theorem Box.left_cast (b : Box) (axis : Fin 3) (cut : ℚ) :
    (b.left axis cut).toClosedBox = b.toClosedBox.left axis (cut : ℝ) :=
  Exact.Root.ClosedBox.ofRat_left b.lower b.upper axis cut

theorem Box.right_cast (b : Box) (axis : Fin 3) (cut : ℚ) :
    (b.right axis cut).toClosedBox = b.toClosedBox.right axis (cut : ℝ) :=
  Exact.Root.ClosedBox.ofRat_right b.lower b.upper axis cut

theorem Box.split_covers (b : Box) (axis : Fin 3) (cut : ℚ)
    {x : Fin 3 → ℝ} (hx : b.Contains x) :
    (b.left axis cut).Contains x ∨ (b.right axis cut).Contains x :=
  Exact.Root.ClosedBox.ofRat_split_covers b.lower b.upper axis cut hx

inductive Tree (n : ℕ) where
  | leaf (index : Fin n)
  | split (axis : Fin 3) (cut : ℚ) (left right : Tree n)

def Tree.check {n : ℕ} (boxes : Fin n → Box) : Tree n → Box → Bool
  | .leaf i, b => decide (∀ j, b.lower j = (boxes i).lower j ∧
      b.upper j = (boxes i).upper j)
  | .split axis cut l r, b =>
      l.check boxes (b.left axis cut) && r.check boxes (b.right axis cut)

/-- A checked tree covers its entire real root box.  Closed split faces
are included in both children, so no boundary point is lost. -/
theorem Tree.sound {n : ℕ} (boxes : Fin n → Box) (tree : Tree n)
    (root : Box) (hc : tree.check boxes root = true)
    {x : Fin 3 → ℝ} (hx : root.Contains x) :
    ∃ i : Fin n, (boxes i).Contains x := by
  induction tree generalizing root with
  | leaf i =>
      have he : ∀ j, root.lower j = (boxes i).lower j ∧
          root.upper j = (boxes i).upper j := by
        simpa [Tree.check] using hc
      refine ⟨i, ?_⟩
      intro j
      have hj := hx j
      change (root.lower j : ℝ) ≤ x j ∧ x j ≤ (root.upper j : ℝ) at hj
      change ((boxes i).lower j : ℝ) ≤ x j ∧ x j ≤ ((boxes i).upper j : ℝ)
      simpa only [(he j).1, (he j).2] using hj
  | split axis cut l r ihl ihr =>
      have hchildren := Bool.and_eq_true_iff.mp hc
      rcases root.split_covers axis cut hx with hl | hr
      · exact ihl (root.left axis cut) hchildren.1 hl
      · exact ihr (root.right axis cut) hchildren.2 hr

end DiskCovering.N19.Lower.Residual.Hexagon.BoxPartition
