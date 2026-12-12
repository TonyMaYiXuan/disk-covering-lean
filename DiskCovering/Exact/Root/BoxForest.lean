module

public import DiskCovering.Exact.Root.ClosedBox

@[expose] public section

namespace DiskCovering.Exact.Root

/-- A closed-box forest with optional narrowing justified on the actual
admissible points. Leaves carry the original certificate labels. -/
inductive BoxForest (n : ℕ) (Label : Type*) (admissible : (Fin n → ℝ) → Prop) :
    ClosedBox n → Type _
  | empty {b : ClosedBox n} (empty_sound : ¬ ∃ x, b.Contains x) : BoxForest n Label admissible b
  | leaf {b : ClosedBox n} (tag : Label) : BoxForest n Label admissible b
  | split {b : ClosedBox n} (axis : Fin n) (cut : ℝ)
      (left : BoxForest n Label admissible (ClosedBox.left b axis cut))
      (right : BoxForest n Label admissible (ClosedBox.right b axis cut)) : BoxForest n Label admissible b
  | tighten {b next : ClosedBox n}
      (contains : ∀ x, admissible x → b.Contains x → next.Contains x)
      (child : BoxForest n Label admissible next) : BoxForest n Label admissible b

namespace BoxForest

variable {n : ℕ} {Label : Type*} {admissible : (Fin n → ℝ) → Prop}

/-! A leaf obligation belongs to a particular tree.  It is never required for
arbitrary tags or boxes outside that tree. -/
def ForallLeaves {b : ClosedBox n}
    (t : BoxForest n Label admissible b) (L : Label → ClosedBox n → Prop) : Prop :=
  match t with
  | .empty _ => True
  | @BoxForest.leaf _ _ _ b tag => L tag b
  | .split _ _ left right => left.ForallLeaves L ∧ right.ForallLeaves L
  | .tighten _ child => child.ForallLeaves L

theorem forallLeaves_mono {b : ClosedBox n}
    {L K : Label → ClosedBox n → Prop} (t : BoxForest n Label admissible b)
    (h : t.ForallLeaves L)
    (himp : ∀ tag b, L tag b → K tag b) : t.ForallLeaves K := by
  induction t with
  | empty _ => trivial
  | leaf tag => exact himp tag _ h
  | split axis cut left right ihl ihr => exact ⟨ihl h.1, ihr h.2⟩
  | tighten _ _ ih => exact ih h

theorem forallLeaves_compose {b : ClosedBox n}
    {A B C : Label → ClosedBox n → Prop} (t : BoxForest n Label admissible b)
    (ha : t.ForallLeaves A) (hb : t.ForallLeaves B)
    (hcomp : ∀ tag box, A tag box → B tag box → C tag box) :
    t.ForallLeaves C := by
  induction t with
  | empty _ => trivial
  | leaf tag => exact hcomp tag _ ha hb
  | split axis cut left right ihl ihr =>
    exact ⟨ihl ha.1 hb.1, ihr ha.2 hb.2⟩
  | tighten _ _ ih => exact ih ha hb

theorem excludes {P : (Fin n → ℝ) → Prop}
    {b : ClosedBox n} (t : BoxForest n Label admissible b)
    (leaf_sound : t.ForallLeaves (fun _ b =>
      ∀ x : Fin n → ℝ, b.Contains x → P x → False)) :
    ∀ x, b.Contains x → P x → admissible x → False := by
  induction t with
  | empty hEmpty =>
    intro x hx hp ha
    exact hEmpty ⟨x, hx⟩
  | leaf tag =>
    intro x hx hp ha
    exact leaf_sound x hx hp
  | @split b axis cut left right ihl ihr =>
    intro x hx hp ha
    rcases DiskCovering.Exact.Root.ClosedBox.split_covers b axis cut hx with hleft | hright
    · exact ihl leaf_sound.1 x hleft hp ha
    · exact ihr leaf_sound.2 x hright hp ha
  | tighten contains _ ih =>
    intro x hx hp ha
    exact ih leaf_sound x (contains x ha hx) hp ha

end BoxForest
end DiskCovering.Exact.Root
