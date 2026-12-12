module

public import DiskCovering.Exact.Root.ClosedBox

@[expose] public section

namespace DiskCovering.Exact.Root.ClosedBox

/-- Interpret the endpoints of a rational certificate box in the real domain. -/
def ofRat {n : ℕ} (lo hi : Fin n → ℚ) : ClosedBox n :=
  ⟨fun i => (lo i : ℝ), fun i => (hi i : ℝ)⟩

theorem ofRat_left {n : ℕ} (lo hi : Fin n → ℚ) (axis : Fin n) (cut : ℚ) :
    ofRat lo (Function.update hi axis cut) = (ofRat lo hi).left axis (cut : ℝ) := by
  refine ClosedBox.ext ?_ ?_
  · rfl
  · exact Function.comp_update (fun a : ℚ => (a : ℝ)) hi axis cut

theorem ofRat_right {n : ℕ} (lo hi : Fin n → ℚ) (axis : Fin n) (cut : ℚ) :
    ofRat (Function.update lo axis cut) hi = (ofRat lo hi).right axis (cut : ℝ) := by
  refine ClosedBox.ext ?_ ?_
  · exact Function.comp_update (fun a : ℚ => (a : ℝ)) lo axis cut
  · rfl

/-- A rational cut covers the entire real parent box with closed children. -/
theorem ofRat_split_covers {n : ℕ} (lo hi : Fin n → ℚ) (axis : Fin n) (cut : ℚ)
    {x : Fin n → ℝ} (hx : (ofRat lo hi).Contains x) :
    (ofRat lo (Function.update hi axis cut)).Contains x ∨
      (ofRat (Function.update lo axis cut) hi).Contains x := by
  rw [ofRat_left, ofRat_right]
  exact (ofRat lo hi).split_covers axis (cut : ℝ) hx

end DiskCovering.Exact.Root.ClosedBox
