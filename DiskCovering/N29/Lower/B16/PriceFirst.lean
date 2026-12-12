module

public import DiskCovering.N29.Lower.B16.Price
meta import DiskCovering.N29.Lower.B16.Price

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenPrice
open OwnerAnnulus.Sixteen.SourceWord (Physical)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem first : Exact.Matrix.RationalLDL.check (matrix (tickets.get 0))=true := by native_decide

def Remaining (t : Fin 71) : Prop := (∃ i : Fin 7,scalar.get i=t) ∨
  ∃ j : Fin 64,j≠0 ∧ (tickets.get j).index=t ∧ Exact.Matrix.RationalLDL.check (matrix (tickets.get j))=false

theorem remaining {t : Fin 71} {z : DiskCovering.N29.Lower.B16.Classification.SixteenJoint.Node→Point} {r : ℝ} (Y : Physical t z r)
    (small : r^2≤(Root.cap:ℝ)^2) : Remaining t := by
  rcases splitRow t with sc|⟨j,rfl⟩
  · exact Or.inl sc
  have no : Exact.Matrix.RationalLDL.check (matrix (tickets.get j))=false :=
    Bool.eq_false_iff.mpr (impossible j Y small)
  have nz : j≠0 := by rintro rfl;rw [first] at no;contradiction
  exact Or.inr ⟨j,nz,rfl,no⟩
end DiskCovering.N29.Lower.B16.Classification.SixteenPrice
