module

public import DiskCovering.N29.Lower.Residual.Twelve.AreaForm
public import DiskCovering.Energy.Schur.HermitianSchur

public import DiskCovering.Energy.Schur.HermitianSchurBridge
meta import DiskCovering.Energy.Schur.HermitianSchurBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OriginalHermitian
open Geometry.Basic (cross dot sqNorm)

open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped BigOperators

variable {n : Nat}
abbrev HTerms (n : Nat) := Energy.Schur.Exact.HermitianSchur.Terms n

def expand : ℚ × Atom n → HTerms n
  | (a, .sq u v) => [(a, .rod u v)]
  | (a, .scalar u v) => [(a/2, .norm u), (a/2, .norm v), (-a/2, .rod u v)]
  | (a, .determinant u v) => [(a, .cross u v)]

def hermitian (terms : Terms n) : HTerms n := terms.flatMap expand

def check (L : Terms n) : Bool := Energy.Schur.Exact.HermitianSchur.check (hermitian L)

noncomputable section

private theorem evaluate_append (z : Fin n → Point) (x y : HTerms n) :
    Energy.Schur.Exact.HermitianSchur.eval z (x ++ y) = Energy.Schur.Exact.HermitianSchur.eval z x + Energy.Schur.Exact.HermitianSchur.eval z y := by
  induction x with
  | nil => simp [Energy.Schur.Exact.HermitianSchur.eval]
  | cons t xs ih => simp [Energy.Schur.Exact.HermitianSchur.eval, ih, add_assoc]

private theorem expand_sound (z : Fin n → Point) (t : ℚ × Atom n) :
    Energy.Schur.Exact.HermitianSchur.eval z (expand t) = (t.1 : ℝ)*t.2.value z := by
  rcases t with ⟨a, r⟩
  cases r <;> simp [expand, Energy.Schur.Exact.HermitianSchur.eval, Energy.Schur.Exact.HermitianSchur.Atom.eval, Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,
    dot, sqNorm, sqDist, Rat.cast_div]; ring

theorem hermitian_sound (z : Fin n → Point) (terms : Terms n) :
    Energy.Schur.Exact.HermitianSchur.eval z (hermitian terms) = value z terms := by
  induction terms with
  | nil => rfl
  | cons t rest ih =>
    change Energy.Schur.Exact.HermitianSchur.eval z (expand t ++ hermitian rest) = _
    rw [evaluate_append, expand_sound, ih]
    rfl

theorem nonnegative {L : Terms n} (h : check L = true) (z : Fin n → Point) : 0 ≤ value z L := by
  rw [← hermitian_sound]
  exact Energy.Schur.Exact.HermitianSchur.check_sound _ h z

end
end DiskCovering.N29.Lower.B15.Classification.OriginalHermitian
