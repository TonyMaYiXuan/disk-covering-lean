module

public import DiskCovering.N29.Lower.B16.K11.PortInput
public import DiskCovering.N29.Lower.B16.K11.AnchorWindowTable
public import DiskCovering.Energy.Schur.HermitianSchur
meta import DiskCovering.N29.Lower.B16.K11.PortInput
meta import DiskCovering.N29.Lower.B16.K11.AnchorWindowTable
meta import DiskCovering.Energy.Schur.HermitianSchur

public import DiskCovering.Energy.Schur.HermitianSchurBridge
meta import DiskCovering.Energy.Schur.HermitianSchurBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
open Geometry.Basic (cross dot sqNorm)

open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped BigOperators

abbrev HTerms := DiskCovering.Energy.Schur.Exact.HermitianSchur.Terms 70

def expand : ℚ × Atom 70 → HTerms
  | (a, .sq u v) => [(a, .rod u v)]
  | (a, .scalar u v) => [(a/2, .norm u), (a/2, .norm v), (-a/2, .rod u v)]
  | (a, .determinant u v) => [(a, .cross u v)]

def hermitian (terms : R) : HTerms := terms.flatMap expand

noncomputable section

private theorem evaluate_append (z : Node → Point) (x y : HTerms) :
    DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z (x ++ y) = DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z x + DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z y := by
  induction x with
  | nil => simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
  | cons t xs ih => simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval, ih, add_assoc]

private theorem expand_sound (z : Node → Point) (t : ℚ × Atom 70) :
    DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z (expand t) = (t.1 : ℝ)*t.2.value z := by
  rcases t with ⟨a, r⟩
  cases r <;> simp [expand, DiskCovering.Energy.Schur.Exact.HermitianSchur.eval, DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval, Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,
    dot, sqNorm, sqDist, Rat.cast_div]; ring

theorem hermitian_sound (z : Node → Point) (terms : R) :
    DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z (hermitian terms) = value z terms := by
  induction terms with
  | nil => rfl
  | cons t rest ih =>
    change DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z (expand t ++ hermitian rest) = _
    rw [evaluate_append, expand_sound, ih]
    rfl

end

def phaseCoefficients (k : Nat) : ℚ × ℚ := ((phaseAt k).cosine, (phaseAt k).sine)

def coefficientsFrom (entries : Array Nat) (u v : Fin 16) : ℚ × ℚ :=
  phaseCoefficients (entries.getD (pairs.idxOf (u,v)) 0)

theorem coefficientsFrom_map (f : Fin 16 → Fin 16 → Nat) {u v : Fin 16} (h : u < v) :
    coefficientsFrom (pairs.map (fun p => f p.1 p.2)).toArray u v = phaseCoefficients (f u v) := by
  have mem : (u,v) ∈ pairs := by simp [pairs,h]
  simp only [coefficientsFrom, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_idxOf mem,
    Option.map_some, Option.getD_some]

def firstForm : R := formWith firstId (coefficientsFrom firstEntries)

theorem first_form_of_window_addresses (f : Fin 16 → Fin 16 → Nat)
    (addresses : (pairs.map (fun p => f p.1 p.2)).toArray = firstEntries) :
    firstForm = formWith firstId (fun u v => phaseCoefficients (f u v)) := by
  unfold firstForm
  apply formWith_congr firstId
  intro u v ordered
  rw [← addresses, coefficientsFrom_map _ ordered]

set_option maxHeartbeats 2000000 in
theorem first_sources : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.book.isSome = true ∧ firstEntries.size = 120 ∧
    firstEntries.all (fun k => decide (k < windows.size)) = true := by native_decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
theorem first_schur : firstId = 108 ∧ (anchored firstId).isSome = true ∧
    DiskCovering.Energy.Schur.Exact.HermitianSchur.check (hermitian firstForm) = true := by native_decide

theorem first_form_nonnegative (z : Node → Point) : 0 ≤ value z firstForm := by
  rw [← hermitian_sound]
  exact DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound _ first_schur.2.2 z

def term (w : S→Nat) (m : T) : Item→R :=
  termWith w (fun i j => ((phase m i j).cosine, (phase m i j).sine))

def form (i : Id) : R :=
  let m := matrixAt (g i)
  formWith i (fun u v => ((phase m u v).cosine, (phase m u v).sine))

/-- Both consumers assemble the form from the same 286 tickets, with the representative's
120 phase addresses identified by the original directed window check. -/
theorem first_form_eq : firstForm = form firstId := by
  rw [first_form_of_window_addresses (index (matrixAt (g firstId))) first.2.1]
  rfl

theorem first_production_nonnegative (z : Node → Point) : 0 ≤ value z (form firstId) := by
  rw [← first_form_eq]
  exact first_form_nonnegative z

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
