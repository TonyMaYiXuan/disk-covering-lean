module

public import DiskCovering.N29.Lower.B16.K11.AreaController
meta import DiskCovering.N29.Lower.B16.K11.AreaController

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.Signed
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (dot sqNorm)
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open Residual.Twelve.Receiver.BridgeLeaf.Angles (Kind)
open Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal (epsilon)
open Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Gaussian (work stepAt)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open scoped BigOperators

def proposalFast (i : Id) : Option Table :=
  let (qden, B) := buildIntMatrix 70 (form i)
  let initial := Array.ofFn fun a : Node =>
    let ra := B.getD (coordinate a).val #[]
    Array.ofFn fun b : Node =>
      let xb := (coordinate b).val
      let yb := 70 + xb
      ((ra.getD xb 0 * work) / qden, (-(ra.getD yb 0) * work) / qden)
  (List.range 54).foldlM (stepAt 70) initial

def checkFast (i : Id) : Bool :=
  match proposalFast i with
  | none => false
  | some u =>
    let w := boundary u
    let k := if (pp i).degree = 2 then Kind.gram else .cubic
    DiskCovering.Energy.Schur.Exact.HermitianSchur.check
      (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.hermitian (residual i w)) &&
      (angle k w || angle .quartic w)

def rangeCheckFast (lo len : Nat) : Bool :=
  (List.range len).all fun d =>
    if h : lo + d < 9312 then
      let i : Id := ⟨lo + d, h⟩
      if condition i then checkFast i else true
    else false

theorem rangeCheckFast_paid {lo len : Nat}
    (pass : rangeCheckFast lo len = true) (i : Id) (active : condition i = true)
    (lower : lo ≤ i.val) (upper : i.val < lo + len) :
    checkFast i = true := by
  have d : i.val - lo ∈ List.range len := List.mem_range.mpr (by omega)
  have atWord := List.all_eq_true.mp pass _ d
  have addr : lo + (i.val - lo) = i.val := by omega
  simpa [addr, i.isLt, active] using atWord

noncomputable section

variable {n : Nat} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {v o : S → Fin n} {hb : (positiveOwners d).card = 16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {b : Bool} {a : S}

theorem exclude_of_checkFast {i : Id} (live : (polynomial i).isSome = true) (Z : Placed W (g i) b a)
    (fees : Charges (g i) Z.z r) (areas : AreaWallet (g i) Z.z r) (hr : 0 ≤ r)
    (cap : r ≤ (Root.cap : ℝ)) (pass : checkFast i = true) : False := by
  unfold checkFast at pass
  cases found : proposalFast i with
  | none => simp only [found] at pass; cases pass
  | some u =>
    let w := boundary u
    let k := if (pp i).degree = 2 then Kind.gram else .cubic
    have ok : (DiskCovering.Energy.Schur.Exact.HermitianSchur.check
        (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.hermitian (residual i w)) &&
        (angle k w || angle .quartic w)) = true := by
      simpa only [found] using pass
    obtain ⟨schurOk, angOr⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨kind, angOk⟩ : ∃ c, angle c w = true := by
      rcases Bool.or_eq_true_iff.mp angOr with h | h
      · exact ⟨k, h⟩
      · exact ⟨.quartic, h⟩
    have low := DiskCovering.N29.Lower.B16.Classification.SixteenSigned.price kind w threshold
      (fun p bad => by simp [w, boundary, bad]) (angle_paid angOk) Z.order
    have top := original_budget live Z fees areas
    have psd : 0 ≤ value Z.z (residual i w) := by
      rw [← DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.hermitian_sound]
      exact DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound _ schurOk Z.z
    have val : value Z.z (boundForm w) = DiskCovering.N29.Lower.B16.Classification.SixteenSigned.terminalValue w (Z.z ∘ anchor) := by
      simp only [boundForm, sq, det, value_all, value_append, value_weight, value_one,
        Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,
        Rat.cast_div, Rat.cast_ofNat, DiskCovering.N29.Lower.B16.Classification.SixteenSigned.terminalValue,
        Fintype.sum_prod_type, Function.comp_apply]
    have each (j : O) : dot (Z.z (anchor j)) (Z.z (anchor j)) = 1 := by
      have unit := Z.order.unit_length j
      dsimp [Function.comp_apply, sqNorm, dot] at unit ⊢
      linarith only [unit]
    have unit : value Z.z unitForm = 16 := by
      simp [unitForm, xy, Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value, each]
    simp only [residual, value_append, value_weight, Rat.cast_neg, Rat.cast_one, val, unit] at psd
    simp only [threshold, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at low
    linarith only [psd, low, top, pow_le_pow_left₀ hr cap 2]

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.Signed
