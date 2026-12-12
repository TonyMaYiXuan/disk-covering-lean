module

public import DiskCovering.N27.Lower.B17.PhaseClosure.B17ExitBank
public import DiskCovering.N27.Lower.B17.Posterior.Product.Bundle00
public import DiskCovering.N27.Lower.Residual.Posterior.Product.Direct
public import DiskCovering.N27.Lower.B17.Posterior.Product.Bundle01
public import DiskCovering.N27.Lower.B17.RingArea.Bundle02
public import DiskCovering.N27.Lower.B17.RingArea.ChoiceCover
public import DiskCovering.N27.Lower.B17.RingArea.Bundle03

@[expose] public section

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product
open Residual.Posterior.Product (Block checked gate)
open Residual.Posterior (Entry)
open DiskCovering.Geometry.Basic (length)

open Residual.PhaseClosure DiskCovering.N27.Lower.B17.Posterior.Product.PhaseClosure

/-- Look up the single interpreted physical requirement selected by its original global offset. -/
def b17Exit (id : Nat) : Option (Residual.PhaseClosure.FiniteExitBank.Entry 16) := do
  if h : id < 3311 then return DiskCovering.N27.Lower.B17.PhaseClosure.B17ExitBank.prefixEntry ⟨id,h⟩
  let s := id-3311
  if h : s < DiskCovering.N27.Lower.B17.PhaseClosure.B17CompactSuffixData.rows.size then return DiskCovering.N27.Lower.B17.PhaseClosure.B17ExitBank.suffixEntry ⟨s,h⟩
  let o := s-DiskCovering.N27.Lower.B17.PhaseClosure.B17CompactSuffixData.rows.size
  if o < 5234 then return ← B17Paid.lookup o
  let w := o-5234
  if h : w < DiskCovering.N27.Lower.B17.PhaseClosure.B17CompactWheelMapsData.rows.size then return DiskCovering.N27.Lower.B17.PhaseClosure.B17ExitBank.wheelEntry ⟨w,h⟩
  let p := w-DiskCovering.N27.Lower.B17.PhaseClosure.B17CompactWheelMapsData.rows.size
  if h : p < 15655 then return DiskCovering.N27.Lower.B17.PhaseClosure.B17ExitBank.pathEntry ⟨p,h⟩
  none

def retained (ids : List Nat) : Array (Residual.PhaseClosure.FiniteExitBank.Entry 16) := (ids.filterMap b17Exit).toArray

def residualGate (contexts : Nat → Residual.PhaseClosure.ProductContext.Context) (core : Residual.PhaseClosure.ProductContext.Factor)
    (ids keys : List Nat) (code : String) : Bool :=
  let bank := retained ids
  decide (bank.size = ids.length) && gate 17 (Residual.PhaseClosure.FiniteExitBank.masks bank) contexts core keys code

def residual (contexts : Nat → Residual.PhaseClosure.ProductContext.Context) (core : Residual.PhaseClosure.ProductContext.Factor)
    (binding : ∀ k, (contexts k).factor 0 = core) (ids keys : List Nat) (code : String)
    (ok : residualGate contexts core ids keys code = true) : Block 16 contexts :=
  checked 16 (Residual.PhaseClosure.FiniteExitBank.masks (retained ids)) (Residual.PhaseClosure.FiniteExitBank.excluded (retained ids))
    contexts core binding keys code (Bool.and_eq_true_iff.mp ok).2

end DiskCovering.N27.Lower.B17.Posterior.Product
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product

open DiskCovering.N27.Lower.Classification

/-- Every term is named by the corresponding actual-parent exclusion.
The balanced word is used in the nine-shell parent. -/
def omittedWords (k : Nat) : List (List Nat) :=
  RingArea.Classification.Area17.ThinMounted.bank.val ++ RingArea.Classification.Area17.sectorWords false ++
    RingArea.Classification.Area17.Choice.closed ++ (if k = 9 then [RingArea.Classification.Area17.Star.word] else [])

end DiskCovering.N27.Lower.B17.Posterior.Product
end
