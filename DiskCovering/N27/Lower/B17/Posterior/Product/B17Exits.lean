module

public import DiskCovering.N27.Lower.B17.PhaseClosure.B17ExitBank
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid
public import DiskCovering.N27.Lower.Posterior.Product.Direct
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Context

@[expose] public section

namespace DiskCovering.N27.Posterior.Product

open PhaseClosure

/-- Look up the single interpreted physical requirement selected by its original global offset. -/
def b17Exit (id : Nat) : Option (FiniteExitBank.Entry 16) := do
  if h : id < 3311 then return B17ExitBank.prefixEntry ⟨id,h⟩
  let s := id-3311
  if h : s < B17CompactSuffixData.rows.size then return B17ExitBank.suffixEntry ⟨s,h⟩
  let o := s-B17CompactSuffixData.rows.size
  if o < 5234 then return ← B17Paid.lookup o
  let w := o-5234
  if h : w < B17CompactWheelMapsData.rows.size then return B17ExitBank.wheelEntry ⟨w,h⟩
  let p := w-B17CompactWheelMapsData.rows.size
  if h : p < 15655 then return B17ExitBank.pathEntry ⟨p,h⟩
  none

def retained (ids : List Nat) : Array (FiniteExitBank.Entry 16) := (ids.filterMap b17Exit).toArray

def residualGate (contexts : Nat → ProductContext.Context) (core : ProductContext.Factor)
    (ids keys : List Nat) (code : String) : Bool :=
  let bank := retained ids
  decide (bank.size = ids.length) && gate 17 (FiniteExitBank.masks bank) contexts core keys code

def residual (contexts : Nat → ProductContext.Context) (core : ProductContext.Factor)
    (binding : ∀ k, (contexts k).factor 0 = core) (ids keys : List Nat) (code : String)
    (ok : residualGate contexts core ids keys code = true) : Block 16 contexts :=
  checked 16 (FiniteExitBank.masks (retained ids)) (FiniteExitBank.excluded (retained ids))
    contexts core binding keys code (Bool.and_eq_true_iff.mp ok).2

end DiskCovering.N27.Posterior.Product
