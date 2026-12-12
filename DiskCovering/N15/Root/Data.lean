module

public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N15.Root.Data.Block000
meta import DiskCovering.N15.Root.Data.Block000
public import DiskCovering.N15.Root.Data.Block001
meta import DiskCovering.N15.Root.Data.Block001
public import DiskCovering.N15.Root.Data.Block002
meta import DiskCovering.N15.Root.Data.Block002

@[expose] public section

/-! Exact rational preconditioner entries for the 148-dimensional Newton box.
Generated from the inverse Jacobian rational approximation; only soundness of
the contraction check uses these values. -/
namespace DiskCovering.N15.Root
open DiskCovering.N15.Root.Data (inversePart0 inversePart1 inversePart2)

open DiskCovering.Exact.Certificate.CompactStream

def inverseDenominator : Nat := 100000000000000000000000000000000000000000000000000000000000000000000000000000000

def inversePayload : Payload := ⟨21904, inversePart0 ++ inversePart1 ++ inversePart2⟩

def inverseNumerators : Array (Array Int) :=
  match inversePayload.decode with
  | none => #[]
  | some flat =>
      if flat.size == 148 * 148 then
        Array.ofFn fun i : Fin 148 =>
          Array.ofFn fun j : Fin 148 => flat[i.val * 148 + j.val]!
      else #[]

end DiskCovering.N15.Root
