module

public import Mathlib.Data.List.FinRange

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17AddressCheck

def lookup {count : Nat} (address indices : Array Nat) (thinWords : Array (List Nat))
    (word : Nat → List Nat) (i : Fin count) : Bool :=
  let pos := address[i.val]?.getD 0
  if pos < count then decide (indices[pos]? = some i.val)
  else decide (thinWords[pos - count]? = some (word i.val))

/-- Share the actual address and certificate arrays across the full finite domain. -/
@[noinline, no_expose] def check (count : Nat) (address indices : Array Nat)
    (thinWords : Array (List Nat)) (word : Nat → List Nat) : Bool :=
  (List.finRange count).all (lookup address indices thinWords word)

theorem at_of_check {count : Nat} {address indices : Array Nat} {thinWords : Array (List Nat)}
    {word : Nat → List Nat} (checked : check count address indices thinWords word = true)
    (i : Fin count) : lookup address indices thinWords word i = true :=
  List.all_eq_true.mp checked i (List.mem_finRange i)

end DiskCovering.N27.Posterior.Product.B17AddressCheck
