module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Second.CommonCheck

open PhaseClosure Classification PhaseClosure.ProductContext PhaseClosure.ProductNetwork

private def contextOn (core : Factor) (id : Nat) : Context :=
  let word := B16Context.word 10 id
  let faces := ActualFiniteNetwork.oiiFaces 16 word
  Context.ordered (ownerMask B16Context.hs ||| facesMask faces) faces core (outerFactor 16 word)

/-- Materialize the actual central factor once for the common rows of a block. -/
@[noinline] private def checkOn (core : Factor) (parts : List (List (Nat × Nat))) : Bool :=
  let check := directCheck B16SecondExits.fetch (contextOn core) (coreMask core)
  parts.all fun rows => rows.all check

@[no_expose] def check (parts : List (List (Nat × Nat))) : Bool :=
  checkOn B16Context.secondData parts

theorem partGate {parts : List (List (Nat × Nat))} (checked : check parts = true)
    (i : Fin parts.length) :
    parts[i.val].all (directCheck B16SecondExits.fetch B16Context.secondContext
      B16Context.secondCommon) = true := by
  have allChecked : parts.all (fun rows => rows.all
      (directCheck B16SecondExits.fetch B16Context.secondContext B16Context.secondCommon)) = true := checked
  exact List.all_eq_true.mp allChecked _ (List.getElem_mem i.isLt)

end DiskCovering.N27.Posterior.Product.B16Second.CommonCheck
