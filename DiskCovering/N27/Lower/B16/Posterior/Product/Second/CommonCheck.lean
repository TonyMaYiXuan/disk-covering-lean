module

public import DiskCovering.N27.Lower.B16.Posterior.Product.Bundle01

@[expose] public section

namespace DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck
open Residual.Posterior.Product (checked coreMask directCheck)
open DiskCovering.Geometry.Basic (length)

open Residual.PhaseClosure DiskCovering.N27.Lower.Classification Residual.PhaseClosure.ProductContext Residual.PhaseClosure.ProductNetwork

private def contextOn (core : Factor) (id : Nat) : Context :=
  let word := DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.word 10 id
  let faces := Residual.PhaseClosure.ActualFiniteNetwork.oiiFaces 16 word
  Residual.PhaseClosure.ProductContext.Context.ordered (ownerMask DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.hs ||| facesMask faces) faces core (outerFactor 16 word)

/-- Materialize the actual central factor once for the common rows of a block. -/
@[noinline] private def checkOn (core : Factor) (parts : List (List (Nat × Nat))) : Bool :=
  let check := directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch (contextOn core) (coreMask core)
  parts.all fun rows => rows.all check

@[no_expose] def check (parts : List (List (Nat × Nat))) : Bool :=
  checkOn DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData parts

theorem partGate {parts : List (List (Nat × Nat))} (checked : check parts = true)
    (i : Fin parts.length) :
    parts[i.val].all (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext
      DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon) = true := by
  have allChecked : parts.all (fun rows => rows.all
      (directCheck DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondCommon)) = true := checked
  exact List.all_eq_true.mp allChecked _ (List.getElem_mem i.isLt)

end DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.CommonCheck
