module

public import DiskCovering.N27.Lower.B17.Posterior.Product.Bundle02

@[expose] public section

namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck
open Residual.Posterior.Product (checked coreMask directCheck)
open Residual.Posterior (Entry)
open DiskCovering.Geometry.Basic (length)

open Residual.Posterior.PhaseClosure Residual.PhaseClosure Residual.PhaseClosure.ProductContext Residual.PhaseClosure.ProductNetwork
open PhaseClosure.B17ProductFinite

open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval

private def tripleCandidates : Finset (Finset (Fin 10)) := Finset.univ.powersetCard 3

@[noinline] private def materializedCore (triples : Finset (Finset (Fin 10))) : Factor :=
  Array.ofFn fun i : Fin 1320 =>
    let adj := DiskCovering.Exact.Certificate.FiniteTable.materialize (Residual.PhaseClosure.EightOriginalData.original i).graphFast.adj
    ofFaces (Residual.PhaseClosure.ActualCanonicalOuter.mapFaces (Residual.PhaseClosure.ActualFiniteNetwork.innerLabel hs)
      (triples.filter fun f => Residual.PhaseClosure.ActualCentralFaceCount.cliqueCheck adj.get f = true))

private def actualCore : Factor := materializedCore tripleCandidates

private theorem actualCore_eq : actualCore = coreEight := by
  unfold actualCore materializedCore coreEight coreFactor
  apply congrArg Array.ofFn
  funext i
  simp only [DiskCovering.Exact.Certificate.FiniteTable.materialize_get, Residual.PhaseClosure.EightDeepCatalogue.Entry.graphFast_eq,
    Residual.PhaseClosure.ActualFiniteNetwork.centralFaces, Residual.PhaseClosure.ActualCentralFaceCount.cliques, tripleCandidates, coresEight]
  rfl

private def contextOn (core : Factor) (key : Nat) : Context :=
  let w := word 8 key
  let faces := Residual.PhaseClosure.ActualFiniteNetwork.oiiFaces 17 w
  Residual.PhaseClosure.ProductContext.Context.ordered (ownerMask hs ||| facesMask faces) faces core (outerFactor 17 w)

@[noinline] private def checkOn (core : Factor) (parts : List (List (Nat × Nat))) : Bool :=
  let check := directCheck b17Exit (contextOn core) (coreMask core)
  parts.all fun rows => rows.all check

/-- Use one exact central factor for all common rows in an eight-shell block. -/
@[no_expose] def check (parts : List (List (Nat × Nat))) : Bool :=
  checkOn actualCore parts

theorem partGate {parts : List (List (Nat × Nat))} (checked : check parts = true)
    (i : Fin parts.length) :
    parts[i.val].all (directCheck b17Exit contextEight (coreMask coreEight)) = true := by
  have allChecked : parts.all (fun rows => rows.all
      (directCheck b17Exit contextEight (coreMask coreEight))) = true := by
    have h : checkOn actualCore parts = true := checked
    rw [actualCore_eq] at h
    exact h
  exact List.all_eq_true.mp allChecked _ (List.getElem_mem i.isLt)

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck
