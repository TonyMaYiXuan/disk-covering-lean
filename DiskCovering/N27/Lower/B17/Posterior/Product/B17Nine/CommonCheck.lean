module

public import DiskCovering.N27.Lower.B17.Posterior.Product.Bundle02

@[expose] public section

namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck
open Residual.Posterior.Product (checked coreMask directCheck)
open DiskCovering.Geometry.Basic (length)

open Residual.PhaseClosure.ProductContext Residual.PhaseClosure.ProductNetwork
open PhaseClosure.B17ProductFinite

open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval

private def tripleCandidates : Finset (Finset (Fin 10)) := Finset.univ.powersetCard 3

@[noinline] private def materializedCore (triples : Finset (Finset (Fin 10))) : Factor :=
  Array.ofFn fun i : Fin 2002 =>
    let adj := DiskCovering.Exact.Certificate.FiniteTable.materialize (Residual.PhaseClosure.OneDeepCoreFramesNineData.original i).adj
    ofFaces (Residual.PhaseClosure.ActualCanonicalOuter.mapFaces (Residual.PhaseClosure.ActualFiniteNetwork.innerLabel hs)
      (triples.filter fun f => Residual.PhaseClosure.ActualCentralFaceCount.cliqueCheck adj.get f = true))

private def actualCore : Factor := materializedCore tripleCandidates

private theorem actualCore_eq : actualCore = coreNine := by
  unfold actualCore materializedCore coreNine coreFactor
  apply congrArg Array.ofFn
  funext i
  simp only [DiskCovering.Exact.Certificate.FiniteTable.materialize_get,
    Residual.PhaseClosure.ActualFiniteNetwork.centralFaces, Residual.PhaseClosure.ActualCentralFaceCount.cliques, tripleCandidates, coresNine]
  rfl

private def contextOn (core : Factor) (key : Nat) : Context :=
  let w := word 9 key
  let faces := Residual.PhaseClosure.ActualFiniteNetwork.oiiFaces 17 w
  Residual.PhaseClosure.ProductContext.Context.ordered (ownerMask hs ||| facesMask faces) faces core (outerFactor 17 w)

@[noinline] private def checkGroupsOn (core : Factor) (groups : List (List (List (Nat × Nat)))) : Bool :=
  let check := directCheck b17Exit (contextOn core) (coreMask core)
  groups.all fun group => group.all fun rows => rows.all check

/-- Use one exact central factor and single gate across all common rows in a nine-shell part file. -/
@[no_expose] def checkGroups (groups : List (List (List (Nat × Nat)))) : Bool :=
  checkGroupsOn actualCore groups

theorem groupPartGate {groups : List (List (List (Nat × Nat)))} (checked : checkGroups groups = true)
    (g : Fin groups.length) (i : Fin groups[g.val].length) :
    groups[g.val][i.val].all (directCheck b17Exit contextNine (coreMask coreNine)) = true := by
  have allChecked : groups.all (fun group => group.all fun rows =>
      rows.all (directCheck b17Exit contextNine (coreMask coreNine))) = true := by
    have h : checkGroupsOn actualCore groups = true := checked
    rw [actualCore_eq] at h
    exact h
  have hg := List.all_eq_true.mp allChecked _ (List.getElem_mem g.isLt)
  exact List.all_eq_true.mp hg _ (List.getElem_mem i.isLt)

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.CommonCheck
