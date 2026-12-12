module

public import DiskCovering.N27.Lower.B16.Posterior.Product.Bundle01

@[expose] public section

namespace DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.ResidualCheck
open Residual.Posterior.Product (checked)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification Residual.PhaseClosure.ProductContext Residual.PhaseClosure.ProductNetwork

open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval

private def tripleCandidates : Finset (Finset (Fin 11)) := Finset.univ.powersetCard 3

@[noinline] private def materializedCore (triples : Finset (Finset (Fin 11))) : Factor :=
  Array.ofFn fun i : Fin 8008 =>
    let adj := DiskCovering.Exact.Certificate.FiniteTable.materialize (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second i)
    ofFaces (Residual.PhaseClosure.ActualCanonicalOuter.mapFaces (Residual.PhaseClosure.ActualFiniteNetwork.innerLabel DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.hs)
      (triples.filter fun f => Residual.PhaseClosure.ActualCentralFaceCount.cliqueCheck adj.get f = true))

private def actualCore : Factor := materializedCore tripleCandidates

private theorem actualCore_eq : actualCore = DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData := by
  unfold actualCore materializedCore DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData coreFactor
  apply congrArg Array.ofFn
  funext i
  simp only [DiskCovering.Exact.Certificate.FiniteTable.materialize_get, Residual.PhaseClosure.ActualFiniteNetwork.centralFaces,
    Residual.PhaseClosure.ActualCentralFaceCount.cliques, tripleCandidates]

private def contextOn (core : Factor) (id : Nat) : Context :=
  let word := DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.word 10 id
  let faces := Residual.PhaseClosure.ActualFiniteNetwork.oiiFaces 16 word
  Residual.PhaseClosure.ProductContext.Context.ordered (ownerMask DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.hs ||| facesMask faces) faces core (outerFactor 16 word)

structure Part where
  exits : List Nat
  keys : List Nat
  code : String

@[noinline] private def checkBatch (core : Factor) (columns : Array Nat) (parts : List Part) : Bool :=
  let context := contextOn core
  parts.all fun part => gate16 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch context core columns part.exits part.keys part.code

/-- Evaluate every residual program of a block with the same materialized central factor. -/
@[no_expose] def check (columns : Array Nat) (parts : List Part) : Bool :=
  checkBatch actualCore columns parts

theorem partGate {columns : Array Nat} {parts : List Part}
    (checked : check columns parts = true) (i : Fin parts.length) :
    gate16 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData
      columns parts[i.val].exits parts[i.val].keys parts[i.val].code = true := by
  have allChecked : parts.all (fun part => gate16 DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits.fetch DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext
    DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondData columns part.exits part.keys part.code) = true := by
    have h : checkBatch actualCore columns parts = true := checked
    rw [actualCore_eq] at h
    exact h
  exact List.all_eq_true.mp allChecked _ (List.getElem_mem i.isLt)

end DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second.ResidualCheck
