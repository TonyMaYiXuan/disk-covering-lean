module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondExits

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Second.ResidualCheck

open PhaseClosure Classification PhaseClosure.ProductContext PhaseClosure.ProductNetwork

open DiskCovering.Exact

private def tripleCandidates : Finset (Finset (Fin 11)) := Finset.univ.powersetCard 3

@[noinline] private def materializedCore (triples : Finset (Finset (Fin 11))) : Factor :=
  Array.ofFn fun i : Fin 8008 =>
    let adj := FiniteTable.materialize (B16Context.second i)
    ofFaces (ActualCanonicalOuter.mapFaces (ActualFiniteNetwork.innerLabel B16Context.hs)
      (triples.filter fun f => ActualCentralFaceCount.cliqueCheck adj.get f = true))

private def actualCore : Factor := materializedCore tripleCandidates

private theorem actualCore_eq : actualCore = B16Context.secondData := by
  unfold actualCore materializedCore B16Context.secondData coreFactor
  apply congrArg Array.ofFn
  funext i
  simp only [FiniteTable.materialize_get, ActualFiniteNetwork.centralFaces,
    ActualCentralFaceCount.cliques, tripleCandidates]

private def contextOn (core : Factor) (id : Nat) : Context :=
  let word := B16Context.word 10 id
  let faces := ActualFiniteNetwork.oiiFaces 16 word
  Context.ordered (ownerMask B16Context.hs ||| facesMask faces) faces core (outerFactor 16 word)

structure Part where
  exits : List Nat
  keys : List Nat
  code : String

@[noinline] private def checkBatch (core : Factor) (columns : Array Nat) (parts : List Part) : Bool :=
  let context := contextOn core
  parts.all fun part => gate16 B16SecondExits.fetch context core columns part.exits part.keys part.code

/-- Evaluate every residual program of a block with the same materialized central factor. -/
@[no_expose] def check (columns : Array Nat) (parts : List Part) : Bool :=
  checkBatch actualCore columns parts

theorem partGate {columns : Array Nat} {parts : List Part}
    (checked : check columns parts = true) (i : Fin parts.length) :
    gate16 B16SecondExits.fetch B16Context.secondContext B16Context.secondData
      columns parts[i.val].exits parts[i.val].keys parts[i.val].code = true := by
  have allChecked : parts.all (fun part => gate16 B16SecondExits.fetch B16Context.secondContext
    B16Context.secondData columns part.exits part.keys part.code) = true := by
    have h : checkBatch actualCore columns parts = true := checked
    rw [actualCore_eq] at h
    exact h
  exact List.all_eq_true.mp allChecked _ (List.getElem_mem i.isLt)

end DiskCovering.N27.Posterior.Product.B16Second.ResidualCheck
