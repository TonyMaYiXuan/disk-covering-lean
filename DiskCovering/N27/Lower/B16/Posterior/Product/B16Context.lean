module

public import DiskCovering.N27.Lower.Posterior.Product.Direct
public import DiskCovering.N27.Lower.PhaseClosure.OriginalCentralData
public import DiskCovering.N27.Lower.PhaseClosure.OneDeepCoreFramesTenData
public import DiskCovering.N27.Lower.B16.PhaseClosure.ActualCanonicalParentB16
public import DiskCovering.N27.Lower.PhaseClosure.CachedProductCertificate
public import DiskCovering.N27.Lower.PhaseClosure.CheckedProduct

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Context

open PhaseClosure Classification PhaseClosure.ProductContext PhaseClosure.ProductNetwork

theorem hs : 16+11=27 := rfl

def first (i : Fin 6435) : Fin 11 → Fin 11 → Bool := (OriginalCentralData.entries i).graph.adj
def second (i : Fin 8008) : Fin 11 → Fin 11 → Bool := (OneDeepCoreFramesTenData.original i).adj

def coreAt {count : Nat} (cs : Fin count → Fin 11 → Fin 11 → Bool) (i : Fin count) : Bool :=
  GraphBitset.checkBinding (ofFaces (ActualFiniteNetwork.centralFaces hs (cs i))).mask
    (ActualFiniteNetwork.coreEdge hs (cs i))

theorem all_cores {count : Nat} (cs : Fin count → Fin 11 → Fin 11 → Bool)
    (h : ∀ i, coreAt cs i=true) : coreCheck hs cs=true := by
  apply List.all_eq_true.mpr
  intro i _
  simpa only [coreFactor_get,coreAt] using h i

def word (k key : Nat) : List Nat :=
  if h : key<(SupportWordData.table 16 k).size then
    List.ofFn (SupportWordCensus.sourceWord 16 k ⟨key,h⟩)
  else []

def firstData : Factor := coreFactor hs first
open DiskCovering.Exact.TwoDeepGraph

private def coreTriples : Finset (Finset (Fin 11)) := Finset.univ.powersetCard 3

/-- Compute the shell graph, deep links and clique candidates once at their respective scopes. -/
@[noinline] private def firstOption (triples : Finset (Finset (Fin 11)))
    (e : TwoDeepCatalogue.Entry) : OptionData :=
  let shell := FiniteTable.materialize (TwoDeepCatalogue.shell e.flags)
  let left := Vector.ofFn (mask e.left)
  let right := Vector.ofFn (recoverRight shell.get left.get)
  let g : Data 9 := ⟨shell.get, left.get, right.get, e.joined⟩
  let adj := FiniteTable.materialize g.adj
  ofFaces (ActualCanonicalOuter.mapFaces (ActualFiniteNetwork.innerLabel hs)
    (triples.filter (fun f => ActualCentralFaceCount.cliqueCheck adj.get f = true)))

private theorem firstOption_eq (e : TwoDeepCatalogue.Entry) :
    firstOption coreTriples e = ofFaces (ActualFiniteNetwork.centralFaces hs e.graph.adj) := by
  simp only [firstOption, FiniteTable.materialize_get, FiniteTable.vector_get_ofFn,
    TwoDeepCatalogue.Entry.graph, reconstruct, ActualFiniteNetwork.centralFaces,
    ActualCentralFaceCount.cliques, coreTriples]
  rfl

@[noinline] private def firstDataOn (triples : Finset (Finset (Fin 11)))
    (entries : Array TwoDeepCatalogue.Entry) (size : entries.size = 6435) : Factor :=
  Array.ofFn fun i : Fin 6435 =>
    firstOption triples (entries[i.val]'(by rw [size]; exact i.isLt))

@[no_expose] def firstDataFast : Factor :=
  firstDataOn coreTriples OriginalCentralData.entriesData OriginalCentralData.entriesData_size

@[csimp] theorem firstData_eq_fast : firstData = firstDataFast := by
  unfold firstData firstDataFast firstDataOn coreFactor
  apply congrArg Array.ofFn
  funext i
  exact (firstOption_eq _).symm

def firstCommon : Nat := coreMask firstData

def firstWords : Array Nat := SupportWordData.table 16 9

@[noinline] def firstWordOn (codes : Array Nat) (id : Nat) : List Nat :=
  if h : id < codes.size then List.ofFn (SupportWordCensus.decode 5 9 codes[id])
  else []

@[noinline] def firstContextOn (codes : Array Nat) (core : Factor) (id : Nat) : Context :=
  let w := firstWordOn codes id
  let faces := ActualFiniteNetwork.oiiFaces 16 w
  Context.ordered (ownerMask hs ||| facesMask faces) faces core (outerFactor 16 w)

def firstContext (id : Nat) : Context := firstContextOn firstWords firstData id

theorem first_eq (id : Nat) : firstContext id=context hs first (word 9 id) := rfl

theorem first_binding (id : Nat) : (firstContext id).factor 0=firstData :=
  Context.ordered_core _ _ _ _

def secondData : Factor := coreFactor hs second
def secondCommon : Nat := coreMask secondData

def secondContext (id : Nat) : Context :=
  let w := word 10 id
  Context.ordered (ownerMask hs ||| facesMask (ActualFiniteNetwork.oiiFaces 16 w))
    (ActualFiniteNetwork.oiiFaces 16 w) secondData (outerFactor 16 w)

theorem second_eq (id : Nat) : secondContext id=context hs second (word 10 id) := rfl

theorem second_binding (id : Nat) : (secondContext id).factor 0=secondData :=
  Context.ordered_core _ _ _ _

end DiskCovering.N27.Posterior.Product.B16Context
