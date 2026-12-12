module

public import DiskCovering.Exact.Certificate.FiniteBitset
public import DiskCovering.N27.Lower.Exact.Bundle00
public import DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate
public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec

@[expose] public section

/-! The final product DAG is read directly from compact shared tables.
Masks have one shared provider; a mask may use raw, sparse, complement or
run encoding. Selection vectors reference that provider. Original word
keys, source keys and local Catalan indices are retained by the decoder.
The parser grants no mathematical trust: ProductDispatch.check and the
same ProductCertificate leaf rule are the only acceptance gate.
-/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.CompactProductData

open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval
open DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate

def bits (indices : List Nat) : Nat :=
  DiskCovering.Exact.Certificate.FiniteBitset.union (indices.map fun i => 2^i)

def runBits (start count : Nat) : Nat := (2^count-1)*2^start

def parseMask : Parser Nat := do
  match ← nat with
  | 0 => nat
  | 1 => return bits (← list nat)
  | 2 =>
      let width ← nat
      let absent ← list nat
      if absent.all (fun i => decide (i < width)) then
        return (2^width-1) ^^^ bits absent
      else reject
  | 3 =>
      let runs ← list (pair nat nat)
      return DiskCovering.Exact.Certificate.FiniteBitset.union (runs.map fun r => runBits r.1 r.2)
  | _ => reject

def parseLeaf (B : Nat) : Parser (Leaf B) := do
  match ← nat with
  | 0 => return .source (← nat)
  | 1 => return .longOwner (← fin B) (← fin B)
  | 2 => return .missingFace (← fin 27) (← fin 27) (← fin 27)
  | 3 => return .smallDegree (← fin 27)
  | 4 => return .fourFour (← fin 27) (← fin 27)
  | _ => reject

structure Forest where
  original : Nat
  nodes : Array DiskCovering.N27.Lower.Exact.ProductDispatch.Node
  root : Nat

structure Family (B : Nat) where
  masks : Array Nat
  leaves : Array (Leaf B)
  forests : Array Forest

def parseAction : Parser DiskCovering.N27.Lower.Exact.ProductDispatch.Action := do
  match ← nat with
  | 0 => return .leaf (← nat)
  | 1 => return .split (← nat) (← list nat)
  | _ => reject

def parseRawNode : Parser DiskCovering.N27.Lower.Exact.ProductDispatch.Node := do
  return ⟨← array nat, ← parseAction⟩

def decodeNodes (text : String) : Option (Array DiskCovering.N27.Lower.Exact.ProductDispatch.Node) :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec.parse (array parseRawNode) text

def parseSelection (masks : Array Nat) : Parser (Array Nat) := do
  let ids ← array (fin masks.size)
  return ids.map fun i => masks[i.val]'i.isLt

def parseBoundedAction (leafCount : Nat) : Parser DiskCovering.N27.Lower.Exact.ProductDispatch.Action := do
  match ← nat with
  | 0 => return .leaf (← fin leafCount).val
  | 1 => return .split (← nat) (← list nat)
  | _ => reject

def parseNode (selections : Array (Array Nat)) (leafCount : Nat) :
    Parser DiskCovering.N27.Lower.Exact.ProductDispatch.Node := do
  let sel ← fin selections.size
  let action ← parseBoundedAction leafCount
  return ⟨selections[sel.val]'sel.isLt,action⟩

def parseForest (selections : Array (Array Nat)) (leafCount : Nat) : Parser Forest := do
  return ⟨← nat,← array (parseNode selections leafCount),← nat⟩

def parser (B : Nat) : Parser (Family B) := do
  let masks ← array parseMask
  let selections ← array (parseSelection masks)
  let leaves ← array (parseLeaf B)
  let forests ← array (parseForest selections leaves.size)
  return ⟨masks,leaves,forests⟩

def decode (B : Nat) (text : String) : Option (Family B) :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec.parse (parser B) text

def decodeCompressed (B : Nat) (text : String) : Option (Family B) :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec.parseCompressed (parser B) text

def emptyFamily (B : Nat) : Family B := ⟨#[],#[],#[]⟩

def Forest.check {B : Nat} (exits : Array Nat) (leaves : Array (Leaf B))
    (domain : Nat → DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.Domain) (f : Forest) : Bool :=
  DiskCovering.N27.Lower.Exact.ProductDispatch.check (domain f.original).arity
    (checkedLeaf exits (domain f.original) leaves) f.nodes &&
  DiskCovering.N27.Lower.Exact.ProductDispatch.checkRoot (domain f.original).arity f.nodes f.root

def Family.check {B : Nat} (exits : Array Nat)
    (domain : Nat → DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.Domain) (f : Family B) : Bool :=
  f.forests.toList.all (Forest.check exits f.leaves domain)

theorem Forest.closed {n : Nat} (exits : Array Nat) (leaves : Array (Leaf (n+1)))
    (domain : Nat → DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.Domain) (f : Forest)
    (hc : f.check exits leaves domain=true)
    (he : ∀ i : Fin exits.size, DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.Excluded
      (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.target (fun j : Fin (n+1) => DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label j.val) exits[i.val]))
    (q : DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.Choice (domain f.original))
    (ha : Admissible (n+1) (DiskCovering.N27.Lower.Residual.PhaseClosure.ProductGraphBounds.full (domain f.original).toDomain q)
      (fullFaces (domain f.original) q)) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.Excluded (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.target
      (fun j : Fin (n+1) => DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label j.val)
      (DiskCovering.N27.Lower.Residual.PhaseClosure.ProductGraphBounds.full (domain f.original).toDomain q)) := by
  intro R C hcount l actual outer reverse mapping realization
  have h := Bool.and_eq_true_iff.mp hc
  exact DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.closed exits (domain f.original) leaves f.nodes f.root h.1 h.2 he q ha
    C hcount actual outer reverse mapping realization

theorem Family.closed {n : Nat} (exits : Array Nat)
    (domain : Nat → DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.Domain) (f : Family (n+1))
    (hc : f.check exits domain=true) (i : Fin f.forests.size)
    (he : ∀ j : Fin exits.size, DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.Excluded
      (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.target (fun k : Fin (n+1) => DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label k.val) exits[j.val]))
    (q : DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.Choice (domain f.forests[i.val].original))
    (ha : Admissible (n+1) (DiskCovering.N27.Lower.Residual.PhaseClosure.ProductGraphBounds.full
      (domain f.forests[i.val].original).toDomain q)
      (fullFaces (domain f.forests[i.val].original) q)) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.Excluded (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.target
      (fun j : Fin (n+1) => DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label j.val)
      (DiskCovering.N27.Lower.Residual.PhaseClosure.ProductGraphBounds.full (domain f.forests[i.val].original).toDomain q)) := by
  intro R C hcount l actual outer reverse mapping realization
  exact Forest.closed exits f.leaves domain f.forests[i.val]
    (List.all_eq_true.mp hc _ (by simp)) he q ha C hcount actual outer reverse mapping realization


end DiskCovering.N27.Lower.Residual.PhaseClosure.CompactProductData
