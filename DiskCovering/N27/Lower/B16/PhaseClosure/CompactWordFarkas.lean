module

public import DiskCovering.N27.Lower.PhaseClosure.CompactJointPaths

@[expose] public section

/-! Original whole-word Farkas inputs in the common route representation.
The expensive choice of center routes is pooled. Original OII/switch hubs,
rod indices, directed arms and all rational inequalities are derived. The
existing B16WordFarkas.Row.check remains the mathematical acceptance gate.
-/
namespace DiskCovering.N27.PhaseClosure.CompactWordFarkas
open Classification CompactSourcesCodec CompactJointPaths

/-- The original hub code order: owners first, then original OII faces. -/
def rods (word : List Nat) : List (Nat × Nat) :=
  ((B16WordFarkas.faces word).zipIdx.flatMap fun fi => fi.1.map fun v => (43+fi.2,v)) ++
    (List.range 16).flatMap (fun i => [(27+i,i),(27+i,(i+1)%16)])

def commonHub (word : List Nat) (a b : Nat) : Option Nat :=
  (List.range (43+word.length)).find? fun h =>
    decide ((h,a) ∈ rods word ∧ (h,b) ∈ rods word)

def rawArm (word : List Nat) (a b : Nat) : Option Nat :=
  ((rods word).zipIdx).foldl (fun found ri => match found with
    | some v => some v
    | none => if ri.1=(a,b) then some (2*ri.2)
      else if ri.1=(b,a) then some (2*ri.2+1) else none) none

def rawRoute (word : List Nat) (r : CenterRoute 16) : Option B16WordFarkas.RawRoute := do
  let first ← r.centers.head?
  let pieces ← (r.centers.zip r.centers.tail).mapM fun ab => do
    let h ← commonHub word ab.1.val ab.2.val
    pure [h,ab.2.val]
  let nodes := [27+r.left.val,first.val] ++ pieces.flatten ++ [27+r.right.val]
  let arms ← (nodes.zip nodes.tail).mapM fun ab => rawArm word ab.1 ab.2
  pure ⟨nodes.toArray,arms.toArray⟩

def rule (word : List Nat) : RawRule 16 → Option B16WordFarkas.Rule
  | .gap i => some (.gap i)
  | .nonnegative i => some (.nonnegative i)
  | .path r => do
      if h : 1 ≤ r.centers.length ∧ r.centers.length ≤ 4 then
        pure (.path r.left r.right ⟨r.centers.length-1,by omega⟩ (← rawRoute word r))
      else none

structure Store where
  rows : Array B16WordFarkas.Row
  remaining : Array Nat
  route : Array Nat

def empty : Store := ⟨#[],#[],#[]⟩

def row (k : Nat) (pool : Array (CenterRoute 16)) : Parser B16WordFarkas.Row := do
  let index ← fin (SupportWordData.table 16 k).size
  let word := List.ofFn (SupportWordCensus.sourceWord 16 k index)
  let raw ← list (parseRawRule 16 pool)
  let rules ← match raw.mapM (rule word) with
    | none => reject
    | some rs => pure rs
  pure ⟨k,index.val,rules⟩

def parser (k : Nat) : Parser Store := do
  let pool ← array (parseCenterRoute 16)
  return ⟨← array (row k pool), ← array nat, ← array nat⟩

def decode (k : Nat) (text : String) : Option Store :=
  CompactSourcesCodec.parseCompressed (parser k) text
end DiskCovering.N27.PhaseClosure.CompactWordFarkas
