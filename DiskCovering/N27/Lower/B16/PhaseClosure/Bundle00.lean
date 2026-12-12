module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactGraphTransport
public import DiskCovering.N27.Lower.B16.PhaseClosure.CompactOrdinaryCompoundChecks
public import DiskCovering.N27.Lower.Residual.PhaseBatchReplay.Sound
public import DiskCovering.N27.Lower.Residual.PhaseCyclicBounds
public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactJointPaths
public import DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII
public import DiskCovering.N27.Lower.Residual.PhaseClosure.FrameGraphTransport
public import DiskCovering.N27.Lower.Classification.SupportWordCensus
public import DiskCovering.N27.Lower.B16.Elimination.Bundle00
public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec
public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourceRecipes

@[expose] public section

section
/-! B16 keeps its existing family names, while both owner counts consume
one shared whole-center transport and the same mathematical checker. -/
namespace DiskCovering.N27.Lower.B16.PhaseClosure.B16CompactMaps
open DiskCovering.N27.Root (upperRadiusQ)
open Elimination.Residual DiskCovering.N27.Lower.Residual
abbrev Row (count : Nat) := Residual.PhaseClosure.CompactGraphTransport.Row 16 count
abbrev decode (count : Nat) := Residual.PhaseClosure.CompactGraphTransport.decode 16 count
end DiskCovering.N27.Lower.B16.PhaseClosure.B16CompactMaps
end

section
namespace DiskCovering.N27.Lower.B16.PhaseClosure.CompactOrdinaryCompoundData

open Elimination.Residual DiskCovering.N27.Lower.Residual

theorem checked (i : Fin 4) : (packed i).check (DiskCovering.N27.Root.upperRadiusQ^2) = true :=
  (Residual.PhaseBatchReplay.check_eq (packed i) (DiskCovering.N27.Root.upperRadiusQ^2) Residual.SourcePathDomain.Cyclic.check_sixteen).symm.trans
    (replayed i)

theorem transport_checked : (packed 0).transport.check = true := by
  have h := checked 0
  simp only [Residual.PhaseBatch.Packed.check,Residual.PhaseBatch.Packed.localCheck,Bool.and_eq_true_iff] at h
  exact h.2.1.1.2

end DiskCovering.N27.Lower.B16.PhaseClosure.CompactOrdinaryCompoundData
end

section
/-! Original whole-word Farkas inputs in the common route representation.
The expensive choice of center routes is pooled. Original OII/switch hubs,
rod indices, directed arms and all rational inequalities are derived. The
existing B16WordFarkas.Row.check remains the mathematical acceptance gate.
-/
namespace DiskCovering.N27.Lower.B16.PhaseClosure.CompactWordFarkas
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N27.Lower.Classification Residual.PhaseClosure.CompactSourcesCodec Residual.PhaseClosure.CompactJointPaths

/-- The original hub code order: owners first, then original OII faces. -/
def rods (word : List Nat) : List (Nat × Nat) :=
  ((Residual.PhaseClosure.B16WordFarkas.faces word).zipIdx.flatMap fun fi => fi.1.map fun v => (43+fi.2,v)) ++
    (List.range 16).flatMap (fun i => [(27+i,i),(27+i,(i+1)%16)])

def commonHub (word : List Nat) (a b : Nat) : Option Nat :=
  (List.range (43+word.length)).find? fun h =>
    decide ((h,a) ∈ rods word ∧ (h,b) ∈ rods word)

def rawArm (word : List Nat) (a b : Nat) : Option Nat :=
  ((rods word).zipIdx).foldl (fun found ri => match found with
    | some v => some v
    | none => if ri.1=(a,b) then some (2*ri.2)
      else if ri.1=(b,a) then some (2*ri.2+1) else none) none

def rawRoute (word : List Nat) (r : CenterRoute 16) : Option Residual.PhaseClosure.B16WordFarkas.RawRoute := do
  let first ← r.centers.head?
  let pieces ← (r.centers.zip r.centers.tail).mapM fun ab => do
    let h ← commonHub word ab.1.val ab.2.val
    pure [h,ab.2.val]
  let nodes := [27+r.left.val,first.val] ++ pieces.flatten ++ [27+r.right.val]
  let arms ← (nodes.zip nodes.tail).mapM fun ab => rawArm word ab.1 ab.2
  pure ⟨nodes.toArray,arms.toArray⟩

def rule (word : List Nat) : RawRule 16 → Option Residual.PhaseClosure.B16WordFarkas.Rule
  | .gap i => some (.gap i)
  | .nonnegative i => some (.nonnegative i)
  | .path r => do
      if h : 1 ≤ r.centers.length ∧ r.centers.length ≤ 4 then
        pure (.path r.left r.right ⟨r.centers.length-1,by omega⟩ (← rawRoute word r))
      else none

structure Store where
  rows : Array Residual.PhaseClosure.B16WordFarkas.Row
  remaining : Array Nat
  route : Array Nat

def empty : Store := ⟨#[],#[],#[]⟩

def row (k : Nat) (pool : Array (CenterRoute 16)) : Parser Residual.PhaseClosure.B16WordFarkas.Row := do
  let index ← fin (Classification.SupportWordData.table 16 k).size
  let word := List.ofFn (Classification.SupportWordCensus.sourceWord 16 k index)
  let raw ← list (parseRawRule 16 pool)
  let rules ← match raw.mapM (rule word) with
    | none => reject
    | some rs => pure rs
  pure ⟨k,index.val,rules⟩

def parser (k : Nat) : Parser Store := do
  let pool ← array (parseCenterRoute 16)
  return ⟨← array (row k pool), ← array nat, ← array nat⟩

def decode (k : Nat) (text : String) : Option Store :=
  Residual.PhaseClosure.CompactSourcesCodec.parseCompressed (parser k) text
end DiskCovering.N27.Lower.B16.PhaseClosure.CompactWordFarkas
end

section
/-! Original positive support maps into the high-shell OII graph.
The eight source shell labels may fold; all 24 source centers have ONE
map, and the source's Required predicate keeps precisely its original
positive rods. Whole-word coverage of the listed original maps does not
need any central triangulation or outer-fan hypothesis.
The concrete 5636 maps and their evaluated gates are generated separately.
-/
namespace DiskCovering.N27.Lower.B16.PhaseClosure.B16SupportSourceMaps

open DiskCovering.N27.Lower.Classification Elimination.Residual DiskCovering.N27.Lower.Residual Residual.SourcePathDomain
open Residual.PhaseClosure.SourceGraphTransport

structure Row where
  shell : ℕ
  wordIndex : ℕ
  source : Fin 194
  shift : Fin 16
  reverse : Bool
  inner : Fin 8 → Fin 27
  face : Fin 8 → Recipe 27

namespace Row

/-- Invalid raw indices cannot be accepted: Valid below includes the
strict original-array bound. The empty branch is only a total parser. -/
def word (r : Row) : List ℕ :=
  if h : r.wordIndex < (Classification.SupportWordData.table 16 r.shell).size then
    List.ofFn (Classification.SupportWordCensus.sourceWord 16 r.shell ⟨r.wordIndex,h⟩)
  else []

def sourceData (r : Row) : Data := Elimination.Residual.B16SupportPhaseBatchFamily.data r.source
def target (r : Row) : Target 16 27 := Residual.PhaseClosure.CanonicalOII.graph 16 r.word
def frame (r : Row) : Energy.Graph.Exact.CyclicAngleTransport.Data 16 := Residual.PhaseClosure.OwnerFrames.frame r.shift r.reverse

def center (r : Row) (v : ℕ) : Fin 27 :=
  if h : v < 16 then r.target.owner (Residual.PhaseClosure.OwnerFrames.owner r.shift r.reverse ⟨v,h⟩)
  else if h : v < 24 then r.inner ⟨v-16,by omega⟩ else 0

def transport (r : Row) : Certificate r.sourceData r.target r.frame where
  center := r.center
  face := fun f => if h : f < 8 then r.face ⟨f,h⟩ else .point 0

def Valid (r : Row) : Prop :=
  (r.shell = 9 ∨ r.shell = 10) ∧
    r.wordIndex < (Classification.SupportWordData.table 16 r.shell).size ∧
    (∀ i, 16 ≤ (r.inner i).val ∧ (r.inner i).val < 16+r.shell) ∧
    r.transport.check = true

instance (r : Row) : Decidable r.Valid := by
  unfold Valid
  infer_instance

def check (r : Row) : Bool := decide r.Valid

theorem word_binding (r : Row) (hc : r.check = true) :
    ∃ i : Fin (Classification.SupportWordData.table 16 r.shell).size,
      i.val = r.wordIndex ∧
        r.word = List.ofFn (Classification.SupportWordCensus.sourceWord 16 r.shell i) := by
  have hv : r.Valid := of_decide_eq_true hc
  refine ⟨⟨r.wordIndex,hv.2.1⟩, rfl, ?_⟩
  simp only [word, dite_eq_left hv.2.1]

/-- No central edge, outer face or extra actual source-angle premise is
used. The actual canonical-word provider supplies this one OII relabel. -/
theorem actual_excluded (r : Row) (hc : r.check = true)
    (outer : Fin 16) (reverse : Bool) (actual : Target 16 27)
    (relabel : Residual.PhaseClosure.FrameGraphTransport.Relabel r.target actual outer reverse)
    {R : ℝ} {C : ActualCompetitor R} {hcount : C.ownerCycle.count = 16}
    (I : Realization C hcount actual) : False := by
  have hv : r.Valid := of_decide_eq_true hc
  exact relabel.excludes (Or.inl rfl) r.transport hv.2.2.2
    (Elimination.Residual.B16SupportPhaseBatchFamily.all_excluded r.source) I

end Row

/-- Retain the original source key and whole inner-center map.  Required
face recipes are derived from this same map and the source's original
positive arms, before the unchanged full map checker is applied. -/
def compactRow (shell wordIndex : Nat) (source : Fin 194) (shift : Fin 16)
    (reverse : Bool) (inner : Fin 8 → Fin 27) : Row :=
  let r : Row := ⟨shell,wordIndex,source,shift,reverse,inner,fun _ => .point 0⟩
  { r with face := fun i =>
      Residual.PhaseClosure.CompactSourceRecipes.recipe (Residual.PhaseClosure.CompactSourceRecipes.faceLabels r.sourceData r.center i.val) }

def parseCompactRows : Residual.PhaseClosure.CompactSourcesCodec.Parser (Array Row) := do
  let pool ← Residual.PhaseClosure.CompactSourcesCodec.array
    (Residual.PhaseClosure.CompactSourcesCodec.fixedList 8 (Residual.PhaseClosure.CompactSourcesCodec.fin 27))
  Residual.PhaseClosure.CompactSourcesCodec.array do
    let shell ← Residual.PhaseClosure.CompactSourcesCodec.nat
    let wordIndex ← Residual.PhaseClosure.CompactSourcesCodec.nat
    let source ← Residual.PhaseClosure.CompactSourcesCodec.fin 194
    let shift ← Residual.PhaseClosure.CompactSourcesCodec.fin 16
    let reverse ← Residual.PhaseClosure.CompactSourcesCodec.bool
    let key ← Residual.PhaseClosure.CompactSourcesCodec.nat
    let labels ← match pool[key]? with
      | none => Residual.PhaseClosure.CompactSourcesCodec.reject
      | some xs => pure xs.toArray
    if h : labels.size=8 then
      pure (compactRow shell wordIndex source shift reverse
        (fun i => labels[i.val]'(by rw [h]; exact i.isLt)))
    else Residual.PhaseClosure.CompactSourcesCodec.reject

def decodeCompact (text : String) : Option (Array Row) :=
  Residual.PhaseClosure.CompactSourcesCodec.parseCompressed parseCompactRows text

/-- Scope-preserving family gate. Each row retains an original source
index and an original high-shell word index. -/
def check {count : ℕ} (rows : Fin count → Row) : Bool :=
  (List.finRange count).all (fun i => (rows i).check)

theorem checked_entry {count : ℕ} (rows : Fin count → Row)
    (hc : check rows = true) (i : Fin count) : (rows i).check = true :=
  List.all_eq_true.mp hc i (List.mem_finRange i)




end DiskCovering.N27.Lower.B16.PhaseClosure.B16SupportSourceMaps
end
