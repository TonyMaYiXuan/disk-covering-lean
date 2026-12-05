module

public import DiskCovering.N27.Lower.PhaseClosure.CanonicalOII
public import DiskCovering.N27.Lower.PhaseClosure.FrameGraphTransport
public import DiskCovering.N27.Lower.Classification.SupportWordCensus
public import DiskCovering.N27.Lower.B16.Residual.B16SupportPhaseBatchFamily
public import DiskCovering.N27.Lower.PhaseClosure.CompactSourcesCodec
public import DiskCovering.N27.Lower.PhaseClosure.CompactSourceRecipes

@[expose] public section

/-! Original positive support maps into the high-shell OII graph.
The eight source shell labels may fold; all 24 source centers have ONE
map, and the source's Required predicate keeps precisely its original
positive rods. Whole-word coverage of the listed original maps does not
need any central triangulation or outer-fan hypothesis.
The concrete 5636 maps and their evaluated gates are generated separately.
-/
namespace DiskCovering.N27.PhaseClosure.B16SupportSourceMaps

open Classification Residual Residual.SourcePathDomain
open Residual.SourceGraphTransport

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
  if h : r.wordIndex < (SupportWordData.table 16 r.shell).size then
    List.ofFn (SupportWordCensus.sourceWord 16 r.shell ⟨r.wordIndex,h⟩)
  else []

def sourceData (r : Row) : Data := B16SupportPhaseBatchFamily.data r.source
def target (r : Row) : Target 16 27 := CanonicalOII.graph 16 r.word
def frame (r : Row) : Exact.CyclicAngleTransport.Data 16 := OwnerFrames.frame r.shift r.reverse

def center (r : Row) (v : ℕ) : Fin 27 :=
  if h : v < 16 then r.target.owner (OwnerFrames.owner r.shift r.reverse ⟨v,h⟩)
  else if h : v < 24 then r.inner ⟨v-16,by omega⟩ else 0

def transport (r : Row) : Certificate r.sourceData r.target r.frame where
  center := r.center
  face := fun f => if h : f < 8 then r.face ⟨f,h⟩ else .point 0

def Valid (r : Row) : Prop :=
  (r.shell = 9 ∨ r.shell = 10) ∧
    r.wordIndex < (SupportWordData.table 16 r.shell).size ∧
    (∀ i, 16 ≤ (r.inner i).val ∧ (r.inner i).val < 16+r.shell) ∧
    r.transport.check = true

instance (r : Row) : Decidable r.Valid := by
  unfold Valid
  infer_instance

def check (r : Row) : Bool := decide r.Valid

theorem word_binding (r : Row) (hc : r.check = true) :
    ∃ i : Fin (SupportWordData.table 16 r.shell).size,
      i.val = r.wordIndex ∧
        r.word = List.ofFn (SupportWordCensus.sourceWord 16 r.shell i) := by
  have hv : r.Valid := of_decide_eq_true hc
  refine ⟨⟨r.wordIndex,hv.2.1⟩, rfl, ?_⟩
  simp only [word, dite_eq_left hv.2.1]

/-- No central edge, outer face or extra actual source-angle premise is
used. The actual canonical-word provider supplies this one OII relabel. -/
theorem actual_excluded (r : Row) (hc : r.check = true)
    (outer : Fin 16) (reverse : Bool) (actual : Target 16 27)
    (relabel : FrameGraphTransport.Relabel r.target actual outer reverse)
    {R : ℝ} {C : ActualCompetitor R} {hcount : C.ownerCycle.count = 16}
    (I : Realization C hcount actual) : False := by
  have hv : r.Valid := of_decide_eq_true hc
  exact relabel.excludes (Or.inl rfl) r.transport hv.2.2.2
    (B16SupportPhaseBatchFamily.all_excluded r.source) I

end Row

/-- Retain the original source key and whole inner-center map.  Required
face recipes are derived from this same map and the source's original
positive arms, before the unchanged full map checker is applied. -/
def compactRow (shell wordIndex : Nat) (source : Fin 194) (shift : Fin 16)
    (reverse : Bool) (inner : Fin 8 → Fin 27) : Row :=
  let r : Row := ⟨shell,wordIndex,source,shift,reverse,inner,fun _ => .point 0⟩
  { r with face := fun i =>
      CompactSourceRecipes.recipe (CompactSourceRecipes.faceLabels r.sourceData r.center i.val) }

def parseCompactRows : CompactSourcesCodec.Parser (Array Row) := do
  let pool ← CompactSourcesCodec.array
    (CompactSourcesCodec.fixedList 8 (CompactSourcesCodec.fin 27))
  CompactSourcesCodec.array do
    let shell ← CompactSourcesCodec.nat
    let wordIndex ← CompactSourcesCodec.nat
    let source ← CompactSourcesCodec.fin 194
    let shift ← CompactSourcesCodec.fin 16
    let reverse ← CompactSourcesCodec.bool
    let key ← CompactSourcesCodec.nat
    let labels ← match pool[key]? with
      | none => CompactSourcesCodec.reject
      | some xs => pure xs.toArray
    if h : labels.size=8 then
      pure (compactRow shell wordIndex source shift reverse
        (fun i => labels[i.val]'(by rw [h]; exact i.isLt)))
    else CompactSourcesCodec.reject

def decodeCompact (text : String) : Option (Array Row) :=
  CompactSourcesCodec.parseCompressed parseCompactRows text

/-- Scope-preserving family gate. Each row retains an original source
index and an original high-shell word index. -/
def check {count : ℕ} (rows : Fin count → Row) : Bool :=
  (List.finRange count).all (fun i => (rows i).check)

theorem checked_entry {count : ℕ} (rows : Fin count → Row)
    (hc : check rows = true) (i : Fin count) : (rows i).check = true :=
  List.all_eq_true.mp hc i (List.mem_finRange i)




end DiskCovering.N27.PhaseClosure.B16SupportSourceMaps
