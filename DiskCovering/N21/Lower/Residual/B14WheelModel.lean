module

public import DiskCovering.N21.Lower.Residual.B14Common
public import DiskCovering.N21.Lower.Residual.WholeArcEnergy
public import DiskCovering.N21.Lower.Residual.B14Codec
public import DiskCovering.N21.Lower.Residual.CompactInput

@[expose] public section

namespace DiskCovering.N21.Residual.B14WheelData
open scoped BigOperators

structure Source where
  centers : ℕ
  faces : Array (Array ℕ)
  arcs : Array (Option ℕ)
  nodes : ℕ
  rodCount : ℕ
  rods : Fin rodCount → Fin nodes × Fin nodes
  numerator : Fin rodCount → ℕ
  anchor : Fin 14 → Fin nodes
  responseNumerators : Array ℕ
  word : Array ℕ
  referenceArcs : Array ℚ
  facetProducts : Array (ℕ × ℕ × ℚ)
  squares : Array (ℚ × Array ℚ)

/-- The rational interface and the integer angular gate read the same
single response array.  No second response witness is stored. -/
def Source.response (s : Source) (k : Fin 91) : ℚ :=
  (s.responseNumerators.getD k.val 0 : ℚ) / 10000000000000000

structure RawSource where
  centers : ℕ := 0
  faces : Array (Array ℕ) := #[]
  arcs : Array (Option ℕ) := #[]
  numerators : Array ℕ := #[]
  responses : Array ℕ := #[]
  word : Array ℕ := #[]
  referenceArcs : Array ℚ := #[]
  facetProducts : Array (ℕ × ℕ × ℚ) := #[]
  squares : Array (ℚ × Array ℚ) := #[]

def readArc (centers : ℕ) : CompactData.Reader (Option ℕ) := fun c => do
  let (v,c) ← CompactData.readInt c
  if v = -1 then return (none,c)
  else if 0 ≤ v ∧ v < centers then return (some v.toNat,c)
  else none

def readFacet : CompactData.Reader (ℕ × ℕ × ℚ) := fun c => do
  let (a,c) ← B14Codec.readBelow 28 c
  let (b,c) ← B14Codec.readBelow 28 c
  let (q,c) ← B14Codec.readRat c
  if a ≤ b ∧ 0 ≤ q then return ((a,b,q),c) else none

def readSquare : CompactData.Reader (ℚ × Array ℚ) := fun c => do
  let (q,c) ← B14Codec.readRat c
  let (v,c) ← B14Codec.readFixed 14 B14Codec.readRat c
  if 0 ≤ q then return ((q,v),c) else none

def readRawSource : CompactData.Reader RawSource := fun c => do
  let (centers,c) ← B14Codec.readBelow 22 c
  let (faces,c) ← CompactData.readArray (B14Codec.readFixed 3 (B14Codec.readBelow centers)) c
  let (arcs,c) ← B14Codec.readFixed 14 (readArc centers) c
  let r := 3 * faces.size + 2 * (arcs.toList.filter Option.isSome).length
  let (numerators,c) ← B14Codec.readFixed r B14Codec.readPositive c
  let (responses,c) ← B14Codec.readFixed 91 CompactData.readNat c
  let (word,c) ← B14Codec.readFixed 6 (B14Codec.readBelow 3) c
  let (referenceArcs,c) ← B14Codec.readFixed 14 B14Codec.readRat c
  let (facetProducts,c) ← CompactData.readArray readFacet c
  let (squares,c) ← CompactData.readArray readSquare c
  if word.toList.sum = 8 then
    return (⟨centers,faces,arcs,numerators,responses,word,referenceArcs,facetProducts,squares⟩,c)
  else none

def rawRods (s : RawSource) : Array (ℕ × ℕ) :=
  let faces := ((List.range s.faces.size).flatMap fun f =>
    ((s.faces.getD f #[]).toList.map fun v => (14 + v,14 + s.centers + f)))
  let arcs := ((List.range s.arcs.size).flatMap fun i =>
    match s.arcs.getD i none with
    | none => []
    | some owner => [(i,14 + owner),((i + 1) % 14,14 + owner)])
  (faces ++ arcs).toArray

def makeSource (s : RawSource) : Source :=
  let n := 14 + s.centers + s.faces.size
  let edges := rawRods s
  { centers := s.centers
    faces := s.faces
    arcs := s.arcs
    nodes := n
    rodCount := edges.size
    rods := fun k =>
      let e := edges.getD k.val (0,0)
      (if h : e.1 < n then ⟨e.1,h⟩ else ⟨0,by dsimp [n];omega⟩,
       if h : e.2 < n then ⟨e.2,h⟩ else ⟨0,by dsimp [n];omega⟩)
    numerator := fun k => s.numerators.getD k.val 0
    anchor := fun i => ⟨i.val,by dsimp [n];omega⟩
    responseNumerators := s.responses
    word := s.word
    referenceArcs := s.referenceArcs
    facetProducts := s.facetProducts
    squares := s.squares }

def readBounds : CompactData.Reader Interval.Bounds := fun c => do
  let (lo,c) ← B14Codec.readRat c
  let (hi,c) ← B14Codec.readRat c
  if lo ≤ hi then return (⟨lo,hi⟩,c) else none

end DiskCovering.N21.Residual.B14WheelData
