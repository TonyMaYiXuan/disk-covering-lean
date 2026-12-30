module

public import DiskCovering.N11.Lower.Classification.CensusCertificate
public import DiskCovering.N11.Lower.Classification.Frontier.Buckets92
public import DiskCovering.N11.Lower.Classification.Frontier.Buckets101

@[expose] public section

/-! Fixed pure frontier checker. Source definition, NOT kernel-evaluated here.
The XOR implementation was independently replayed in Python and compared with the
once/twice C++ enumerator. Its Finset/bitmask refinement and the two actual true
values are explicit census obligations, not silently trusted external computations.
Each cache hit checks the FULL transformed original face list; a hash or row id
alone never establishes membership. -/
namespace DiskCovering.N11.Lower.Classification.Frontier.Frontier11
open Geometry.Basic (length)
open DiskCovering.N11.Lower.Classification.CensusData CensusData.Rows92 CensusData.Rows101 CensusData.FarkasRows92 CensusData.FarkasRows101

def oneBit (i : ℕ) : ℕ := Nat.shiftLeft 1 i
def bitIndices (m width : ℕ) : List ℕ := (List.range width).filter (Nat.testBit m)
def popCount (m width : ℕ) : ℕ := (bitIndices m width).length

def edgeUniverse : Array Edge := ((List.range 11).flatMap fun a =>
  (List.range 11).filterMap fun b => if a < b then some (a,b) else none).toArray

def faceUniverse : Array Face := ((List.range 11).flatMap fun a =>
  (List.range 11).flatMap fun b => (List.range 11).filterMap fun c =>
    if a < b ∧ b < c then some (a,b,c) else none).toArray

def boundaryMask (B : ℕ) : ℕ := (List.range edgeUniverse.size).foldl (fun m k =>
  match edgeUniverse[k]? with
  | none => m
  | some e => if boundaryEdge B e then Nat.lor m (oneBit k) else m) 0

def faceEdgeMasks : Array ℕ := faceUniverse.map fun f =>
  (List.range edgeUniverse.size).foldl (fun m k =>
    match edgeUniverse[k]? with
    | some e => if e ∈ faceEdges f then Nat.lor m (oneBit k) else m
    | none => m) 0

def faceVertexMasks : Array ℕ := faceUniverse.map fun f =>
  (faceVertices f).foldl (fun m v => Nat.lor m (oneBit v)) 0

def edgeFaceMasks : Array ℕ := edgeUniverse.map fun e =>
  (List.range faceUniverse.size).foldl (fun m k =>
    match faceUniverse[k]? with
    | some f => if e ∈ faceEdges f then Nat.lor m (oneBit k) else m
    | none => m) 0

def decodeFaces (selected : ℕ) : List Face :=
  (bitIndices selected faceUniverse.size).filterMap fun k => faceUniverse[k]?

def boundCodeCheck (B I : ℕ) (rows : Array CensusState11)
    (selected code : ℕ) : Bool :=
  let shift := (code % 64) / 4
  let reflect := (code / 2) % 2 == 1
  let swap := code % 2 == 1
  match rows[code / 64]? with
  | none => false
  | some row => decide (row.boundaryCount = B ∧ row.interiorCount = I ∧ shift < B) &&
      (!swap || I == 2) &&
      decide ((transformState row shift reflect swap).faces = decodeFaces selected)

def acceptMask (B I : ℕ) (rows : Array CensusState11)
    (buckets : Array (List (ℕ × ℕ))) (selected : ℕ) : Bool :=
  ((buckets[selected % 4093]?).getD []).any fun item =>
    (item.1 == selected) && boundCodeCheck B I rows selected item.2

structure MaskState where
  frontier : ℕ
  available : ℕ
  vertices : ℕ
  selected : ℕ
  deriving Repr

def initialState (B : ℕ) : MaskState :=
  ⟨boundaryMask B, 2^faceUniverse.size - 1, 0, 0⟩

/-- The heuristic need not be proved optimal. It selects an actual required edge;
The census proof establishes this elementary property and coverage of its candidate mask. -/
def chooseAux (available : ℕ) : List ℕ → Option ℕ → ℕ
  | [], none => 0
  | [], some best => best
  | e::es, best =>
      let current := Nat.land available ((edgeFaceMasks[e]?).getD 0)
      let chosen := match best with
        | none => current
        | some old => if popCount current 165 < popCount old 165 then current else old
      if popCount chosen 165 ≤ 1 then chosen else chooseAux available es (some chosen)

def candidates (s : MaskState) : ℕ :=
  chooseAux s.available (bitIndices s.frontier 55) none

def advance (s : MaskState) (f : ℕ) : MaskState :=
  let fe := (faceEdgeMasks[f]?).getD 0
  let closed := Nat.land s.frontier fe
  let forbidden := (bitIndices closed 55).foldl (fun m e =>
    Nat.lor m ((edgeFaceMasks[e]?).getD 0)) 0
  ⟨Nat.xor s.frontier fe,
    Nat.land s.available (Nat.xor (2^165-1) forbidden),
    Nat.lor s.vertices ((faceVertexMasks[f]?).getD 0),
    Nat.lor s.selected (oneBit f)⟩

def searchFuel (accept : ℕ → Bool) : ℕ → MaskState → Bool
  | 0, s => if s.frontier == 0 && s.vertices == 2^11-1
      then accept s.selected else true
  | fuel+1, s =>
      if popCount s.frontier 55 > 3*(fuel+1) ||
          11-popCount s.vertices 11 > 3*(fuel+1) then true
      else if s.frontier == 0 then
        if s.vertices == 2^11-1 then accept s.selected else true
      else (bitIndices (candidates s) 165).all fun f =>
        searchFuel accept fuel (advance s f)

/-- Decode once per family; malformed payloads reject before search starts.
The successful branch captures the parsed table in the acceptance closure.
Bucket hits still verify the entire relabelled original face list. -/
def enumerationCheck (B I fuel : ℕ) (rows : Array CensusState11)
    (encoded : Array String) : Bool :=
  match BucketCodec.decodeTable encoded with
  | none => false
  | some buckets => searchFuel (acceptMask B I rows buckets) fuel (initialState B)

def enumeration92Check : Bool :=
  enumerationCheck 9 2 11 actualCensus11.rows92 buckets92

def enumeration101Check : Bool :=
  enumerationCheck 10 1 10 actualCensus11.rows101 buckets101

/-- These consume row dispositions but do NOT call checkFamily / rowsShapeCheck. -/
def disposition92Check : Bool := classifyRows actualCensus11.rows92
  (actualCensus11.rows92.map graphAnchorDistanceMatrix) actualCensus11.farkas92
  (actualSurvivors92 ++ [actualCandidateState])
def disposition101Check : Bool := classifyRows actualCensus11.rows101
  (actualCensus11.rows101.map graphAnchorDistanceMatrix) actualCensus11.farkas101
  actualSurvivors101

def fixedChecks : Bool := enumeration92Check && enumeration101Check &&
  disposition92Check && disposition101Check &&
  checkFarkasTable actualCensus11.farkas92 9 169 &&
  checkFarkasTable actualCensus11.farkas101 10 271

def FixedChecksGoal : Prop := fixedChecks = true
end DiskCovering.N11.Lower.Classification.Frontier.Frontier11
