module

public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import Mathlib.Tactic
public import Mathlib.Analysis.Real.Pi.Bounds
public import DiskCovering.N11.Lower.Classification.Targets
public import DiskCovering.N11.Lower.Classification.CensusTypes
public import DiskCovering.N11.Lower.Classification.CensusData.Rows91
public import DiskCovering.N11.Lower.Classification.CensusData.Rows92.Block000
public import DiskCovering.N11.Lower.Classification.CensusData.Rows92.Block001
public import DiskCovering.N11.Lower.Classification.CensusData.Rows92.Block002
public import DiskCovering.N11.Lower.Classification.CensusData.Rows92.Block003
public import DiskCovering.N11.Lower.Classification.CensusData.Rows92.Block004
public import DiskCovering.N11.Lower.Classification.CensusData.Rows101.Block000
public import DiskCovering.N11.Lower.Classification.CensusData.Rows101.Block001
public import DiskCovering.N11.Lower.Classification.CensusData.FarkasRows91
public import DiskCovering.N11.Lower.Classification.CensusData.FarkasRows92.Block000
public import DiskCovering.N11.Lower.Classification.CensusData.FarkasRows92.Block001
public import DiskCovering.N11.Lower.Classification.CensusData.FarkasRows101.Block000
public import DiskCovering.N11.Lower.Classification.CensusData.FarkasRows101.Block001
public import DiskCovering.N11.Lower.Classification.CensusData.FarkasRows101.Block002

@[expose] public section

namespace DiskCovering.N11.Lower.Classification
open DiskCovering.N11.Lower.Classification.CensusData (censusFarkasRows91Block000 censusRows91Block000)
open CensusData.Rows92 (censusRows92Block000 censusRows92Block001 censusRows92Block002 censusRows92Block003 censusRows92Block004)
open CensusData.Rows101 (censusRows101Block000 censusRows101Block001)
open CensusData.FarkasRows92 (censusFarkasRows92Block000 censusFarkasRows92Block001)
open CensusData.FarkasRows101 (censusFarkasRows101Block000 censusFarkasRows101Block001 censusFarkasRows101Block002)
open Geometry.Basic (length)

open Root
open scoped BigOperators
noncomputable section

/-! # Finite N=11 topology census

This module contains a finite, executable certificate for the three tables
used by the first graph-distance/Farkas screen.  A table row stores the full
face set; an orbit number is metadata only.  The checker recomputes face
normalization, the dihedral/interior-label orbit representative, legal local
flips, and flip closure from those faces.  Each Farkas row stores its full
anchor-distance matrix and integer multipliers; a Boolean lookup key is never
accepted without rechecking the corresponding finite walk witnesses and exact
rational inequalities.

The table-level checker does not itself assert that every geometric Voronoi
dual is a disk triangulation, or that the flip graph on all such triangulations
is connected.  Those are explicit adapter/completeness obligations below.
-/

def nodeCount (s : CensusState11) : ℕ :=
  2 * s.boundaryCount + s.interiorCount + s.faces.length

def faceVertices (f : Face) : List ℕ := [f.1, f.2.1, f.2.2]

def orderedFace (a b c : ℕ) : Face :=
  let xs := ([a, b, c] : List ℕ).mergeSort (· ≤ ·)
  (xs[0]?.getD 0, xs[1]?.getD 0, xs[2]?.getD 0)

def compareFace (f g : Face) : Ordering :=
  match compare f.1 g.1 with
  | .eq =>
      match compare f.2.1 g.2.1 with
      | .eq => compare f.2.2 g.2.2
      | o => o
  | o => o

def faceLE (f g : Face) : Bool :=
  decide (compareFace f g ≠ .gt)

def canonicalFaces (fs : List Face) : List Face :=
  (fs.map fun f => orderedFace f.1 f.2.1 f.2.2).mergeSort faceLE

def canonicalState (s : CensusState11) : CensusState11 :=
  { s with faces := canonicalFaces s.faces }

def mapBoundary (b shift : ℕ) (reflect : Bool) (v : ℕ) : ℕ :=
  ((if reflect then b - v else v) + shift) % b

def mapVertex (s : CensusState11) (shift : ℕ) (reflect swap : Bool)
    (v : ℕ) : ℕ :=
  if v < s.boundaryCount then
    mapBoundary s.boundaryCount shift reflect v
  else if swap && (s.interiorCount == 2) then
    s.boundaryCount + (1 - (v - s.boundaryCount))
  else v

def transformState (s : CensusState11) (shift : ℕ) (reflect swap : Bool) :
    CensusState11 :=
  { s with faces := canonicalFaces (s.faces.map fun f =>
      orderedFace (mapVertex s shift reflect swap f.1)
        (mapVertex s shift reflect swap f.2.1)
        (mapVertex s shift reflect swap f.2.2)) }

def compareFaceLists : List Face → List Face → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
      match compareFace x y with
      | .eq => compareFaceLists xs ys
      | o => o

def chooseFaceList (a b : List Face) : List Face :=
  if compareFaceLists a b == .gt then b else a

def transformedStates (s : CensusState11) : List CensusState11 :=
  (List.range 2).flatMap fun rb =>
    (List.range s.boundaryCount).flatMap fun shift =>
      (if s.interiorCount = 2 then [false, true] else [false]).map fun swap =>
        transformState s shift (rb == 1) swap

def canonicalOrbit (s : CensusState11) : CensusState11 :=
  let start := canonicalState s
  let best := (transformedStates start).foldl
    (fun current candidate =>
      if compareFaceLists candidate.faces current.faces == .lt
      then candidate else current) start
  { boundaryCount := s.boundaryCount,
    interiorCount := s.interiorCount,
    orbit := s.orbit,
    faces := best.faces }

def canonEdge (a b : ℕ) : Edge := if a ≤ b then (a, b) else (b, a)

def compareEdge (e f : Edge) : Ordering :=
  match compare e.1 f.1 with
  | .eq => compare e.2 f.2
  | o => o

def edgeLE (e f : Edge) : Bool :=
  decide (compareEdge e f ≠ .gt)

def faceEdges (f : Face) : List Edge :=
  [canonEdge f.1 f.2.1, canonEdge f.1 f.2.2, canonEdge f.2.1 f.2.2]

def allEdges (s : CensusState11) : List Edge :=
  ((s.faces.flatMap faceEdges).mergeSort edgeLE).eraseDups

def graphEdges (s : CensusState11) : List Edge :=
  let boundary := (List.range s.boundaryCount).flatMap fun i =>
    let a := i
    let c₁ := s.boundaryCount + i
    let c₂ := s.boundaryCount + ((i + 1) % s.boundaryCount)
    [(a, c₁), (c₁, a), (a, c₂), (c₂, a)]
  let faceRods := s.faces.zipIdx.flatMap fun (f, k) =>
    let p := 2 * s.boundaryCount + s.interiorCount + k
    let a := s.boundaryCount + f.1
    let b := s.boundaryCount + f.2.1
    let c := s.boundaryCount + f.2.2
    [(p, a), (a, p), (p, b), (b, p), (p, c), (c, p)]
  boundary ++ faceRods

def neighborsFrom (edges : List Edge) (v : ℕ) : List ℕ :=
  (edges.filterMap fun e =>
    if e.1 = v then some e.2 else if e.2 = v then some e.1 else none).eraseDups

def closureFuel (edges : List Edge) (seen : List ℕ) : ℕ → List ℕ
  | 0 => seen.eraseDups
  | fuel + 1 =>
      let frontier := seen.flatMap (neighborsFrom edges)
      closureFuel edges (seen ++ frontier) fuel

def graphConnectedOn (edges : List Edge) (vertices : List ℕ) : Bool :=
  match vertices with
  | [] => true
  | root :: _ =>
      let reached := closureFuel edges [root] vertices.length
      vertices.all (fun v => decide (v ∈ reached))

def bfsDistancesFuel (edges : List Edge) (dist : Array ℕ)
    (queue : List ℕ) : ℕ → Array ℕ
  | 0 => dist
  | fuel + 1 =>
      match queue with
      | [] => dist
      | u :: rest =>
          let du := dist[u]?.getD 999
          let (dist', discovered) := (neighborsFrom edges u).foldl
            (fun (acc : Array ℕ × List ℕ) v =>
              if acc.1[v]?.getD 999 = 999 then
                (acc.1.set! v (du + 1), acc.2 ++ [v])
              else acc)
            (dist, [])
          bfsDistancesFuel edges dist' (rest ++ discovered) fuel

def bfsDistances (s : CensusState11) (source : ℕ) : Array ℕ :=
  let n := nodeCount s
  let start := (Array.replicate n 999).set! source 0
  bfsDistancesFuel (graphEdges s) start [source] (n + 1)

def graphAnchorDistanceMatrix (s : CensusState11) : Array ℕ :=
  ((List.range s.boundaryCount).flatMap fun source =>
    let ds := bfsDistances s source
    (List.range s.boundaryCount).map fun target => ds[target]?.getD 999).toArray

def otherVerticesEdge (f : Face) (v : ℕ) : Option Edge :=
  match (faceVertices f).filter (fun x => x != v) with
  | [a, b] => some (canonEdge a b)
  | _ => none

def linkEdgesAt (s : CensusState11) (v : ℕ) : List Edge :=
  s.faces.filterMap fun f =>
    if v ∈ faceVertices f then otherVerticesEdge f v else none

def linkNodesAt (s : CensusState11) (v : ℕ) : List ℕ :=
  ((linkEdgesAt s v).flatMap fun e => [e.1, e.2]).eraseDups

def linkCheck (s : CensusState11) (v : ℕ) : Bool :=
  let edges := linkEdgesAt s v
  let nodes := linkNodesAt s v
  let degreeCheck := nodes.all fun w =>
    let d := (neighborsFrom edges w).length
    if v < s.boundaryCount then
      if w = (v + s.boundaryCount - 1) % s.boundaryCount ∨
          w = (v + 1) % s.boundaryCount then decide (d = 1)
      else decide (d = 2)
    else decide (d = 2)
  let sizeCheck := if v < s.boundaryCount then decide (2 ≤ nodes.length)
    else decide (3 ≤ nodes.length)
  let endpointsPresent := if v < s.boundaryCount then
    decide (((v + s.boundaryCount - 1) % s.boundaryCount) ∈ nodes ∧
      ((v + 1) % s.boundaryCount) ∈ nodes)
    else true
  sizeCheck && endpointsPresent && degreeCheck && graphConnectedOn edges nodes

def incidentFaces (s : CensusState11) (e : Edge) : List Face :=
  s.faces.filter fun f => e ∈ faceEdges f

def oppositeVertex (f : Face) (e : Edge) : Option ℕ :=
  (faceVertices f).find? fun v => v ≠ e.1 ∧ v ≠ e.2

def flippedState? (s : CensusState11) (e : Edge) : Option CensusState11 := do
  let inc := incidentFaces s e
  if inc.length != 2 then none else
  let f₁ ← inc[0]?
  let f₂ ← inc[1]?
  let c ← oppositeVertex f₁ e
  let d ← oppositeVertex f₂ e
  if c = d then none else
  let cd := canonEdge c d
  if cd ∈ allEdges s then none else
  let keep := s.faces.filter fun f => f ∉ inc
  some { s with faces := canonicalFaces (keep ++
    [orderedFace c d e.1, orderedFace c d e.2]) }

def legalFlips (s : CensusState11) : List CensusState11 :=
  (allEdges s).filterMap (flippedState? s)

def outgoingEdges (s : CensusState11) (src : ℕ) : List Edge :=
  (graphEdges s).filter fun e => decide (e.1 = src)

inductive GraphWalk (s : CensusState11) : ℕ → ℕ → ℕ → Prop where
  | refl (v : ℕ) : GraphWalk s v v 0
  | snoc {a b c n : ℕ} (hab : GraphWalk s a b n)
      (hbc : (b, c) ∈ graphEdges s) : GraphWalk s a c (n + 1)

/- Exact-length reachability with a deduplicated frontier.  The old checker
enumerated every walk recursively, which repeated the same suffix search
exponentially often.  Deduplication preserves existence while bounding each
layer by the finite vertex set. -/
def walkFrontierStep (s : CensusState11) (frontier : List ℕ) : List ℕ :=
  (frontier.flatMap fun src =>
    (outgoingEdges s src).map fun e => e.2).eraseDups

def walkFrontier (s : CensusState11) (src : ℕ) : ℕ → List ℕ
  | 0 => [src]
  | n + 1 => walkFrontierStep s (walkFrontier s src n)

theorem mem_walkFrontierStep_iff (s : CensusState11) (frontier : List ℕ)
    (dst : ℕ) : dst ∈ walkFrontierStep s frontier ↔
      ∃ src, src ∈ frontier ∧ (src, dst) ∈ graphEdges s := by
  simp [walkFrontierStep, outgoingEdges, List.mem_filter,
    and_left_comm, and_comm]

theorem mem_walkFrontier_iff_graphWalk (s : CensusState11) (src dst n : ℕ) :
    dst ∈ walkFrontier s src n ↔ GraphWalk s src dst n := by
  induction n generalizing dst with
  | zero =>
      change dst ∈ [src] ↔ GraphWalk s src dst 0
      constructor
      · intro h
        have heq : dst = src := List.mem_singleton.mp h
        subst dst
        exact GraphWalk.refl src
      · intro h
        cases h with
        | refl => simp
  | succ n ih =>
      change dst ∈ walkFrontierStep s (walkFrontier s src n) ↔
        GraphWalk s src dst (n + 1)
      rw [mem_walkFrontierStep_iff]
      constructor
      · rintro ⟨mid, hmid, hedge⟩
        exact GraphWalk.snoc ((ih mid).mp hmid) hedge
      · intro h
        cases h with
        | snoc hprefix hedge => exact ⟨_, (ih _).mpr hprefix, hedge⟩

def boundaryEdge (b : ℕ) (e : Edge) : Bool :=
  (List.range b).any fun i =>
    decide (e = canonEdge i ((i + 1) % b))

def checkStateShape (s : CensusState11) : Bool :=
  decide (9 ≤ s.boundaryCount ∧ s.boundaryCount ≤ 10 ∧
    1 ≤ s.interiorCount ∧ s.boundaryCount + s.interiorCount ≤ 11 ∧
    s.faces.length + 2 = s.boundaryCount + 2 * s.interiorCount ∧
    nodeCount s ≤ 31) &&
  decide (s.faces = canonicalFaces s.faces) &&
  decide (s.faces.eraseDups.length = s.faces.length) &&
  s.faces.all (fun f => decide
    (f.1 < s.boundaryCount + s.interiorCount ∧
     f.2.1 < s.boundaryCount + s.interiorCount ∧
     f.2.2 < s.boundaryCount + s.interiorCount ∧
     f.1 < f.2.1 ∧ f.2.1 < f.2.2)) &&
  (allEdges s).all (fun e =>
    decide ((incidentFaces s e).length =
      if boundaryEdge s.boundaryCount e then 1 else 2)) &&
  decide (s.boundaryCount + s.interiorCount + s.faces.length =
    (allEdges s).length + 1) &&
  (List.range s.boundaryCount).all (fun i =>
    decide ((incidentFaces s
      (canonEdge i ((i + 1) % s.boundaryCount))).length = 1)) &&
  (List.range (s.boundaryCount + s.interiorCount)).all (fun v =>
    (s.faces.any fun f => decide (v ∈ faceVertices f)) && linkCheck s v) &&
  graphConnectedOn (allEdges s) (List.range (s.boundaryCount + s.interiorCount))

def boundarySeed (b : ℕ) : List Face :=
  canonicalFaces ((List.range (b - 2)).map fun k =>
    orderedFace 0 (k + 1) (k + 2))

def insertVertexFirst (fs : List Face) (v : ℕ) : List Face :=
  match fs with
  | [] => []
  | f :: rest =>
      canonicalFaces
        (rest ++ [orderedFace v f.1 f.2.1,
          orderedFace v f.2.1 f.2.2, orderedFace v f.2.2 f.1])

def seedState (b i : ℕ) : CensusState11 :=
  let s₀ : CensusState11 := ⟨b, i, 0, boundarySeed b⟩
  let s₁ := { s₀ with faces := insertVertexFirst s₀.faces b }
  if i = 2 then
    { s₁ with faces := insertVertexFirst s₁.faces (b + 1) }
  else s₁

def faceStateEqual (a b : CensusState11) : Bool :=
  decide (a.boundaryCount = b.boundaryCount ∧
    a.interiorCount = b.interiorCount ∧ a.faces = b.faces)

def stateMem (s : CensusState11) (rows : Array CensusState11) : Bool :=
  rows.any (faceStateEqual s)

def rowsUniqueByFaces (rows : Array CensusState11) : Bool :=
  (List.range rows.size).all (fun i =>
    (List.range rows.size).all (fun j =>
      if i < j then
        match rows[i]?, rows[j]? with
        | some a, some b => decide (faceStateEqual a b = false)
        | _, _ => false
      else true))

def rowsShapeCheck (rows : Array CensusState11) (b i : ℕ) : Bool :=
  rows.all (fun s => decide (s.boundaryCount = b ∧ s.interiorCount = i) &&
    checkStateShape s) &&
  rowsUniqueByFaces rows &&
  rows.all (fun s => decide (canonicalOrbit s = s)) &&
  rows.all (fun s => (legalFlips s).all fun child =>
    stateMem (canonicalOrbit child) rows) &&
  stateMem (canonicalOrbit (seedState b i)) rows

def powAlphaDenom : ℕ := 50000
def alphaNumerator (d : ℕ) : ℕ :=
  if d = 2 then 38980 else if d = 3 then 60650 else
  if d = 4 then 86330 else if d = 5 then 125311 else 0

def gapCapNumerator : ℕ := 19489
def gapCapDenominator : ℕ := 25000
def piLowerNumerator : ℕ := 314159265358979323846
def piLowerDenominator : ℕ := 10^20
def farkasScale : ℕ := 10^10

def alphaQ (d : ℕ) : ℚ := (alphaNumerator d : ℚ) / powAlphaDenom
def piLowerQ : ℚ := (piLowerNumerator : ℚ) / piLowerDenominator

def distanceAt (r : FarkasRow11) (i j : ℕ) : ℕ :=
  r.distances[i * r.boundaryCount + j]?.getD 999

def multiplierAt (r : FarkasRow11) (i j : ℕ) : ℕ :=
  r.multipliers[i * r.boundaryCount + j]?.getD 0

def shortArcContains (b i j h : ℕ) : Bool :=
  if i ≥ j ∨ i ≥ b ∨ j ≥ b ∨ h ≥ b then false
  else if 2 * (j - i) < b then decide (i ≤ h ∧ h < j)
  else decide ((j ≤ h ∧ h < b) ∨ h < i)

def activePair (r : FarkasRow11) (i j : ℕ) : Bool :=
  decide (i < j ∧ 2 * (j - i) ≠ r.boundaryCount ∧
    distanceAt r i j ≤ 5 ∧ 2 ≤ distanceAt r i j)

def multiplierQ (r : FarkasRow11) (i j : Fin r.boundaryCount) : ℚ :=
  (multiplierAt r i.val j.val : ℚ) / farkasScale

def matrixQ (r : FarkasRow11) (i j h : Fin r.boundaryCount) : ℚ :=
  if activePair r i.val j.val &&
      shortArcContains r.boundaryCount i.val j.val h.val then 1 else 0

def rightQ (r : FarkasRow11) (i j : Fin r.boundaryCount) : ℚ :=
  if activePair r i.val j.val then alphaQ (distanceAt r i.val j.val) else 1

def farkasDualQ (r : FarkasRow11) (h : Fin r.boundaryCount) : ℚ :=
  ∑ p : Fin r.boundaryCount × Fin r.boundaryCount,
    multiplierQ r p.1 p.2 * matrixQ r p.1 p.2 h

def farkasCostQ (r : FarkasRow11) : ℚ :=
  ∑ p : Fin r.boundaryCount × Fin r.boundaryCount,
    multiplierQ r p.1 p.2 * rightQ r p.1 p.2

def checkFarkasDimensions (r : FarkasRow11) : Bool :=
  decide (r.boundaryCount = 9 ∨ r.boundaryCount = 10) &&
  decide (r.distances.size = r.boundaryCount * r.boundaryCount) &&
  decide (r.multipliers.size = r.boundaryCount * r.boundaryCount) &&
  decide (∀ i < r.boundaryCount, ∀ j < r.boundaryCount,
    distanceAt r i j < 1000) &&
  decide (∀ i < r.boundaryCount, ∀ j < r.boundaryCount,
    activePair r i j = true ∨ multiplierAt r i j = 0)

def checkFarkasArithmetic (r : FarkasRow11) : Bool :=
  decide ((∀ h : Fin r.boundaryCount, (1 : ℚ) ≤ farkasDualQ r h) ∧
    farkasCostQ r < 2 * piLowerQ)

def shortestWalkCheck (s : CensusState11) (r : FarkasRow11)
    (i j : ℕ) : Bool :=
  let d := distanceAt r i j
  decide (j ∈ walkFrontier s i d) &&
    (List.range d).all (fun k => decide (j ∉ walkFrontier s i k))

def distanceMatrixCheck (s : CensusState11) (r : FarkasRow11) : Bool :=
  (List.range r.boundaryCount).all (fun i =>
    (List.range r.boundaryCount).all (fun j =>
      shortestWalkCheck s r i j))

theorem shortestWalkCheck_sound (s : CensusState11) (r : FarkasRow11)
    (i j : ℕ) (hc : shortestWalkCheck s r i j = true) :
    GraphWalk s i j (distanceAt r i j) ∧
      ∀ k, k < distanceAt r i j → ¬ GraphWalk s i j k := by
  change (decide (j ∈ walkFrontier s i (distanceAt r i j)) &&
    (List.range (distanceAt r i j)).all
      (fun k => decide (j ∉ walkFrontier s i k))) = true at hc
  rcases Bool.and_eq_true_iff.mp hc with ⟨hwalk, hshort⟩
  have hpath := (mem_walkFrontier_iff_graphWalk s i j _).mp
    (of_decide_eq_true hwalk)
  refine ⟨hpath, ?_⟩
  intro k hk hbad
  have hmem : k ∈ List.range (distanceAt r i j) := by simp [hk]
  have hnone : j ∉ walkFrontier s i k := of_decide_eq_true
    ((List.all_eq_true.mp hshort) k hmem)
  exact hnone ((mem_walkFrontier_iff_graphWalk s i j k).mpr hbad)

def checkFarkasForState (r : FarkasRow11) (s : CensusState11) : Bool :=
  decide (r.boundaryCount = s.boundaryCount ∧
    checkFarkasDimensions r = true ∧
    checkFarkasArithmetic r = true ∧
    nodeCount s ≤ 31 ∧
    (∀ i < r.boundaryCount, ∀ j < r.boundaryCount,
      distanceAt r i j < nodeCount s) ∧
    distanceMatrixCheck s r = true)

def residualState (c : Residual.ResidualGeometry.CaseData) : CensusState11 :=
  ⟨c.boundaryCount, c.interiorCount, c.orbit, c.faces.map
    (fun f => orderedFace f.1 f.2.1 f.2.2)⟩

def actualCaseList11 : List Residual.ResidualGeometry.CaseData :=
  (List.finRange 54).map Residual.ResidualGeometry.actualCases

def actualSurvivors91 : List CensusState11 :=
  (actualCaseList11.filter fun c => c.boundaryCount = 9 &&
    c.interiorCount = 1).map residualState

def actualSurvivors92 : List CensusState11 :=
  (actualCaseList11.filter fun c => c.boundaryCount = 9 &&
    c.interiorCount = 2).map residualState

def actualSurvivors101 : List CensusState11 :=
  (actualCaseList11.filter fun c => c.boundaryCount = 10 &&
    c.interiorCount = 1).map residualState

def actualCandidateState : CensusState11 := residualState Residual.ResidualGeometry.candidateCase

def survivorMem (s : CensusState11) (rows : List CensusState11) : Bool :=
  rows.any (faceStateEqual s)

def lookupFarkasByDistance (farkas : Array FarkasRow11)
    (distances : Array ℕ) : Option FarkasRow11 :=
  farkas.toList.find? fun f => f.distances == distances

def classifyOne (s : CensusState11) (key : Array ℕ)
    (farkas : Array FarkasRow11) (survivors : List CensusState11) : Bool :=
  let survivor := survivorMem s survivors
  match lookupFarkasByDistance farkas key with
  | none => survivor
  | some f =>
      !survivor && checkFarkasForState f s

def classifyRows (rows : Array CensusState11) (keys : Array (Array ℕ))
    (farkas : Array FarkasRow11) (survivors : List CensusState11) : Bool :=
  decide (keys.size = rows.size) &&
  (List.range rows.size).all (fun i =>
    match rows[i]?, keys[i]? with
    | some s, some key => classifyOne s key farkas survivors
    | _, _ => false)

def checkFamily (rows : Array CensusState11) (farkas : Array FarkasRow11)
    (survivors : List CensusState11) (b i expectedRows expectedSurvivors : ℕ) : Bool :=
  if decide (rows.size = expectedRows ∧ survivors.length = expectedSurvivors) &&
      rowsShapeCheck rows b i then
    let keys := rows.map graphAnchorDistanceMatrix
    classifyRows rows keys farkas survivors &&
      survivors.all (fun s => stateMem s rows) &&
      farkas.all (fun f => keys.any fun key => key == f.distances)
  else false

def farkasRowsUniqueByDistance (rows : Array FarkasRow11) : Bool :=
  (List.range rows.size).all (fun i =>
    (List.range rows.size).all (fun j =>
      if i < j then
        match rows[i]?, rows[j]? with
        | some a, some b => decide (a.boundaryCount = b.boundaryCount ∧
            a.distances ≠ b.distances)
        | _, _ => false
      else true))

def checkFarkasTable (rows : Array FarkasRow11) (b expected : ℕ) : Bool :=
  decide (rows.size = expected) &&
  rows.all (fun r => decide (r.boundaryCount = b) &&
    checkFarkasDimensions r && checkFarkasArithmetic r) &&
  farkasRowsUniqueByDistance rows

def checkCensus11 (cert : CensusCertificate11) : Bool :=
  checkFamily cert.rows91 cert.farkas91 actualSurvivors91 9 1 291 3 &&
  checkFamily cert.rows92 cert.farkas92
    (actualSurvivors92 ++ [actualCandidateState]) 9 2 2548 34 &&
  checkFamily cert.rows101 cert.farkas101 actualSurvivors101 10 1 1004 18 &&
  checkFarkasTable cert.farkas91 9 86 &&
  checkFarkasTable cert.farkas92 9 169 &&
  checkFarkasTable cert.farkas101 10 271

/-! The following semantic adapter is intentionally stated independently of
the geometry package's private record.  It requires the same finite face set
and its associated gap vector.  A geometry result can instantiate it after
the Voronoi construction has produced this exact table state. -/

def IsTableState (s : CensusState11) (rows : Array CensusState11) : Prop :=
  ∃ t ∈ rows.toList, t.boundaryCount = s.boundaryCount ∧
    t.interiorCount = s.interiorCount ∧ t.faces = s.faces

def gapSegment {B : ℕ} (g : Fin B → ℝ) (i j : ℕ) : ℝ :=
  ∑ h : Fin B, if shortArcContains B i j h.val then g h else 0

def FarkasGapAssumptions (r : FarkasRow11) (g : Fin r.boundaryCount → ℝ) : Prop :=
  (∀ h, 0 ≤ g h) ∧
  (∑ h, g h) = 2 * Real.pi ∧
  (∀ i j, activePair r i j = true →
    gapSegment g i j <
      (alphaNumerator (distanceAt r i j) : ℝ) / powAlphaDenom)

def lambdaReal (r : FarkasRow11) (i j : Fin r.boundaryCount) : ℝ :=
  (multiplierQ r i j : ℝ)

def matrixEntry (r : FarkasRow11) (i j h : Fin r.boundaryCount) : ℝ :=
  (matrixQ r i j h : ℝ)

def rightEntry (r : FarkasRow11) (i j : Fin r.boundaryCount) : ℝ :=
  (rightQ r i j : ℝ)

lemma matrixRowSum_eq_gapSegment (r : FarkasRow11)
    (g : Fin r.boundaryCount → ℝ) (i j : Fin r.boundaryCount)
    (ha : activePair r i.val j.val = true) :
    (∑ h : Fin r.boundaryCount, matrixEntry r i j h * g h) =
      gapSegment g i.val j.val := by
  classical
  unfold matrixEntry matrixQ gapSegment
  rw [ha]
  simp only [Bool.true_and]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hs : shortArcContains r.boundaryCount i.val j.val h.val = true
  · simp [hs]
  · simp [hs]

set_option maxHeartbeats 1000000 in
private theorem farkasConstraints_of_gaps (r : FarkasRow11)
    (g : Fin r.boundaryCount → ℝ)
    (hshort : ∀ i j, activePair r i j = true →
      gapSegment g i j <
        (alphaNumerator (distanceAt r i j) : ℝ) / powAlphaDenom) :
    ∀ p : Fin r.boundaryCount × Fin r.boundaryCount,
      (∑ h : Fin r.boundaryCount,
        matrixEntry r p.1 p.2 h * g h) < rightEntry r p.1 p.2 := by
  intro p
  by_cases ha : activePair r p.1.val p.2.val = true
  · rw [matrixRowSum_eq_gapSegment r g p.1 p.2 ha]
    simpa [rightEntry, rightQ, ha, alphaQ, powAlphaDenom] using
      hshort p.1.val p.2.val ha
  · have hfalse : activePair r p.1.val p.2.val = false :=
      Bool.eq_false_of_not_eq_true ha
    have hzero : ∀ h : Fin r.boundaryCount,
        matrixEntry r p.1 p.2 h = 0 := by
      intro h
      simp [matrixEntry, matrixQ, hfalse]
    have hrhs : rightEntry r p.1 p.2 = 1 := by
      simp [rightEntry, rightQ, hfalse]
    simp [hzero, hrhs]

private theorem lambdaReal_nonneg (r : FarkasRow11) :
    ∀ p : Fin r.boundaryCount × Fin r.boundaryCount,
      0 ≤ lambdaReal r p.1 p.2 := by
  intro p
  unfold lambdaReal multiplierQ
  positivity

private theorem farkasDualQ_cast (r : FarkasRow11)
    (h : Fin r.boundaryCount) :
    (farkasDualQ r h : ℝ) =
      ∑ p : Fin r.boundaryCount × Fin r.boundaryCount,
        lambdaReal r p.1 p.2 * matrixEntry r p.1 p.2 h := by
  simp only [farkasDualQ, lambdaReal, matrixEntry, Rat.cast_sum,
    Rat.cast_mul]

set_option maxHeartbeats 1000000 in
private theorem farkasDual_lower_of_rational (r : FarkasRow11)
    (hdual : ∀ h : Fin r.boundaryCount, (1 : ℚ) ≤ farkasDualQ r h) :
    ∀ h : Fin r.boundaryCount,
      (1 : ℝ) ≤ ∑ p : Fin r.boundaryCount × Fin r.boundaryCount,
        lambdaReal r p.1 p.2 * matrixEntry r p.1 p.2 h := by
  intro h
  have hr : (1 : ℝ) ≤ (farkasDualQ r h : ℝ) := by
    exact_mod_cast hdual h
  rw [← farkasDualQ_cast r h]
  exact hr

private theorem farkasCostQ_cast (r : FarkasRow11) :
    (farkasCostQ r : ℝ) =
      ∑ p : Fin r.boundaryCount × Fin r.boundaryCount,
        lambdaReal r p.1 p.2 * rightEntry r p.1 p.2 := by
  simp only [farkasCostQ, lambdaReal, rightEntry, Rat.cast_sum,
    Rat.cast_mul]

private theorem farkasCost_lt_two_pi (r : FarkasRow11)
    (hcost : farkasCostQ r < 2 * piLowerQ) :
    (farkasCostQ r : ℝ) < 2 * Real.pi := by
  have hcostReal : (farkasCostQ r : ℝ) < 2 * (piLowerQ : ℝ) := by
    exact_mod_cast hcost
  have hpi : (piLowerQ : ℝ) < Real.pi := by
    norm_num [piLowerQ, piLowerNumerator, piLowerDenominator]
    linarith [Real.pi_gt_d20]
  linarith

set_option maxHeartbeats 1000000 in
theorem farkas_gap_excludes
    (r : FarkasRow11)
    (hcheck : checkFarkasDimensions r = true ∧ checkFarkasArithmetic r = true)
    (hB : 0 < r.boundaryCount)
    (g : Fin r.boundaryCount → ℝ)
    (hgap : FarkasGapAssumptions r g) : False := by
  have hdualCost :
      (∀ h : Fin r.boundaryCount, (1 : ℚ) ≤ farkasDualQ r h) ∧
        farkasCostQ r < 2 * piLowerQ := by
    unfold checkFarkasArithmetic at hcheck
    exact of_decide_eq_true hcheck.2
  let : Nonempty (Fin r.boundaryCount) := ⟨⟨0, hB⟩⟩
  rcases hgap with ⟨hg, hsum, hshort⟩
  have hconstraints := farkasConstraints_of_gaps r g hshort
  have hμ := lambdaReal_nonneg r
  have hdual := farkasDual_lower_of_rational r hdualCost.1
  have hstrict :
      (∑ p : Fin r.boundaryCount × Fin r.boundaryCount,
        lambdaReal r p.1 p.2 * rightEntry r p.1 p.2) < 2 * Real.pi := by
    rw [← farkasCostQ_cast r]
    exact farkasCost_lt_two_pi r hdualCost.2
  exact DiskCovering.N11.Lower.Classification.LowerTargets.farkas_gap_contradiction
    (I := Fin r.boundaryCount)
    (J := Fin r.boundaryCount × Fin r.boundaryCount)
    (A := fun p h => matrixEntry r p.1 p.2 h)
    (b := fun p => rightEntry r p.1 p.2)
    (g := g) (μ := fun p => lambdaReal r p.1 p.2)
    hg hsum hconstraints hμ hdual hstrict

/-- Assemble the original tables in block order before running the
classification and Farkas checks that consume each complete table. -/
def censusData11 : CensusCertificate11 where
  rows91 := censusRows91Block000
  rows92 := Exact.Certificate.IndexedBlocks.concatArrays [censusRows92Block000, censusRows92Block001,
    censusRows92Block002, censusRows92Block003, censusRows92Block004]
  rows101 := Exact.Certificate.IndexedBlocks.concatArrays [censusRows101Block000, censusRows101Block001]
  farkas91 := censusFarkasRows91Block000
  farkas92 := Exact.Certificate.IndexedBlocks.concatArrays [censusFarkasRows92Block000, censusFarkasRows92Block001]
  farkas101 := Exact.Certificate.IndexedBlocks.concatArrays [censusFarkasRows101Block000, censusFarkasRows101Block001,
    censusFarkasRows101Block002]

def actualCensus11 : CensusCertificate11 := censusData11

def actualCheckCensus11 : Bool := checkCensus11 actualCensus11


end
end DiskCovering.N11.Lower.Classification

