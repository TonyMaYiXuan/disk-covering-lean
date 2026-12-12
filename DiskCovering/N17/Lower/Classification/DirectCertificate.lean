module

public import DiskCovering.Geometry.Rod.IndexedRodTable
public import DiskCovering.N17.Root.OriginalData
public import Mathlib.Tactic

@[expose] public section

/-! Pure finite definitions for the complete B12/I5 direct-role domain.

This is the literal fan/ear domain and explicit dispatch of
the offline certificate generator, the offline certificate generator, and
the offline certificate generator.  No graph catalogue, canonical-isomorphism
search, floating-point oracle, or externally supplied `PASS` is used.

The checker validates the actual paths, primitive local hypotheses,
rational weighted rows, and site/anchor/face/rod embeddings.  Analytic
F/G/Q prices, the angle-lift semantics of rod paths, and the extraction of
these parameters from an arbitrary cover are separate logical obligations.
-/

namespace DiskCovering.N17.Lower.Classification.DirectCertificate
open Geometry.Basic (length)

abbrev Face := ℕ × ℕ × ℕ
abbrev Edge := ℕ × ℕ

structure Parameter where
  fan : List ℕ
  ears : List ℕ
  deriving BEq, DecidableEq, Repr

def sortedFace (a b c : ℕ) : Face :=
  let lo := min a (min b c)
  let hi := max a (max b c)
  (lo, a + b + c - lo - hi, hi)

def faceVertices (f : Face) : List ℕ := [f.1, f.2.1, f.2.2]
def faceCode (f : Face) : ℕ := 289 * f.1 + 17 * f.2.1 + f.2.2
def sortedEdge (a b : ℕ) : Edge := (min a b, max a b)

def activeCount (p : Parameter) : ℕ := p.fan.sum
def «prefix» (p : Parameter) (j : ℕ) : ℕ := (p.fan.take j).sum
def starts (p : Parameter) : List ℕ := (List.range 5).map («prefix» p)
def active (p : Parameter) (j : ℕ) : ℕ :=
  j + (p.ears.filter (fun e => decide (e < j))).length
def guard (p : Parameter) (j : ℕ) : ℕ :=
  active p («prefix» p ((j % 5) + 1) % activeCount p)

def words : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => [1, 2, 3, 4].flatMap (fun a => (words n).map (List.cons a))

def earChoices : ℕ → List (List ℕ)
  | 0 => [[]]
  | 1 => (List.range 11).map (fun j => [j])
  | 2 => (List.range 10).map (fun j =>
      [min j ((j + 1) % 10), max j ((j + 1) % 10)])
  | _ => []

def localParameterCheck (p : Parameter) : Bool :=
  decide (p.fan.sum + p.ears.length = 12) &&
  p.ears.all (fun e => decide (e ∈ starts p ∨
    (e + 1) % activeCount p ∈ starts p)) &&
  decide (((List.range 5).filter (fun j =>
    p.fan[j]?.getD 0 == 1 && !(p.ears.contains («prefix» p j)))).length ≤ 1)

/-- The full 1,145 domain, before any exclusion or symmetry quotient. -/
def domain : List Parameter :=
  [0, 1, 2].flatMap (fun e =>
    (earChoices e).flatMap (fun ears =>
      (words 5).filterMap (fun fan =>
        let p : Parameter := ⟨fan, ears⟩
        if localParameterCheck p then some p else none)))

def coreT5 : List Face := [(0, 1, 2), (0, 2, 3), (0, 3, 4)]

/-- Unsorted role order, exactly the original `collar_faces` node order:
ears, each fan's BBI faces and its BII face, then the supplied III faces. -/
def collarFaces (p : Parameter) (core : List Face) : List Face :=
  p.ears.map (fun e => sortedFace (active p e) (active p e + 1)
      (active p ((e + 1) % activeCount p))) ++
  (List.range 5).flatMap (fun j =>
    (List.range (p.fan[j]?.getD 0)).map (fun h =>
      sortedFace (active p ((«prefix» p j + h) % activeCount p))
        (active p ((«prefix» p j + h + 1) % activeCount p)) (12 + j)) ++
    [sortedFace (guard p j) (12 + j) (12 + (j + 1) % 5)]) ++
  core.map (fun f => sortedFace (12 + f.1) (12 + f.2.1) (12 + f.2.2))

/-- Actual complete face order for direct parameters, including all III
faces.  This is the order used by the negative-cycle node numbers. -/
def fullFaces (p : Parameter) : List Face :=
  (collarFaces p coreT5).mergeSort (fun f g => faceCode f ≤ faceCode g)

def rods (faces : List Face) : List Edge :=
  Geometry.Rod.IndexedRodTable.orderedEdges 12 17 faces faceVertices sortedEdge

def faceWellFormed (f : Face) : Prop :=
  f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < 17

instance (f : Face) : Decidable (faceWellFormed f) := by
  unfold faceWellFormed
  infer_instance

def fullFaceCheck (faces : List Face) : Bool :=
  decide (faces.length = 20 ∧ faces.Nodup) && faces.all (fun f => decide (faceWellFormed f))

/-- The candidate target is the single original-data provider, not a new
copy of the public twenty-face table. -/
def candidateFaces : List Face :=
  (List.finRange 20).map (fun h =>
    ((Root.OriginalData.faces h 0).val, (Root.OriginalData.faces h 1).val,
      (Root.OriginalData.faces h 2).val))

inductive DifferenceKind where
  | arcUpper | arcLower | rod
  deriving BEq, DecidableEq, Repr

structure DifferenceEdge where
  kind : DifferenceKind
  source : ℕ
  target : ℕ
  weight : ℤ
  cap : ℕ := 0
  path : List ℕ := []
  deriving BEq, DecidableEq, Repr

def chainCheck : ℕ → ℕ → List DifferenceEdge → Bool
  | a, b, [] => a == b
  | a, b, e :: es => a == e.source && chainCheck e.target b es

def rodPathCheck (faces : List Face) (e : DifferenceEdge) : Bool :=
  decide (e.cap = 20370 ∨ e.cap = 35330) &&
  decide (e.source ≠ e.target) &&
  decide (e.path.head? = some e.source ∧ e.path.getLast? = some e.target) &&
  decide (1 < e.path.length ∧
    e.path.length - 1 ≤ if e.cap = 20370 then 4 else 6) &&
  e.path.all (fun x => decide (x < 49)) &&
  (e.path.zip e.path.tail).all (fun st =>
    (rods faces).contains (sortedEdge st.1 st.2)) &&
  decide (((e.target + 12 - e.source) % 12) * 9650 < 100000 - e.cap) &&
  decide (e.weight = (e.cap : ℤ) - if e.target < e.source then 100000 else 0)

def differenceEdgeCheck (faces : List Face) (e : DifferenceEdge) : Bool :=
  decide (e.source < 12 ∧ e.target < 12) &&
  match e.kind with
  | .arcUpper => decide (e.target = (e.source + 1) % 12 ∧
      e.weight = 9650 - if e.target = 0 then 100000 else 0)
  | .arcLower => decide (e.source = (e.target + 1) % 12 ∧
      e.weight = if e.source = 0 then 100000 else 0)
  | .rod => rodPathCheck faces e

def negativeCheck (faces : List Face) (es : List DifferenceEdge) : Bool :=
  match es with
  | [] => false
  | e :: _ => decide (es.length ≤ 12) && chainCheck e.source e.source es &&
      es.all (differenceEdgeCheck faces) && decide ((es.map (·.weight)).sum < 0)

inductive PriceKind where
  | f | g | q
  deriving BEq, DecidableEq, Repr

structure Price where
  kind : PriceKind
  price : ℚ
  reference : Option ℚ
  radialLower : Option ℚ
  radialUpper : Option ℚ
  upper : ℚ
  deriving BEq, DecidableEq, Repr

inductive Primitive where
  | f (i g : ℕ) (price : ℚ)
  | j (i g : ℕ) (price : ℚ)
  | route (i len shift g₀ g₁ : ℕ)
  | fanArc (i : ℕ) (neighbors : List ℕ)
  | q (i middle : ℕ) (price : ℚ)
  | earArc (middle : ℕ) (block : List ℕ)
  deriving BEq, DecidableEq, Repr

structure ScalarTerm where
  row : Primitive
  weight : ℚ
  deriving BEq, DecidableEq, Repr

/-- A scalar certificate selected by its unchanged original input key. -/
structure ScalarCertificate where
  sourceKey : String
  seed : Parameter
  terms : List ScalarTerm
  responsibilityPrice : ℚ
  certifiedCapacity : ℚ
  ownerCoefficients : List ℚ
  ownerDeficits : List ℚ
  deriving BEq, DecidableEq, Repr

def cycleMap (n shift : ℕ) (reflected : Bool) (j : ℕ) : ℕ :=
  if reflected then (shift + n - j % n) % n else (shift + j) % n

def mapPrimitive (edgeShift ownerShift : ℕ) (reflected : Bool) : Primitive → Primitive
  | .f i g p => .f (cycleMap 5 edgeShift reflected i) (cycleMap 12 ownerShift reflected g) p
  | .j i g p => .j (cycleMap 5 edgeShift reflected i) (cycleMap 12 ownerShift reflected g) p
  | .q i m p => .q (cycleMap 5 edgeShift reflected i) (cycleMap 12 ownerShift reflected m) p
  | .route i len _ g₀ g₁ =>
      let start := cycleMap 5 edgeShift reflected (if reflected then i + len - 1 else i)
      let first := cycleMap 12 ownerShift reflected (if reflected then g₁ else g₀)
      let last := cycleMap 12 ownerShift reflected (if reflected then g₀ else g₁)
      .route start len ((last + 12 - first) % 12) first last
  | .fanArc j ns =>
      let v := if reflected then cycleMap 5 ((edgeShift + 1) % 5) true j
        else cycleMap 5 edgeShift false j
      .fanArc v ((ns.map (cycleMap 12 ownerShift reflected)).mergeSort (· ≤ ·))
  | .earArc m block => .earArc (cycleMap 12 ownerShift reflected m)
      ((block.map (cycleMap 12 ownerShift reflected)).mergeSort (· ≤ ·))

def earMiddle (p : Parameter) : List ℕ := p.ears.map (fun e => active p e + 1)
def earBlock (middle : ℕ) : List ℕ :=
  [(middle + 11) % 12, middle, (middle + 1) % 12]
def outerNeighbors (p : Parameter) (i : ℕ) : List ℕ :=
  ((fullFaces p).filter (fun f => (faceVertices f).contains (12 + i))).flatMap
    (fun f => (faceVertices f).filter (fun v => decide (v < 12)))

def primitiveCheck (p : Parameter) : Primitive → Bool
  | .f i g price | .j i g price => decide (i < 5 ∧ g = guard p i ∧ 0 ≤ price)
  | .route i len shift g₀ g₁ =>
      decide (i < 5 ∧ 2 ≤ len ∧ len ≤ 5 ∧ g₀ = guard p i ∧
        g₁ = guard p ((i + len - 1) % 5) ∧ 0 < shift ∧ shift < 12 ∧
        shift = (g₁ + 12 - g₀) % 12)
  | .fanArc i ns => decide (i < 5 ∧ ns ≠ [] ∧ ns.Nodup) &&
      ns.all (fun v => (outerNeighbors p i).contains v)
  | .q i middle price => decide (i < 5 ∧ 0 < price ∧ middle < 12 ∧
      middle ∈ earMiddle p ∧ guard p i ∈ earBlock middle ∧ guard p i ≠ middle ∧
      sortedFace ((middle + 11) % 12) middle ((middle + 1) % 12) ∈ fullFaces p)
  | .earArc middle block => decide (middle < 12 ∧ middle ∈ earMiddle p ∧
      block.length = 3 ∧ block.toFinset = (earBlock middle).toFinset ∧
      sortedFace ((middle + 11) % 12) middle ((middle + 1) % 12) ∈ fullFaces p)

def priceLookup (prices : List Price) (kind : PriceKind) (price : ℚ) : Option ℚ :=
  ((prices.find? (fun p => p.kind == kind && p.price == price)).map (·.upper))

def primitiveRhs (prices : List Price) : Primitive → Option ℚ
  | .f _ _ p => priceLookup prices .f p
  | .j _ _ p => priceLookup prices .g (1 + 2 * p)
  | .q _ _ p => priceLookup prices .q p
  | .route _ _ _ _ _ => some 0
  | .fanArc _ _ => some (3533 / 10000)
  | .earArc _ _ => some (2037 / 10000)

/-- Sparse coefficients in columns a₀..a₁₁, δ₀..δ₄, J₀..J₄. -/
def primitiveTerms : Primitive → List (ℕ × ℚ)
  | .f i g p => [(g, p), (12 + i, 1)]
  | .j i g p => [(g, 2 * p), (17 + i, 1)]
  | .route i len shift g₀ _ =>
      (List.range len).map (fun j => (12 + (i + j) % 5, 1)) ++
      [(17 + i, -1 / 2), (17 + (i + len - 1) % 5, -1 / 2)] ++
      ((List.range (shift - 1)).map (fun h => ((g₀ + h + 1) % 12, -1)))
  | .fanArc _ ns => ns.map (fun v => (v, 1))
  | .q i m p => (earBlock m).map (fun v => (v, p)) ++ [(12 + i, 1)]
  | .earArc m _ => (earBlock m).map (fun v => (v, 1))

def primitiveCoeff (p : Primitive) (j : ℕ) : ℚ :=
  ((primitiveTerms p).map (fun iv => if iv.1 = j then iv.2 else 0)).sum

def aggregateCoeff : List ScalarTerm → ℕ → ℚ
  | [], _ => 0
  | t :: ts, j => t.weight * primitiveCoeff t.row j + aggregateCoeff ts j

def aggregateRhs (prices : List Price) : List ScalarTerm → ℚ
  | [] => 0
  | t :: ts => t.weight * (primitiveRhs prices t.row).getD 0 + aggregateRhs prices ts

def scalarCapacity (prices : List Price) (terms : List ScalarTerm) (q : ℚ) : ℚ :=
  aggregateRhs prices terms - q + (193 / 2000) *
    ((List.range 12).map (fun j => max 0 (q - aggregateCoeff terms j))).sum

def mappedTerms (role : ScalarCertificate) (edgeShift ownerShift : ℕ) (reflected : Bool) :
    List ScalarTerm := role.terms.map (fun t =>
      ⟨mapPrimitive edgeShift ownerShift reflected t.row, t.weight⟩)

def scalarCheck (prices : List Price) (p : Parameter) (role : ScalarCertificate)
    (edgeShift ownerShift : ℕ) (reflected : Bool) : Bool :=
  let ts := mappedTerms role edgeShift ownerShift reflected
  decide (edgeShift < 5 ∧ ownerShift < 12 ∧ 0 ≤ role.responsibilityPrice) &&
  ts.all (fun t => decide (0 < t.weight) && primitiveCheck p t.row &&
    (primitiveRhs prices t.row).isSome) &&
  (List.range 5).all (fun j =>
    decide (aggregateCoeff ts (12 + j) = 1 ∧ aggregateCoeff ts (17 + j) = 0)) &&
  decide (scalarCapacity prices ts role.responsibilityPrice = role.certifiedCapacity ∧
    role.certifiedCapacity < 1)

/-- A Gram certificate selected by its unchanged original input key. -/
structure GramCertificate where
  sourceKey : String
  parameter : Parameter
  core : List Face
  deriving BEq, DecidableEq, Repr

structure Embedding where
  outerShift : ℕ
  innerShift : ℕ
  reflected : Bool
  innerReflected : Bool
  deriving BEq, DecidableEq, Repr

def siteMap (m : Embedding) (j : ℕ) : ℕ :=
  if j < 12 then cycleMap 12 m.outerShift m.reflected j
  else 12 + cycleMap 5 m.innerShift m.innerReflected (j - 12)

def anchorMap (m : Embedding) (j : ℕ) : ℕ :=
  siteMap m (if m.reflected then (j + 1) % 12 else j)

def mapFace (m : Embedding) (f : Face) : Face :=
  sortedFace (siteMap m f.1) (siteMap m f.2.1) (siteMap m f.2.2)

def faceMap (required actual : List Face) (m : Embedding) : List ℕ :=
  required.map (fun f => actual.idxOf (mapFace m f))

def nodeMap (required actual : List Face) (m : Embedding) : List ℕ :=
  (List.range 12).map (anchorMap m) ++
  (List.range 17).map (fun j => 12 + siteMap m j) ++
  (faceMap required actual m).map (fun h => 29 + h)

def imageRod (nodes : List ℕ) (e : Edge) : Edge :=
  sortedEdge (nodes[e.1]?.getD 49) (nodes[e.2]?.getD 49)

/-- Explicit geometric-map checking; every source rod is inspected. -/
def embeddingCheck (required actual : List Face) (m : Embedding) (full : Bool) : Bool :=
  let fm := faceMap required actual m
  let nodes := nodeMap required actual m
  decide (m.outerShift < 12 ∧ m.innerShift < 5) &&
  fullFaceCheck actual &&
  decide (required.length = 17 ∨ required.length = 18 ∨ required.length = 20) &&
  decide (required.Nodup) && required.all (fun f => decide (faceWellFormed f)) &&
  decide (((List.range 17).map (siteMap m)).Nodup) &&
  decide (((List.range 12).map (anchorMap m)).Nodup) &&
  required.all (fun f => actual.contains (mapFace m f)) &&
  decide (fm.Nodup ∧ nodes.Nodup ∧ nodes.length = 29 + required.length) &&
  nodes.all (fun v => decide (v < 49)) &&
  (rods required).all (fun e => (rods actual).contains (imageRod nodes e)) &&
  (if full then decide (required.length = actual.length) &&
    ((rods actual).all (fun e => ((rods required).map (imageRod nodes)).contains e))
   else true)

def gramEmbeddingCheck (role : GramCertificate) (actual : List Face) (m : Embedding) : Bool :=
  embeddingCheck (collarFaces role.parameter role.core) actual m false &&
  decide (m.innerReflected = m.reflected) &&
  match role.core with
  | [] => true
  | [f] => decide (mapFace m (sortedFace (12 + f.1) (12 + f.2.1) (12 + f.2.2)) =
      (12, 14, 15))
  | _ => false

inductive Route where
  | negative (cycle : List DifferenceEdge)
  | scalar (sourceKey : String) (edgeShift ownerShift : ℕ) (reflected : Bool)
  | gram (sourceKey : String) (embedding : Embedding)
  | candidate (embedding : Embedding)
  deriving BEq, DecidableEq, Repr

structure Row where
  parameter : Parameter
  route : Route
  deriving BEq, DecidableEq, Repr

structure Certificate where
  prices : List Price
  scalarCertificates : List ScalarCertificate
  gramCertificates : List GramCertificate
  rows : List Row
  deriving BEq, DecidableEq, Repr

def rowCheck (c : Certificate) (row : Row) : Bool :=
  let faces := fullFaces row.parameter
  fullFaceCheck faces &&
  match row.route with
  | .negative es => negativeCheck faces es
  | .scalar name es os refl =>
      match c.scalarCertificates.find? (fun r => r.sourceKey == name) with
      | none => false
      | some role => scalarCheck c.prices row.parameter role es os refl
  | .gram name m =>
      match c.gramCertificates.find? (fun r => r.sourceKey == name) with
      | none => false
      | some role => gramEmbeddingCheck role faces m
  | .candidate m => embeddingCheck faces candidateFaces m true

def check (c : Certificate) : Bool :=
  decide (c.prices.length = 56 ∧ c.scalarCertificates.length = 23 ∧ c.gramCertificates.length = 37) &&
  decide ((c.prices.map (fun p => (p.kind, p.price))).Nodup ∧
    (c.scalarCertificates.map (·.sourceKey)).Nodup ∧ (c.gramCertificates.map (·.sourceKey)).Nodup) &&
  decide (c.rows.map (·.parameter) = domain) && c.rows.all (rowCheck c)

/-- This theorem says exactly what the finite gate supplies.  Its target
is a complete checked dispatch for the full semantic parameter domain;
it is not a theorem that arbitrary covers already supply such parameters. -/
theorem check_sound {c : Certificate} (h : check c = true) :
    ∀ p ∈ domain, ∃ row ∈ c.rows, row.parameter = p ∧ rowCheck c row = true := by
  have hh := h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hh
  have hm : c.rows.map (·.parameter) = domain := by tauto
  have hall : c.rows.all (rowCheck c) = true := by tauto
  intro p hp
  have hp' : p ∈ c.rows.map (·.parameter) := by rw [hm]; exact hp
  obtain ⟨row, hrow, heq⟩ := List.mem_map.mp hp'
  exact ⟨row, hrow, heq, (List.all_eq_true.mp hall) row hrow⟩

end DiskCovering.N17.Lower.Classification.DirectCertificate
