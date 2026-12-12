module

public import DiskCovering.N23.Lower.Certificates.Check
public import DiskCovering.N23.Lower.Residual.Source

@[expose] public section

/-! The two supplied local price laws are executable finite data.  They
construct weights on the literal original face network.  Their only route
to geometry is the existing AreaCertificate.check and its soundness theorem.
No optimization or external acceptance result is a premise of this module. -/
namespace DiskCovering.N23.Lower.Certificates.AreaCertificate.LocalPrice
open Root (upperRadiusQ)
open DiskCovering.Geometry.Basic (length)

structure Model where
  fans : List ℕ
  ears : List ℕ
  deriving DecidableEq, Repr

structure Law where
  repeated : Bool
  scale : ℕ
  coefficients : List (String × ℤ)
  deriving DecidableEq, Repr

structure Term where
  anchor : Bool
  left : ℕ
  right : ℕ
  keys : List String
  deriving DecidableEq, Repr

def key (parts : List String) : String := String.intercalate "/" parts

def num (n : ℕ) : String := toString n

def bit (b : Bool) : String := if b then "1" else "0"

def Model.fan (m : Model) (i : ℕ) : ℕ := m.fans.getD (i % 8) 0

def Model.prefix (m : Model) (i : ℕ) : ℕ := (m.fans.take i).sum

def Model.roots (m : Model) : List ℕ :=
  (List.range 8).filter (fun i => !m.ears.contains i)

def Model.rootEdges (m : Model) : List (ℕ × ℕ) :=
  m.roots.zip (m.roots.drop 1 ++ m.roots.take 1)

def Model.core (m : Model) : List Face :=
  m.rootEdges.map (fun p => (p.1, p.2, 8)) ++
    m.ears.map (fun i => ((i + 7) % 8, i, (i + 1) % 8))

def Model.source (m : Model) : Source :=
  let annulus := (List.range 8).flatMap fun i =>
    ((List.range (m.fan i)).map fun j =>
      (14 + i, (m.prefix i + j) % 14, (m.prefix i + j + 1) % 14)) ++
    [(14 + i, 14 + (i + 1) % 8, (m.prefix i + m.fan i) % 14)]
  let central := m.core.map (fun t => (14 + t.1, 14 + t.2.1, 14 + t.2.2))
  ⟨14, 23, DiskCovering.N23.Lower.Residual.canonicalFaces 23 (annulus ++ central)⟩

def Model.faceTerms (m : Model) (vertices : List ℕ)
    (factors : ℕ → List String) : List Term :=
  let t : Face := (vertices.getD 0 0, vertices.getD 1 0, vertices.getD 2 0)
  let witness := 37 + m.source.faces.idxOf (DiskCovering.N23.Lower.Residual.normalizeFace t)
  vertices.zipIdx |>.map fun p => ⟨false, witness, 14 + p.1, factors p.2⟩

def Model.repeatedOuterKeys (m : Model) (i step : ℕ) (kind : String) : List String :=
  let len := m.fan i
  let role := [0, 1, 2, 3, 3, 3, 3, 3].getD i 3
  [key [kind, "step", num len, num step], key [kind, "role", num role],
    key [kind, "left", num (m.fan (i + 7)), bit (step == 0)],
    key [kind, "right", num (m.fan (i + 1)), bit (step + 1 == len)]]

def Model.repeatedTerms (m : Model) : List Term :=
  ((List.range 8).flatMap fun i =>
    ((List.range (m.fan i)).flatMap fun step =>
      let a := (m.prefix i + step) % 14
      let b := (m.prefix i + step + 1) % 14
      [⟨true, a, 0, m.repeatedOuterKeys i step "anchor"⟩,
        ⟨false, a, 14 + a, m.repeatedOuterKeys i step "boundary/0"⟩,
        ⟨false, a, 14 + b, m.repeatedOuterKeys i step "boundary/1"⟩] ++
      m.faceTerms [a, b, 14 + i]
        (fun j => m.repeatedOuterKeys i step (key ["outer-face", num j]))) ++
    m.faceTerms [(m.prefix i + m.fan i) % 14, 14 + i, 14 + (i + 1) % 8]
      (fun j =>
        let kind := key ["rim-face", num j]
        let role := [0, 1, 2, 3, 3, 3, 3, 4].getD i 4
        [key [kind, "left", num (m.fan i)], key [kind, "right", num (m.fan (i + 1))],
          key [kind, "role", num role]])) ++
  (m.core.zipIdx.flatMap fun p =>
    let vertices := [p.1.1, p.1.2.1, p.1.2.2]
    let members := (vertices.filter (fun v => v < 8)).map m.fan
    let role := [1, 2, 3, 3, 3, 3, 2, 0].getD p.2 0
    m.faceTerms (vertices.map (fun v => 14 + v)) (fun j =>
      let kind := key ["core-face", num j]
      [key [kind, "role", num role], key [kind, "first", num (members.getD 0 0)],
        key [kind, "last", num (members.getLastD 0)]]))

def Model.role (m : Model) (i : ℕ) : String :=
  if m.ears.contains (i % 8) then "H"
  else num ((if m.ears.contains ((i + 7) % 8) then 1 else 0) +
    (if m.ears.contains ((i + 1) % 8) then 1 else 0))

def sortedPair (a b : String) : List String := if a ≤ b then [a, b] else [b, a]

def Model.longOuterKeys (m : Model) (kind : String) (i step port : ℕ) : List String :=
  let len := m.fan i
  let back := len - 1 - step
  let middle := port == 2
  let group := if middle then key [kind, num (min step back)] else kind
  let left := if port = 1 then m.fan (i + 1) else m.fan (i + 7)
  let right := if port = 1 then m.fan (i + 7) else m.fan (i + 1)
  let front := if port = 1 then back else step
  let rear := if port = 1 then step else back
  [key [group, "slot", num len, num (if middle then min front rear else front)],
    key [group, "role", m.role i], key [group, "vr", num len, m.role i],
    key [group, "side", num left, bit (front == 0)],
    key [group, if middle then "side" else "far", num right, bit (rear == 0)]]

def Model.longRimKeys (m : Model) (i port : ℕ) : List String :=
  let j := (i + 1) % 8
  if port = 0 then
    [key (["DO", "type"] ++ sortedPair (m.role i) (m.role j)),
      key ["DO", "len", num (min (m.fan i) (m.fan j)), num (max (m.fan i) (m.fan j))]]
  else
    let a := if port = 1 then i else j
    let b := if port = 1 then j else i
    [key ["DS", "own", num (m.fan a), m.role a],
      key ["DS", "other", num (m.fan b), m.role b],
      key ["DS", "lr", num (m.fan a), num (m.fan b)],
      key ["DS", "role", m.role a, m.role b]]

def Model.longCoreKeys (m : Model) (i j port : ℕ) : List String :=
  let skip := bit ((j + 8 - i) % 8 == 2)
  if port = 2 then
    [key ["CZ", skip, num (min (m.fan i) (m.fan j)), num (max (m.fan i) (m.fan j))],
      key (["CZ", "r"] ++ sortedPair (m.role i) (m.role j))]
  else
    let a := if port = 0 then i else j
    let b := if port = 0 then j else i
    [key ["CS", skip, num (m.fan a), m.role a],
      key ["CS", "opp", skip, num (m.fan b), m.role b],
      key ["CS", "pair", num (m.fan a), num (m.fan b)]]

def Model.longEarKeys (m : Model) (i port : ℕ) : List String :=
  let a := if port = 0 then (i + 7) % 8 else if port = 1 then i else (i + 1) % 8
  let b := if port = 0 then (i + 1) % 8 else if port = 1 then i else (i + 7) % 8
  let tip := bit (port == 1)
  [key ["E", tip, num (m.fan i), num (m.fan a)], key ["E", "r", tip, m.role a],
    key ["E", "opp", tip, num (m.fan b)]]

def Model.longTerms (m : Model) : List Term :=
  ((List.range 8).flatMap fun i =>
    ((List.range (m.fan i)).flatMap fun step =>
      let a := (m.prefix i + step) % 14
      let b := (m.prefix i + step + 1) % 14
      [⟨true, a, 0, m.longOuterKeys "a" i step 0⟩,
        ⟨false, a, 14 + a, m.longOuterKeys "B" i step 0⟩,
        ⟨false, a, 14 + b, m.longOuterKeys "B" i step 1⟩] ++
      m.faceTerms [a, b, 14 + i]
        (fun j => m.longOuterKeys (if j = 2 then "OS" else "OO") i step j)) ++
    m.faceTerms [(m.prefix i + m.fan i) % 14, 14 + i, 14 + (i + 1) % 8]
      (m.longRimKeys i)) ++
  (m.rootEdges.flatMap fun p => m.faceTerms [14 + p.1, 14 + p.2, 22]
    (m.longCoreKeys p.1 p.2)) ++
  (m.ears.flatMap fun i => m.faceTerms [14 + (i + 7) % 8, 14 + i, 14 + (i + 1) % 8]
    (m.longEarKeys i))

def coefficient (law : Law) (name : String) : ℤ :=
  ((law.coefficients.find? (fun p => p.1 == name)).map Prod.snd).getD 0

def terms (law : Law) (m : Model) : List Term :=
  if law.repeated then m.repeatedTerms else m.longTerms

/-- Round to the nearest integer, with ties to even, as in the supplied
exact Fraction verifier; this is defined for negative diagonal prices too. -/
def roundEven (q : ℚ) : ℤ :=
  let d : ℤ := q.den
  let a := q.num / d
  let r := q.num % d
  if 2 * r < d then a else if d < 2 * r then a + 1
  else if a % 2 = 0 then a else a + 1

def precision : ℕ := 10^9

def referenceLower : ℚ :=
  85634705291135596712121430936733167042488299473548884111661429 /
    25000000000000000000000000000000000000000000000000000000000000

def record (law : Law) (m : Model) : Record :=
  let ts := terms law m
  let rodKeys (e : ℕ × ℕ) : List String :=
    ((ts.find? (fun t => !t.anchor && t.left == e.1 && t.right == e.2)).map Term.keys).getD []
  let anchorKeys (i : ℕ) : List String :=
    ((ts.find? (fun t => t.anchor && t.left == i)).map Term.keys).getD []
  let weights := m.source.rods.map fun e =>
    let ks := rodKeys e
    (roundEven ((precision : ℚ) * ((ks.map (coefficient law)).prod : ℤ) /
      (law.scale : ℚ)^ks.length)).toNat
  let diagonal := (List.range 14).map fun i =>
    ((anchorKeys i |>.map (coefficient law)).sum : ℚ) / law.scale
  let mean := diagonal.sum / 14
  let shift := (referenceLower - 1 / 200 - upperRadiusQ^2 * (weights.sum : ℚ) / precision) / 14
  let prices := diagonal.map (fun a => roundEven ((precision : ℚ) * (a - mean + shift)))
  let pivots := (List.range m.source.nodeCount).reverse.filter (fun i => 14 ≤ i)
  ⟨"local-price", m.source, ⟨precision, weights, prices, 14 / 25, 0, pivots⟩⟩

def modelCheck (law : Law) (m : Model) : Bool :=
  let ts := terms law m
  decide (m.fans.length = 8 ∧ m.fans.sum = 14 ∧ m.ears.Nodup ∧
    0 < law.scale ∧ (law.coefficients.map Prod.fst).Nodup) &&
  m.ears.all (fun i => decide (i < 8)) &&
  ts.all (fun t => !t.keys.isEmpty &&
    t.keys.all (fun k => (law.coefficients.any (fun p => p.1 == k)))) &&
  (m.source.rods.all fun e => decide
    ((ts.filter (fun t => !t.anchor && t.left == e.1 && t.right == e.2)).length = 1)) &&
  ((List.range 14).all fun i => decide
    ((ts.filter (fun t => t.anchor && t.left == i)).length = 1)) &&
  DiskCovering.N23.Lower.Certificates.AreaCertificate.check (record law m)

theorem checked_record {law : Law} {m : Model} (h : modelCheck law m = true) :
    DiskCovering.N23.Lower.Certificates.AreaCertificate.check (record law m) = true := (Bool.and_eq_true_iff.mp h).2

theorem certified_source {law : Law} {m : Model} (h : modelCheck law m = true) :
    DiskCovering.N23.Lower.Certificates.AreaCertificate.CertifiedSource m.source :=
  ⟨record law m, checked_record h, rfl⟩

end DiskCovering.N23.Lower.Certificates.AreaCertificate.LocalPrice
