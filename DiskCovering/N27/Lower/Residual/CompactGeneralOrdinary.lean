module

public import DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical
public import DiskCovering.Energy.Harmonic.HarmonicReplay
public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec
public import DiskCovering.Energy.Harmonic.RationalHarmonicCertificate
public import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.N27.Root.Constants

@[expose] public section

/-! The common compact provider for all nonphase ordinary source families.

The pool stores each identical certificate once and addresses it by its original
catalogue position.  Incidence, integer arm weights, reference angles, rational
trigonometric enclosures and expensive scalar/Gram/moment witnesses are retained.
Positive arms, the harmonic response, the full closed deficit domain, affine
prices, Taylor coefficients and homogeneous matrix are reconstructed in pure Lean.
No decoded value is accepted without the original mathematical checker.

The parser rejects bad tags, bad finite indices, zero rational denominators,
truncated vectors and unused trailing words.  It never reads external files.
-/
namespace DiskCovering.N27.Lower.Residual.CompactGeneralOrdinary
open DiskCovering.N27.Root (upperRadiusQ)
open DiskCovering.Geometry.Basic (length)
open PhaseClosure.CompactSourcesCodec
open DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical DiskCovering.N27.Lower.Residual.OrdinaryEnergy DiskCovering.Exact.Interval
open scoped BigOperators

/-- Array storage avoids nested function-vector reconstruction at every lookup. -/
def vector {α : Type} (n : Nat) (p : Parser α) : Parser (Fin n → α) := do
  let values ← array p
  if h : values.size = n then
    pure (fun i => values[i.val]'(by simpa only [h] using i.isLt))
  else reject

def checkedFin (n value : Nat) : Parser (Fin n) :=
  if h : value < n then pure ⟨value,h⟩ else reject

def matrix (n : Nat) : Parser (Fin n → Fin n → Rat) := vector n (vector n rat)

def rounded (scale : Nat) (q : Rat) : Rat :=
  (((q.num * (scale : Int)) / (q.den : Int) : Int) : Rat) / (scale : Rat)

def enclosure (q : Rat) : Bounds := ⟨rounded (10^20) q,-rounded (10^20) (-q)⟩

def scaledBounds : Parser Bounds := do
  let a ← int
  let b ← int
  pure ⟨(a : Rat)/(10^20 : Rat),(b : Rat)/(10^20 : Rat)⟩

def parseTree : Nat → Parser DiskCovering.N27.Lower.Residual.ScalarRemainder.Tree
  | 0 => reject
  | fuel+1 => do
      match ← nat with
      | 0 => pure .elementary
      | 1 => return .tangent (← rat) (← scaledBounds) (← scaledBounds)
      | 2 => return .split (← rat) (← parseTree fuel) (← parseTree fuel)
      | _ => reject

def scalar : Parser (Option DiskCovering.N27.Lower.Residual.ScalarRemainder.Certificate) := option do
  let coefficient ← rat
  let depth ← nat
  let tree ← parseTree depth
  pure ⟨coefficient,tree⟩

def sourceData (B : Nat) : Parser Data := do
  let centers ← nat
  let faces ← list (list nat)
  let weights ← list nat
  let denominator ← nat
  let positiveScope ← bool
  pure ⟨⟨B,centers,faces⟩,weights,denominator,positiveScope⟩

def label (B N : Nat) : Hub ⊕ Nat → Nat
  | .inl (.anchor i) => i
  | .inl (.face f) => B+N+f
  | .inr v => B+v

def inverseMass (B : Nat) : Bounds :=
  ⟨1/(massBounds B).hi,1/(massBounds B).lo⟩

/-- Both endpoints include zero and the complete original cyclic gap domain. -/
def shiftBounds {B : Nat} (p : Fin B × Fin B) (reference : Rat) : Bounds :=
  let steps : Rat := (p.2.val : Rat)-(p.1.val : Rat)
  let pi := DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds
  ⟨min 0 (max 0 (2*pi.lo-((B : Rat)-steps)*cap)-reference),
    max 0 (min (steps*cap) (2*pi.hi)-reference)⟩

def lowerTau {B : Nat} (p : Fin B × Fin B) : Rat :=
  if (massBounds B).hi < ((p.2.val : Rat)-(p.1.val : Rat))*cap then -1 else 0

def upperTau {B : Nat} (p : Fin B × Fin B) : Rat :=
  if (massBounds B).lo > ((B : Rat)-(p.2.val : Rat)+(p.1.val : Rat))*cap then 1 else 0

/-- Materialized reconstruction of the exact original homogeneous lower matrix. -/
@[noinline] def quadraticMatrixTable {B k : Nat} (d : Model B k 2) (target : Rat) :
    DiskCovering.Exact.Certificate.FiniteTable.FiniteMatrix Rat B B :=
  let base := d.fullBase
  let linear := Vector.ofFn d.fullLinear
  let quadratic := d.fastMatrix
  let inv := inverseMass B
  let inv2 := mulBounds inv inv
  DiskCovering.Exact.Certificate.FiniteTable.materialize (fun i j : Fin B =>
    rounded (10^18) (quadratic.get i j +
      (scaleBounds inv ((linear.get i + linear.get j)/2)).lo +
      (scaleBounds inv2 (base-target)).lo))

/-- Every model field depending cheaply on the original pair is reconstructed. -/
def parseModel {B free rods pairs : Nat}
    (h : DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.Certificate B free rods pairs) :
    Parser (Model B pairs 2) := do
  let reference ← vector pairs rat
  let cosine ← vector pairs scaledBounds
  let sine ← vector pairs scaledBounds
  let scalarWitness ← vector pairs scalar
  let freq := DiskCovering.Exact.Certificate.FiniteTable.materialize (fun j => frequency (h.pairs j))
  let consts := Vector.ofFn (fun j => constant (h.pairs j))
  let bounds := Vector.ofFn (fun j => enclosure (h.coefficients j))
  let shifts := Vector.ofFn (fun j => shiftBounds (h.pairs j) (reference j))
  let lowers := Vector.ofFn (fun j =>
    price (fun i => pointBounds (freq.get j i)) (lowerTau (h.pairs j)))
  let uppers := Vector.ofFn (fun j =>
    price (fun i => pointBounds (-freq.get j i)) (upperTau (h.pairs j)))
  let initial : Model B pairs 2 := {
    system := system B
    frequency := freq.get
    constant := consts.get
    reference := reference
    weight := h.coefficients
    weightBounds := bounds.get
    cosine := cosine
    sine := sine
    shift := shifts.get
    coefficient := fun _ => 0
    lower := lowers.get
    upper := uppers.get
    scalar := scalarWitness }
  let coefficient := Vector.ofFn (fun j => rounded (10^20)
    (scaleBounds (initial.weightBounds j) (initial.minorant j)).lo)
  pure { initial with coefficient := coefficient.get }

def momentRow (B : Nat) : Parser (DiskCovering.N27.Lower.Exact.CappedSimplexQuadratic.Row B) := do
  match ← nat with
  | 0 => return .lower (← fin B)
  | 1 => return .upper (← fin B)
  | 2 => return .product (← fin B) (← fin B)
  | 3 => return .leftProduct (← fin B) (← fin B)
  | 4 => return .rightProduct (← fin B) (← fin B)
  | 5 => return .boxProduct (← fin B) (← fin B)
  | 6 => return .square (← rat) (← vector B rat)
  | _ => reject

def parseMoment {B k : Nat} (model : Model B k 2) (target : Rat) :
    Parser (MomentCertificate B 2) := do
  let normalizedCap ← rat
  let terms ← list (pair rat (momentRow B))
  let massPrice ← rat
  let fiberPrice ← vector B rat
  let A := quadraticMatrixTable model target
  pure {
    mass := massBounds B
    inverseMass := inverseMass B
    massLower := price (fun _ => pointBounds 1) 1
    massUpper := price (fun _ => pointBounds (-1)) (-1)
    matrix := A.get
    normalizedCap := normalizedCap
    dual := ⟨terms,massPrice,fiberPrice⟩ }

def parseEvidence {B k : Nat} (model : Model B k 2) (target : Rat) : Parser (Evidence B 2) := do
  match ← nat with
  | 0 =>
      let tau ← rat
      pure (.simplex ⟨price model.linearBounds tau⟩)
  | 1 =>
      let rank ← nat
      let epsilon ← rat
      let A := quadraticMatrixTable model target
      if rank = 0 then
        pure (.homogeneous 0 {
          mass := massBounds B
          inverseMass := inverseMass B
          massLower := price (fun _ => pointBounds 1) 1
          massUpper := price (fun _ => pointBounds (-1)) (-1)
          matrix := A.get
          factor := ⟨fun _ _ => 0,fun _ => 0⟩
          epsilon := epsilon })
      else
        let P ← matrix rank
        let groupIndex ← vector B (fin rank)
        let gramState := DiskCovering.Exact.Matrix.RationalLDL.final P
        let fac := DiskCovering.Energy.Graph.GramDomination.cacheCertificate
          ⟨fun k i => gramState.lower (groupIndex i) k, gramState.pivots⟩
        pure (.homogeneous rank {
          mass := massBounds B
          inverseMass := inverseMass B
          massLower := price (fun _ => pointBounds 1) 1
          massUpper := price (fun _ => pointBounds (-1)) (-1)
          matrix := A.get
          factor := fac
          epsilon := epsilon })
  | 2 => return .moment (← parseMoment model target)
  | _ => reject

structure Network (B : Nat) where
  free : Nat
  rods : Nat
  pairs : Nat
  data : Data
  harmonic : DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.Certificate B free rods pairs
  rawRod : Fin rods → data.Rod
  vertex : Fin (B+free) → Hub ⊕ Nat
  model : Model B pairs 2

/-- Derive the positive-rod subnetwork from the original weights once. -/
def value {α : Type} (a : Option α) : Parser α := fun state =>
  a.map (fun x => (x,state))

def parseNetwork (B : Nat) (sources : Nat → Option Data) : Parser (Network B) := do
  let d ← value (sources (← nat))
  let free := d.geometry.N+d.geometry.faces.length
  let raw := ((List.finRange d.geometry.rods.length).filter
    (fun r => decide (0 < d.weightNat r))).toArray
  let e := raw.size
  let rawRod : Fin e → d.Rod := fun i => raw[i.val]'i.isLt
  let table := DiskCovering.N27.Lower.Residual.OrdinaryRodTable.materialize d.geometry
  let edgesList ← (List.finRange e).mapM (fun i => do
    let endpoints := DiskCovering.N27.Lower.Residual.OrdinaryRodTable.ends table (rawRod i)
    let a ← checkedFin (B+free) (label B d.geometry.N endpoints.1)
    let b ← checkedFin (B+free) (label B d.geometry.N endpoints.2)
    pure (a,b))
  let edgesArray := edgesList.toArray
  if he : edgesArray.size = e then
    let edges : Fin e → Fin (B+free) × Fin (B+free) :=
      fun i => edgesArray[i.val]'(by simpa only [he] using i.isLt)
    let weightsV := Vector.ofFn (fun i : Fin e =>
      (d.weightNat (rawRod i) : Rat)/(d.denominator : Rat))
    let weights := weightsV.get
    let k ← nat
    let pairs ← vector k (pair (fin B) (fin B))
    let harmonic := DiskCovering.Energy.Harmonic.Exact.HarmonicReplay.propose edges weights pairs
      (DiskCovering.Energy.Harmonic.Exact.HarmonicReplay.faceFirstOrder d.geometry.N free)
    let model ← parseModel harmonic
    let vertex : Fin (B+free) → Hub ⊕ Nat := Fin.addCases
      (fun i => .inl (.anchor i.val))
      (fun i => if i.val < d.geometry.N then .inr i.val
        else .inl (.face (i.val-d.geometry.N)))
    pure ⟨free,e,k,d,harmonic,rawRod,vertex,model⟩
  else reject

def parseEntry (B : Nat) (sources : Nat → Option Data) (target : Rat) : Parser (Entry B) := do
  let n ← parseNetwork B sources
  let evidence ← parseEvidence n.model target
  pure ⟨n.free,n.rods,n.pairs,⟨n.data,n.harmonic,n.rawRod,n.vertex,n.model,evidence⟩⟩

/-- A shared pool is followed by the complete original-key-to-pool index vector. -/
def document (B : Nat) (sources : Nat → Option Data) (target : Rat) : Parser (List (Entry B)) := do
  let version ← nat
  let owners ← nat
  if version ≠ 3 ∨ owners ≠ B then reject else
    let pool ← array (parseEntry B sources target)
    let indices ← list (fin pool.size)
    pure (indices.map (fun i => pool[i.val]'i.isLt))

def decode (B : Nat) (sources : Nat → Option Data) (code : String) : Option (List (Entry B)) :=
  parseCompressed (document B sources (upperRadiusQ^2)) code

/-- The unique lightweight incidence/weight provider, also used by actual finite
classification. Certificate blocks only hold indices into this shared pool. -/
def dataDocument (B : Nat) : Parser (List Data) := do
  let version ← nat
  let owners ← nat
  if version ≠ 1 ∨ owners ≠ B then reject else
    let pool ← array (sourceData B)
    let indices ← list (fin pool.size)
    pure (indices.map (fun i => pool[i.val]'i.isLt))

def decodeData (B : Nat) (code : String) : Option (List Data) :=
  parseCompressed (dataDocument B) code

def check {B : Nat} (target : Rat) (rows : List (Entry B)) : Bool :=
  rows.all (fun r => r.check target)

theorem checked_member {B : Nat} {target : Rat} {rows : List (Entry B)}
    (h : check target rows = true) (r : Entry B) (hr : r ∈ rows) : r.check target = true := by
  exact List.all_eq_true.mp h r hr

theorem check_append {B : Nat} (target : Rat) (a b : List (Entry B)) :
    check target (a++b) = (check target a && check target b) := by
  simp only [check, List.all_append]

theorem check_of_halves {B : Nat} (target : Rat) (rows : List (Entry B)) (cut : Nat)
    (left : check target (rows.take cut)=true) (right : check target (rows.drop cut)=true) :
    check target rows=true := by
  calc
    check target rows = check target (rows.take cut ++ rows.drop cut) :=
      congrArg (check target) (List.take_append_drop cut rows).symm
    _ = true := by rw [check_append,left,right] ; rfl

theorem checked_excluded {B actualCount : Nat} {rows : List (Entry B)}
    (h : check (upperRadiusQ^2) rows = true) (r : Entry B) (hr : r ∈ rows)
    (C : Fin actualCount → Point) (p : Placement actualCount) (s : ℝ)
    (x : RVec B) (origin : ℝ) (reverse : Bool)
    (hp : p.Premises r.certificate.data C s)
    (ha : ∀ j : Fin B, p.anchors j.val =
      (Real.cos (framedAngle origin reverse (angles x j)),
       Real.sin (framedAngle origin reverse (angles x j))))
    (hx : Deficits x) (hs : s^2 ≤ ((upperRadiusQ^2 : Rat) : ℝ)) : False :=
  r.certificate.sound_framed (upperRadiusQ^2) (checked_member h r hr)
    C p s x origin reverse hp ha hx hs

end DiskCovering.N27.Lower.Residual.CompactGeneralOrdinary
