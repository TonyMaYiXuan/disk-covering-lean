module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec
public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesFormat
public import DiskCovering.N27.Lower.Residual.PhaseClosure.FramedSourceFamily
public import DiskCovering.N27.Lower.Residual.CompactPath
public import DiskCovering.Energy.Harmonic.HarmonicReplay
public import DiskCovering.Energy.Harmonic.RationalHarmonicCertificate
public import DiskCovering.N27.Lower.Exact.Bundle00
public import DiskCovering.Energy.Graph.GramDomination

@[expose] public section

/-! Ordinary-source parsing and construction, independent of the full source library.

The harmonic response uses the shared materialized proposal, exactly equal
to the original cached certificate. Input data, paths, dual codes, Gram and
closed trees retain their original representation and checks. No per-source
Lean declaration or externally certified Boolean is required.

Every reconstructed source is checked by the unchanged PhaseBatch predicate.
The parser never coerces an out-of-range natural to a finite index.
-/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.CompactOrdinaryKernel
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N27.Lower.Residual.PhaseLeaf DiskCovering.N27.Lower.Residual.SourcePathDomain
open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- Store vectors as arrays and check their lengths before forming functions. -/
def vector {α : Type} (n : Nat) (p : Parser α) : Parser (Fin n → α) := do
  let a ← array p
  if h : a.size = n then
    pure (fun i => a[i.val]'(by rw [h]; exact i.isLt))
  else reject

def bound : Parser DiskCovering.Exact.Interval.Bounds := do
  pure ⟨← rat, ← rat⟩

/-- Exact fixed-denominator endpoints used by the original rational trig proposals. -/
def trigBound : Parser DiskCovering.Exact.Interval.Bounds := do
  let a ← int
  let b ← int
  pure ⟨(a : Rat) / 1000000000000000000, (b : Rat) / 1000000000000000000⟩

def priceCode (n m : Nat) : Parser (DiskCovering.N27.Lower.Exact.AffineReplay.PriceCode n m) := do
  match ← nat with
  | 0 =>
      let rows ← list (pair (fin m) rat)
      pure (.explicit (fun i => (rows.filter (fun p => p.1 == i)).foldl
        (fun total p => total + p.2) 0))
  | 1 =>
      let k ← nat
      let rows ← vector k (fin m)
      let cols ← vector k (fin n)
      pure (.minor k rows cols)
  | _ => reject

def data : Parser Data := do
  let b ← nat
  let n ← nat
  let faces ← list (list nat)
  let weights ← list nat
  let denominator ← nat
  let positive ← bool
  pure ⟨⟨b,n,faces⟩,weights,denominator,positive⟩

abbrev RodCount (d : Data) := { n : Nat // n = d.geometry.rods.length }

@[noinline] def rodCount (d : Data) : RodCount d := ⟨d.geometry.rods.length,rfl⟩

def boundedRod (d : Data) (width : RodCount d) : Parser d.Rod := do
  let i ← fin width.val
  pure (Fin.cast width.property i)

def recipeWithCount (d : Data) (width : RodCount d) : Parser (DiskCovering.N27.Lower.Residual.ActualAugmentation.Recipe d) := do
  match ← nat with
  | 0 => return .original (.face (← nat))
  | 1 => return .original (.anchor (← nat))
  | 2 =>
      let a ← nat
      let b ← nat
      let c ← nat
      let ab₁ ← boundedRod d width
      let ab₂ ← boundedRod d width
      let bc₁ ← boundedRod d width
      let bc₂ ← boundedRod d width
      let ca₁ ← boundedRod d width
      let ca₂ ← boundedRod d width
      pure (.clique ⟨a,b,c,⟨ab₁,ab₂⟩,⟨bc₁,bc₂⟩,⟨ca₁,ca₂⟩⟩)
  | _ => reject

def recipe (d : Data) : Parser (DiskCovering.N27.Lower.Residual.ActualAugmentation.Recipe d) :=
  recipeWithCount d (rodCount d)

def pathWithCount (d : Data) (width : RodCount d) : Parser (DiskCovering.N27.Lower.Residual.PathDomain.Path d) := do
  let steps ← nat
  let nodes ← vector (steps+1) nat
  let arms ← vector steps (boundedRod d width)
  let reverse ← vector steps bool
  pure ⟨steps, fun i => DiskCovering.N27.Lower.Residual.CompactPath.vertex d (nodes i), arms, reverse⟩

def path (d : Data) : Parser (DiskCovering.N27.Lower.Residual.PathDomain.Path d) :=
  pathWithCount d (rodCount d)

def ruleWithCount (d : Data) (width : RodCount d) (b : Nat) : Parser (Rule d b) := do
  match ← nat with
  | 0 => return .adjacent (← fin b)
  | 1 => return .order (← fin b)
  | 2 =>
      let a ← fin b
      let z ← fin b
      let cap ← fin 8
      let p ← pathWithCount d width
      pure (.pair ⟨a,z,cap,p⟩)
  | 3 =>
      let count ← nat
      let indices ← vector count (fin b)
      let next ← vector count (fin count)
      let selected ← fin count
      let cap ← fin 4
      let node ← nat
      let paths ← vector count (pathWithCount d width)
      pure (.ball ⟨count,indices,next,selected,cap,DiskCovering.N27.Lower.Residual.CompactPath.vertex d node,paths⟩)
  | _ => reject

def rule (d : Data) (b : Nat) : Parser (Rule d b) :=
  ruleWithCount d (rodCount d) b

def difference (b : Nat) : Parser (DiskCovering.N27.Lower.Exact.PhaseDifference.Difference b) := do
  pure ⟨← fin b, ← fin b, ← rat⟩

/-- Stored closure routes retain original row indices and exact multiplicities. -/
def closurePrice (n m : Nat) : Parser (DiskCovering.Exact.Interval.AffineBound.Certificate n m) := do
  let rows ← list (fin m)
  pure ⟨fun i => ((rows.filter (fun j => j == i)).length : Rat), fun _ => 0⟩

def readTree {n e q rank m : Nat}
    (model : CosineData n e) (correction : Correction n q)
    (gram : Energy.Graph.GramDomination.Certificate n rank)
    (base : DiskCovering.Exact.Interval.AffineBound.System n m) :
    Nat → DiskCovering.N27.Lower.Residual.ProjectionCover.Box q → Parser
      (DiskCovering.N27.Lower.Residual.ProjectionCover.Tree q (DiskCovering.N27.Lower.Residual.SourceChecker.Evidence n e q rank m))
  | 0, _ => reject
  | fuel+1, box => do
      match ← nat with
      | 0 =>
          let code ← priceCode n (m+q*2)
          pure (.leaf (.empty (DiskCovering.N27.Lower.Exact.AffineReplay.proposeCached
            (DiskCovering.N27.Lower.Residual.SourceChecker.extend base correction.vector box)
            (fun _ => DiskCovering.Exact.Interval.pointBounds 0) code)))
      | 1 =>
          let point ← vector n rat
          let cosine ← vector e trigBound
          let sine ← vector e trigBound
          let code ← priceCode n (m+q*2)
          let cosineData : CosineData n e := { model with point := point, cosine := cosine, sine := sine }
          let correctionData : Correction n q :=
            { correction with lo := fun j => (box j).lo, hi := fun j => (box j).hi }
          let system := DiskCovering.N27.Lower.Residual.SourceChecker.extend base correction.vector box
          let leaf : Leaf n e q rank (m+q*2) := {
            cosine := cosineData
            correction := correctionData
            gram := gram
            system := system
            lowerProjection := fun j => ⟨fun k => if k.val = m+2*j.val then 1 else 0, fun _ => 0⟩
            upperProjection := fun j => ⟨fun k => if k.val = m+2*j.val+1 then 1 else 0, fun _ => 0⟩
            tangentDual := DiskCovering.N27.Lower.Exact.AffineReplay.proposeCached system
              (cosineData.correctedGradientBounds correctionData) code }
          pure (.leaf (.tangent leaf))
      | 2 =>
          let coordinate ← fin q
          let cut ← rat
          let left ← readTree model correction gram base fuel
            (DiskCovering.N27.Lower.Residual.ProjectionCover.leftBox box coordinate cut)
          let right ← readTree model correction gram base fuel
            (DiskCovering.N27.Lower.Residual.ProjectionCover.rightBox box coordinate cut)
          pure (.split coordinate cut left right)
      | _ => reject

structure Network (n : Nat) (data : Data) where
  free : Nat
  rods : Nat
  pairs : Nat
  rawRod : Fin rods → data.Rod
  harmonic : Energy.Harmonic.RationalHarmonicCertificate.Certificate (n+1) free rods pairs

def network (n : Nat) (source : Data) : Parser (Network n source) := do
  let free := source.geometry.N + source.geometry.faces.length
  let rods ← nat
  let physicalWidth := rodCount source
  let rawRod ← vector rods (boundedRod source physicalWidth)
  let edges ← vector rods (pair (fin (n+1+free)) (fin (n+1+free)))
  let pairs ← nat
  let pairVector ← vector pairs (pair (fin (n+1)) (fin (n+1)))
  let weights := fun i => (source.weightNat (rawRod i) : Rat) / (source.denominator : Rat)
  let harmonic := Energy.Harmonic.Exact.HarmonicReplay.proposeCached edges weights pairVector
    (Energy.Harmonic.Exact.HarmonicReplay.faceFirstOrder source.geometry.N free)
  pure ⟨free,rods,pairs,rawRod,harmonic⟩

/-- The dimension remains definitionally fixed for closed compound pieces. -/
structure TypedPacked (n : Nat) where
  free : Nat
  rods : Nat
  pairs : Nat
  projections : Nat
  rank : Nat
  pathRows : Nat
  cutRows : Nat
  source : Data
  physical : DiskCovering.N27.Lower.Residual.SourcePhysical.Certificate n free rods pairs projections rank (pathRows+cutRows)
  augmentation : Data
  transport : DiskCovering.N27.Lower.Residual.ActualAugmentation.Certificate source augmentation
  rules : Fin pathRows → Rule augmentation (n+1)
  cuts : Fin cutRows → DiskCovering.N27.Lower.Exact.PhaseDifference.Difference (n+1)
  scale : Int

namespace TypedPacked

def packed {n : Nat} (s : TypedPacked n) : DiskCovering.N27.Lower.Residual.PhaseBatch.Packed := {
  dimension := n, free := s.free, rods := s.rods, pairs := s.pairs,
  projections := s.projections, rank := s.rank, pathRows := s.pathRows, cutRows := s.cutRows,
  source := s.source, physical := s.physical, augmentation := s.augmentation,
  transport := s.transport, rules := s.rules, cuts := s.cuts, scale := s.scale }

/-- A rejected parse has an explicitly invalid fallback. Its empty physical
network has total weight zero, so it cannot pass the original checker. -/
def invalid (n : Nat) : TypedPacked n := {
  free := 0, rods := 0, pairs := 0, projections := 0, rank := 0, pathRows := 0, cutRows := 0,
  source := DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesFormat.emptyData,
  physical := {
    data := DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesFormat.emptyData,
    harmonic := ⟨Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0⟩,
    rawRod := Fin.elim0, vertex := fun i => .inl (.anchor i.val),
    phase := {
      model := ⟨Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,
        fun _ => 0,Fin.elim0,Fin.elim0,Fin.elim0⟩,
      vector := Fin.elim0, rootBox := Fin.elim0,
      system := ⟨Fin.elim0,Fin.elim0,fun _ => ⟨0,0⟩⟩,
      projectionLower := Fin.elim0, projectionUpper := Fin.elim0,
      phaseLower := Fin.elim0, phaseUpper := Fin.elim0,
      tree := .leaf (.empty ⟨Fin.elim0,fun _ => 0⟩) } },
  augmentation := DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesFormat.emptyData,
  transport := ⟨fun _ => .original (.face 0),Fin.elim0⟩,
  rules := Fin.elim0, cuts := Fin.elim0, scale := 1000000000000 }

end TypedPacked

/-- Parse a whole source.  All dimensions and reference ranges are checked
before the old dependent certificate type is constructed. -/
def typedRecordWithPhysical (n : Nat) (source physicalData : Data) : Parser (TypedPacked n) := do
  if source.geometry.B ≠ n+1 ∨ physicalData.geometry.B ≠ n+1 then reject else do
    let net ← network n physicalData
    let free := net.free
    let rods := net.rods
    let pairs := net.pairs
    let rawRod := net.rawRod
    let harmonic := net.harmonic
    let pairVector := harmonic.pairs
    let projections ← nat
    let rank ← nat
    let lo ← vector pairs rat
    let hi ← vector pairs rat
    let curvature ← vector pairs rat
    let v ← vector projections (vector n rat)
    let beta ← vector projections rat
    let rootBox ← vector projections bound
    let keep ← vector rank (fin n)
    let lift ← vector rank (vector n rat)
    let augmentation ← data
    let originalWidth := rodCount source
    let augmentedWidth := rodCount augmentation
    let recipes ← list (recipeWithCount source originalWidth)
    let oldIndices ← vector augmentedWidth.val (boundedRod source originalWidth)
    let oldRod : augmentation.Rod → source.Rod :=
      fun i => oldIndices (Fin.cast augmentedWidth.property.symm i)
    let pathRows ← nat
    let rules ← vector pathRows (ruleWithCount augmentation augmentedWidth (n+1))
    let cutRows ← nat
    let cuts ← vector cutRows (difference (n+1))
    let row : Fin (pathRows+cutRows) → DiskCovering.N27.Lower.Exact.PhaseDifference.Difference (n+1) :=
      Fin.addCases (fun i => (rules i).row) cuts
    let boxes ← vector n bound
    let system : DiskCovering.Exact.Interval.AffineBound.System n (pathRows+cutRows) := {
      A := fun i j => -DiskCovering.N27.Lower.Residual.SourcePhysical.frequency ((row i).left,(row i).right) j
      rhs := fun i => -(row i).upper
      box := boxes }
    let model0 : CosineData n pairs := {
      frequency := fun i => DiskCovering.N27.Lower.Residual.SourcePhysical.frequency (pairVector i)
      weight := harmonic.coefficients
      lo := lo
      hi := hi
      curvature := curvature
      point := fun _ => 0
      cosine := fun _ => ⟨0,0⟩
      sine := fun _ => ⟨0,0⟩
      hessianWeight := fun _ => 0 }
    let model : CosineData n pairs :=
      { model0 with hessianWeight := fun j => (model0.hessianBound j).lo }
    let correction : Correction n projections := {
      vector := v, beta := beta,
      lo := fun j => (rootBox j).lo, hi := fun j => (rootBox j).hi }
    let gram := DiskCovering.N27.Lower.Exact.GramReplay.proposeCached (model.correctedMatrix correction) keep lift
    let phaseLower ← vector pairs (closurePrice n (pathRows+cutRows))
    let phaseUpper ← vector pairs (closurePrice n (pathRows+cutRows))
    let projectionLowerCode ← vector projections (priceCode n (pathRows+cutRows))
    let projectionUpperCode ← vector projections (priceCode n (pathRows+cutRows))
    let fuel ← nat
    let tree ← readTree model correction gram system fuel rootBox
    let phase : DiskCovering.N27.Lower.Residual.SourceChecker.Source n pairs projections rank (pathRows+cutRows) := {
      model := model, vector := v, rootBox := rootBox, system := system,
      projectionLower := fun j => DiskCovering.N27.Lower.Exact.AffineReplay.proposeCached system
        (fun i => DiskCovering.Exact.Interval.pointBounds (v j i)) (projectionLowerCode j)
      projectionUpper := fun j => DiskCovering.N27.Lower.Exact.AffineReplay.proposeCached system
        (fun i => DiskCovering.Exact.Interval.pointBounds (-v j i)) (projectionUpperCode j)
      phaseLower := phaseLower, phaseUpper := phaseUpper, tree := tree }
    let physical : DiskCovering.N27.Lower.Residual.SourcePhysical.Certificate n free rods pairs projections rank (pathRows+cutRows) := {
      data := physicalData, harmonic := harmonic, rawRod := rawRod,
      vertex := fun i => DiskCovering.N27.Lower.Residual.CompactPath.vertex physicalData i.val, phase := phase }
    pure {
      free := free, rods := rods, pairs := pairs,
      projections := projections, rank := rank, pathRows := pathRows, cutRows := cutRows,
      source := source, physical := physical, augmentation := augmentation,
      transport := ⟨fun i => recipes.getD i (.original (.face 0)), oldRod⟩,
      rules := rules, cuts := cuts, scale := 1000000000000 }

def recordWithPhysical (n : Nat) (source physicalData : Data) : Parser DiskCovering.N27.Lower.Residual.PhaseBatch.Packed := do
  pure (← typedRecordWithPhysical n source physicalData).packed

def record (n : Nat) (source : Data) : Parser DiskCovering.N27.Lower.Residual.PhaseBatch.Packed :=
  recordWithPhysical n source source

end DiskCovering.N27.Lower.Residual.PhaseClosure.CompactOrdinaryKernel
