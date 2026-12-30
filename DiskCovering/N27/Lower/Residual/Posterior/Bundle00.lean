module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec
public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactOrdinaryFormat
public import DiskCovering.N27.Lower.Residual.SeventhRoutedMomentPhaseBatch
public import DiskCovering.N27.Lower.Residual.RoutedMomentPhaseBatch
public import DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport
public import DiskCovering.N27.Lower.Residual.PhaseClosure.SeventhSourceFamily
public import DiskCovering.N27.Lower.Residual.PhaseBatchReplay.Kernel
public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSources
public import DiskCovering.N27.Lower.Residual.PhaseBatchReplay.Sound
public import DiskCovering.N27.Lower.Residual.PhaseCyclicBounds
public import DiskCovering.N27.Lower.Residual.PhaseClosure.FramedSourceFamily
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N27.Lower.Residual.TrigReconstruct
public import DiskCovering.N27.Lower.Residual.Posterior.NativeBridge

@[expose] public section

section
namespace DiskCovering.N27.Lower.Residual.Posterior
open DiskCovering.N27.Root (upperRadiusQ)

open DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec

namespace Dictionary

def table (steps : List Nat) : Option (Array Nat) := do
  let (_, values) ← steps.foldlM (fun (state : Nat × Array Nat) delta =>
    if delta = 0 then none else
      let next := state.1 + delta
      some (next, state.2.push next)) (127, (List.range 128).toArray)
  return values

def document : Parser (List Nat × (Nat × List Command)) := do
  if (← nat) ≠ 1 then reject else
    return (← list nat, ← compressedDocument)

end Dictionary

/-- Expand one strictly increasing local dictionary, rejecting a bad symbol
or an invalid backwards copy before any mathematical record is constructed. -/
def dictionaryWords (text : String) : Option (Array Nat) := do
  let (steps, total, commands) ← parse Dictionary.document text
  let values ← Dictionary.table steps
  let indices ← expand total commands
  indices.mapM (fun i => values[i]?)

end DiskCovering.N27.Lower.Residual.Posterior
end

section
namespace DiskCovering.N27.Lower.Residual.Posterior.PhaseClosure.CompactSourcesKernel
open DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec DiskCovering.N27.Lower.Residual.PhaseClosure.CompactOrdinaryKernel
open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval

inductive Packed (n : Nat) where
  | gram {f e k rank : Nat} (physical : DiskCovering.N27.Lower.Residual.SeventhEnergyPhysicalPhaseBatch.Certificate n f e k rank)
      (auxiliary : Data)
  | moment {f e k r : Nat} (physical : DiskCovering.N27.Lower.Residual.SeventhEnergyPhysicalPhaseBatch.Certificate n f e k 0)
      (certificate : DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Certificate (n+1) 0 r) (auxiliary : Data)
  | routed {f e k p r a : Nat} (certificate : DiskCovering.N27.Lower.Residual.SeventhRoutedMomentPhaseBatch.Certificate n f e k p r a)
  | elementaryGram {f e k rank : Nat} (physical : DiskCovering.N27.Lower.Residual.EnergyPhysicalPhaseBatch.Certificate n f e k rank)
      (auxiliary : Data)
  | elementaryMoment {f e k r : Nat} (physical : DiskCovering.N27.Lower.Residual.EnergyPhysicalPhaseBatch.Certificate n f e k 0)
      (certificate : DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Certificate (n+1) 0 r) (auxiliary : Data)
  | elementaryRouted {f e k p r a : Nat} (certificate : DiskCovering.N27.Lower.Residual.RoutedMomentPhaseBatch.Certificate n f e k p r a)

namespace Packed

def source {n : Nat} : Packed n → Data
  | .gram c _ => c.data
  | .moment c _ _ => c.data
  | .routed c => c.physical.data
  | .elementaryGram c _ => c.data
  | .elementaryMoment c _ _ => c.data
  | .elementaryRouted c => c.physical.data

def auxiliary {n : Nat} : Packed n → Data
  | .gram _ auxiliary => auxiliary
  | .moment _ _ auxiliary => auxiliary
  | .routed c => c.auxiliary
  | .elementaryGram _ auxiliary => auxiliary
  | .elementaryMoment _ _ auxiliary => auxiliary
  | .elementaryRouted c => c.auxiliary

def check {n : Nat} : Packed n → Bool
  | .gram c _ => c.check (DiskCovering.N27.Root.upperRadiusQ^2)
  | .moment physical lp _ => physical.analyticCheck (DiskCovering.N27.Root.upperRadiusQ^2) && lp.check &&
      decide (lp.cap = physical.normalizedCap ∧ ∀ i j, lp.matrix i j = physical.matrix i j)
  | .routed c => c.check
  | .elementaryGram c _ => c.check (DiskCovering.N27.Root.upperRadiusQ^2)
  | .elementaryMoment physical lp _ => physical.analyticCheck (DiskCovering.N27.Root.upperRadiusQ^2) && lp.check &&
      decide (lp.cap = physical.normalizedCap ∧ ∀ i j, lp.matrix i j = physical.matrix i j)
  | .elementaryRouted c => c.check

@[no_expose, noinline] def seventhAnalyticCheckFast {n f e k r : Nat}
    (c : DiskCovering.N27.Lower.Residual.SeventhEnergyPhysicalPhaseBatch.Certificate n f e k r)
    (target : ℚ) : Bool :=
  c.data.check &&
    DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.checkHarmonicFast c.harmonic &&
    c.elementary.check &&
    (let (pC, pL, pQ) := DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.seventhPolyNative c.elementary
     let mass := DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.budgetBounds (n + 1) c.elementary.cap
     DiskCovering.N27.Lower.NativeKernel.homogeneousCheckCore (n + 1) pC pL pQ target mass.lo mass.hi
       (DiskCovering.N27.Lower.Classification.NativeKernelBridge.flatMat c.matrix)) &&
    DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.check (n + 1) c.elementary.cap c.normalizedCap &&
    decide c.Binding

theorem seventhAnalyticCheckFast_eq {n f e k r : Nat}
    (c : DiskCovering.N27.Lower.Residual.SeventhEnergyPhysicalPhaseBatch.Certificate n f e k r)
    (target : ℚ) :
    seventhAnalyticCheckFast c target = c.analyticCheck target := by
  unfold seventhAnalyticCheckFast
    DiskCovering.N27.Lower.Residual.SeventhEnergyPhysicalPhaseBatch.Certificate.analyticCheck
    DiskCovering.N27.Lower.Residual.SeventhEnergyPhysicalPhaseBatch.Certificate.homogeneous
  rw [DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.checkHarmonicFast_eq]
  have h := DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.seventhHomogeneousCheck_eq
    c.elementary target (DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.budgetBounds (n + 1) c.elementary.cap) c.matrix
  dsimp only at h ⊢
  rw [h]

@[no_expose, noinline] def seventhCheckFast {n f e k r : Nat}
    (c : DiskCovering.N27.Lower.Residual.SeventhEnergyPhysicalPhaseBatch.Certificate n f e k r)
    (target : ℚ) : Bool :=
  c.data.check &&
    DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.checkHarmonicFast c.harmonic &&
    c.elementary.check &&
    (let (pC, pL, pQ) := DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.seventhPolyNative c.elementary
     let mass := DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.budgetBounds (n + 1) c.elementary.cap
     DiskCovering.N27.Lower.NativeKernel.homogeneousCheckCore (n + 1) pC pL pQ target mass.lo mass.hi
       (DiskCovering.N27.Lower.Classification.NativeKernelBridge.flatMat c.matrix)) &&
    c.copositive.check &&
    DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.check (n + 1) c.elementary.cap c.normalizedCap &&
    decide c.Binding

theorem seventhCheckFast_eq {n f e k r : Nat}
    (c : DiskCovering.N27.Lower.Residual.SeventhEnergyPhysicalPhaseBatch.Certificate n f e k r)
    (target : ℚ) :
    seventhCheckFast c target = c.check target := by
  unfold seventhCheckFast
    DiskCovering.N27.Lower.Residual.SeventhEnergyPhysicalPhaseBatch.Certificate.check
    DiskCovering.N27.Lower.Residual.SeventhEnergyPhysicalPhaseBatch.Certificate.homogeneous
  rw [DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.checkHarmonicFast_eq]
  have h := DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.seventhHomogeneousCheck_eq
    c.elementary target (DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.budgetBounds (n + 1) c.elementary.cap) c.matrix
  dsimp only at h ⊢
  rw [h]

@[no_expose, noinline] def elementaryAnalyticCheckFast {n f e k r : Nat}
    (c : DiskCovering.N27.Lower.Residual.EnergyPhysicalPhaseBatch.Certificate n f e k r)
    (target : ℚ) : Bool :=
  c.data.check &&
    DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.checkHarmonicFast c.harmonic &&
    c.elementary.check &&
    (let (pC, pL, pQ) := DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.elementaryPolyNative c.elementary
     let mass := DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.budgetBounds (n + 1) c.elementary.cap
     DiskCovering.N27.Lower.NativeKernel.homogeneousCheckCore (n + 1) pC pL pQ target mass.lo mass.hi
       (DiskCovering.N27.Lower.Classification.NativeKernelBridge.flatMat c.matrix)) &&
    DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.check (n + 1) c.elementary.cap c.normalizedCap &&
    decide c.Binding

theorem elementaryAnalyticCheckFast_eq {n f e k r : Nat}
    (c : DiskCovering.N27.Lower.Residual.EnergyPhysicalPhaseBatch.Certificate n f e k r)
    (target : ℚ) :
    elementaryAnalyticCheckFast c target = c.analyticCheck target := by
  unfold elementaryAnalyticCheckFast
    DiskCovering.N27.Lower.Residual.EnergyPhysicalPhaseBatch.Certificate.analyticCheck
    DiskCovering.N27.Lower.Residual.EnergyPhysicalPhaseBatch.Certificate.homogeneous
  rw [DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.checkHarmonicFast_eq]
  have h := DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.elementaryHomogeneousCheck_eq
    c.elementary target (DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.budgetBounds (n + 1) c.elementary.cap) c.matrix
  dsimp only at h ⊢
  rw [h]

@[no_expose, noinline] def elementaryCheckFast {n f e k r : Nat}
    (c : DiskCovering.N27.Lower.Residual.EnergyPhysicalPhaseBatch.Certificate n f e k r)
    (target : ℚ) : Bool :=
  c.data.check &&
    DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.checkHarmonicFast c.harmonic &&
    c.elementary.check &&
    (let (pC, pL, pQ) := DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.elementaryPolyNative c.elementary
     let mass := DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.budgetBounds (n + 1) c.elementary.cap
     DiskCovering.N27.Lower.NativeKernel.homogeneousCheckCore (n + 1) pC pL pQ target mass.lo mass.hi
       (DiskCovering.N27.Lower.Classification.NativeKernelBridge.flatMat c.matrix)) &&
    c.copositive.check &&
    DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.check (n + 1) c.elementary.cap c.normalizedCap &&
    decide c.Binding

theorem elementaryCheckFast_eq {n f e k r : Nat}
    (c : DiskCovering.N27.Lower.Residual.EnergyPhysicalPhaseBatch.Certificate n f e k r)
    (target : ℚ) :
    elementaryCheckFast c target = c.check target := by
  unfold elementaryCheckFast
    DiskCovering.N27.Lower.Residual.EnergyPhysicalPhaseBatch.Certificate.check
    DiskCovering.N27.Lower.Residual.EnergyPhysicalPhaseBatch.Certificate.homogeneous
  rw [DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.checkHarmonicFast_eq]
  have h := DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.elementaryHomogeneousCheck_eq
    c.elementary target (DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.budgetBounds (n + 1) c.elementary.cap) c.matrix
  dsimp only at h ⊢
  rw [h]

@[no_expose, noinline] def checkFast {n : Nat} : Packed n → Bool
  | .gram c _ => seventhCheckFast c (DiskCovering.N27.Root.upperRadiusQ^2)
  | .moment physical lp _ => seventhAnalyticCheckFast physical (DiskCovering.N27.Root.upperRadiusQ^2) && lp.check &&
      decide (lp.cap = physical.normalizedCap ∧ ∀ i j, lp.matrix i j = physical.matrix i j)
  | .routed c => seventhAnalyticCheckFast c.physical (DiskCovering.N27.Root.upperRadiusQ^2) &&
      c.moment.check && decide c.Bindings
  | .elementaryGram c _ => elementaryCheckFast c (DiskCovering.N27.Root.upperRadiusQ^2)
  | .elementaryMoment physical lp _ => elementaryAnalyticCheckFast physical (DiskCovering.N27.Root.upperRadiusQ^2) && lp.check &&
      decide (lp.cap = physical.normalizedCap ∧ ∀ i j, lp.matrix i j = physical.matrix i j)
  | .elementaryRouted c => elementaryAnalyticCheckFast c.physical (DiskCovering.N27.Root.upperRadiusQ^2) &&
      c.moment.check && decide c.Bindings

@[csimp] theorem check_eq_fast : @check = @checkFast := by
  funext n p
  cases p with
  | gram c _ => exact (seventhCheckFast_eq c _).symm
  | moment physical lp _ =>
      simp only [check, checkFast, seventhAnalyticCheckFast_eq]
  | routed c =>
      simp only [check, checkFast,
        DiskCovering.N27.Lower.Residual.SeventhRoutedMomentPhaseBatch.Certificate.check,
        seventhAnalyticCheckFast_eq]
  | elementaryGram c _ => exact (elementaryCheckFast_eq c _).symm
  | elementaryMoment physical lp _ =>
      simp only [check, checkFast, elementaryAnalyticCheckFast_eq]
  | elementaryRouted c =>
      simp only [check, checkFast,
        DiskCovering.N27.Lower.Residual.RoutedMomentPhaseBatch.Certificate.check,
        elementaryAnalyticCheckFast_eq]

end Packed

/-- Every original row, including all zero-price rows, has this fixed order. -/
def momentRows (b p : Nat) (squares : List (DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine b)) :
    Array (DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row b p) :=
  (((List.finRange b).flatMap (fun i : Fin b => [.coordinate i, .complement i]) ++
    (List.finRange b).flatMap (fun i : Fin b =>
      ((List.finRange b).filter (fun j : Fin b => decide (i.val ≤ j.val))).flatMap
        (fun j : Fin b => [.product i j, .leftCap i j, .rightCap i j, .bothCaps i j])) ++
    squares.map DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row.square ++
    (List.finRange p).flatMap (fun k : Fin p => [.path k] ++
      (List.finRange b).flatMap (fun i : Fin b => [.pathProduct k i, .pathComplement k i]))) :
    List (DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Row b p)).toArray

def affine (b : Nat) : Parser (DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine b) := do
  pure ⟨← rat, ← vector b rat⟩

def sparsePrice (rows : Nat) : Parser (Fin rows → Rat) := do
  let values ← list (pair (fin rows) rat)
  if (values.map (fun p => p.1.val)).Nodup then
    let table := values.foldl (fun a p => a.set! p.1.val p.2) (Array.replicate rows (0 : Rat))
    pure (fun i => table[i.val]?.getD 0)
  else reject

def pairWitness {n : Nat} (left right : Fin (n+1)) (weight : Rat) :
    Parser (DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Pair (n+1)) := do
  let reference ← rat
  let shift ← bound
  let cosine ← trigBound
  let sine ← trigBound
  let minorant ← rat
  pure ⟨⟨left,right,weight,reference,shift,cosine,sine⟩,minorant⟩

def readPairs {n : Nat} {source : Data} (net : Network n source) :
    Parser (Fin net.pairs → DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Pair (n+1)) := do
  let count ← nat
  if h : count = net.pairs then
    let entries ← (List.finRange net.pairs).mapM (fun i =>
      pairWitness (net.harmonic.pairs i).1 (net.harmonic.pairs i).2 (net.harmonic.coefficients i))
    let table := entries.toArray
    if ht : table.size = net.pairs then
      pure (fun i => table[i.val]'(by rw [ht]; exact i.isLt))
    else reject
  else reject

def fixedMatrix (b : Nat) : Parser (Fin b → Fin b → Rat) :=
  vector b (vector b (do pure (((← int) : Rat) / 1000000000000000000000000000000)))

def readBound (b p : Nat) (auxiliary : Data) :
    Parser (DiskCovering.N27.Lower.Residual.RoutedMomentPhaseBatch.Bound b auxiliary p) := do
  let index ← fin p
  let left ← fin b
  let right ← fin b
  let count ← nat
  let edges ← fin 4
  let route ← path auxiliary
  let mass ← rat
  pure ⟨index,⟨left,right,count,edges,route⟩,mass⟩

def readMoment (b p : Nat) (matrix : Fin b → Fin b → Rat) (cap : Rat) :
    Parser (Sigma (fun r => DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Certificate b p r)) := do
  let pathRows ← vector p (affine b)
  let squares ← list (affine b)
  let rows := momentRows b p squares
  let prices ← sparsePrice rows.size
  let equalities ← vector (b+1) rat
  pure ⟨rows.size,⟨matrix,cap,pathRows,fun i => rows[i.val]'i.isLt,prices,equalities⟩⟩

/-- The lower endpoints use the original homogenization, followed by the
same floor on the decimal grid of the original integer matrix. All entries
are materialized before the moment or Gram checker requests an entry. -/
@[noinline] def homogeneousMatrix {b : Nat} (p : DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial b) (cap : Rat) :
    DiskCovering.Exact.Certificate.FiniteTable.FiniteMatrix Rat b b :=
  let linear := Vector.ofFn p.linear
  let quadratic := DiskCovering.Exact.Certificate.FiniteTable.materialize p.quadratic
  let poly : DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial b := ⟨p.constant, linear.get, quadratic.get⟩
  let c : DiskCovering.N27.Lower.Residual.HomogeneousPhaseBatch.Certificate b :=
    ⟨poly, DiskCovering.N27.Root.upperRadiusQ^2, DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.budgetBounds b cap, fun _ _ => 0⟩
  DiskCovering.Exact.Certificate.FiniteTable.materialize (fun i j =>
    let q := (c.coefficientBounds i j).lo
    let m : Rat := 1000000000000000000000000000000
    ((⌊q*m⌋ : Int) : Rat) / m)

def networkNative (n : Nat) (source : Data) : Parser (Network n source) := do
  let free := source.geometry.N + source.geometry.faces.length
  let rods ← nat
  let physicalWidth := rodCount source
  let rawRod ← vector rods (boundedRod source physicalWidth)
  let edges ← vector rods (pair (fin (n+1+free)) (fin (n+1+free)))
  let pairs ← nat
  let pairVector ← vector pairs (pair (fin (n+1)) (fin (n+1)))
  let weights := fun i => (source.weightNat (rawRod i) : Rat) / (source.denominator : Rat)
  let harmonic := DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.proposeHarmonicNative
    edges weights pairVector
    (Energy.Harmonic.Exact.HarmonicReplay.faceFirstOrder source.geometry.N free)
  pure ⟨free,rods,pairs,rawRod,harmonic⟩

def recordUsing (deriveMatrix : Bool) (n : Nat) (source auxiliary : Data) : Parser (Packed n) := do
  if source.geometry.B ≠ n+1 ∨ auxiliary.geometry.B ≠ n+1 then reject else do
    let net ← networkNative n source
    let seventh ← bool
    let cap ← rat
    let normalizedCap ← rat
    let pairs ← readPairs net
    let lower ← vector (n+1) rat
    let upper ← vector (n+1) rat
    let elementary : DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Certificate (n+1) net.pairs := ⟨cap,pairs,lower,upper⟩
    let ordinary : DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Certificate (n+1) net.pairs :=
      ⟨cap,fun i => (pairs i).base,lower,upper⟩
    let matrix ← if deriveMatrix then
      let mass := DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.budgetBounds (n+1) cap
      let table := if seventh then
        DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.seventhHomogeneousMatrix elementary
          (DiskCovering.N27.Root.upperRadiusQ^2) mass
      else
        DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.elementaryHomogeneousMatrix ordinary
          (DiskCovering.N27.Root.upperRadiusQ^2) mass
      pure table.get
      else fixedMatrix (n+1)
    match ← nat with
    | 0 =>
        let epsilon ← rat
        let strategy ← fin 2
        let labels ← vector (n+1) nat
        let positive := fun i j : Fin (n+1) =>
          if strategy.val = 0 then
            if labels i = labels j then matrix i j - (if i = j then epsilon else 0) else 0
          else if i = j then matrix i j - epsilon else min (matrix i j) 0
        let gram := DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.proposeGramIdNative positive
        if seventh then
          let physical : DiskCovering.N27.Lower.Residual.SeventhEnergyPhysicalPhaseBatch.Certificate n net.free net.rods net.pairs (n+1) := {
            data := source, harmonic := net.harmonic, rawRod := net.rawRod,
            vertex := fun i => DiskCovering.N27.Lower.Residual.CompactPath.vertex source i.val,
            elementary := elementary, normalizedCap := normalizedCap,
            matrix := matrix, positive := positive, gram := gram, epsilon := epsilon }
          pure (.gram physical auxiliary)
        else
          let physical : DiskCovering.N27.Lower.Residual.EnergyPhysicalPhaseBatch.Certificate n net.free net.rods net.pairs (n+1) := {
            data := source, harmonic := net.harmonic, rawRod := net.rawRod,
            vertex := fun i => DiskCovering.N27.Lower.Residual.CompactPath.vertex source i.val,
            elementary := ordinary, normalizedCap := normalizedCap,
            matrix := matrix, positive := positive, gram := gram, epsilon := epsilon }
          pure (.elementaryGram physical auxiliary)
    | 1 =>
        let ⟨_,moment⟩ ← readMoment (n+1) 0 matrix normalizedCap
        if seventh then
          let physical : DiskCovering.N27.Lower.Residual.SeventhEnergyPhysicalPhaseBatch.Certificate n net.free net.rods net.pairs 0 := {
            data := source, harmonic := net.harmonic, rawRod := net.rawRod,
            vertex := fun i => DiskCovering.N27.Lower.Residual.CompactPath.vertex source i.val,
            elementary := elementary, normalizedCap := normalizedCap,
            matrix := matrix, positive := fun _ _ => 0,
            gram := ⟨Fin.elim0,Fin.elim0⟩, epsilon := 0 }
          pure (.moment physical moment auxiliary)
        else
          let physical : DiskCovering.N27.Lower.Residual.EnergyPhysicalPhaseBatch.Certificate n net.free net.rods net.pairs 0 := {
            data := source, harmonic := net.harmonic, rawRod := net.rawRod,
            vertex := fun i => DiskCovering.N27.Lower.Residual.CompactPath.vertex source i.val,
            elementary := ordinary, normalizedCap := normalizedCap,
            matrix := matrix, positive := fun _ _ => 0,
            gram := ⟨Fin.elim0,Fin.elim0⟩, epsilon := 0 }
          pure (.elementaryMoment physical moment auxiliary)
    | 2 =>
        let paths ← nat
        let ⟨_,moment⟩ ← readMoment (n+1) paths matrix normalizedCap
        let active ← nat
        let bounds ← vector active (readBound (n+1) paths auxiliary)
        if seventh then
          let physical : DiskCovering.N27.Lower.Residual.SeventhEnergyPhysicalPhaseBatch.Certificate n net.free net.rods net.pairs 0 := {
            data := source, harmonic := net.harmonic, rawRod := net.rawRod,
            vertex := fun i => DiskCovering.N27.Lower.Residual.CompactPath.vertex source i.val,
            elementary := elementary, normalizedCap := normalizedCap,
            matrix := matrix, positive := fun _ _ => 0,
            gram := ⟨Fin.elim0,Fin.elim0⟩, epsilon := 0 }
          pure (.routed ⟨physical,moment,auxiliary,bounds⟩)
        else
          let physical : DiskCovering.N27.Lower.Residual.EnergyPhysicalPhaseBatch.Certificate n net.free net.rods net.pairs 0 := {
            data := source, harmonic := net.harmonic, rawRod := net.rawRod,
            vertex := fun i => DiskCovering.N27.Lower.Residual.CompactPath.vertex source i.val,
            elementary := ordinary, normalizedCap := normalizedCap,
            matrix := matrix, positive := fun _ _ => 0,
            gram := ⟨Fin.elim0,Fin.elim0⟩, epsilon := 0 }
          pure (.elementaryRouted ⟨physical,moment,auxiliary,bounds⟩)
    | _ => reject

def record (n : Nat) (source auxiliary : Data) : Parser (Packed n) :=
  recordUsing false n source auxiliary

end DiskCovering.N27.Lower.Residual.Posterior.PhaseClosure.CompactSourcesKernel
end

section
namespace DiskCovering.N27.Lower.Residual.Posterior.StructuralTransport

open DiskCovering.N27.Lower.Residual.SourcePathDomain DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport

abbrev Arm := Hub × Nat

/-- Source order and the original full/positive weights determine this array once. -/
def active (d : Data) : List Arm :=
  (d.geometry.rods.zipIdx.filter fun p =>
    decide (d.positiveScope = false ∨ 0 < d.weights.getD p.2 0)).map Prod.fst

theorem required_mem (d : Data) (e : d.Rod) (he : d.Required e) :
    d.geometry.rods.get e ∈ active d := by
  have hm : (d.geometry.rods.get e, e.val) ∈ d.geometry.rods.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by
      rw [List.get_eq_getElem, List.getElem?_eq_getElem e.isLt])
  apply List.mem_map.mpr
  exact ⟨(d.geometry.rods.get e, e.val), List.mem_filter.mpr ⟨hm, decide_eq_true he⟩, rfl⟩

variable {n m : Nat} {d : Data} {g : Target (n+1) m}
  {frame : Energy.Graph.Exact.CyclicAngleTransport.Data (n+1)}

def armCheck (t : Certificate d g frame) : Arm → Bool
  | (.face f, v) => decide ((t.face f).Valid g ∧ (t.face f).Contains (t.center v))
  | (.anchor a, v) => if h : a < n+1 then
      decide (t.center v = g.owner (frame.anchor ⟨a,h⟩) ∨
        t.center v = g.owner (SourcePathDomain.Cyclic.next (frame.anchor ⟨a,h⟩)))
    else false

@[noinline] def gate (t : Certificate d g frame) (arms : List Arm) : Bool :=
  decide (d.geometry.B = n+1) && arms.all (armCheck t)

theorem checked (t : Certificate d g frame) {arms : List Arm}
    (rows : arms = active d) (h : gate t arms = true) : t.check = true := by
  have both := Bool.and_eq_true_iff.mp h
  apply decide_eq_true
  refine ⟨of_decide_eq_true both.1, ?_⟩
  intro e he
  have hm := required_mem d e he
  rw [← rows] at hm
  have ht := List.all_eq_true.mp both.2 _ hm
  rcases hp : d.geometry.rods.get e with ⟨hub,v⟩
  rw [hp] at ht
  cases hub with
  | face f => simpa only [DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport.Certificate.ArmValid, hp] using of_decide_eq_true ht
  | anchor a =>
      simp only [DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport.Certificate.ArmValid, hp]
      by_cases ha : a < n+1
      · exact ⟨⟨a,ha⟩, rfl, of_decide_eq_true (by simpa only [armCheck, dite_eq_left ha] using ht)⟩
      · simp [armCheck, ha] at ht

end DiskCovering.N27.Lower.Residual.Posterior.StructuralTransport
end

section
namespace DiskCovering.N27.Lower.Residual.Posterior
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec DiskCovering.N27.Lower.Residual.PhaseClosure.CompactOrdinaryKernel


abbrev Entry (n : Nat) := Nat × Data × List (TypedPacked n)

namespace Format

def lengthDelimited {α : Type} (read : Parser α) : Parser α := do
  let length ← nat
  let state ← get
  if state.position + length ≤ state.words.size then
    let some item := parseWords read (state.words.extract state.position (state.position + length))
      | reject
    set { state with position := state.position + length }
    return item
  else reject

def entry (n : Nat) : Parser (Entry n) := do
  let key ← nat
  let pieces ← nat
  let reference ← data
  if reference.geometry.B ≠ n+1 then reject else
    match pieces with
    | 1 =>
      let item ← lengthDelimited (typedRecordWithPhysical n reference reference)
      return (key, reference, [item])
    | 4 =>
      if n ≠ 15 ∨ key ≠ 2245 then reject else
        let items ← fixedList pieces (do
          let physical ← data
          lengthDelimited (typedRecordWithPhysical n reference physical))
        return (key, reference, items)
    | _ => reject

def block (n : Nat) : Parser (List (Entry n)) := do
  let version ← nat
  let owner ← nat
  let count ← nat
  if version = 1 ∧ owner = n+1 ∧ 5 ≤ count ∧ count ≤ 30 then
    fixedList count (entry n)
  else reject
end Format

def readBlock (n : Nat) (code : String) : Option (List (Entry n)) := do
  parseWords (Format.block n) (← dictionaryWords code)

end DiskCovering.N27.Lower.Residual.Posterior
end

section
namespace DiskCovering.N27.Lower.Residual.Posterior.PhaseClosure.CompactSourcesKernel
open DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec DiskCovering.N27.Lower.Residual.PhaseClosure.CompactOrdinaryKernel
open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval

namespace Packed
noncomputable section

theorem excluded {n : Nat} (hn : 0 < n) (c : Packed n) (h : c.check = true) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.PairedSourceFamily.Excluded n c.source c.auxiliary := by
  cases c with
  | gram physical auxiliary => exact DiskCovering.N27.Lower.Residual.PhaseClosure.SeventhSourceFamily.copositive hn physical h auxiliary
  | routed certificate => exact DiskCovering.N27.Lower.Residual.PhaseClosure.SeventhSourceFamily.routed_moment hn certificate h
  | elementaryGram physical auxiliary =>
      exact DiskCovering.N27.Lower.Residual.PhaseClosure.PairedSourceFamily.of_single auxiliary (DiskCovering.N27.Lower.Residual.PhaseClosure.FramedSourceFamily.elementary hn physical h)
  | elementaryRouted certificate => exact DiskCovering.N27.Lower.Residual.PhaseClosure.PairedSourceFamily.routed_moment hn certificate h
  | moment physical lp auxiliary =>
      have hv : physical.analyticCheck (DiskCovering.N27.Root.upperRadiusQ^2) = true ∧ lp.check = true ∧
          (lp.cap = physical.normalizedCap ∧ ∀ i j, lp.matrix i j = physical.matrix i j) := by
        simpa only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h
      intro R C hcount frame hframe source paths same
      exact DiskCovering.N27.Lower.Residual.PhaseClosure.SeventhSourceFamily.moment hn physical hv.1 lp hv.2.1 hv.2.2.1 hv.2.2.2 auxiliary
        C hcount frame hframe source paths same
  | elementaryMoment physical lp auxiliary =>
      have hv : physical.analyticCheck (DiskCovering.N27.Root.upperRadiusQ^2) = true ∧ lp.check = true ∧
          (lp.cap = physical.normalizedCap ∧ ∀ i j, lp.matrix i j = physical.matrix i j) := by
        simpa only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h
      apply DiskCovering.N27.Lower.Residual.PhaseClosure.PairedSourceFamily.of_single auxiliary
      intro R C hcount frame hframe I
      apply EnergyPhysicalPhaseBatch.Certificate.analytic_framed_excluded
        hn physical hv.1 ?_ C hcount frame hframe I
      intro y hy hmass
      have hd : lp.Domain y := by
        refine ⟨?_,hmass,fun i => Fin.elim0 i⟩
        simpa only [hv.2.2.1] using hy
      have positive := lp.check_sound hv.2.1 y hd
      simp_rw [hv.2.2.2] at positive
      exact positive

end
end Packed
end DiskCovering.N27.Lower.Residual.Posterior.PhaseClosure.CompactSourcesKernel
end

section
namespace DiskCovering.N27.Lower.Residual.Posterior
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Residual.PhaseClosure.CompactOrdinaryKernel

def checkedPiece {n : Nat} (p : TypedPacked n) (target : ℚ) : Bool :=
  if n=15 ∨ n=16 then DiskCovering.N27.Lower.Residual.PhaseBatchReplay.check p.packed target else p.packed.check target

def entryCheck {n : Nat} (r : Entry n) : Bool :=
  let bound := match DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSources.ordinaryData (n+1) r.1 with
    | none => true
    | some d => decide (r.2.1 = d)
  bound && match r.2.2 with
    | [p] => decide (p.source = r.2.1 ∧ p.cutRows = 0) && checkedPiece p (DiskCovering.N27.Root.upperRadiusQ^2)
    | [a,b,c,d] => decide (n = 15 ∧ r.1 = 2245) &&
        [a,b,c,d].all (fun p => decide (p.source = r.2.1) && checkedPiece p (DiskCovering.N27.Root.upperRadiusQ^2))
    | _ => false

def ordinaryKeys {n : Nat} (rows : List (Entry n)) : List Nat :=
  (rows.filter (fun r => r.2.2.length == 1)).map Prod.fst

def accepts (n : Nat) (code : String) (keys : List Nat) : Bool :=
  match readBlock n code with
  | none => false
  | some rows => decide (ordinaryKeys rows = keys) && rows.all entryCheck

end DiskCovering.N27.Lower.Residual.Posterior
end

section
namespace DiskCovering.N27.Lower.Residual.Posterior
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Residual.PhaseClosure.CompactOrdinaryKernel

theorem checkedPiece_eq {n : Nat} (p : TypedPacked n) (target : ℚ) :
    checkedPiece p target = p.packed.check target := by
  by_cases h : n=15 ∨ n=16
  · rw [checkedPiece, ite_eq_left h]
    apply DiskCovering.N27.Lower.Residual.PhaseBatchReplay.check_eq
    rcases h with rfl | rfl
    · exact SourcePathDomain.Cyclic.check_sixteen
    · exact DiskCovering.N27.Lower.Residual.PhaseBatch.check_seventeen
  · simp only [checkedPiece, ite_eq_right h]

def KeyExcluded (n key : Nat) : Prop :=
  ∀ d : Data, DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSources.ordinaryData (n+1) key = some d →
    DiskCovering.N27.Lower.Residual.PhaseClosure.FramedSourceFamily.Excluded n d

theorem ordinary_excluded {n : Nat} (key : Nat) (ref : Data) (p : TypedPacked n)
    (h : entryCheck (key, ref, [p]) = true) : DiskCovering.N27.Lower.Residual.PhaseClosure.FramedSourceFamily.Excluded n ref := by
  have hp := (Bool.and_eq_true_iff.mp h).2
  change (decide (p.source = ref ∧ p.cutRows = 0) && checkedPiece p (DiskCovering.N27.Root.upperRadiusQ^2)) = true at hp
  rw [checkedPiece_eq] at hp
  obtain ⟨he, hn⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1
  have hx : DiskCovering.N27.Lower.Residual.PhaseClosure.FramedSourceFamily.Excluded n p.source :=
    DiskCovering.N27.Lower.Residual.PhaseClosure.FramedSourceFamily.ordinary p.packed (Bool.and_eq_true_iff.mp hp).2 hn
  rw [← he]
  intro R C hcount frame hframe I
  exact hx C hcount frame hframe I

theorem key_of_checked {n : Nat} {rows : List (Entry n)}
    (hc : rows.all entryCheck = true) {key : Nat} (hk : key ∈ ordinaryKeys rows) :
    KeyExcluded n key := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hk
  obtain ⟨hr, hs⟩ := List.mem_filter.mp hr
  rcases r with ⟨k, ref, parts⟩
  change (parts.length == 1) = true at hs
  have hh := List.all_eq_true.mp hc _ hr
  intro d hd
  cases parts with
  | nil => simp at hs
  | cons p ps =>
    cases ps with
    | cons q qs => simp at hs
    | nil =>
      have hbind := (Bool.and_eq_true_iff.mp hh).1
      change (match DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSources.ordinaryData (n+1) k with
        | none => true | some found => decide (ref = found)) = true at hbind
      change DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSources.ordinaryData (n+1) k = some d at hd
      rw [hd] at hbind
      have he : ref = d := of_decide_eq_true hbind
      rw [← he]
      intro R C hcount frame hframe I
      exact ordinary_excluded k ref p hh C hcount frame hframe I

abbrev KeyBlock (n : Nat) := { keys : List Nat // ∀ k ∈ keys, KeyExcluded n k }

def checkedKeys (n : Nat) (code : String) (keys : List Nat)
    (h : accepts n code keys = true) : KeyBlock n := by
  refine ⟨keys, ?_⟩
  intro k hk
  cases hp : readBlock n code with
  | none => simp [accepts, hp] at h
  | some rows =>
    rw [accepts, hp] at h
    obtain ⟨he, hc⟩ := Bool.and_eq_true_iff.mp h
    have eqKeys : ordinaryKeys rows = keys := of_decide_eq_true he
    exact key_of_checked hc (eqKeys.symm ▸ hk)

def joinKeys {n : Nat} (xs : List (KeyBlock n)) : KeyBlock n :=
  ⟨xs.flatMap Subtype.val, by
    intro k hk
    obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hk
    exact b.property k hb⟩

end DiskCovering.N27.Lower.Residual.Posterior
end

section
/-! CompactStream decoder and TrigReconstruct verifier for `Posterior`
ordinary certificates (`B16` and `B17`).

Eliminates redundant stored rational `trigBound` (`10^18` cos/sin intervals),
fixed `10^12` leaf point denominators, redundant fixed-length array prefixes,
and `Data` records already present in `CompactSources.ordinaryData`. -/
namespace DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval
open DiskCovering.Exact.Certificate.CompactStream

open DiskCovering.N27.Lower.Residual.PhaseLeaf
open DiskCovering.N27.Lower.Residual.SourcePathDomain

open DiskCovering.N27.Lower.Residual.PhaseClosure.CompactOrdinaryKernel

def readBool : Reader Bool := fun c => do
  let (x, c') ← readNat c
  match x with
  | 0 => some (false, c')
  | 1 => some (true, c')
  | _ => none

def readFin (n : Nat) : Reader (Fin n) := fun c => do
  let (a, c') ← readNat c
  if h : a < n then some (⟨a, h⟩, c') else none

def readRat : Reader Rat := fun c => do
  let (a, c1) ← readInt c
  let (b, c2) ← readNat c1
  if 0 < b then some ((a : Rat) / (b : Rat), c2) else none

def readRat12 : Reader Rat := fun c => do
  let (a, c1) ← readInt c
  some ((a : Rat) / 1000000000000, c1)

def readPair {α β : Type} (pa : Reader α) (pb : Reader β) : Reader (α × β) := fun c => do
  let (a, c1) ← pa c
  let (b, c2) ← pb c1
  some ((a, b), c2)

def readBound : Reader DiskCovering.Exact.Interval.Bounds := fun c => do
  let (lo, c1) ← readRat c
  let (hi, c2) ← readRat c1
  some (⟨lo, hi⟩, c2)

def readVector {α : Type} (n : Nat) (p : Reader α) : Reader (Fin n → α) := fun c =>
  let rec go (rem : Nat) (acc : Array α) (cur : Cursor) : Option (Array α × Cursor) :=
    match rem with
    | 0 => some (acc, cur)
    | k + 1 => do
      let (a, cur') ← p cur
      go k (acc.push a) cur'
  do
    let (arr, c') ← go n (Array.emptyWithCapacity n) c
    if h : arr.size = n then
      some (fun i => arr[i.val]'(by rw [h]; exact i.isLt), c')
    else none

def readPriceCode (n m : Nat) : Reader (DiskCovering.N27.Lower.Exact.AffineReplay.PriceCode n m) := fun c => do
  let (tag, c1) ← readNat c
  match tag with
  | 0 =>
      let (rows, c2) ← readList (readPair (readFin m) readRat) c1
      some (.explicit (fun i => (rows.filter (fun p => p.1 == i)).foldl
        (fun total p => total + p.2) 0), c2)
  | 1 =>
      let (k, c2) ← readNat c1
      let (rows, c3) ← readVector k (readFin m) c2
      let (cols, c4) ← readVector k (readFin n) c3
      some (.minor k rows cols, c4)
  | _ => none

def readData : Reader Data := fun c => do
  let (b, c1) ← readNat c
  let (n, c2) ← readNat c1
  let (faces, c3) ← readList (readList readNat) c2
  let (weights, c4) ← readList readNat c3
  let (denominator, c5) ← readNat c4
  let (positive, c6) ← readBool c5
  some (⟨⟨b, n, faces⟩, weights, denominator, positive⟩, c6)

def readBoundedRod (d : Data) (width : RodCount d) : Reader d.Rod := fun c => do
  let (i, c') ← readFin width.val c
  some (Fin.cast width.property i, c')

def readRecipeWithCount (d : Data) (width : RodCount d) :
    Reader (DiskCovering.N27.Lower.Residual.ActualAugmentation.Recipe d) := fun c => do
  let (tag, c1) ← readNat c
  match tag with
  | 0 =>
      let (i, c2) ← readNat c1
      some (.original (.face i), c2)
  | 1 =>
      let (i, c2) ← readNat c1
      some (.original (.anchor i), c2)
  | 2 =>
      let (a, c2) ← readNat c1
      let (b, c3) ← readNat c2
      let (cc, c4) ← readNat c3
      let (ab₁, c5) ← readBoundedRod d width c4
      let (ab₂, c6) ← readBoundedRod d width c5
      let (bc₁, c7) ← readBoundedRod d width c6
      let (bc₂, c8) ← readBoundedRod d width c7
      let (ca₁, c9) ← readBoundedRod d width c8
      let (ca₂, c10) ← readBoundedRod d width c9
      some (.clique ⟨a, b, cc, ⟨ab₁, ab₂⟩, ⟨bc₁, bc₂⟩, ⟨ca₁, ca₂⟩⟩, c10)
  | _ => none

def readPathWithCount (d : Data) (width : RodCount d) : Reader (DiskCovering.N27.Lower.Residual.PathDomain.Path d) := fun c => do
  let (steps, c1) ← readNat c
  let (nodes, c2) ← readVector (steps + 1) readNat c1
  let (arms, c3) ← readVector steps (readBoundedRod d width) c2
  let (reverse, c4) ← readVector steps readBool c3
  some (⟨steps, fun i => DiskCovering.N27.Lower.Residual.CompactPath.vertex d (nodes i), arms, reverse⟩, c4)

def readRuleWithCount (d : Data) (width : RodCount d) (b : Nat) : Reader (Rule d b) := fun c => do
  let (tag, c1) ← readNat c
  match tag with
  | 0 =>
      let (i, c2) ← readFin b c1
      some (.adjacent i, c2)
  | 1 =>
      let (i, c2) ← readFin b c1
      some (.order i, c2)
  | 2 =>
      let (a, c2) ← readFin b c1
      let (z, c3) ← readFin b c2
      let (cap, c4) ← readFin 8 c3
      let (p, c5) ← readPathWithCount d width c4
      some (.pair ⟨a, z, cap, p⟩, c5)
  | 3 =>
      let (count, c2) ← readNat c1
      let (indices, c3) ← readVector count (readFin b) c2
      let (next, c4) ← readVector count (readFin count) c3
      let (selected, c5) ← readFin count c4
      let (cap, c6) ← readFin 4 c5
      let (node, c7) ← readNat c6
      let (paths, c8) ← readVector count (readPathWithCount d width) c7
      some (.ball ⟨count, indices, next, selected, cap, DiskCovering.N27.Lower.Residual.CompactPath.vertex d node, paths⟩, c8)
  | _ => none

def readDifference (b : Nat) : Reader (DiskCovering.N27.Lower.Exact.PhaseDifference.Difference b) := fun c => do
  let (l, c1) ← readFin b c
  let (r, c2) ← readFin b c1
  let (u, c3) ← readRat c2
  some (⟨l, r, u⟩, c3)

def readClosurePrice (n m : Nat) : Reader (DiskCovering.Exact.Interval.AffineBound.Certificate n m) := fun c => do
  let (rows, c1) ← readList (readFin m) c
  some (⟨fun i => ((rows.filter (fun j => j == i)).length : Rat), fun _ => 0⟩, c1)

def readTree {n e q rank m : Nat}
    (model : DiskCovering.N27.Lower.Residual.PhaseLeaf.CosineData n e)
    (correction : DiskCovering.N27.Lower.Residual.PhaseLeaf.Correction n q)
    (gram : Energy.Graph.GramDomination.Certificate n rank)
    (base : DiskCovering.Exact.Interval.AffineBound.System n m)
    (pt12 : Bool) :
    Nat → DiskCovering.N27.Lower.Residual.ProjectionCover.Box q → Reader
      (DiskCovering.N27.Lower.Residual.ProjectionCover.Tree q (DiskCovering.N27.Lower.Residual.SourceChecker.Evidence n e q rank m))
  | 0, _, _ => none
  | fuel + 1, box, c => do
    let (tag, c1) ← readNat c
    match tag with
    | 0 =>
        let (code, c2) ← readPriceCode n (m + q * 2) c1
        some (.leaf (.empty (DiskCovering.N27.Lower.Exact.AffineReplay.proposeCached
          (DiskCovering.N27.Lower.Residual.SourceChecker.extend base correction.vector box)
          (fun _ => DiskCovering.Exact.Interval.pointBounds 0) code)), c2)
    | 1 =>
        let (point, c2) ← readVector n (if pt12 then readRat12 else readRat) c1
        let (code, c3) ← readPriceCode n (m + q * 2) c2
        let d0 : DiskCovering.N27.Lower.Residual.PhaseLeaf.CosineData n e := { model with point := point }
        let phases := Array.ofFn (fun j : Fin e => d0.phaseAt j)
        let cosArr := phases.map DiskCovering.N27.Lower.Residual.TrigReconstruct.cosTurnBound18
        let sinArr := phases.map DiskCovering.N27.Lower.Residual.TrigReconstruct.sinTurnBound18
        let cosine : Fin e → DiskCovering.Exact.Interval.Bounds := fun j =>
          if h : j.val < cosArr.size then cosArr[j.val] else ⟨0, 0⟩
        let sine : Fin e → DiskCovering.Exact.Interval.Bounds := fun j =>
          if h : j.val < sinArr.size then sinArr[j.val] else ⟨0, 0⟩
        let cosineData : DiskCovering.N27.Lower.Residual.PhaseLeaf.CosineData n e :=
          { d0 with cosine := cosine, sine := sine }
        let correctionData : DiskCovering.N27.Lower.Residual.PhaseLeaf.Correction n q :=
          { correction with lo := fun j => (box j).lo, hi := fun j => (box j).hi }
        let system := DiskCovering.N27.Lower.Residual.SourceChecker.extend base correction.vector box
        let leaf : DiskCovering.N27.Lower.Residual.PhaseLeaf.Leaf n e q rank (m + q * 2) := {
          cosine := cosineData
          correction := correctionData
          gram := gram
          system := system
          lowerProjection := fun j => ⟨fun k => if k.val = m + 2 * j.val then 1 else 0, fun _ => 0⟩
          upperProjection := fun j => ⟨fun k => if k.val = m + 2 * j.val + 1 then 1 else 0, fun _ => 0⟩
          tangentDual := DiskCovering.N27.Lower.Exact.AffineReplay.proposeCached system
            (cosineData.correctedGradientBounds correctionData) code }
        some (.leaf (.tangent leaf), c3)
    | 2 =>
        let (coordinate, c2) ← readFin q c1
        let (cut, c3) ← readRat c2
        let (left, c4) ← readTree model correction gram base pt12 fuel
          (DiskCovering.N27.Lower.Residual.ProjectionCover.leftBox box coordinate cut) c3
        let (right, c5) ← readTree model correction gram base pt12 fuel
          (DiskCovering.N27.Lower.Residual.ProjectionCover.rightBox box coordinate cut) c4
        some (.split coordinate cut left right, c5)
    | _ => none

def readNetwork (n : Nat) (source : Data) : Reader (Network n source) := fun c => do
  let free := source.geometry.N + source.geometry.faces.length
  let (rods, c1) ← readNat c
  let physicalWidth := rodCount source
  let (rawRod, c2) ← readVector rods (readBoundedRod source physicalWidth) c1
  let (edges, c3) ← readVector rods (readPair (readFin (n + 1 + free)) (readFin (n + 1 + free))) c2
  let (pairs, c4) ← readNat c3
  let (pairVector, c5) ← readVector pairs (readPair (readFin (n + 1)) (readFin (n + 1))) c4
  let weights := fun i => (source.weightNat (rawRod i) : Rat) / (source.denominator : Rat)
  let harmonic := DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.proposeHarmonicNative
    edges weights pairVector
    (Energy.Harmonic.Exact.HarmonicReplay.faceFirstOrder source.geometry.N free)
  some (⟨free, rods, pairs, rawRod, harmonic⟩, c5)

def readTypedRecord (n : Nat) (source : Data) (pt12 : Bool) : Reader (TypedPacked n) := fun c => do
  if source.geometry.B ≠ n + 1 then none else do
    let (net, c1) ← readNetwork n source c
    let free := net.free
    let rods := net.rods
    let pairs := net.pairs
    let rawRod := net.rawRod
    let harmonic := net.harmonic
    let pairVector := harmonic.pairs
    let (projections, c2) ← readNat c1
    let (rank, c3) ← readNat c2
    let (lo, c4) ← readVector pairs readRat c3
    let (hi, c5) ← readVector pairs readRat c4
    let (curvature, c6) ← readVector pairs readRat c5
    let (v, c7) ← readVector projections (readVector n readRat) c6
    let (beta, c8) ← readVector projections readRat c7
    let (rootBox, c9) ← readVector projections readBound c8
    let (keep, c10) ← readVector rank (readFin n) c9
    let (lift, c11) ← readVector rank (readVector n readRat) c10
    let (augmentation, c12) ← readData c11
    let originalWidth := rodCount source
    let augmentedWidth := rodCount augmentation
    let (recipes, c13) ← readList (readRecipeWithCount source originalWidth) c12
    let (oldIndices, c14) ← readVector augmentedWidth.val (readBoundedRod source originalWidth) c13
    let oldRod : augmentation.Rod → source.Rod :=
      fun i => oldIndices (Fin.cast augmentedWidth.property.symm i)
    let (pathRows, c15) ← readNat c14
    let (rules, c16) ← readVector pathRows (readRuleWithCount augmentation augmentedWidth (n + 1)) c15
    let (cutRows, c17) ← readNat c16
    let (cuts, c18) ← readVector cutRows (readDifference (n + 1)) c17
    let row : Fin (pathRows + cutRows) → DiskCovering.N27.Lower.Exact.PhaseDifference.Difference (n + 1) :=
      Fin.addCases (fun i => (rules i).row) cuts
    let (boxes, c19) ← readVector n readBound c18
    let system : DiskCovering.Exact.Interval.AffineBound.System n (pathRows + cutRows) := {
      A := fun i j => -DiskCovering.N27.Lower.Residual.SourcePhysical.frequency ((row i).left, (row i).right) j
      rhs := fun i => -(row i).upper
      box := boxes }
    let model0 : DiskCovering.N27.Lower.Residual.PhaseLeaf.CosineData n pairs := {
      frequency := fun i => DiskCovering.N27.Lower.Residual.SourcePhysical.frequency (pairVector i)
      weight := harmonic.coefficients
      lo := lo
      hi := hi
      curvature := curvature
      point := fun _ => 0
      cosine := fun _ => ⟨0, 0⟩
      sine := fun _ => ⟨0, 0⟩
      hessianWeight := fun _ => 0 }
    let model : DiskCovering.N27.Lower.Residual.PhaseLeaf.CosineData n pairs :=
      { model0 with hessianWeight := fun j => (model0.hessianBound j).lo }
    let correction : DiskCovering.N27.Lower.Residual.PhaseLeaf.Correction n projections := {
      vector := v, beta := beta,
      lo := fun j => (rootBox j).lo, hi := fun j => (rootBox j).hi }
    let gram := DiskCovering.N27.Lower.Exact.GramReplay.proposeCached (model.correctedMatrix correction) keep lift
    let (phaseLower, c20) ← readVector pairs (readClosurePrice n (pathRows + cutRows)) c19
    let (phaseUpper, c21) ← readVector pairs (readClosurePrice n (pathRows + cutRows)) c20
    let (projectionLowerCode, c22) ← readVector projections (readPriceCode n (pathRows + cutRows)) c21
    let (projectionUpperCode, c23) ← readVector projections (readPriceCode n (pathRows + cutRows)) c22
    let (fuel, c24) ← readNat c23
    let (tree, c25) ← readTree model correction gram system pt12 fuel rootBox c24
    let phase : DiskCovering.N27.Lower.Residual.SourceChecker.Source n pairs projections rank (pathRows + cutRows) := {
      model := model, vector := v, rootBox := rootBox, system := system,
      projectionLower := fun j => DiskCovering.N27.Lower.Exact.AffineReplay.proposeCached system
        (fun i => DiskCovering.Exact.Interval.pointBounds (v j i)) (projectionLowerCode j)
      projectionUpper := fun j => DiskCovering.N27.Lower.Exact.AffineReplay.proposeCached system
        (fun i => DiskCovering.Exact.Interval.pointBounds (-v j i)) (projectionUpperCode j)
      phaseLower := phaseLower, phaseUpper := phaseUpper, tree := tree }
    let physical : DiskCovering.N27.Lower.Residual.SourcePhysical.Certificate n free rods pairs projections rank (pathRows + cutRows) := {
      data := source, harmonic := harmonic, rawRod := rawRod,
      vertex := fun i => DiskCovering.N27.Lower.Residual.CompactPath.vertex source i.val, phase := phase }
    some ({
      free := free, rods := rods, pairs := pairs,
      projections := projections, rank := rank, pathRows := pathRows, cutRows := cutRows,
      source := source, physical := physical, augmentation := augmentation,
      transport := ⟨fun i => recipes.getD i (.original (.face 0)), oldRod⟩,
      rules := rules, cuts := cuts, scale := 1000000000000 }, c25)

def lookupRef (n : Nat) (extras : Array (Nat × Data)) (key : Nat) : Option Data :=
  match extras.find? (fun p => p.1 == key) with
  | some p => some p.2
  | none => DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSources.ordinaryData (n + 1) key

abbrev EntryRow (n : Nat) := Nat × Data × TypedPacked n

def readEntry (n : Nat) (extras : Array (Nat × Data)) (pt12 : Bool) : Reader (EntryRow n) := fun c => do
  let (key, c1) ← readNat c
  let some source := lookupRef n extras key | none
  let (p, c2) ← readTypedRecord n source pt12 c1
  some ((key, source, p), c2)

def readBlock (n : Nat) (extras : Array (Nat × Data)) (payload : Payload) :
    Option (List (EntryRow n)) :=
  parse payload fun c => do
    let (version, c1) ← readNat c
    let (owner, c2) ← readNat c1
    let (flags, c3) ← readNat c2
    let (count, c4) ← readNat c3
    let pt12 := (flags &&& 1) != 0
    if version = 1 ∧ owner = n + 1 ∧ 1 ≤ count then
      readMany (readEntry n extras pt12) count c4
    else none

def entryCheck {n : Nat} (extras : Array (Nat × Data)) (r : EntryRow n) : Bool :=
  decide (lookupRef n extras r.1 = some r.2.1 ∧ r.2.2.source = r.2.1 ∧ r.2.2.cutRows = 0) &&
    DiskCovering.N27.Lower.Residual.Posterior.checkedPiece r.2.2 (DiskCovering.N27.Root.upperRadiusQ ^ 2)

def readArray {α : Type} (n : Nat) (p : Reader α) : Reader (Array α) := fun c =>
  let rec go (rem : Nat) (acc : Array α) (cur : Cursor) : Option (Array α × Cursor) :=
    match rem with
    | 0 => some (acc, cur)
    | k + 1 => do
      let (a, cur') ← p cur
      go k (acc.push a) cur'
  go n (Array.emptyWithCapacity n) c

def readNativePriceCode (n m : Nat) : Reader DiskCovering.N27.Lower.NativeKernel.NativePriceCode := fun c => do
  let (tag, c1) ← readNat c
  match tag with
  | 0 =>
      let (rows, c2) ← readList (readPair (readFin m) readRat) c1
      some (.explicit (rows.map fun p => (p.1.val, p.2)).toArray, c2)
  | 1 =>
      let (k, c2) ← readNat c1
      let (rows, c3) ← readArray k (readFin m) c2
      let (cols, c4) ← readArray k (readFin n) c3
      some (.minor (rows.map Fin.val) (cols.map Fin.val), c4)
  | _ => none

def readClosurePriceFast (m : Nat) : Reader (Fin m → ℚ) := fun c => do
  let (rows, c1) ← readList (readFin m) c
  let tbl := rows.foldl (fun (a : Array ℚ) (j : Fin m) => a.set! j.val (a[j.val]! + 1)) (Array.replicate m 0)
  some (fun i => tbl[i.val]!, c1)

def readNativeTree (n q m : Nat) (pt12 : Bool) : Nat → Reader DiskCovering.N27.Lower.NativeKernel.NativeTree
  | 0, _ => none
  | fuel + 1, c => do
    let (tag, c1) ← readNat c
    match tag with
    | 0 =>
        let (code, c2) ← readNativePriceCode n (m + q * 2) c1
        some (.empty code, c2)
    | 1 =>
        let (pt, c2) ← readArray n (if pt12 then readRat12 else readRat) c1
        let (code, c3) ← readNativePriceCode n (m + q * 2) c2
        some (.tangent pt code, c3)
    | 2 =>
        let (coord, c2) ← readFin q c1
        let (cut, c3) ← readRat c2
        let (left, c4) ← readNativeTree n q m pt12 fuel c3
        let (right, c5) ← readNativeTree n q m pt12 fuel c4
        some (.split coord.val cut left right, c5)
    | _ => none

structure NativeRecord (n : Nat) where
  free : Nat
  rods : Nat
  pairs : Nat
  projections : Nat
  rank : Nat
  pathRows : Nat
  cutRows : Nat
  source : Data
  rawRod : Fin rods → source.Rod
  harmonic : Energy.Harmonic.RationalHarmonicCertificate.Certificate (n + 1) free rods pairs
  model : DiskCovering.N27.Lower.Residual.PhaseLeaf.CosineData n pairs
  v : Fin projections → DiskCovering.N27.Lower.Residual.PhaseLeaf.QVec n
  beta : Fin projections → ℚ
  rootBox : DiskCovering.N27.Lower.Residual.ProjectionCover.Box projections
  keep : Fin rank → Fin n
  lift : Fin rank → DiskCovering.N27.Lower.Residual.PhaseLeaf.QVec n
  augmentation : Data
  transport : DiskCovering.N27.Lower.Residual.ActualAugmentation.Certificate source augmentation
  rules : Fin pathRows → Rule augmentation (n + 1)
  cuts : Fin cutRows → DiskCovering.N27.Lower.Exact.PhaseDifference.Difference (n + 1)
  system : DiskCovering.Exact.Interval.AffineBound.System n (pathRows + cutRows)
  phaseLower : Fin pairs → Fin (pathRows + cutRows) → ℚ
  phaseUpper : Fin pairs → Fin (pathRows + cutRows) → ℚ
  projLowerCode : Fin projections → DiskCovering.N27.Lower.NativeKernel.NativePriceCode
  projUpperCode : Fin projections → DiskCovering.N27.Lower.NativeKernel.NativePriceCode
  tree : DiskCovering.N27.Lower.NativeKernel.NativeTree
  scale : ℤ

def NativeRecord.toPacked {n : Nat} (r : NativeRecord n)
    (phase : DiskCovering.N27.Lower.Residual.SourceChecker.Source n r.pairs r.projections r.rank (r.pathRows + r.cutRows)) :
    DiskCovering.N27.Lower.Residual.PhaseBatch.Packed where
  dimension := n
  free := r.free
  rods := r.rods
  pairs := r.pairs
  projections := r.projections
  rank := r.rank
  pathRows := r.pathRows
  cutRows := r.cutRows
  source := r.source
  physical := {
    data := r.source
    harmonic := r.harmonic
    rawRod := r.rawRod
    vertex := fun i => DiskCovering.N27.Lower.Residual.CompactPath.vertex r.source i.val
    phase := phase }
  augmentation := r.augmentation
  transport := r.transport
  rules := r.rules
  cuts := r.cuts
  scale := r.scale

def NativeRecord.emptyPhase {n : Nat} (r : NativeRecord n) :
    DiskCovering.N27.Lower.Residual.SourceChecker.Source n r.pairs r.projections r.rank (r.pathRows + r.cutRows) :=
  { model := r.model
    vector := r.v
    rootBox := r.rootBox
    system := r.system
    projectionLower := fun _ => ⟨fun _ => 0, fun _ => 0⟩
    projectionUpper := fun _ => ⟨fun _ => 0, fun _ => 0⟩
    phaseLower := fun _ => ⟨fun _ => 0, fun _ => 0⟩
    phaseUpper := fun _ => ⟨fun _ => 0, fun _ => 0⟩
    tree := .leaf (.empty ⟨fun _ => 0, fun _ => 0⟩) }

def readNativeRecord (n : Nat) (source : Data) (pt12 : Bool) : Reader (NativeRecord n) := fun c => do
  if source.geometry.B ≠ n + 1 then none else do
    let (net, c1) ← readNetwork n source c
    let free := net.free
    let rods := net.rods
    let pairs := net.pairs
    let rawRod := net.rawRod
    let harmonic := net.harmonic
    let pairVector := harmonic.pairs
    let (projections, c2) ← readNat c1
    let (rank, c3) ← readNat c2
    let (lo, c4) ← readVector pairs readRat c3
    let (hi, c5) ← readVector pairs readRat c4
    let (curvature, c6) ← readVector pairs readRat c5
    let (v, c7) ← readVector projections (readVector n readRat) c6
    let (beta, c8) ← readVector projections readRat c7
    let (rootBox, c9) ← readVector projections readBound c8
    let (keep, c10) ← readVector rank (readFin n) c9
    let (lift, c11) ← readVector rank (readVector n readRat) c10
    let (augmentation, c12) ← readData c11
    let originalWidth := rodCount source
    let augmentedWidth := rodCount augmentation
    let (recipes, c13) ← readList (readRecipeWithCount source originalWidth) c12
    let (oldIndices, c14) ← readVector augmentedWidth.val (readBoundedRod source originalWidth) c13
    let oldRod : augmentation.Rod → source.Rod :=
      fun i => oldIndices (Fin.cast augmentedWidth.property.symm i)
    let (pathRows, c15) ← readNat c14
    let (rules, c16) ← readVector pathRows (readRuleWithCount augmentation augmentedWidth (n + 1)) c15
    let (cutRows, c17) ← readNat c16
    let (cuts, c18) ← readVector cutRows (readDifference (n + 1)) c17
    let row : Fin (pathRows + cutRows) → DiskCovering.N27.Lower.Exact.PhaseDifference.Difference (n + 1) :=
      Fin.addCases (fun i => (rules i).row) cuts
    let (boxes, c19) ← readVector n readBound c18
    let system : DiskCovering.Exact.Interval.AffineBound.System n (pathRows + cutRows) := {
      A := fun i j => -DiskCovering.N27.Lower.Residual.SourcePhysical.frequency ((row i).left, (row i).right) j
      rhs := fun i => -(row i).upper
      box := boxes }
    let hwArr := Array.ofFn fun j : Fin pairs =>
      DiskCovering.N27.Lower.NativeKernel.hessianBoundLoNative (harmonic.coefficients j) (curvature j)
    let model : DiskCovering.N27.Lower.Residual.PhaseLeaf.CosineData n pairs := {
      frequency := fun i => DiskCovering.N27.Lower.Residual.SourcePhysical.frequency (pairVector i)
      weight := harmonic.coefficients
      lo := lo
      hi := hi
      curvature := curvature
      point := fun _ => 0
      cosine := fun _ => ⟨0, 0⟩
      sine := fun _ => ⟨0, 0⟩
      hessianWeight := fun j => hwArr[j.val]! }
    let (phaseLower, c20) ← readVector pairs (readClosurePriceFast (pathRows + cutRows)) c19
    let (phaseUpper, c21) ← readVector pairs (readClosurePriceFast (pathRows + cutRows)) c20
    let (projectionLowerCode, c22) ← readVector projections (readNativePriceCode n (pathRows + cutRows)) c21
    let (projectionUpperCode, c23) ← readVector projections (readNativePriceCode n (pathRows + cutRows)) c22
    let (fuel, c24) ← readNat c23
    let (tree, c25) ← readNativeTree n projections (pathRows + cutRows) pt12 fuel c24
    some ({
      free := free, rods := rods, pairs := pairs,
      projections := projections, rank := rank, pathRows := pathRows, cutRows := cutRows,
      source := source, rawRod := rawRod, harmonic := harmonic,
      model := model, v := v, beta := beta, rootBox := rootBox, keep := keep, lift := lift,
      augmentation := augmentation,
      transport := ⟨fun i => recipes.getD i (.original (.face 0)), oldRod⟩,
      rules := rules, cuts := cuts, system := system,
      phaseLower := phaseLower, phaseUpper := phaseUpper,
      projLowerCode := projectionLowerCode, projUpperCode := projectionUpperCode,
      tree := tree, scale := 1000000000000 }, c25)

abbrev NativeEntryRow (n : Nat) := Nat × Data × NativeRecord n

def readNativeEntry (n : Nat) (extras : Array (Nat × Data)) (pt12 : Bool) : Reader (NativeEntryRow n) := fun c => do
  let (key, c1) ← readNat c
  let some source := lookupRef n extras key | none
  let (p, c2) ← readNativeRecord n source pt12 c1
  some ((key, source, p), c2)

def readNativeBlock (n : Nat) (extras : Array (Nat × Data)) (payload : Payload) :
    Option (List (NativeEntryRow n)) :=
  parse payload fun c => do
    let (version, c1) ← readNat c
    let (owner, c2) ← readNat c1
    let (flags, c3) ← readNat c2
    let (count, c4) ← readNat c3
    let pt12 := (flags &&& 1) != 0
    if version = 1 ∧ owner = n + 1 ∧ 1 ≤ count then
      readMany (readNativeEntry n extras pt12) count c4
    else none

@[no_expose, noinline] def nativeRecordCheck {n : Nat} (r : NativeRecord n) (target : ℚ) : Bool :=
  let dummy := r.toPacked r.emptyPhase
  let old := DiskCovering.N27.Lower.Residual.PhaseBatchReplay.materialize r.source.geometry
  let new := DiskCovering.N27.Lower.Residual.PhaseBatchReplay.materialize r.augmentation.geometry
  let vtx := fun i : Fin (n + 1 + r.free) => DiskCovering.N27.Lower.Residual.CompactPath.vertex r.source i.val
  decide (n = 15 ∨ n = 16) &&
  r.source.check &&
  DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.checkHarmonicFast r.harmonic &&
  DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.ordinarySourceCheckNative target
    r.model r.v r.beta r.rootBox r.keep r.lift r.system
    r.phaseLower r.phaseUpper r.projLowerCode r.projUpperCode r.tree &&
  decide ((∀ e, (vtx (r.harmonic.edges e).1, vtx (r.harmonic.edges e).2) =
      DiskCovering.N27.Lower.Residual.PhaseBatchReplay.ends old (r.rawRod e) ∧
      r.source.Required (r.rawRod e) ∧
      r.harmonic.weights e = (r.source.weightNat (r.rawRod e) : ℚ) / (r.source.denominator : ℚ)) ∧
    (∀ i, vtx (Fin.castAdd r.free i) = .inl (.anchor i.val)) ∧
    (∀ e, r.model.frequency e = DiskCovering.N27.Lower.Residual.SourcePhysical.frequency (r.harmonic.pairs e) ∧
      r.model.weight e = r.harmonic.coefficients e)) &&
  DiskCovering.N27.Lower.Residual.PhaseBatchReplay.bounds dummy.pathCertificate new dummy.pathCertificate.closure &&
  DiskCovering.N27.Lower.Residual.PhaseBatchReplay.augment old new r.transport

def nativeEntryCheck {n : Nat} (extras : Array (Nat × Data)) (r : NativeEntryRow n) : Bool :=
  decide (lookupRef n extras r.1 = some r.2.1 ∧ r.2.2.source = r.2.1 ∧ r.2.2.cutRows = 0) &&
    nativeRecordCheck r.2.2 (DiskCovering.N27.Root.upperRadiusQ ^ 2)

theorem nativeRecord_excluded {n : Nat} (r : NativeRecord n)
    (h : nativeRecordCheck r (DiskCovering.N27.Root.upperRadiusQ ^ 2) = true) (hCut : r.cutRows = 0) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.FramedSourceFamily.Excluded n r.source := by
  unfold nativeRecordCheck at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hn, hData⟩, hHarm⟩, hSrc⟩, hBind⟩, hBounds⟩, hAug⟩
  obtain ⟨phase, hM, hS, hPhaseCheck⟩ :=
    DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.ordinarySourceCheckNative_sound
      (DiskCovering.N27.Root.upperRadiusQ ^ 2) r.model r.v r.beta r.rootBox r.keep r.lift r.system
      r.phaseLower r.phaseUpper r.projLowerCode r.projUpperCode r.tree hSrc
  let packed := r.toPacked phase
  have hHarmC : Energy.Harmonic.RationalHarmonicCertificate.checkCached r.harmonic = true := by
    rw [Energy.Harmonic.RationalHarmonicCertificate.checkCached_eq,
      ← DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.checkHarmonicFast_eq]
    exact hHarm
  have hPathEq : packed.pathCertificate = (r.toPacked r.emptyPhase).pathCertificate := by
    unfold DiskCovering.N27.Lower.Residual.PhaseBatch.Packed.pathCertificate
    simp [packed, NativeRecord.toPacked, NativeRecord.emptyPhase, hM, hS]
  have hReplay : DiskCovering.N27.Lower.Residual.PhaseBatchReplay.check packed (DiskCovering.N27.Root.upperRadiusQ ^ 2) = true := by
    unfold DiskCovering.N27.Lower.Residual.PhaseBatchReplay.check
      DiskCovering.N27.Lower.Residual.PhaseBatchReplay.physical
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨hData, hHarmC⟩, hPhaseCheck⟩, ?_⟩, ⟨⟨?_, hAug⟩, Or.inl rfl⟩⟩
    · simpa only [packed, NativeRecord.toPacked, hM] using hBind
    · exact (congrArg (fun s : DiskCovering.N27.Lower.Residual.PhaseBatchDomain.Certificate n r.pathRows r.cutRows r.pairs =>
        DiskCovering.N27.Lower.Residual.PhaseBatchReplay.bounds s
          (DiskCovering.N27.Lower.Residual.PhaseBatchReplay.materialize s.data.geometry) s.closure) hPathEq).trans hBounds
  have hCheck : packed.check (DiskCovering.N27.Root.upperRadiusQ ^ 2) = true := by
    rw [← DiskCovering.N27.Lower.Residual.PhaseBatchReplay.check_eq packed (DiskCovering.N27.Root.upperRadiusQ ^ 2)]
    · exact hReplay
    · rcases hn with rfl | rfl
      · exact SourcePathDomain.Cyclic.check_sixteen
      · exact DiskCovering.N27.Lower.Residual.PhaseBatch.check_seventeen
  intro R C hcount frame hframe I
  exact DiskCovering.N27.Lower.Residual.PhaseClosure.FramedSourceFamily.ordinary packed hCheck hCut C hcount frame hframe I

def accepts (n : Nat) (extras : Array (Nat × Data)) (payload : Payload)
    (keys : List Nat) : Bool :=
  match readNativeBlock n extras payload with
  | none => false
  | some rows =>
      decide (rows.map Prod.fst = keys) &&
      rows.all (nativeEntryCheck extras) &&
      keys.all (fun k => (lookupRef n extras k).isSome)

abbrev Paid (n : Nat) := { d : DiskCovering.N27.Lower.Residual.Data // DiskCovering.N27.Lower.Residual.PhaseClosure.FramedSourceFamily.Excluded n d }

abbrev Cached (n : Nat) :=
  { t : Paid n × List DiskCovering.N27.Lower.Residual.Posterior.StructuralTransport.Arm // t.2 = DiskCovering.N27.Lower.Residual.Posterior.StructuralTransport.active t.1.val }

theorem ref_excluded {n : Nat} (extras : Array (Nat × Data)) (payload : Payload)
    (keys : List Nat) (h : accepts n extras payload keys = true)
    {k : Nat} (hk : k ∈ keys) {d : Data} (hd : lookupRef n extras k = some d) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.FramedSourceFamily.Excluded n d := by
  cases hb : readNativeBlock n extras payload with
  | none => simp [accepts, hb] at h
  | some rows =>
    rw [accepts, hb] at h
    have h1 := (Bool.and_eq_true_iff.mp h).1
    have h2 := Bool.and_eq_true_iff.mp h1
    have hmap : rows.map Prod.fst = keys := of_decide_eq_true h2.1
    rw [← hmap] at hk
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hk
    have hrOk := List.all_eq_true.mp h2.2 r hr
    unfold nativeEntryCheck at hrOk
    have hLeft := (Bool.and_eq_true_iff.mp hrOk).1
    have hPiece := (Bool.and_eq_true_iff.mp hrOk).2
    obtain ⟨hRef, hSrc, hCut⟩ := of_decide_eq_true hLeft
    have hEx : DiskCovering.N27.Lower.Residual.PhaseClosure.FramedSourceFamily.Excluded n r.2.2.source :=
      nativeRecord_excluded r.2.2 hPiece hCut
    have hdEq : r.2.1 = d := by
      have : some r.2.1 = some d := hRef.symm.trans hd
      exact Option.some.inj this
    rw [← hdEq, ← hSrc]
    intro R C hcount frame hframe I
    exact hEx C hcount frame hframe I

def buildCachedEntries (n : Nat) (extras : Array (Nat × Data)) (payload : Payload)
    (keys : List Nat) (h : accepts n extras payload keys = true) : Array (Nat × Cached n) :=
  let hSomeAll : keys.all (fun k => (lookupRef n extras k).isSome) = true := by
    cases hb : readNativeBlock n extras payload with
    | none => simp [accepts, hb] at h
    | some rows =>
      rw [accepts, hb] at h
      exact (Bool.and_eq_true_iff.mp h).2
  (keys.attach.map (fun k =>
    match hd : lookupRef n extras k.val with
    | none =>
      by
        have hs := List.all_eq_true.mp hSomeAll k.val k.property
        simp [hd] at hs
    | some d =>
      let paid : Paid n := ⟨d, ref_excluded extras payload keys h k.property hd⟩
      (k.val, ⟨(paid, DiskCovering.N27.Lower.Residual.Posterior.StructuralTransport.active d), rfl⟩))).toArray

def getCached {n : Nat} (group : Array (Nat × Cached n)) (i key : Nat) : Option (Cached n) := do
  let p ← group[i]?
  if p.1 = key then return p.2 else none

def splitSizes {α : Type} (arr : Array α) (sizes : List Nat) : Array (Array α) :=
  let rec go (idx : Nat) (acc : Array (Array α)) : List Nat → Array (Array α)
    | [] => acc
    | s :: rest => go (idx + s) (acc.push (arr.extract idx (idx + s))) rest
  go 0 (Array.emptyWithCapacity sizes.length) sizes

def sealGroups (n : Nat) (extras : Array (Nat × Data)) (payload : Payload)
    (keyGroups : List (List Nat)) (h : accepts n extras payload keyGroups.flatten = true) :
    Array (Array (Nat × Cached n)) :=
  splitSizes (buildCachedEntries n extras payload keyGroups.flatten h) (keyGroups.map List.length)

def getGroupCached {n : Nat} (groups : Array (Array (Nat × Cached n)))
    (groupIdx slotIdx key : Nat) : Option (Cached n) := do
  let grp ← groups[groupIdx]?
  getCached grp slotIdx key

end DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream
end
