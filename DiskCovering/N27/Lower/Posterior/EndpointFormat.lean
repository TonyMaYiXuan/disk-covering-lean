module

public import DiskCovering.N27.Lower.PhaseClosure.CompactOrdinaryFormat
public import DiskCovering.N27.Lower.Residual.SeventhRoutedMomentPhaseBatch
public import DiskCovering.N27.Lower.Residual.RoutedMomentPhaseBatch

@[expose] public section

namespace DiskCovering.N27.PhaseClosure.CompactSourcesKernel
open Residual CompactSourcesCodec CompactOrdinaryKernel
open DiskCovering.Exact

inductive Packed (n : Nat) where
  | gram {f e k rank : Nat} (physical : SeventhEnergyPhysicalPhaseBatch.Certificate n f e k rank)
      (auxiliary : Data)
  | moment {f e k r : Nat} (physical : SeventhEnergyPhysicalPhaseBatch.Certificate n f e k 0)
      (certificate : MomentPhaseBatch.Certificate (n+1) 0 r) (auxiliary : Data)
  | routed {f e k p r a : Nat} (certificate : SeventhRoutedMomentPhaseBatch.Certificate n f e k p r a)
  | elementaryGram {f e k rank : Nat} (physical : EnergyPhysicalPhaseBatch.Certificate n f e k rank)
      (auxiliary : Data)
  | elementaryMoment {f e k r : Nat} (physical : EnergyPhysicalPhaseBatch.Certificate n f e k 0)
      (certificate : MomentPhaseBatch.Certificate (n+1) 0 r) (auxiliary : Data)
  | elementaryRouted {f e k p r a : Nat} (certificate : RoutedMomentPhaseBatch.Certificate n f e k p r a)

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
  | .gram c _ => c.check (upperRadiusQ^2)
  | .moment physical lp _ => physical.analyticCheck (upperRadiusQ^2) && lp.check &&
      decide (lp.cap = physical.normalizedCap ∧ ∀ i j, lp.matrix i j = physical.matrix i j)
  | .routed c => c.check
  | .elementaryGram c _ => c.check (upperRadiusQ^2)
  | .elementaryMoment physical lp _ => physical.analyticCheck (upperRadiusQ^2) && lp.check &&
      decide (lp.cap = physical.normalizedCap ∧ ∀ i j, lp.matrix i j = physical.matrix i j)
  | .elementaryRouted c => c.check

end Packed

/-- Every original row, including all zero-price rows, has this fixed order. -/
def momentRows (b p : Nat) (squares : List (MomentPhaseBatch.Affine b)) :
    Array (MomentPhaseBatch.Row b p) :=
  (((List.finRange b).flatMap (fun i : Fin b => [.coordinate i, .complement i]) ++
    (List.finRange b).flatMap (fun i : Fin b =>
      ((List.finRange b).filter (fun j : Fin b => decide (i.val ≤ j.val))).flatMap
        (fun j : Fin b => [.product i j, .leftCap i j, .rightCap i j, .bothCaps i j])) ++
    squares.map MomentPhaseBatch.Row.square ++
    (List.finRange p).flatMap (fun k : Fin p => [.path k] ++
      (List.finRange b).flatMap (fun i : Fin b => [.pathProduct k i, .pathComplement k i]))) :
    List (MomentPhaseBatch.Row b p)).toArray

def affine (b : Nat) : Parser (MomentPhaseBatch.Affine b) := do
  pure ⟨← rat, ← vector b rat⟩

def sparsePrice (rows : Nat) : Parser (Fin rows → Rat) := do
  let values ← list (pair (fin rows) rat)
  if (values.map (fun p => p.1.val)).Nodup then
    let table := values.foldl (fun a p => a.set! p.1.val p.2) (Array.replicate rows (0 : Rat))
    pure (fun i => table[i.val]?.getD 0)
  else reject

def pairWitness {n : Nat} (left right : Fin (n+1)) (weight : Rat) :
    Parser (SeventhPhaseBatch.Pair (n+1)) := do
  let reference ← rat
  let shift ← bound
  let cosine ← trigBound
  let sine ← trigBound
  let minorant ← rat
  pure ⟨⟨left,right,weight,reference,shift,cosine,sine⟩,minorant⟩

def readPairs {n : Nat} {source : Data} (net : Network n source) :
    Parser (Fin net.pairs → SeventhPhaseBatch.Pair (n+1)) := do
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
    Parser (RoutedMomentPhaseBatch.Bound b auxiliary p) := do
  let index ← fin p
  let left ← fin b
  let right ← fin b
  let count ← nat
  let edges ← fin 4
  let route ← path auxiliary
  let mass ← rat
  pure ⟨index,⟨left,right,count,edges,route⟩,mass⟩

def readMoment (b p : Nat) (matrix : Fin b → Fin b → Rat) (cap : Rat) :
    Parser (Sigma (fun r => MomentPhaseBatch.Certificate b p r)) := do
  let pathRows ← vector p (affine b)
  let squares ← list (affine b)
  let rows := momentRows b p squares
  let prices ← sparsePrice rows.size
  let equalities ← vector (b+1) rat
  pure ⟨rows.size,⟨matrix,cap,pathRows,fun i => rows[i.val]'i.isLt,prices,equalities⟩⟩

/-- The lower endpoints use the original homogenization, followed by the
same floor on the decimal grid of the original integer matrix. All entries
are materialized before the moment or Gram checker requests an entry. -/
@[noinline] def homogeneousMatrix {b : Nat} (p : MomentPhaseBatch.Polynomial b) (cap : Rat) :
    FiniteTable.FiniteMatrix Rat b b :=
  let linear := Vector.ofFn p.linear
  let quadratic := FiniteTable.materialize p.quadratic
  let poly : MomentPhaseBatch.Polynomial b := ⟨p.constant, linear.get, quadratic.get⟩
  let c : HomogeneousPhaseBatch.Certificate b :=
    ⟨poly, upperRadiusQ^2, DeficitPhaseBatch.budgetBounds b cap, fun _ _ => 0⟩
  FiniteTable.materialize (fun i j =>
    let q := (c.coefficientBounds i j).lo
    let m : Rat := 1000000000000000000000000000000
    ((⌊q*m⌋ : Int) : Rat) / m)

def recordUsing (deriveMatrix : Bool) (n : Nat) (source auxiliary : Data) : Parser (Packed n) := do
  if source.geometry.B ≠ n+1 ∨ auxiliary.geometry.B ≠ n+1 then reject else do
    let net ← network n source
    let seventh ← bool
    let cap ← rat
    let normalizedCap ← rat
    let pairs ← readPairs net
    let lower ← vector (n+1) rat
    let upper ← vector (n+1) rat
    let elementary : SeventhPhaseBatch.Certificate (n+1) net.pairs := ⟨cap,pairs,lower,upper⟩
    let ordinary : ElementaryPhaseBatch.Certificate (n+1) net.pairs :=
      ⟨cap,fun i => (pairs i).base,lower,upper⟩
    let matrix ← if deriveMatrix then
      let table := homogeneousMatrix (if seventh then elementary.polynomial else ordinary.polynomial) cap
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
        let gram := GramReplay.proposeCached positive (fun i => i)
          (fun i j => if i = j then 1 else 0)
        if seventh then
          let physical : SeventhEnergyPhysicalPhaseBatch.Certificate n net.free net.rods net.pairs (n+1) := {
            data := source, harmonic := net.harmonic, rawRod := net.rawRod,
            vertex := fun i => CompactPath.vertex source i.val,
            elementary := elementary, normalizedCap := normalizedCap,
            matrix := matrix, positive := positive, gram := gram, epsilon := epsilon }
          pure (.gram physical auxiliary)
        else
          let physical : EnergyPhysicalPhaseBatch.Certificate n net.free net.rods net.pairs (n+1) := {
            data := source, harmonic := net.harmonic, rawRod := net.rawRod,
            vertex := fun i => CompactPath.vertex source i.val,
            elementary := ordinary, normalizedCap := normalizedCap,
            matrix := matrix, positive := positive, gram := gram, epsilon := epsilon }
          pure (.elementaryGram physical auxiliary)
    | 1 =>
        let ⟨_,moment⟩ ← readMoment (n+1) 0 matrix normalizedCap
        if seventh then
          let physical : SeventhEnergyPhysicalPhaseBatch.Certificate n net.free net.rods net.pairs 0 := {
            data := source, harmonic := net.harmonic, rawRod := net.rawRod,
            vertex := fun i => CompactPath.vertex source i.val,
            elementary := elementary, normalizedCap := normalizedCap,
            matrix := matrix, positive := fun _ _ => 0,
            gram := ⟨Fin.elim0,Fin.elim0⟩, epsilon := 0 }
          pure (.moment physical moment auxiliary)
        else
          let physical : EnergyPhysicalPhaseBatch.Certificate n net.free net.rods net.pairs 0 := {
            data := source, harmonic := net.harmonic, rawRod := net.rawRod,
            vertex := fun i => CompactPath.vertex source i.val,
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
          let physical : SeventhEnergyPhysicalPhaseBatch.Certificate n net.free net.rods net.pairs 0 := {
            data := source, harmonic := net.harmonic, rawRod := net.rawRod,
            vertex := fun i => CompactPath.vertex source i.val,
            elementary := elementary, normalizedCap := normalizedCap,
            matrix := matrix, positive := fun _ _ => 0,
            gram := ⟨Fin.elim0,Fin.elim0⟩, epsilon := 0 }
          pure (.routed ⟨physical,moment,auxiliary,bounds⟩)
        else
          let physical : EnergyPhysicalPhaseBatch.Certificate n net.free net.rods net.pairs 0 := {
            data := source, harmonic := net.harmonic, rawRod := net.rawRod,
            vertex := fun i => CompactPath.vertex source i.val,
            elementary := ordinary, normalizedCap := normalizedCap,
            matrix := matrix, positive := fun _ _ => 0,
            gram := ⟨Fin.elim0,Fin.elim0⟩, epsilon := 0 }
          pure (.elementaryRouted ⟨physical,moment,auxiliary,bounds⟩)
    | _ => reject

def record (n : Nat) (source auxiliary : Data) : Parser (Packed n) :=
  recordUsing false n source auxiliary

end DiskCovering.N27.PhaseClosure.CompactSourcesKernel
