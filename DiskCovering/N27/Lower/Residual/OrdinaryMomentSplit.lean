module

public import DiskCovering.N27.Lower.Residual.CompactGeneralOrdinary

@[expose] public section

namespace DiskCovering.N27.Residual.OrdinaryMomentSplit

open OrdinaryEnergy GeneralOrdinaryPhysical DiskCovering.Interval

def pairGate {n e rows : ℕ} (d : Model n e rows) (j : Fin e) : Bool := decide (
  0 ≤ d.weight j ∧ (d.weightBounds j).lo ≤ d.weight j ∧ d.weight j ≤ (d.weightBounds j).hi ∧
  RationalTrig.checkCosRadian (d.reference j) (d.cosine j).lo (d.cosine j).hi = true ∧
  RationalTrig.checkSinRadian (d.reference j) (d.sine j).lo (d.sine j).hi = true ∧
  (d.shift j).lo ≤ 0 ∧ 0 ≤ (d.shift j).hi ∧
  AffineBound.check d.system (fun i => pointBounds (d.frequency j i)) (d.lower j) = true ∧
  AffineBound.check d.system (fun i => pointBounds (-d.frequency j i)) (d.upper j) = true ∧
  (d.shift j).lo ≤ d.offset j+AffineBound.value d.system (d.lower j) ∧
  -(d.shift j).hi ≤ -d.offset j+AffineBound.value d.system (d.upper j) ∧
  d.coefficient j ≤ (scaleBounds (d.weightBounds j) (d.minorant j)).lo ∧ d.remainderCheck j = true)

theorem model_checked {n e rows : ℕ} (d : Model n e rows)
    (h : ∀ j,pairGate d j=true) : d.check=true := by
  apply decide_eq_true
  intro j
  exact of_decide_eq_true (h j)

def momentBounds {n e rows : ℕ} (c : MomentCertificate n rows)
    (d : Model n e rows) (target : ℚ) : Bool :=
  let dMat := d.fastMatrix
  let dLin := Vector.ofFn d.fullLinear
  let cMat := FiniteTable.materialize c.matrix
  let tail := scaleBounds (mulBounds c.inverseMass c.inverseMass) (d.fullBase-target)
  decide (
    (∀ i, 0 ≤ (d.system.box i).lo) ∧ 0 < c.mass.lo ∧ CheckInv c.mass c.inverseMass ∧
    AffineBound.check d.system (fun _ => pointBounds 1) c.massLower = true ∧
    AffineBound.check d.system (fun _ => pointBounds (-1)) c.massUpper = true ∧
    c.mass.lo ≤ AffineBound.value d.system c.massLower ∧
    -c.mass.hi ≤ AffineBound.value d.system c.massUpper ∧
    (∀ i j, cMat.get i j ≤ (addBounds (pointBounds (dMat.get i j))
      (addBounds (scaleBounds c.inverseMass ((dLin.get i + dLin.get j)/2)) tail)).lo) ∧
    0 ≤ c.normalizedCap ∧ (∀ i, (d.system.box i).hi ≤ c.normalizedCap * c.mass.lo))

theorem split_bounds {n e rows : ℕ} (m : MomentCertificate n rows)
    (d : Model n e rows) (target : ℚ) :
    m.boundsCheck d target=(d.check && momentBounds m d target) := by
  rw [← m.boundsCheckFast_eq] ; rfl

def tail {B f e k : Nat} (c : Certificate B f e k) (target : ℚ) : Bool :=
  match c.evidence with
  | .moment m =>
    c.data.check && RationalHarmonicCertificate.check c.harmonic &&
    (momentBounds m c.model target && m.dual.check m.matrix m.normalizedCap) && c.binding
  | .homogeneous _ m =>
    c.data.check && RationalHarmonicCertificate.check c.harmonic &&
    m.gramBounds c.model target && c.binding
  | .simplex _ => false

theorem checked {B f e k : Nat} (c : Certificate B f e k) (target : ℚ)
    (rows : ∀ j,pairGate c.model j=true) (rest : tail c target=true) :
    c.check target=true := by
  rw [← c.checkPacked_eq]
  cases he : c.evidence with
  | simplex s => simp [tail,he] at rest
  | homogeneous r h =>
    simp only [GeneralOrdinaryPhysical.Certificate.checkPacked,he,Evidence.check,
      ← h.checkFast_eq,HomogeneousCertificate.checkFast,model_checked c.model rows,Bool.true_and]
    simpa only [tail,he] using rest
  | moment m =>
    simp only [GeneralOrdinaryPhysical.Certificate.checkPacked,he,Evidence.check,
      MomentCertificate.check,split_bounds,model_checked c.model rows,Bool.true_and]
    simpa only [tail,he] using rest

theorem entry_checked {B : Nat} (e : GeneralOrdinaryPhysical.Entry B) (target : ℚ)
    (rows : ∀ j, pairGate e.certificate.model j = true)
    (rest : tail e.certificate target = true) :
    e.check target = true :=
  checked e.certificate target rows rest

def entryAtPair {B m : Nat} (e : GeneralOrdinaryPhysical.Entry B) (hp : e.pairs = m) (i : Fin m) : Bool :=
  pairGate e.certificate.model (Fin.cast hp.symm i)

theorem entry_checked_of_cast {B m : Nat} (e : GeneralOrdinaryPhysical.Entry B) (target : ℚ)
    (hp : e.pairs = m)
    (all : ∀ i : Fin m, entryAtPair e hp i = true)
    (rest : tail e.certificate target = true) :
    e.check target = true := by
  refine entry_checked e target ?_ rest
  intro j
  have h := all (Fin.cast hp j)
  dsimp only [entryAtPair] at h
  rwa [show Fin.cast hp.symm (Fin.cast hp j) = j from Fin.ext rfl] at h

end DiskCovering.N27.Residual.OrdinaryMomentSplit
