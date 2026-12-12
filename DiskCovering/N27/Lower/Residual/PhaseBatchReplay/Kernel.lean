module

public import DiskCovering.N27.Lower.Residual.PhaseBatchReplay.Rows

@[expose] public section

namespace DiskCovering.N27.Lower.Residual.PhaseBatchReplay

open DiskCovering.N27.Lower.Residual.SourcePathDomain
open DiskCovering.Exact.Root.IntegerDifferenceClosure

@[noinline] def physical {n f e k q r m : Nat}
    (c : DiskCovering.N27.Lower.Residual.SourcePhysical.Certificate n f e k q r m) (t : RodTable c.data.geometry) (target : ℚ) : Bool :=
  c.data.check && Energy.Harmonic.RationalHarmonicCertificate.checkCached c.harmonic && c.phase.check target &&
  decide ((∀ e, (c.vertex (c.harmonic.edges e).1, c.vertex (c.harmonic.edges e).2) =
      ends t (c.rawRod e) ∧ c.data.Required (c.rawRod e) ∧
      c.harmonic.weights e = (c.data.weightNat (c.rawRod e) : ℚ)/(c.data.denominator : ℚ)) ∧
    (∀ i, c.vertex (Fin.castAdd f i) = .inl (.anchor i.val)) ∧
    (∀ e, c.phase.model.frequency e = DiskCovering.N27.Lower.Residual.SourcePhysical.frequency (c.harmonic.pairs e) ∧
      c.phase.model.weight e = c.harmonic.coefficients e))

@[noinline] def bounds {n p c e : Nat} (s : DiskCovering.N27.Lower.Residual.PhaseBatchDomain.Certificate n p c e)
    (t : RodTable s.data.geometry) (closure : Array (Array ℤ)) : Bool :=
  decide (0 < s.scale ∧ (∀ i, rule t (s.rules i) = true) ∧
    (∀ i, s.system.rhs i = -(s.row i).upper ∧
      s.system.A i = (fun j => -DiskCovering.N27.Lower.Residual.SourcePhysical.frequency ((s.row i).left, (s.row i).right) j) ∧
      ((s.edge i).weight : ℚ) = (s.row i).upper*(s.scale : ℚ)) ∧
    (∀ i, (s.system.box i).lo ≤
        -((matrixGet s.scale closure i.succ 0 : ℤ) : ℚ)/(s.scale : ℚ) ∧
      ((matrixGet s.scale closure 0 i.succ : ℤ) : ℚ)/(s.scale : ℚ) ≤ (s.system.box i).hi) ∧
    (∀ i, s.model.frequency i = DiskCovering.N27.Lower.Residual.SourcePhysical.frequency (s.pair i) ∧
      s.model.lo i ≤ -((matrixGet s.scale closure (s.pair i).2 (s.pair i).1 : ℤ) : ℚ)/(s.scale : ℚ) ∧
      ((matrixGet s.scale closure (s.pair i).1 (s.pair i).2 : ℤ) : ℚ)/(s.scale : ℚ) ≤ s.model.hi i))

def check (s : DiskCovering.N27.Lower.Residual.PhaseBatch.Packed) (target : ℚ) : Bool :=
  let old := materialize s.source.geometry
  let new := materialize s.augmentation.geometry
  physical s.physical (materialize s.physical.data.geometry) target &&
    ((bounds s.pathCertificate new s.pathCertificate.closure && augment old new s.transport) &&
      decide s.PremiseBinding)

end DiskCovering.N27.Lower.Residual.PhaseBatchReplay
