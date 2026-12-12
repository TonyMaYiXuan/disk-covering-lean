module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.PairedSourceFamily
public import DiskCovering.N27.Lower.Residual.SeventhRoutedMomentPhaseBatch

@[expose] public section

/-! Bernstein-seven source consumers in the unchanged common packet.
The source and all positively priced auxiliary routes retain one actual
center map and one frame.  The only hypotheses below are finite checks
and finite coefficient identities, never a continuous energy minorant. -/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.SeventhSourceFamily
open DiskCovering.N27.Root (upperRadiusQ)

open DiskCovering.N27.Lower.Classification

/-- A full checked Gram endpoint needs only its original source incidence.
The auxiliary slot remains available for the common finite clause type. -/
theorem copositive {n f e k r : ℕ} (hn : 0 < n)
    (c : DiskCovering.N27.Lower.Residual.SeventhEnergyPhysicalPhaseBatch.Certificate n f e k r)
    (hc : c.check (upperRadiusQ^2) = true) (auxiliary : Data) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.PairedSourceFamily.Excluded n c.data auxiliary := by
  apply DiskCovering.N27.Lower.Residual.PhaseClosure.PairedSourceFamily.of_single auxiliary
  intro R C hcount frame hframe I
  exact SeventhEnergyPhysicalPhaseBatch.Certificate.framed_competitor_excluded
    hn c hc C hcount frame hframe I

/-- The original no-path LP is linked by exact cap and matrix identities.
The positivity theorem is derived from its finite check inside this adapter. -/
theorem moment {n f e k rank rows : ℕ} (hn : 0 < n)
    (physical : DiskCovering.N27.Lower.Residual.SeventhEnergyPhysicalPhaseBatch.Certificate n f e k rank)
    (hp : physical.analyticCheck (upperRadiusQ^2) = true)
    (lp : DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Certificate (n+1) 0 rows) (hlp : lp.check = true)
    (hcap : lp.cap = physical.normalizedCap)
    (hmatrix : ∀ i j, lp.matrix i j = physical.matrix i j)
    (auxiliary : Data) : DiskCovering.N27.Lower.Residual.PhaseClosure.PairedSourceFamily.Excluded n physical.data auxiliary := by
  apply DiskCovering.N27.Lower.Residual.PhaseClosure.PairedSourceFamily.of_single auxiliary
  intro R C hcount frame hframe I
  apply SeventhEnergyPhysicalPhaseBatch.Certificate.analytic_framed_excluded
    hn physical hp ?_ C hcount frame hframe I
  intro y hy hmass
  have hdomain : lp.Domain y := by
    refine ⟨?_, hmass, fun i => Fin.elim0 i⟩
    simpa only [hcap] using hy
  have hpositive := lp.check_sound hlp y hdomain
  simp_rw [hmatrix] at hpositive
  exact hpositive

/-- Every original positive-price path is already proved by the new
consumer on the common source/auxiliary physical packet. -/
theorem routed_moment {n f e k p r a : ℕ} (hn : 0 < n)
    (c : DiskCovering.N27.Lower.Residual.SeventhRoutedMomentPhaseBatch.Certificate n f e k p r a)
    (hc : c.check = true) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.PairedSourceFamily.Excluded n c.physical.data c.auxiliary := by
  intro R C hcount frame hframe source paths same
  exact SeventhRoutedMomentPhaseBatch.Certificate.framed_competitor_excluded
    hn c hc C hcount frame hframe source paths same




end DiskCovering.N27.Lower.Residual.PhaseClosure.SeventhSourceFamily
