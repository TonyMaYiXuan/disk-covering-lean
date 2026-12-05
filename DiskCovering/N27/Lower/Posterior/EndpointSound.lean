module

public import DiskCovering.N27.Lower.Posterior.EndpointFormat
public import DiskCovering.N27.Lower.PhaseClosure.SeventhSourceFamily

@[expose] public section

namespace DiskCovering.N27.PhaseClosure.CompactSourcesKernel
open Residual CompactSourcesCodec CompactOrdinaryKernel
open DiskCovering.Exact

namespace Packed
noncomputable section

theorem excluded {n : Nat} (hn : 0 < n) (c : Packed n) (h : c.check = true) :
    PairedSourceFamily.Excluded n c.source c.auxiliary := by
  cases c with
  | gram physical auxiliary => exact SeventhSourceFamily.copositive hn physical h auxiliary
  | routed certificate => exact SeventhSourceFamily.routed_moment hn certificate h
  | elementaryGram physical auxiliary =>
      exact PairedSourceFamily.of_single auxiliary (FramedSourceFamily.elementary hn physical h)
  | elementaryRouted certificate => exact PairedSourceFamily.routed_moment hn certificate h
  | moment physical lp auxiliary =>
      have hv : physical.analyticCheck (upperRadiusQ^2) = true ∧ lp.check = true ∧
          (lp.cap = physical.normalizedCap ∧ ∀ i j, lp.matrix i j = physical.matrix i j) := by
        simpa only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h
      intro R C hcount frame hframe source paths same
      exact SeventhSourceFamily.moment hn physical hv.1 lp hv.2.1 hv.2.2.1 hv.2.2.2 auxiliary
        C hcount frame hframe source paths same
  | elementaryMoment physical lp auxiliary =>
      have hv : physical.analyticCheck (upperRadiusQ^2) = true ∧ lp.check = true ∧
          (lp.cap = physical.normalizedCap ∧ ∀ i j, lp.matrix i j = physical.matrix i j) := by
        simpa only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h
      apply PairedSourceFamily.of_single auxiliary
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
end DiskCovering.N27.PhaseClosure.CompactSourcesKernel
