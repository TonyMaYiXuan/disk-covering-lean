module

public import DiskCovering.N26.Lower.B16.TrialWindows.Sound
public import DiskCovering.N26.Lower.B16.Caps.Realization

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.WindowTrials.Residual.B16NineWindowTrials
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral Ring.Residual.B16Ring TrialWindows.Residual.B16TrialWindows
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N26.Lower.Candidate

theorem original {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=16) (cut : Fin A.rim.size) (s9 : A.rim.size=9)
    (full : originalBlock A.root=interiorSites D.center)
    (single : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center={A.root.val}) (cap : R≤workingUpper)
    (s : System) (good : s.check=true) :
    s.fits (word D A hb cut) (Caps.Residual.B16Caps.Fans.network (Caps.Residual.B16Caps.Fans.fan D hb A full cut)
      (centralCode D A hb cut))≠true := by
  obtain ⟨T,lab⟩ := Caps.Residual.B16Caps.Fans.realization D A hb full cut cap hm (by omega)
  have deep : T.label (modCenter 25)=A.root.val := by
    rw [lab]
    have out : ¬25<16+A.rim.size := by omega
    have odd : ¬(A.rim.size=8 ∧ (originalBlock A.root).card=10) := by omega
    simp [label,modCenter,out,odd]
  have radius : length (D.center (T.label (modCenter 25)))≤5*workingUpper-1 := by
    rw [deep]
    have bound := (div_lt_iff₀ workingUpper_pos).mp (singleton_eccentricity D cap single).2
    rw [show (5-1/workingUpper)*workingUpper=5*workingUpper-1 by field_simp] at bound
    exact bound.le
  exact system_excludes s T cap radius _ good

end DiskCovering.N26.Lower.B16.K9.WindowTrials.Residual.B16NineWindowTrials
