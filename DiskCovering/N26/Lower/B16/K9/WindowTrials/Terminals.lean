module

public import DiskCovering.N26.Lower.B16.K9.WindowTrials.Catalog
public import DiskCovering.N26.Lower.B16.CorePaths.Catalog
public import DiskCovering.N26.Lower.B16.CoreArea.Catalog

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.WindowTrials.Residual.B16NineWindowTrials
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral Ring.Residual.B16Ring Uniform.Residual.B16Uniform TrialWindows.Residual.B16TrialWindows
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

def stopped (w : List Nat) (fs : Ring.Residual.B16Ring.Metric.Faces) : Bool :=
  ((!Ring.Residual.B16Ring.Metric.consistent fs || CoreArea.Residual.B16CoreArea.certificates.any (fun p => present p.packet fs)) ||
    CorePaths.Residual.B16CorePaths.certificates.any (fun p => p.fits fs)) || catalog.any (fun p => p.fits w fs)

theorem necessary {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=16) (cut : Fin A.rim.size) (s9 : A.rim.size=9)
    (full : originalBlock A.root=interiorSites D.center)
    (single : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center={A.root.val}) (cap : R≤workingUpper) :
    stopped (word D A hb cut) (Caps.Residual.B16Caps.Fans.network (Caps.Residual.B16Caps.Fans.fan D hb A full cut)
      (centralCode D A hb cut))≠true := by
  obtain ⟨T,_⟩ := Caps.Residual.B16Caps.Fans.realization D A hb full cut cap hm (by omega)
  intro yes
  rcases Bool.or_eq_true_iff.mp yes with cheap|linear
  · rcases Bool.or_eq_true_iff.mp cheap with small|paths
    · rcases Bool.or_eq_true_iff.mp small with impossible|charge
      · rw [Ring.Residual.B16Ring.Metric.actual_consistent T cap] at impossible
        exact Bool.noConfusion (show false=true from impossible)
      · obtain ⟨p,inBook,hit⟩ := List.any_eq_true.mp charge
        obtain ⟨b,_,mem⟩ := List.mem_flatMap.mp inBook
        exact CoreArea.Residual.B16CoreArea.sound p (CoreArea.Residual.B16CoreArea.valid_price b.code b.certified p mem) T hit cap
    · obtain ⟨p,inBook,hit⟩ := List.any_eq_true.mp paths
      obtain ⟨b,_,mem⟩ := List.mem_flatMap.mp inBook
      exact CorePaths.Residual.B16CorePaths.sound T p (CorePaths.Residual.B16CorePaths.valid_price b.code b.passed p mem) hit cap
  · obtain ⟨p,mem,hit⟩ := List.any_eq_true.mp linear
    exact original_rows D A hm hb cut s9 full single cap _ mem hit

end DiskCovering.N26.Lower.B16.K9.WindowTrials.Residual.B16NineWindowTrials
