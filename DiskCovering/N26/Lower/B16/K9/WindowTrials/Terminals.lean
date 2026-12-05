module

public import DiskCovering.N26.Lower.B16.K9.WindowTrials.Catalog
public import DiskCovering.N26.Lower.B16.CorePaths.Catalog
public import DiskCovering.N26.Lower.B16.CoreArea.Catalog

@[expose] public section

namespace DiskCovering.N26.Residual.B16NineWindowTrials
open Classification Classification.Uniform Classification.ActualCentral B16Ring B16Uniform B16TrialWindows
open CentralRootBlock TwoLayerBoundaryCount

def stopped (w : List Nat) (fs : Metric.Faces) : Bool :=
  ((!Metric.consistent fs || B16CoreArea.certificates.any (fun p => present p.packet fs)) ||
    B16CorePaths.certificates.any (fun p => p.fits fs)) || catalog.any (fun p => p.fits w fs)

theorem necessary {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=16) (cut : Fin A.rim.size) (s9 : A.rim.size=9)
    (full : originalBlock A.root=interiorSites D.center)
    (single : CentralBarrier.deepSites D.center={A.root.val}) (cap : R≤workingUpper) :
    stopped (word D A hb cut) (B16Caps.Fans.network (B16Caps.Fans.fan D hb A full cut)
      (centralCode D A hb cut))≠true := by
  obtain ⟨T,_⟩ := B16Caps.Fans.realization D A hb full cut cap hm (by omega)
  intro yes
  rcases Bool.or_eq_true_iff.mp yes with cheap|linear
  · rcases Bool.or_eq_true_iff.mp cheap with small|paths
    · rcases Bool.or_eq_true_iff.mp small with impossible|charge
      · rw [Metric.actual_consistent T cap] at impossible
        exact Bool.noConfusion (show false=true from impossible)
      · obtain ⟨p,inBook,hit⟩ := List.any_eq_true.mp charge
        obtain ⟨b,_,mem⟩ := List.mem_flatMap.mp inBook
        exact B16CoreArea.sound p (B16CoreArea.valid_price b.code b.certified p mem) T hit cap
    · obtain ⟨p,inBook,hit⟩ := List.any_eq_true.mp paths
      obtain ⟨b,_,mem⟩ := List.mem_flatMap.mp inBook
      exact B16CorePaths.sound T p (B16CorePaths.valid_price b.code b.passed p mem) hit cap
  · obtain ⟨p,mem,hit⟩ := List.any_eq_true.mp linear
    exact original_rows D A hm hb cut s9 full single cap _ mem hit

end DiskCovering.N26.Residual.B16NineWindowTrials
