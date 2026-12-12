module

public import DiskCovering.N26.Lower.B16.TrialWindows.Catalog

@[expose] public section

namespace DiskCovering.N26.Lower.B16.TrialWindows.Residual.B16TrialWindows
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Candidate DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral Ring.Residual.B16Ring Uniform.Residual.B16Uniform DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier

def available (w : List Nat) (core : Nat) (fan : List (List Nat)) :=
  catalog.any fun s => s.fits w (Caps.Residual.B16Caps.Fans.network fan core)

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hm : D.m=26) (hb : D.B=16) (full : originalBlock A.root=interiorSites D.center)
  (cut : Fin A.rim.size) (cap : R≤workingUpper)

include cap hm hb full in
theorem actual_absent (s9 : A.rim.size=9) (single : deepSites D.center={A.root.val}) :
    available (word D A hb cut) (centralCode D A hb cut) (Caps.Residual.B16Caps.Fans.fan D hb A full cut)≠true := by
  intro hit
  obtain ⟨s,mem,found⟩ := List.any_eq_true.mp hit
  obtain ⟨T,lab⟩ := Caps.Residual.B16Caps.Fans.realization D A hb full cut cap hm (by omega)
  have root : T.label (modCenter 25)=A.root.val := by
    rw [lab]
    have neg : ¬(A.rim.size=8 ∧ (originalBlock A.root).card=10) := by omega
    have out : ¬(25<16+A.rim.size) := by omega
    simp [label,modCenter,out,neg]
  have eccentric := (div_lt_iff₀ workingUpper_pos).mp (singleton_eccentricity D cap single).2
  have cost : (5-1/workingUpper)*workingUpper=5*workingUpper-1 := by field_simp
  rw [cost] at eccentric
  apply system_excludes s T cap _ _ (certified mem) found
  simpa only [root] using eccentric.le

end
end DiskCovering.N26.Lower.B16.TrialWindows.Residual.B16TrialWindows
