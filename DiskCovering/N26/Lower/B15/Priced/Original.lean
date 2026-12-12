module

public import DiskCovering.N26.Lower.B15.Priced.Sound
public import DiskCovering.N26.Lower.B15.Priced.FaceMap

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Macro.Residual.B15Macro DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.N26.Lower.Minimality DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section

/-- A stored price excludes its actual cyclic word and mode on the original cover. -/
theorem excludes_actual {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=15) (cap : R≤workingUpper) (b : Fin A.rim.size)
    (p : Packet) (stored : p∈Prices.Residual.B15Priced.packets) (same : p.spec.chart.word=Minimality.NineRings.word D A hb b)
    (w : Within D A p.spec) : False := by
  have bounds := w.1
  have equality := w.2.1
  have small : A.rim.size≤10 := by omega
  have pat : p.spec.chart.pattern=⟨Minimality.NineRings.word D A hb b,0,[]⟩ := by rw [Chart.pattern,same]
  have realized : ∃ T : Realization D p.spec.chart.pattern,
      T.label=labels D A hb (A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim b)) b A.root.val := by
    rw [pat]
    exact Minimality.NineRings.realization D A hb small b A.root.val
  obtain ⟨T,lab⟩ := realized
  exact original_excludes A p T hm cap w (hb:=hb) (b:=b)
    ⟨lab,owner_form T,shell_form A hb b A.root.val small _ same T lab,
      exterior_form A hb b A.root.val small _ same T lab⟩ stored

end
end DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced
