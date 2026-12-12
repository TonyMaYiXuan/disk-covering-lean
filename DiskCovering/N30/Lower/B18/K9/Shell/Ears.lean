module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Exit
public import DiskCovering.N30.Lower.B18.K9.Shell.Chart

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineEars

open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile

variable {ρ : ℝ} (M : StrictModel ρ)

/-- The two-ear branch is impossible on the original nine-shell diagram. -/
theorem excluded (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (two : ears M.diagram=2) (P : Data M.diagram.center (originalBlock M.root))
    (whole : originalBlock M.root=interiorSites M.diagram.center) (hk : P.size=9)
    (deep : (deepSites M.diagram.center).card=3) : False :=
  Ears.NinePath.Ring.nine_no_two M hm hb two P whole hk deep

/-- The original owner circle of a competing eighteen-owner diagram has at most one ear. -/
theorem at_most_one (hm : M.diagram.m=30) (hb : M.diagram.B=18) : ears M.diagram≤1 :=
  Ears.NinePath.Ring.at_most_one M hm hb

/-- Each nine-shell disk in the physical split now supplies an unconditional complete chart. -/
theorem chart (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=9)
    (whole : originalBlock M.root=interiorSites M.diagram.center) :
    Nonempty (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineChart.Data M P hk whole hb) :=
  DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineChart.exists_actual M P hk whole hb hm (at_most_one M hm hb)

end DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineEars
