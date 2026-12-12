module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers.Coverage
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.EarNames

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.B18.TwoEars

variable {ρ : ℝ} (M : StrictModel ρ)

theorem nine_no_two (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (P : Data M.diagram.center (originalBlock M.root)) (whole : originalBlock M.root=Q M.diagram)
    (hk : P.size=9) (deep : (deepSites M.diagram.center).card=3) : False:=by
  obtain ⟨x,y,z,xy,xz,yz,xyz⟩:=Finset.card_eq_three.mp deep
  obtain ⟨t,center⟩:=central_face M P hm hb two whole hk xy xz yz xyz
  obtain ⟨A⟩:=two_cuts M.diagram (DiskCovering.N30.Lower.B18.OriginalEars.independent_only M hm hb).1 M.root two
  obtain ⟨C⟩:=cut_positions M P whole hm hb two hk t center A
  obtain ⟨K⟩:=core_chart C hm hb two hk t center
  obtain ⟨S⟩:=realize K hm hb two
  exact Ledgers.excluded K.legal S

/-- Among the original eighteen boundary owners of any strict thirty-disk
competitor, at most one triangular face can have three owner vertices. -/
theorem at_most_one (hm : M.diagram.m=30) (hb : M.diagram.B=18) : ears M.diagram≤1:=by
  obtain ⟨P,_,whole,h⟩:=DiskCovering.N30.Lower.B18.OneDeep.physical M hm hb
  rcases h with ⟨nine,deep⟩|⟨ten,deep⟩
  · by_contra! bad
    have bound:=DiskCovering.N30.Lower.B18.OriginalEars.at_most_two M hm hb
    exact nine_no_two M hm hb (by omega) P whole nine deep
  · obtain ⟨x,y,xy,sites⟩:=Finset.card_eq_two.mp deep
    exact TwoEars.Fan.Single.ten_at_most_one M P hm hb whole ten xy sites

end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
