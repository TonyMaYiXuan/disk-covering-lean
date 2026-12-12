module

public import DiskCovering.N30.Lower.B18.K9.Shell.Positive.Exit
public import DiskCovering.N30.Lower.B18.K9.Shell.Long.Exit

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineNecessary

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.Dominant.Triangle
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (hk : P.size=9) (whole : originalBlock M.root=interiorSites M.diagram.center) (hb : M.diagram.B=18)

include P hk whole hb in
/-- Every physical nine-shell diagram has one of the two unequal deep fans
or the equal fan, with its original orientation and boundary cut. -/
theorem excluded (hm : M.diagram.m=30) : False:=by
  rcases physical_markings M P hk hb hm whole with h | h | h
  · exact h.elim fun T => DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineFront.excluded M P hk whole hb false T hm
  · exact h.elim fun T => DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineFront.excluded M P hk whole hb true T hm
  · exact h.elim fun T => by
      by_cases long : ears M.diagram=0 ∧ ∃h a b : Fin 9,h≠a ∧ h≠b ∧ a<b ∧
          ∀i,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i=Long.B18Actual.NineLong.form h a b i
      · obtain ⟨zero,h,a,b,ha,hb',order,word⟩:=long
        exact Long.B18Actual.NineLong.original M P hk whole hb T zero h a b ha hb' order word
      · exact Positive.B18Actual.NinePositiveExit.excluded T whole hm hb

end DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineNecessary
