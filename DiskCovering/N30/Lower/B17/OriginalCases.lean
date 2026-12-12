module

public import DiskCovering.N30.Lower.B17.Shape
public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineExit
public import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenExit
public import DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafElevenExit
public import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveExit
public import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenOriginalSource
public import DiskCovering.N30.Lower.B17.Whole.Ten.TenHighExit
public import DiskCovering.N30.Lower.B17.Whole.Nine.NineAngleExit
public import DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen
public import DiskCovering.N30.Lower.B17.Rings.RingMesh

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OriginalCases
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
/-- All competitors with attached original sites are excluded. A remaining
intact rim has ten or eleven vertices, at most one outer ear, and no four-step receiver. -/
theorem physical (hm : M.diagram.m=30) (hb : M.diagram.B=17) :
    ∃P : Data M.diagram.center (originalBlock M.root),Classification.OriginalShape.Shape M P ∧
      ∃ all : originalBlock M.root=Q D,(∀i,B18.Planar.B18Actual.RunGeometry.steps M P all i≤3) ∧
        ((P.size=10 ∧ (deepSites M.diagram.center).card=3 ∧ ears D≤1 ∧
            ∃v∈Q D,(neighbors M.diagram.center v).card≤5) ∨
         (P.size=11 ∧ (deepSites M.diagram.center).card=2 ∧ ears D≤1 ∧
            ∃v∈Q D,(neighbors M.diagram.center v).card≤5)) := by
  obtain ⟨P,S,_,whole|leaf⟩:=DiskCovering.N30.Lower.B17.Shape.physical M hm hb
  · obtain ⟨all,census⟩:=whole
    refine ⟨P,S,all,Rings.FourStep.steps_le_three M P all hm hb,?_⟩
    rcases census with nine|ten|eleven|twelve
    · exact (Whole.Nine.NineAngleExit.original M P all hm hb nine.1 S nine.2).elim
    · exact Or.inl ⟨ten.1,ten.2,Ears.Two.TwoEarsTen.at_most_one M P hm hb ten.1 all S,
        Whole.Ten.TenHighExit.low M P ten.1 ten.2 hm hb all S⟩
    · exact Or.inr ⟨eleven.1,eleven.2,Ears.Two.DoubleEars.eleven_no_two M P all hm hb eleven.1 S,
        Whole.Eleven.ElevenHigh.eleven_low M P eleven.1 hb hm all S⟩
    · exact (Whole.Twelve.TwelveExit.excluded M P hm hb twelve.1 all S).elim
  · obtain ⟨x,p,single,inCore,attached,_,nine|ten|eleven⟩:=leaf
    · exact (Leaves.K9.LeafNineExit.excluded M P hm hb S nine.1 nine.2 single inCore attached).elim
    · exact (Leaves.K10.LeafTenExit.excluded M P hm hb S ten.1 ten.2 single inCore attached).elim
    · exact (Leaves.Eleven.LeafElevenExit.excluded M P hm hb eleven.1 S (by rw [single,Finset.card_singleton])).elim

end
end DiskCovering.N30.Lower.B17.OriginalCases
