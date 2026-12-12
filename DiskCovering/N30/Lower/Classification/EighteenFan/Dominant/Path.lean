module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Catalog

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Dominant
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree B17Profile.SevenArc.SeventeenProfile B17Profile.SeventeenProfile B17Profile.Path.SeventeenProfile
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem no_path (hk : P.size=9) (hb : M.diagram.B=18) (hn : M.diagram.m=30)
    (whole : originalBlock M.root=interiorSites M.diagram.center)
    {x y z : Fin M.diagram.m} (deep : deepSites M.diagram.center={x,y,z})
    (xy : VoronoiAdjacent M.diagram.center x y) (yz : VoronoiAdjacent M.diagram.center y z)
    (xz : x≠z) (no : ¬VoronoiAdjacent M.diagram.center x z) : False:=by
  have fail {s : DiskCovering.N30.Lower.Classification.EighteenFan.Capped.Rest} (T : DiskCovering.N30.Lower.Classification.EighteenFan.Bands.MarkedRuns M P hk (DiskCovering.N30.Lower.Classification.EighteenFan.Capped.originalColour s) (DiskCovering.N30.Lower.Classification.EighteenFan.Capped.originalPort s)) : False:=by
    obtain ⟨F⟩:=frame M P hk T.base hb.le whole
    obtain ⟨S⟩:=DiskCovering.N30.Lower.Classification.EighteenFan.Five.actual_roles M P hk T.base hb.le whole F
    obtain ⟨v,pin,rods⟩:=DiskCovering.N30.Lower.Classification.EighteenFan.Bands.realize T F
    exact rejected (network s) S.role (source s S.role) (accepted s S.role)
      F.g F.t S rfl F.cap F.turn F.limit v pin rods
  rcases le_total (neighbors M.diagram.center x).card (neighbors M.diagram.center z).card with first|last
  · obtain ⟨s,T,_,_,_⟩:=DiskCovering.N30.Lower.Classification.EighteenFan.Capped.original M P hk hb hn whole deep xy yz xz no first
    exact fail T
  · have back : deepSites M.diagram.center={z,y,x}:=by rw [deep];ext v;simp [or_comm,or_left_comm]
    obtain ⟨s,T,_,_,_⟩:=DiskCovering.N30.Lower.Classification.EighteenFan.Capped.original M P hk hb hn whole back yz.symm xy.symm xz.symm (fun e=>no e.symm) last
    exact fail T

/-- Every surviving nine-shell original diagram has its three true deep
sites as one common face, for both zero and one exterior ear. -/
theorem central (hk : P.size=9) (hb : M.diagram.B=18) (hn : M.diagram.m=30)
    (whole : originalBlock M.root=interiorSites M.diagram.center) :
    ∃ t : M.diagram.Face,t.val=deepSites M.diagram.center:=by
  let D:=M.diagram
  have sub : shellSites D.center⊆interiorSites D.center:=fun _ h=>(Finset.mem_filter.mp h).1
  have size : P.size=(shellSites D.center).card := by
    have hcard : (originalBlock M.root∩shellSites M.diagram.center).card=(shellSites D.center).card := by
      rw [whole,Finset.inter_eq_right.mpr sub]
    exact P.size_eq_shell_card.trans hcard
  have total:=owner_partition D
  have hB : D.B=18:=hb
  have hm : D.m=30:=hn
  have card : (deepSites D.center).card=3:=by rw [deepSites,Finset.card_sdiff_of_subset sub];omega
  obtain ⟨x,y,z,xy,xz,yz,deep⟩:=Finset.card_eq_three.mp card
  rcases DiskCovering.N30.Lower.Classification.EighteenEar.graph M P hn hb hk whole xy xz yz deep with ⟨n,_⟩|⟨_,_,f⟩
  · exfalso
    have X : deepSites D.center={y,x,z}:=by rw [deep];ext v;simp [or_left_comm]
    have Z : deepSites D.center={x,z,y}:=by rw [deep];ext v;simp [or_comm]
    by_cases a : VoronoiAdjacent M.diagram.center x y <;> by_cases b : VoronoiAdjacent M.diagram.center y z <;>
      by_cases c : VoronoiAdjacent M.diagram.center x z
    all_goals first | exact no_path M P hk hb hn whole deep a b xz c
                    | exact no_path M P hk hb hn whole X a.symm c yz b
                    | exact no_path M P hk hb hn whole Z c b.symm xy a
                    | simp [edgeCount,a,b,c] at n
  · exact f

end
end DiskCovering.N30.Lower.Classification.EighteenFan.Dominant
