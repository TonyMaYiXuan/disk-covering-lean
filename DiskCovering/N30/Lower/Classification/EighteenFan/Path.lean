module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Triangle

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B17Profile.SevenArc.SeventeenProfile B17Profile.SeventeenProfile B17Profile.Path.SeventeenProfile B16Profile.SixteenProfile.Rim DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- Each leaf of the genuine three-deep path has degree at most seven. Its
two complementary triangles are exactly the two sides of its sole deep edge. -/
theorem path_charge (hk : P.size=9) (hb : M.diagram.B=18) (hn : M.diagram.m=30)
    (whole : originalBlock M.root=interiorSites M.diagram.center)
    {x y z : Fin M.diagram.m} (dx : x∈deepSites M.diagram.center)
    (dy : y∈deepSites M.diagram.center) (dz : z∈deepSites M.diagram.center)
    (xy : VoronoiAdjacent M.diagram.center x y) (yz : VoronoiAdjacent M.diagram.center y z)
    (xz : x≠z) (no : ¬VoronoiAdjacent M.diagram.center x z) (R : OriginalRim M P hk) :
    (border R.W R.T x).card≤2 ∧ (fiber M P R.W x).card+2=(neighbors M.diagram.center x).card := by
  let D:=M.diagram
  have free:=DiskCovering.N30.Lower.Classification.EighteenEar.no_shell_face M P hk hb.le whole
  have total:=owner_partition D
  rw [←whole] at total
  have count : (originalBlock M.root).card=12:=by dsimp only [D] at total; omega
  have four : (residue M P R.W).card=4:=by rw [residue_eq R free];exact DiskCovering.N30.Lower.Classification.EighteenEar.residual_four M P hk hb.le whole count
  obtain ⟨split,_,A,_⟩:=path_of_four M P R.W four dx dy dz xy yz xz no
  obtain ⟨two,_⟩:=path_leaf R.W R.T dx dy xy xz no split
  have inc:=incidence_of_injective M P R.W (faithful R whole free) dx
  have eq : (residue M P R.W).filter (fun f=>x∈f.val)=pair D x y:=by
    ext f;rw [Finset.mem_filter,split,Finset.mem_union]
    refine ⟨fun h=>h.1.elim id (fun b=>(no (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f xz h.2 (Finset.mem_filter.mp b).2.2)).elim),
      fun a=>⟨Or.inl a,(Finset.mem_filter.mp a).2.1⟩⟩
  rw [eq,A] at inc
  exact ⟨two,inc⟩

theorem path_leaf_degree (hk : P.size=9) (hb : M.diagram.B=18) (hn : M.diagram.m=30)
    (whole : originalBlock M.root=interiorSites M.diagram.center)
    {x y z : Fin M.diagram.m} (dx : x∈deepSites M.diagram.center)
    (dy : y∈deepSites M.diagram.center) (dz : z∈deepSites M.diagram.center)
    (xy : VoronoiAdjacent M.diagram.center x y) (yz : VoronoiAdjacent M.diagram.center y z)
    (xz : x≠z) (no : ¬VoronoiAdjacent M.diagram.center x z) :
    (neighbors M.diagram.center x).card≤7 := by
  have free:=DiskCovering.N30.Lower.Classification.EighteenEar.no_shell_face M P hk hb.le whole
  obtain ⟨R⟩:=original M P hk whole free
  obtain ⟨two,charge⟩:=path_charge M P hk hb hn whole dx dy dz xy yz xz no R
  have cap:=at_most_five R hb.le whole x two
  omega

end
end DiskCovering.N30.Lower.Classification.EighteenFan
