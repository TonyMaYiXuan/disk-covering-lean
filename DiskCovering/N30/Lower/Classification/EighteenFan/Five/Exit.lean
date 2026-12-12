module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Five.Physical
meta import DiskCovering.N30.Lower.Classification.EighteenFan.Five.Physical

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Five
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree B17Profile.SevenArc.SeventeenProfile B17Profile.SeventeenProfile B17Profile.Path.SeventeenProfile B16Profile.SixteenProfile.Rim
open scoped BigOperators
noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)} {hk : P.size=9}
private theorem mask : ∀ a : Fin 9→Bool,4<(marked a).card → (switches a).card≤2 →
    ∃ k : Fin 9,∀ j : Fin 5,a (k+atIndex (slot j))=true := by native_decide

theorem at_most_four (R : OriginalRim M P hk) (hb : M.diagram.B≤18) (whole : originalBlock M.root=interiorSites M.diagram.center)
    (x : Fin M.diagram.m) (two : (border R.W R.T x).card≤2) : (fiber M P R.W x).card≤4 := by
  let w:=fun i=>decide (R.W.apex (index R.T i)=x)
  have cuts : switches w=border R.W R.T x:=by
    ext i
    simp only [switches,border,Finset.mem_filter,Finset.mem_univ,true_and,w]
    by_cases a : R.W.apex (index R.T i)=x <;> by_cases b : R.W.apex (index R.T (finRotate 9 i))=x <;> simp [*]
  have how : (marked w).card=(fiber M P R.W x).card:=by
    simpa only [marked,w,decide_eq_true_eq] using tour_frequency M P R.W R.T x
  by_contra! many
  obtain ⟨k,all⟩:=mask w (how.symm ▸ many) (cuts.symm ▸ two)
  apply forbidden M P hk (R.T.site k) hb whole x
  intro j
  have e : R.W.apex (index R.T (k+atIndex (slot j)))=x:=of_decide_eq_true (all j)
  have lab:=consecutive R.W R.T (k+atIndex (slot j))
  rw [e,R.inner] at lab
  have site : DiskCovering.N30.Lower.Classification.TwoFanTours.index hk (R.T.site k) (atIndex (slot j))=R.T.site (k+atIndex (slot j)):=by
    rw [R.site,R.site];simp [DiskCovering.N30.Lower.Classification.TwoFanTours.index]
  rw [faceAt,site]
  change x∈(P.insideFace (index R.T (k+atIndex (slot j))).val).val
  rw [lab];simp

variable (M P)
theorem triangle_seven (hk : P.size=9) (hb : M.diagram.B=18) (hn : M.diagram.m=30)
    (whole : originalBlock M.root=interiorSites M.diagram.center)
    (t : M.diagram.Face) (fd : t.val=deepSites M.diagram.center)
    (v : Fin M.diagram.m) (hv : v∈t.val) : (neighbors M.diagram.center v).card≤7 := by
  obtain ⟨R⟩:=original M P hk whole (DiskCovering.N30.Lower.Classification.EighteenEar.no_shell_face M P hk hb.le whole)
  have c:=triangle_charge M P hk hb hn whole t fd v hv R
  have b:=at_most_four R hb.le whole v (triangle_borders R.W R.T t fd v (fd ▸ hv))
  omega

theorem leaf_six (hk : P.size=9) (hb : M.diagram.B=18) (hn : M.diagram.m=30)
    (whole : originalBlock M.root=interiorSites M.diagram.center)
    {x y z : Fin M.diagram.m} (dx : x∈deepSites M.diagram.center)
    (dy : y∈deepSites M.diagram.center) (dz : z∈deepSites M.diagram.center)
    (xy : VoronoiAdjacent M.diagram.center x y) (yz : VoronoiAdjacent M.diagram.center y z)
    (xz : x≠z) (no : ¬VoronoiAdjacent M.diagram.center x z) : (neighbors M.diagram.center x).card≤6 := by
  obtain ⟨R⟩:=original M P hk whole (DiskCovering.N30.Lower.Classification.EighteenEar.no_shell_face M P hk hb.le whole)
  obtain ⟨two,charge⟩:=path_charge M P hk hb hn whole dx dy dz xy yz xz no R
  have b:=at_most_four R hb.le whole x two
  omega

end
end DiskCovering.N30.Lower.Classification.EighteenFan.Five
