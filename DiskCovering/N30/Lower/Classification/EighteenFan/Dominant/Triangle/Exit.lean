module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Triangle.Marks
public import DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Triangle.Catalog
public import DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Path

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Triangle
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree B17Profile.SevenArc.SeventeenProfile B17Profile.SeventeenProfile B17Profile.Path.SeventeenProfile
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem five (hk : P.size=9) (hb : M.diagram.B=18) (hn : M.diagram.m=30)
    (whole : originalBlock M.root=interiorSites M.diagram.center)
    (t : M.diagram.Face) (fd : t.val=deepSites M.diagram.center)
    {x : Fin M.diagram.m} (hx : x∈t.val) : 5≤(neighbors M.diagram.center x).card:=by
  by_contra! small
  have dx : x∈deepSites M.diagram.center:=fd ▸ hx
  have lo:=interior_degree_at_least_four M.diagram.normalizedCover M.diagram.prepared.private_points x
    (mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1)
  obtain ⟨T⟩:=four M P hk hb hn whole t fd hx (by omega)
  obtain ⟨F⟩:=frame M P hk T.base hb.le whole
  obtain ⟨S⟩:=DiskCovering.N30.Lower.Classification.EighteenFan.Five.actual_roles M P hk T.base hb.le whole F
  obtain ⟨z,pin,rods⟩:=realized T F
  exact rejected (edges 1 4) S.role (source S.role) (accepted S.role)
    F.g F.t S rfl F.cap F.turn F.limit z pin rods

/-- The complete nine-shell census after excluding paths and all original
degree-four fans, independently of the exterior ear count. -/
theorem census (hk : P.size=9) (hb : M.diagram.B=18) (hn : M.diagram.m=30)
    (whole : originalBlock M.root=interiorSites M.diagram.center) :
    ∃ t : M.diagram.Face,t.val=deepSites M.diagram.center ∧
      ∃x y z : Fin M.diagram.m,t.val={x,y,z} ∧
        let d:=fun v=>(neighbors M.diagram.center v).card
        (d x=5 ∧ d y=6 ∧ d z=7) ∨ (d x=6 ∧ d y=6 ∧ d z=6):=by
  let D:=M.diagram
  let d:=fun i=>(neighbors D.center i).card
  obtain ⟨t,fd⟩:=central M P hk hb hn whole
  obtain ⟨x,y,z,xy,xz,yz,lab⟩:=Finset.card_eq_three.mp t.card
  have X : x∈t.val:=by rw [lab];simp
  have Y : y∈t.val:=by rw [lab];simp
  have Z : z∈t.val:=by rw [lab];simp
  have lo (i : Fin D.m) (mem : i∈t.val) : 5≤d i:=five M P hk hb hn whole t fd mem
  have hi (i : Fin D.m) (mem : i∈t.val) : d i≤7:=DiskCovering.N30.Lower.Classification.EighteenFan.Five.triangle_seven M P hk hb hn whole t fd i mem
  have a:=lo x X;have b:=lo y Y;have c:=lo z Z
  have a':=hi x X;have b':=hi y Y;have c':=hi z Z
  have edge : edgeCount D x y z=3:=by
    simp [edgeCount,DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D t xy X Y,DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D t xz X Z,
      DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D t yz Y Z]
  have sum : d x+d y+d z=18:=by
    rcases DiskCovering.N30.Lower.Classification.EighteenEar.graph M P hn hb hk whole xy xz yz (fd.symm.trans lab) with ⟨u,_⟩|⟨_,v,_⟩
    · dsimp only [D] at edge; omega
    · exact v
  have perm (i j k : Fin D.m) (h : ({x,y,z}:Finset _)={i,j,k}) : t.val={i,j,k}:=lab.trans h
  refine ⟨t,fd,?_⟩
  have ord : (d x=6 ∧ d y=6 ∧ d z=6) ∨
    (d x=5 ∧ d y=6 ∧ d z=7) ∨ (d x=5 ∧ d z=6 ∧ d y=7) ∨ (d y=5 ∧ d x=6 ∧ d z=7) ∨
    (d y=5 ∧ d z=6 ∧ d x=7) ∨ (d z=5 ∧ d x=6 ∧ d y=7) ∨ (d z=5 ∧ d y=6 ∧ d x=7):=by omega
  rcases ord with h|h|h|h|h|h|h
  · exact ⟨x,y,z,lab,Or.inr h⟩
  · exact ⟨x,y,z,lab,Or.inl h⟩
  · exact ⟨x,z,y,perm _ _ _ (by ext u;simp [or_comm]),Or.inl h⟩
  · exact ⟨y,x,z,perm _ _ _ (by ext u;simp [or_left_comm]),Or.inl h⟩
  · exact ⟨y,z,x,perm _ _ _ (by ext u;simp [or_comm,or_left_comm]),Or.inl h⟩
  · exact ⟨z,x,y,perm _ _ _ (by ext u;simp [or_comm,or_left_comm]),Or.inl h⟩
  · exact ⟨z,y,x,perm _ _ _ (by ext u;simp [or_comm,or_left_comm]),Or.inl h⟩

/-- All nine-shell competitors mark the thirteen original inner faces in one
of three clockwise orders. In particular the two orientations of the
unequal triangle are available for transport along the exterior owner ring. -/
theorem physical_markings (hk : P.size=9) (hb : M.diagram.B=18) (hn : M.diagram.m=30)
    (whole : originalBlock M.root=interiorSites M.diagram.center) :
    Nonempty (Marking M P hk 2 3) ∨ Nonempty (Marking M P hk 2 4) ∨
      Nonempty (Marking M P hk 3 3) := by
  obtain ⟨t,fd,x,y,z,labels,shape⟩ := census M P hk hb hn whole
  rcases shape with mixed|balanced
  · have mem : x ∈ t.val := by rw [labels]; simp
    rcases uneven M P hk hb hn whole t fd mem mixed.1 with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · apply Or.inr (Or.inr (equal_runs M P hk hb hn whole t fd ?_))
    intro v hv
    rw [labels,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact balanced.1
    · exact balanced.2.1
    · exact balanced.2.2

end
end DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Triangle
