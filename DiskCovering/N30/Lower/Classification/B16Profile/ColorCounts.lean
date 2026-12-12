module

public import DiskCovering.N30.Lower.Classification.B16Profile.OnePairing

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B17Profile.Path.SeventeenProfile B17Profile.SeventeenProfile B17Profile.SevenArc.SeventeenProfile B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root)) (W : Word M P)

def fiber (w : Fin M.diagram.m) := Finset.univ.filter (fun i : Index M P=>W.apex i=w)

theorem incidence_of_injective (inj : Function.Injective W.inner) {w : Fin M.diagram.m} (dw : w∈deepSites M.diagram.center) :
    (fiber M P W w).card+((residue M P W).filter (fun f=>w∈f.val)).card=(neighbors M.diagram.center w).card := by
  let D:=M.diagram
  let F:=fiber M P W w
  let T:=F.image W.inner
  let V:=(residue M P W).filter (fun f=>w∈f.val)
  have eq : T∪V=DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center w:=by
    ext f
    rw [Finset.mem_union,mem_star]
    constructor
    · rintro (a|b)
      · obtain ⟨i,h,rfl⟩:=Finset.mem_image.mp a
        have same:=(Finset.mem_filter.mp h).2
        rw [W.labels,←same]; simp
      · exact (Finset.mem_filter.mp b).2
    · intro mem
      by_cases h : f∈fans M P W
      · left; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
        have inside:=Finset.mem_inter.mpr ⟨mem,dw⟩
        rw [inner_deep M P W i,Finset.mem_singleton] at inside
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside.symm⟩)
      · right
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨at_deep D dw mem,fun a=>
          (Finset.mem_union.mp a).elim (fun ss=>(Finset.mem_sdiff.mp dw).2 ((Finset.mem_filter.mp ss).2 mem)) h⟩,mem⟩
  have dis : Disjoint T V:=by
    apply Finset.disjoint_left.mpr
    intro f ft fv; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ft
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp fv).1).2
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have total:=congrArg Finset.card eq
  rw [Finset.card_union_of_disjoint dis,star_card D.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp dw).1)] at total
  change (F.image W.inner).card+V.card=_ at total
  simpa only [Finset.card_image_of_injective _ inj] using total

theorem incidence (hk : P.size=10) {w : Fin M.diagram.m} (dw : w∈deepSites M.diagram.center) :
    (fiber M P W w).card+((residue M P W).filter (fun f=>w∈f.val)).card=(neighbors M.diagram.center w).card :=
  incidence_of_injective M P W (inner_injective M P W hk) dw

theorem triangle_frequency_of_four (fourFaces : (residue M P W).card=4) (hk : P.size=10) {x y z : Fin M.diagram.m}
    (xy : x≠y) (xz : x≠z) (yz : y≠z) (deep : deepSites M.diagram.center={x,y,z}) (K : B17Profile.Marked.SeventeenProfile.Patch M.diagram x y z)
    {w : Fin M.diagram.m} (dw : w∈deepSites M.diagram.center) :
    (fiber M P W w).card+3=(neighbors M.diagram.center w).card := by
  obtain ⟨all,tl,tm,tr,lm,lr,mr⟩:=triangle_of_four M P W fourFaces xy xz yz deep K
  have every:=(incidence M P W hk dw)
  have bill : ((residue M P W).filter (fun f=>w∈f.val)).card=3:=by
    rw [all]
    have wt : w∈K.t.val:=K.central.symm ▸ (deep ▸ dw)
    rw [deep] at dw
    rcases (show w=x ∨ w=y ∨ w=z by simpa only [Finset.mem_insert,Finset.mem_singleton] using dw) with rfl|rfl|rfl <;>
      simp [Finset.filter_insert,Finset.filter_singleton,wt,K.left.1,K.left.2.1,K.left.2.2,K.middle.1,K.middle.2.1,K.middle.2.2,
        K.right.1,K.right.2.1,K.right.2.2,tl,tm,tr,lm,lr,mr]
  rwa [bill] at every

theorem triangle_frequency (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10) {x y z : Fin M.diagram.m}
    (xy : x≠y) (xz : x≠z) (yz : y≠z) (deep : deepSites M.diagram.center={x,y,z}) (K : B17Profile.Marked.SeventeenProfile.Patch M.diagram x y z)
    {w : Fin M.diagram.m} (dw : w∈deepSites M.diagram.center) :
    (fiber M P W w).card+3=(neighbors M.diagram.center w).card :=
  triangle_frequency_of_four M P W (four M P W hn hb whole hk) hk xy xz yz deep K dw

theorem path_frequency (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10) {x y z : Fin M.diagram.m}
    (dx : x∈deepSites M.diagram.center) (dy : y∈deepSites M.diagram.center) (dz : z∈deepSites M.diagram.center)
    (xy : VoronoiAdjacent M.diagram.center x y) (yz : VoronoiAdjacent M.diagram.center y z)
    (xz : x≠z) (no : ¬VoronoiAdjacent M.diagram.center x z) :
    (fiber M P W x).card+2=(neighbors M.diagram.center x).card ∧
    (fiber M P W y).card+4=(neighbors M.diagram.center y).card ∧
    (fiber M P W z).card+2=(neighbors M.diagram.center z).card := by
  let D:=M.diagram
  obtain ⟨all,dis,ca,cb⟩:=path M P W hn hb whole hk dx dy dz xy yz xz no
  let A:=pair D x y
  let B:=pair D y z
  let V:=residue M P W
  have noBoth (f : D.Face) (a : x∈f.val) (b : z∈f.val) : False:=no (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f xz a b)
  have X : V.filter (fun f=>x∈f.val)=A:=by
    ext f; rw [Finset.mem_filter,show V=A∪B from all,Finset.mem_union]
    exact ⟨fun h=>h.1.elim id (fun b=>(noBoth f h.2 (Finset.mem_filter.mp b).2.2).elim),
      fun a=>⟨Or.inl a,(Finset.mem_filter.mp a).2.1⟩⟩
  have Y : V.filter (fun f=>y∈f.val)=V:=by
    ext f; rw [Finset.mem_filter]
    refine ⟨And.left,fun h=>⟨h,?_⟩⟩
    rw [show V=A∪B from all,Finset.mem_union] at h
    exact h.elim (fun a=>(Finset.mem_filter.mp a).2.2) (fun b=>(Finset.mem_filter.mp b).2.1)
  have Z : V.filter (fun f=>z∈f.val)=B:=by
    ext f; rw [Finset.mem_filter,show V=A∪B from all,Finset.mem_union]
    exact ⟨fun h=>h.1.elim (fun a=>(noBoth f (Finset.mem_filter.mp a).2.1 h.2).elim) id,
      fun b=>⟨Or.inr b,(Finset.mem_filter.mp b).2.2⟩⟩
  have A':=incidence M P W hk dx
  have B':=incidence M P W hk dy
  have C':=incidence M P W hk dz
  change _+(V.filter (fun f=>x∈f.val)).card=_ at A'
  change _+(V.filter (fun f=>y∈f.val)).card=_ at B'
  change _+(V.filter (fun f=>z∈f.val)).card=_ at C'
  rw [X,show A.card=2 from ca] at A'
  rw [Y,show V.card=4 from four M P W hn hb whole hk] at B'
  rw [Z,show B.card=2 from cb] at C'
  exact ⟨A',B',C'⟩

theorem tour_frequency {r : ℕ} (T : Tour (DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell.tips M P) r) (w : Fin M.diagram.m) :
    (Finset.univ.filter (fun j : Fin r=>W.apex (index T j)=w)).card=(fiber M P W w).card := by
  let U:=Finset.univ.filter (fun j : Fin r=>W.apex (index T j)=w)
  have e : U.image (index T)=fiber M P W w:=by
    ext i; constructor
    · rintro h; obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
    · intro h; obtain ⟨j,rfl⟩:=(index_bijective T).2 i
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩)
  rw [←e,Finset.card_image_of_injective _ (index_bijective T).1]

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim
