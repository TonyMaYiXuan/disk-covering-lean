module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroCutFaces
public import DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeCentral
public import DiskCovering.N30.Lower.B18.Caps.Quad.Outer
meta import DiskCovering.N30.Lower.B17.Rings.RingMesh
meta import DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeCentral

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedSixCap
open Rings.RingMesh Unmarked.ZeroTaxPhysical Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps
open Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B18.Planar.B18Actual
open scoped Fin.NatCast

def test (fs : Cells) (s : Motion 10) (w : Code 10) := decide
  (DiskCovering.N30.Lower.B17.MarkedEars.MarkedTipMarket.shellCell s 0∈fs ∧ walked w 9=15 ∧ walked w 2=4)

private def atOwner (a : Fin 17) (b : Bool) (i : Fin 17) := if b then a-i else a+i
private def beginAt (b : Bool) : Fin 17:=if b then 4 else 15
private def endAt (b : Bool) : Fin 17:=if b then 15 else 4
private def offset (b : Bool) : ℕ:=if b then 3 else 2
private def mark (b : Bool) : Fin 17:=if b then 1 else 0
private def afterMark (b : Bool) : Fin 17:=if b then 0 else 1
private def leftSlot (b : Bool) : Fin 10:=if b then 1 else 8
private def rightSlot (b : Bool) : Fin 10:=if b then 8 else 1

private theorem ownerIndices : ∀(a : Fin 17) (b : Bool),
    atOwner a b (beginAt b)+6=atOwner a b (endAt b) ∧
    atOwner a b (beginAt b)+(offset b:Fin 17)=atOwner a b (mark b) ∧
    atOwner a b (beginAt b)+(offset b+1:Nat)=atOwner a b (afterMark b) ∧ offset b<6:=by native_decide

private theorem shellIndices : ∀(x : Fin 10) (b : Bool),let q:Motion 10:=⟨x,b⟩
    let r:=x-1
    ({q.site (leftSlot b),q.site (leftSlot b+1)}:Finset _ )={r+(-1),r+0} ∧
    ({q.site (rightSlot b),q.site (rightSlot b+1)}:Finset _ )={r+2,r+(2+1)} ∧
    ({q.site 9,q.site 1}:Finset _)={r+0,r+2}:=by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=10) (hm:M.diagram.m=30) (hb:M.diagram.B=17) (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hb in
private theorem outside (ear:ears D=1) (i : Fin M.diagram.B) (W : Classification.ThreeEdge.Cut D i (path D i 6))
    (t : Fin M.diagram.B) (tm:t∈steps D i 6) (original:face D t∈layer D (Q D) 0) :
    ∀z∉steps D i 6,face D z∈layer D (Q D) 1:=by
  intro z off
  apply B18.Caps.Quad.B18Actual.QuadOuter.mixed_edge D
  intro pure
  obtain ⟨f,eq⟩:=Finset.card_eq_one.mp ear
  have same:face D z=face D t:=by
    have old:=(pure_iff D (face D z)).mp pure
    rw [eq,Finset.mem_singleton] at old original
    exact old.trans original.symm
  have side:=Classification.ThreeEdge.boundary_face_side D W (show 6≤M.diagram.B by omega)
  apply off
  apply (side z).mp
  rw [same]
  exact (side t).mpr tm

include hm hb whole in
theorem forbidden (ear:ears D=1) (u q s : Motion 10) (rel:∀j,q.site j=u.site (s.site j))
    {fs : Cells} {inside : Fin 13→Fin M.diagram.m} (N : Network M P hk u fs inside)
    (w : Code 10) (mesh : Mesh M P hk hb q w) (tag:w.ear=some (0,0)) :
    test fs s w=false:=by
  cases yes:test fs s w with
  | false=>rfl
  | true=>
    exfalso
    obtain ⟨tip,ww9,ww2⟩:=of_decide_eq_true yes
    let r:=q.start-1
    let sh (a:Fin 10):=P.vertex (a.cast hk.symm)
    let o:=owner M P hk hb q
    let own (a:Fin 17):=(shift M P hk hb q a).cast hb.symm
    let i:=own (beginAt q.back)
    have co:=ownerIndices (entry M P hk hb q 0) q.back
    have castEq (a:ℕ) (v:Fin 17)
        (e:atOwner (entry M P hk hb q 0) q.back (beginAt q.back)+(a:Fin 17)=
          atOwner (entry M P hk hb q 0) q.back v):path D i a=own v:=by
      apply Fin.ext
      simpa only [own,Fin.val_cast] using congrArg Fin.val ((Rings.RingMesh.path_cast M hb i a).trans (by simpa [i,own,shift,atOwner] using e))
    have finish:=castEq 6 _ co.1
    have markStart:=castEq (offset q.back) _ co.2.1
    have markEnd:=castEq (offset q.back+1) _ co.2.2.1
    have rr:=shellIndices q.start q.back
    have rev (j:Fin 10) :
        (Unmarked.Model.ZeroFaceSign.rimFace M P hk q j).val=
        ({q.site j,q.site (j+1)}:Finset _).image sh ∪ {o (walked w (j.val+1))}:=by
      rw [Unmarked.ZeroLocal.rim_labels M P hk hb q w mesh]
      simp only [Unmarked.ZeroLocal.names,Unmarked.ZeroLocal.rim,Finset.image_insert,Finset.image_singleton,
        Unmarked.ZeroLocal.ownName,Unmarked.ZeroLocal.rimName,Unmarked.Model.ZeroFaceSign.vertex,receiver,Finset.insert_union,
        Finset.singleton_union,sh,o]
    have wl:walked w ((leftSlot q.back).val+1)=beginAt q.back:=by cases b:q.back <;> simp [leftSlot,beginAt,ww9,ww2]
    have wr:walked w ((rightSlot q.back).val+1)=endAt q.back:=by cases b:q.back <;> simp [rightSlot,endAt,ww9,ww2]
    obtain ⟨F,_,raw⟩:=N.original _ tip
    have inFace (j:Fin 10) (mem:(s.site j).val∈DiskCovering.N30.Lower.B17.MarkedEars.MarkedTipMarket.shellCell s 0):
        sh (q.site j)∈F.val:=by
      change P.vertex (receiver hk q j)∈F.val
      rw [raw,receiver,rel]
      change P.vertex (receiver hk u (s.site j))∈_
      rw [←N.shallow]
      exact Finset.mem_image_of_mem _ mem
    have m0:=inFace 9 (by simp [DiskCovering.N30.Lower.B17.MarkedEars.MarkedTipMarket.shellCell])
    have m1:=inFace 1 (by simp [DiskCovering.N30.Lower.B17.MarkedEars.MarkedTipMarket.shellCell])
    have pair : ({r+0,r+2}:Finset _).image sh⊆F.val:=by
      rw [←rr.2.2];simpa [Finset.insert_subset_iff] using And.intro m0 m1
    have rod:VoronoiAdjacent M.diagram.center (sh (r+0)) (sh (r+2)):=by
      have different:∀x:Fin 10,x+0≠x+2:=by decide
      apply Classification.ShortCaps.original_pair D (f:=F)
      · intro h
        exact different r (Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val (P.vertex.injective h)))
      · exact pair (Finset.mem_image_of_mem _ (by simp))
      · exact pair (Finset.mem_image_of_mem _ (by simp))
    apply Unmarked.ZeroCutFaces.actual_local M P whole (Or.inl rfl) hk hm hb r 2 (Or.inl rfl)
      i 6 (by decide) (by decide) rod (Unmarked.Model.ZeroFaceSign.rimFace M P hk q (leftSlot q.back))
        (Unmarked.Model.ZeroFaceSign.rimFace M P hk q (rightSlot q.back))
    · rw [rev,rr.1,wl];simp [sh,r,B18.K10.B18Actual.TenCuts.site,B18.K10.B18Actual.TenCuts.vertex,i,own,o,owner,O]
    · rw [rev,rr.2.1,wr,finish];simp [sh,r,B18.K10.B18Actual.TenCuts.site,B18.K10.B18Actual.TenCuts.vertex,own,o,owner,O]
    · intro W
      let t:=path D i (offset q.back)
      have inc:t∈steps D i 6:=Finset.mem_image_of_mem _ (Finset.mem_range.mpr co.2.2.2)
      apply outside M hb ear i W t inc
      obtain ⟨f,ef,ep⟩:=mesh.ear 0 0 tag
      have pos:location w (0:Fin 10) 0=0:=by simp [location,walked,edgeOffset,tag]
      simp only [Fin.val_zero,pos] at ef
      have sa : Classification.B17Profile.Outer.SeventeenProfile.O D t=o (mark q.back):=congrArg M.diagram.boundary.owner markStart
      have sb : Classification.B17Profile.Outer.SeventeenProfile.O D (Classification.B17Profile.Outer.SeventeenProfile.N D t)=o (afterMark q.back):=by
        apply congrArg M.diagram.boundary.owner
        exact (path_step D i (offset q.back)).symm.trans markEnd
      have ma:O D t∈f.val:=by rw [ef,sa];cases b:q.back <;> simp [mark,o]
      have mb:O D (Classification.B17Profile.Outer.SeventeenProfile.N D t)∈f.val:=by rw [ef,sb];cases b:q.back <;> simp [afterMark,o]
      have id:=common_outer_impossible D t (boundary_labels D t).1 (boundary_labels D t).2.1 ma mb
      exact id.symm ▸ ep

end
end DiskCovering.N30.Lower.B17.MarkedEars.MarkedSixCap
