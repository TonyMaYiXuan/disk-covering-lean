module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Bands.Catalog
public import DiskCovering.N30.Lower.Classification.EighteenFan.Five.Exit

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Bands
open DiskCovering.Geometry.Basic (length vsmul vsub)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.N30.Lower.Classification.TwoFanTours DiskCovering.N30.Lower.Classification.TwoFanProjection DiskCovering.N30.Lower.Classification.PhysicalRim DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=9)

structure MarkedRuns (paint : I→Fin 3) (ports : Fin 4→I) where
  base : Fin P.size
  site : Fin 3→Fin M.diagram.m
  rim : ∀ i : I,(P.insideFace (index hk base i)).val=
    {vertex P hk base i,vertex P hk base (finRotate 9 i),site (paint i)}
  port_face : ∀ j : Fin 4,∃ f : M.diagram.Face,f.val={site (leaf j),site 1,vertex P hk base (ports j)}

abbrev Marking (s : Shape) := MarkedRuns M P hk (colour s) (port s)

variable {M P hk} {paint : I→Fin 3} {ports : Fin 4→I} (T : MarkedRuns M P hk paint ports)
def originalSite (x : Fin 12) :=
  if h : x.val<9 then vertex P hk T.base ⟨x.val,h⟩ else T.site ⟨x.val-9,by omega⟩

private theorem shellSite (i : I) : originalSite T (DiskCovering.N30.Lower.Classification.ThreeFan.shell i)=vertex P hk T.base i:=by
  simp [originalSite,DiskCovering.N30.Lower.Classification.ThreeFan.shell,i.isLt]
private theorem deepSite (i : Fin 3) : originalSite T (DiskCovering.N30.Lower.Classification.ThreeFan.deep i)=T.site i:=by
  simp [originalSite,DiskCovering.N30.Lower.Classification.ThreeFan.deep]

private theorem sourceFaces (j : Fin 13) : ∃ f : M.diagram.Face,∀ k,originalSite T (rawFace paint ports j k)∈f.val:=by
  by_cases small:j.val<9
  · let i : I:=⟨j.val,small⟩
    refine ⟨P.insideFace (index hk T.base i),?_⟩
    intro k;rw [T.rim]
    fin_cases k <;> simp [rawFace,small,i,shellSite,deepSite]
  · let h : Fin 4:=⟨j.val-9,by omega⟩
    obtain ⟨f,lab⟩:=T.port_face h
    refine ⟨f,?_⟩
    intro k;rw [lab];simp only [rawFace,dite_eq_right small]
    change originalSite T (if k=2 then DiskCovering.N30.Lower.Classification.ThreeFan.shell (ports h) else
      if h.val<2 then DiskCovering.N30.Lower.Classification.ThreeFan.deep k else DiskCovering.N30.Lower.Classification.ThreeFan.deep (k+1))∈_
    by_cases low:h.val<2 <;> fin_cases k <;> simp [leaf,low,shellSite,deepSite]

section Flexible
variable (baseIndex : Fin P.size) (site : Fin 12→Fin M.diagram.m)

def point (F : Fin 13→M.diagram.Face) (v : Fin 34) : Point :=
  if h : v.val<9 then raw P hk baseIndex ⟨v.val,h⟩
  else if k : v.val<21 then M.diagram.center (site ⟨v.val-9,by omega⟩)
  else M.diagram.witness (F ⟨v.val-21,by omega⟩)

private theorem anchor_at (F : Fin 13→M.diagram.Face) (i : I) :
    point (M:=M) (P:=P) (hk:=hk) baseIndex site F (DiskCovering.N30.Lower.Classification.ThreeFan.anchorNode i)=raw P hk baseIndex i:=by simp [point,DiskCovering.N30.Lower.Classification.ThreeFan.anchorNode,i.isLt]
private theorem site_at (F : Fin 13→M.diagram.Face) (v : Fin 12) :
    point (M:=M) (P:=P) (hk:=hk) baseIndex site F (DiskCovering.N30.Lower.Classification.ThreeFan.siteNode v)=M.diagram.center (site v):=by
  simp [point,DiskCovering.N30.Lower.Classification.ThreeFan.siteNode,show ¬9+v.val<9 by omega,show 9+v.val<21 by omega]
private theorem face_at (F : Fin 13→M.diagram.Face) (j : Fin 13) :
    point (M:=M) (P:=P) (hk:=hk) baseIndex site F (DiskCovering.N30.Lower.Classification.ThreeFan.faceNode j)=M.diagram.witness (F j):=by
  simp [point,DiskCovering.N30.Lower.Classification.ThreeFan.faceNode,show ¬21+j.val<9 by omega,show ¬21+j.val<21 by omega]

theorem realize_faces {labels : Fin 13→Fin 3→Fin 12}
    (shell : ∀i : I,site (DiskCovering.N30.Lower.Classification.ThreeFan.shell i)=vertex P hk baseIndex i)
    (faces : ∀j : Fin 13,∃f : M.diagram.Face,∀k,site (labels j k)∈f.val)
    (F : Frame M P hk baseIndex) :
    ∃z : Fin 34→Point,(∀i,z (Fin.castAdd 25 i)=vsmul ((TwoFan.Prices.Radial.L:ℝ)+F.t i)
      (boundaryPoint (base i+deviation F.g i))) ∧
      ∀e,length (vsub (z ((faceWires labels e).1)) (z ((faceWires labels e).2)))≤1:=by
  let D:=M.diagram
  choose G mark using faces
  let z:=fun i=>F.convert (point (M:=M) (P:=P) (hk:=hk) baseIndex site G i)
  refine ⟨z,?_,?_⟩
  · intro i
    have eq : Fin.castAdd 25 i=DiskCovering.N30.Lower.Classification.ThreeFan.anchorNode i:=Fin.ext rfl
    simpa only [eq,z,anchor_at] using F.pin i
  · intro e
    apply F.rods
    by_cases rim:e.val<18
    · let i : I:=⟨e.val/2,by omega⟩
      by_cases even:e.val%2=0
      · have eq : faceWires labels e=(DiskCovering.N30.Lower.Classification.ThreeFan.anchorNode i,DiskCovering.N30.Lower.Classification.ThreeFan.siteNode (DiskCovering.N30.Lower.Classification.ThreeFan.shell i)):=by simp [faceWires,rim,even,i]
        rw [eq,anchor_at,site_at,shell];exact (carrier_rods D P _).1
      · have eq : faceWires labels e=(DiskCovering.N30.Lower.Classification.ThreeFan.anchorNode i,DiskCovering.N30.Lower.Classification.ThreeFan.siteNode (DiskCovering.N30.Lower.Classification.ThreeFan.shell (finRotate 9 i))):=by simp [faceWires,rim,even,i]
        rw [eq,anchor_at,site_at,shell];simp only [vertex,index_next];exact (carrier_rods D P _).2.1
    · let j : Fin 13:=⟨(e.val-18)/3,by omega⟩
      let k : Fin 3:=⟨(e.val-18)%3,by omega⟩
      have eq : faceWires labels e=(DiskCovering.N30.Lower.Classification.ThreeFan.faceNode j,DiskCovering.N30.Lower.Classification.ThreeFan.siteNode (labels j k)):=by simp only [faceWires,dite_eq_right rim];rfl
      rw [eq,face_at,site_at];exact D.witness_rods (G j) (mark j k)

end Flexible

theorem realize (F : Frame M P hk T.base) :
    ∃z : Fin 34→Point,(∀i,z (Fin.castAdd 25 i)=vsmul ((TwoFan.Prices.Radial.L:ℝ)+F.t i)
      (boundaryPoint (base i+deviation F.g i))) ∧
      ∀e,length (vsub (z ((wires paint ports e).1)) (z ((wires paint ports e).2)))≤1 :=
  realize_faces (M:=M) (P:=P) (hk:=hk) T.base (originalSite T) (shellSite T) (sourceFaces T) F

theorem excluded {s : Shape} (T : Marking M P hk s) (hb : M.diagram.B≤18)
    (whole : originalBlock M.root=interiorSites M.diagram.center) : False:=by
  obtain ⟨F⟩:=frame M P hk T.base hb whole
  obtain ⟨S⟩:=DiskCovering.N30.Lower.Classification.EighteenFan.Five.actual_roles M P hk T.base hb whole F
  obtain ⟨z,pin,rods⟩:=realize T F
  exact DiskCovering.N30.Lower.Classification.EighteenFan.Five.paid_net (n:=25) (edge s) S.role (witness s S.role) (accepted s S.role) F.g S.amount F.t S.gaps
    F.cap F.turn S.range S.inactive S.budget S.radial F.limit z pin rods

end
end DiskCovering.N30.Lower.Classification.EighteenFan.Bands
