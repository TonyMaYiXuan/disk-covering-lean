module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Bands.Words
public import DiskCovering.N30.Lower.Classification.EighteenFan.Bands.Physical

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Bands
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier B17Profile.SevenArc.SeventeenProfile B17Profile.SeventeenProfile B17Profile.Path.SeventeenProfile B16Profile.SixteenProfile.Rim
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- Two different path leaves occur on the two sides of a single original DSS
junction precisely when their two leaf intervals share that shell endpoint. -/
def SeparateLeaves {n : ℕ} {cs : Fin n→Point} {q : Finset (Fin n)} (S : Data cs q) (x z : Fin n) : Prop :=
  ∀ i,¬((x∈(S.insideFace i).val ∧ z∈(S.insideFace (finRotate S.size i)).val) ∨
    (z∈(S.insideFace i).val ∧ x∈(S.insideFace (finRotate S.size i)).val))

theorem original_runs (hk : P.size=9) (hb : M.diagram.B=18) (hn : M.diagram.m=30)
    (whole : originalBlock M.root=interiorSites M.diagram.center)
    {x y z : Fin M.diagram.m} (deep : deepSites M.diagram.center={x,y,z})
    (xy : VoronoiAdjacent M.diagram.center x y) (yz : VoronoiAdjacent M.diagram.center y z)
    (xz : x≠z) (no : ¬VoronoiAdjacent M.diagram.center x z)
    : ∃ w : I→Fin 3,freq w 0+2=(neighbors M.diagram.center x).card ∧
      freq w 2+2=(neighbors M.diagram.center z).card ∧ cuts w 0≤2 ∧ cuts w 2≤2 ∧
      (SeparateLeaves P x z → no_shared_end w) ∧
      ∀ (k : I) (paint : I→Fin 3) (ports : Fin 4→I), (∀i,w (k+i)=paint i) →
        (∀ j,(paint ((finRotate 9).symm (ports j))=leaf j ∧ paint (ports j)≠leaf j) ∨
          (paint ((finRotate 9).symm (ports j))≠leaf j ∧ paint (ports j)=leaf j)) →
        ∃ T : MarkedRuns M P hk paint ports,T.site 0=x ∧ T.site 1=y ∧ T.site 2=z := by
  let D:=M.diagram
  have dx : x∈deepSites D.center:=by rw [deep];simp
  have dy : y∈deepSites D.center:=by rw [deep];simp
  have dz : z∈deepSites D.center:=by rw [deep];simp
  have free:=DiskCovering.N30.Lower.Classification.EighteenEar.no_shell_face M P hk hb.le whole
  obtain ⟨R⟩:=original M P hk whole free
  have rev : ¬VoronoiAdjacent D.center z x:=fun h=>no h.symm
  obtain ⟨cx,fx⟩:=path_charge M P hk hb hn whole dx dy dz xy yz xz no R
  obtain ⟨cz,fz⟩:=path_charge M P hk hb hn whole dz dy dx yz.symm xy.symm xz.symm rev R
  have total:=owner_partition D
  rw [←whole] at total
  have count : (originalBlock M.root).card=12:=by dsimp only [D] at total; omega
  have four : (residue M P R.W).card=4:=by rw [residue_eq R free];exact DiskCovering.N30.Lower.Classification.EighteenEar.residual_four M P hk hb.le whole count
  have split:=(path_of_four M P R.W four dx dy dz xy yz xz no).1
  have flipped:=(path_of_four M P R.W four dz dy dx yz.symm xy.symm xz.symm rev).1
  have leftMark:=(path_leaf R.W R.T dx dy xy xz no split).2
  have rightMark:=(path_leaf R.W R.T dz dy yz.symm xz.symm rev flipped).2
  let sites : Fin 3→Fin D.m:=![x,y,z]
  let coord:=fun i=>R.W.apex (index R.T i)
  let w:=fun i : I=>if coord i=x then (0:Fin 3) else if coord i=y then 1 else 2
  have inj : Function.Injective sites:=by
    intro i j;fin_cases i <;> fin_cases j <;> simp [sites,xy.1,xy.1.symm,yz.1,yz.1.symm,xz,xz.symm]
  have word (i : I) : sites (w i)=coord i:=by
    have atD:=R.W.depth (index R.T i)
    rw [deep,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at atD
    change coord i=x ∨ coord i=y ∨ coord i=z at atD
    rcases atD with h|h|h <;> simp [w,sites,h,xy.1.symm,xz.symm,yz.1.symm]
  have equiv (i : I) (t : Fin 3) : w i=t ↔ coord i=sites t:=
    ⟨fun h=>(word i).symm.trans (congrArg sites h),fun h=>inj ((word i).trans h)⟩
  have tally (t : Fin 3) : freq w t=(fiber M P R.W (sites t)).card:=by
    simp only [freq,equiv];exact tour_frequency M P R.W R.T (sites t)
  have cut_eq (t : Fin 3) : cuts w t=(border R.W R.T (sites t)).card:=by simp only [cuts,ne_eq,equiv,border,coord]
  have ft0 : freq w 0+2=(neighbors D.center x).card:=by rw [tally];exact fx
  have ft2 : freq w 2+2=(neighbors D.center z).card:=by rw [tally];exact fz
  refine ⟨w,ft0,ft2,(cut_eq 0).symm ▸ cx,(cut_eq 2).symm ▸ cz,?_,?_⟩
  · intro distinct
    have faceHas {i : I} {t : Fin 3} (eq : w i=t) : sites t∈(P.insideFace (R.T.site i)).val:=by
      have h:=consecutive R.W R.T i
      rw [R.inner] at h
      change (P.insideFace (R.T.site i)).val=_ at h
      rw [h];exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ((equiv i t).mp eq).symm))
    intro i e
    have spin : R.T.site (finRotate 9 i)=finRotate P.size (R.T.site i):=by
      simpa [advance,R.no_tip] using (R.T.next i).symm
    apply distinct (R.T.site i)
    rcases e with ⟨h,k⟩|⟨h,k⟩
    · exact Or.inl ⟨faceHas h,spin ▸ faceHas k⟩
    · exact Or.inr ⟨faceHas h,spin ▸ faceHas k⟩
  · intro k paint ports band crosses
    let baseIndex:=R.T.site k
    have moved (i : I) : DiskCovering.N30.Lower.Classification.TwoFanTours.index hk baseIndex i=R.T.site (k+i):=by simp [DiskCovering.N30.Lower.Classification.TwoFanTours.index,baseIndex,R.site]
    have siteEq (i : I) : coord (k+i)=sites (paint i):=(word _).symm.trans (congrArg sites (band i))
    have turn (i : I) : R.T.site (k+finRotate 9 i)=finRotate P.size (R.T.site (k+i)):=by
      rw [←moved,DiskCovering.N30.Lower.Classification.TwoFanTours.index_next,moved]
    let T : MarkedRuns M P hk paint ports:={
      base:=baseIndex
      site:=sites
      rim:=by
        intro i
        have f:=consecutive R.W R.T (k+i)
        rw [R.inner] at f
        change (P.insideFace (R.T.site (k+i))).val={_,_,coord (k+i)} at f
        simpa only [DiskCovering.N30.Lower.Classification.TwoFanTours.vertex,moved,rotate,siteEq] using f
      port_face:=by
        intro j
        let i:=(finRotate 9).symm (ports j)
        let l:=k+i
        have seam : finRotate 9 l=k+ports j:=by rw [show l=k+i from rfl,rotate];simp [i]
        have marked : l∈border R.W R.T (sites (leaf j)):=by
          apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,?_⟩
          change (coord l=sites (leaf j) ∧ coord (finRotate 9 l)≠sites (leaf j)) ∨
            (coord l≠sites (leaf j) ∧ coord (finRotate 9 l)=sites (leaf j))
          rw [seam,show l=k+i from rfl,siteEq,siteEq]
          simpa only [ne_eq,inj.eq_iff] using crosses j
        have endpoint : P.vertex (R.T.site (finRotate 9 l))=DiskCovering.N30.Lower.Classification.TwoFanTours.vertex P hk baseIndex (ports j):=by
          rw [seam,DiskCovering.N30.Lower.Classification.TwoFanTours.vertex,moved]
        by_cases h:j.val<2
        · have q : sites (leaf j)=x:=by simp [leaf,h,sites]
          obtain ⟨f,hf⟩:=leftMark l (q ▸ marked)
          exact ⟨f,by rw [hf,endpoint,q]; rfl⟩
        · have q : sites (leaf j)=z:=by simp [leaf,h,sites]
          obtain ⟨f,hf⟩:=rightMark l (q ▸ marked)
          exact ⟨f,by rw [hf,endpoint,q]; rfl⟩ }
    exact ⟨T,rfl,rfl,rfl⟩

theorem path_excluded (hk : P.size=9) (hb : M.diagram.B=18) (hn : M.diagram.m=30)
    (whole : originalBlock M.root=interiorSites M.diagram.center)
    {x y z : Fin M.diagram.m} (deep : deepSites M.diagram.center={x,y,z})
    (xy : VoronoiAdjacent M.diagram.center x y) (yz : VoronoiAdjacent M.diagram.center y z)
    (xz : x≠z) (no : ¬VoronoiAdjacent M.diagram.center x z)
    (charge : ((neighbors M.diagram.center x).card=4 ∧ (neighbors M.diagram.center z).card=5) ∨
      ((((neighbors M.diagram.center x).card=4 ∧ (neighbors M.diagram.center z).card=6) ∨
        ((neighbors M.diagram.center x).card=5 ∧ (neighbors M.diagram.center z).card=5)) ∧ SeparateLeaves P x z)) : False := by

  obtain ⟨w,fx,fz,cx,cz,sep,physical⟩:=original_runs M P hk hb hn whole deep xy yz xz no
  have counts : (freq w 0=2 ∧ freq w 2=3) ∨
      (((freq w 0=2 ∧ freq w 2=4) ∨ (freq w 0=3 ∧ freq w 2=3)) ∧ no_shared_end w):=by
    rcases charge with h|⟨h,separate⟩
    · left;omega
    · exact Or.inr ⟨by omega,sep separate⟩
  obtain ⟨k,s,band⟩:=position w counts cx cz
  obtain ⟨T,_,_,_⟩:=physical k (colour s) (port s) band (crossing s)
  exact excluded T hb.le whole

end
end DiskCovering.N30.Lower.Classification.EighteenFan.Bands
