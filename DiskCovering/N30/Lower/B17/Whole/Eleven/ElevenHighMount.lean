module

public import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenHighData

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenHigh
open Root (radius_lt_upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross sqNorm)
open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical BigOperators Fin.NatCast
noncomputable section

def mirror (b : Bool) (x : Point) : Point := if b then (x.1,-x.2) else x
theorem mirror_dist (b : Bool) (x y : Point) : sqDist (mirror b x) (mirror b y)=sqDist x y:=by
  cases b <;> dsimp [mirror,sqDist]
  ring
theorem mirror_unit (b : Bool) (x : Point) : sqNorm (mirror b x)=sqNorm x:=by
  cases b <;> dsimp [mirror,sqNorm]
  ring

private theorem ports (p : Placement) (i : Rim) :
    ({p.site i,p.site (i+1)} : Finset Rim)={portEquiv p i,portEquiv p i+1}:=by
  change _={p.rimEquiv ((if p.back then Equiv.addRight (1:Rim) else Equiv.refl _) i),_}
  cases b:p.back
  · simp [portEquiv,b,site_equiv,ElevenCatalog.Placement.site,add_assoc]
  · have a : p.start-(i+1)+1=p.start-i:=by abel
    simp [portEquiv,b,site_equiv,ElevenCatalog.Placement.site,a,Finset.pair_comm]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (hb : M.diagram.B=17) (two : (deepSites M.diagram.center).card=2) (p : Placement)
local notation "D" => M.diagram

def siteName (j : Fin 30) : Fin M.diagram.m :=
  if h:j.val<17 then owner M P hk hb p ⟨j.val,h⟩
  else name M P hk two p (split ⟨j.val-17,by omega⟩)
private theorem outer_name (i : Fin 17) :
    siteName M P hk hb two p (ownerId i)=owner M P hk hb p i:=by
  simp [siteName,ownerId,i.isLt]
private theorem inner_name (i : Fin 13) :
    siteName M P hk hb two p (innerId i)=name M P hk two p (split i):=by
  simp [siteName,innerId]
private theorem shell_name (i : Rim) :
    siteName M P hk hb two p (shellId i)=shell M P hk (p.site i):=by
  have ix:(⟨i.val,by omega⟩:Fin 13).val<11:=i.isLt
  change siteName M P hk hb two p (innerId ⟨i.val,by omega⟩)=_
  rw [inner_name]
  simp only [split,ix,dite_eq_left]
  change shell M P hk (p.rimEquiv i)=_
  rw [site_equiv]

theorem actual_face (w : Code) (mesh : Mesh M P hk hb p w)
    (central : (triangles (base p.model)).image (Finset.image (name M P hk two p))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q D))
    (no : w.ear=none) (steps : ∀i,advance w i=(base p.model).word i)
    (r : FaceRow) (good : r.good (base p.model)=true) :
    ∃f : M.diagram.Face,∀j : Fin 3,siteName M P hk hb two p (r.corners (base p.model) j)∈f.val:=by
  let g:=base p.model
  have walk (n : ℕ) : walked w n=«prefix» g n:=by simp only [walked,«prefix»,steps,g]
  cases r with
  | core a b c =>
    have h:=(of_decide_eq_true good : a<b ∧ b<c ∧ ({split a,split b,split c}:Finset Vertex)∈triangles g).2.2
    let t:Finset Vertex:={split a,split b,split c}
    have inSet : t.image (name M P hk two p)∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q D):=by
      rw [←central];exact Finset.mem_image.mpr ⟨t,h,rfl⟩
    let f:M.diagram.Face:=⟨_,(Finset.mem_filter.mp inSet).1⟩
    refine ⟨f,?_⟩
    intro j
    change _∈t.image (name M P hk two p)
    fin_cases j <;> simp [FaceRow.corners,inner_name,t]
  | outer i t =>
    have tight : t<g.word i:=of_decide_eq_true good
    have fit:t<widthAt w i:=by simp only [widthAt,fee,no,Nat.sub_zero,steps];exact tight
    obtain ⟨f,face,_⟩:=mesh.exterior i t fit
    refine ⟨f,?_⟩
    intro j
    rw [face]
    fin_cases j <;>
      simp [FaceRow.corners,shell_name,outer_name,shell,receiver,location,edgeOffset,no,walk,Nat.cast_add,add_assoc,g]
  | rim i =>
    let u:=portEquiv p i
    let f:=P.outsideFace (u.cast hk.symm)
    have pair:=congrArg (Finset.image (shell M P hk)) (ports p i)
    simp only [Finset.image_insert,Finset.image_singleton] at pair
    have add := congrArg (fun t:Finset (Fin M.diagram.m)=>t∪{P.support (u.cast hk.symm)}) pair
    have original : {shell M P hk (p.site i),shell M P hk (p.site (i+1)),P.support (u.cast hk.symm)}=f.val :=by
      have e2 : P.vertex ((portEquiv p i+1).cast hk.symm)=P.vertex (finRotate P.size ((portEquiv p i).cast hk.symm)) :=
        congrArg P.vertex (rim_step M P hk _)
      rw [show f=P.outsideFace (u.cast hk.symm) by rfl,P.outside_vertices]
      simpa only [u,shell,e2,Finset.insert_union,Finset.singleton_union] using add
    have atOwner : owner M P hk hb p («prefix» g (i.val+1))=P.support (u.cast hk.symm):=by rw [←walk];exact mesh.support i
    refine ⟨f,?_⟩
    intro j;rw [←original]
    fin_cases j <;> simp [FaceRow.corners,shell_name,outer_name,g,atOwner]

def pinPoint (j : Fin 17) := mirror p.back (M.diagram.boundary.switch (pinIndex M P hk hb p j))

theorem pin_area : (DiskCovering.N30.Lower.B17.FourDeep.anchorFloor:ℝ)≤(1/2)*∑i : Fin 17,
    cross (pinPoint M P hk hb p i) (pinPoint M P hk hb p (i+1)) := by
  let a:=entry M P hk hb p 0
  let V:=fun i : Fin 17=>M.diagram.boundary.switch (i.cast hb.symm)
  let F:=fun i : Fin 17=>cross (V i) (V (i+1))
  have next (i : Fin 17) : M.diagram.boundary.next (i.cast hb.symm)=(i+1).cast hb.symm:=by
    rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate M.diagram.boundary];apply Fin.ext
    simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,hb,Fin.val_add,Fin.val_one,Fin.val_cast]
  have orig : (∑i : Fin 17,F i)=∑i,cross (M.diagram.boundary.switch i) (M.diagram.boundary.switch (M.diagram.boundary.next i)):=by
    simpa only [F,V,finCongr_apply,next] using (finCongr hb.symm).sum_comp
      (fun i=>cross (M.diagram.boundary.switch i) (M.diagram.boundary.switch (M.diagram.boundary.next i)))
  have trueArea:=DiskCovering.N30.Lower.B17.FourDeep.anchor_area D (M.diagram.rho_lt.trans radius_lt_upperRadius)
  rw [←orig] at trueArea
  suffices h : (∑i : Fin 17,cross (pinPoint M P hk hb p i) (pinPoint M P hk hb p (i+1)))=∑i,F i by rwa [h]
  cases b:p.back
  · simpa [pinPoint,mirror,pinIndex,DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord.shift,b,F,V,a,add_assoc] using Equiv.sum_comp (Equiv.addLeft a) F
  · have inv : ∀ c x : Fin 17,c-(c-(x+1+1)+1+1)=x:=by decide +kernel
    let E : Fin 17 ≃ Fin 17 := ⟨fun i=>a-(i+1+1),fun i=>a-(i+1+1),fun x=>inv a x,fun x=>inv a x⟩
    calc _=∑i,F (E i):=by
             apply Finset.sum_congr rfl;intro i _
             have e : E i+1=a-(i+1):=by change a-(i+1+1)+1=_;abel
             simp only [pinPoint,pinIndex,DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord.shift,b,mirror,ite_true]
             rw [show F (E i)=cross (V (a-(i+1+1))) (V (a-(i+1))) by
               change cross (V (a-(i+1+1))) (V (E i+1))=_
               rw [e]]
             dsimp only [V,a,cross];ring
         _=_:=E.sum_comp F

def points (fs : Fin 41→M.diagram.Face) (v : Fin 88) : Point :=
  if h:v.val<41 then mirror p.back (M.diagram.witness (fs ⟨40-v.val,by omega⟩))
  else if h':v.val<71 then mirror p.back (M.diagram.center (siteName M P hk hb two p ⟨70-v.val,by omega⟩))
  else pinPoint M P hk hb p ⟨v.val-71,by omega⟩

theorem points_pin (fs : Fin 41→M.diagram.Face) (j : Fin 17) :
    points M P hk hb two p fs (pinNode j)=pinPoint M P hk hb p j:=by
  have h:¬(pinNode j).val<41:=by change ¬71+j.val<41;omega
  have h':¬(pinNode j).val<71:=by change ¬71+j.val<71;omega
  rw [points,dite_eq_right h,dite_eq_right h']
  refine congrArg (pinPoint M P hk hb p) (Fin.ext ?_)
  change 71+j.val-71=j.val;omega
theorem points_center (fs : Fin 41→M.diagram.Face) (j : Fin 30) :
    points M P hk hb two p fs (centerNode j)=mirror p.back (M.diagram.center (siteName M P hk hb two p j)):=by
  have h:¬(centerNode j).val<41:=by change ¬70-j.val<41;omega
  have h':(centerNode j).val<71:=by change 70-j.val<71;omega
  rw [points,dite_eq_right h,dite_eq_left h']
  refine congrArg (fun x=>mirror p.back (M.diagram.center (siteName M P hk hb two p x))) (Fin.ext ?_)
  change 70-(70-j.val)=j.val;omega
theorem points_face (fs : Fin 41→M.diagram.Face) (j : Fin 41) :
    points M P hk hb two p fs (faceNode j)=mirror p.back (M.diagram.witness (fs j)):=by
  have h:(faceNode j).val<41:=by change 40-j.val<41;omega
  rw [points,dite_eq_left h]
  refine congrArg (fun x=>mirror p.back (M.diagram.witness (fs x))) (Fin.ext ?_)
  change 40-(40-j.val)=j.val;omega

theorem regular_eliminated (w : Code) (net : Mesh M P hk hb p w)
    (central : (triangles (base p.model)).image (Finset.image (name M P hk two p))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q D))
    (no : w.ear=none) (steps : ∀i,advance w i=(base p.model).word i)
    (hreg : regular p.model=true) : False:=by
  obtain ⟨packet,_,found⟩:=List.any_eq_true.mp (covered p.model hreg)
  have same : packet.val.model=p.model:=eq_of_beq found
  let q:=packet.val
  have fit (i : Fin 41) : (row q.model i).good (base p.model)=true:=by rw [←same];exact row_good q packet.property i
  have f (i : Fin 41):=actual_face M P hk hb two p w net central no steps (row q.model i) (fit i)
  let fs:=fun i=>(f i).choose
  let z:=points M P hk hb two p fs
  have hU : M.diagram.rho^2≤(upperRadiusQ:ℝ)^2 := pow_le_pow_left₀ M.diagram.radius_nonneg (M.diagram.rho_lt.trans radius_lt_upperRadius).le 2
  apply local_sound q packet.property z
  · intro i;change sqNorm (points M P hk hb two p fs (pinNode i))=1
    rw [points_pin,pinPoint,mirror_unit];exact (net.pins i).1
  · intro i;change sqDist (points M P hk hb two p fs _) (points M P hk hb two p fs _)≤_
    rw [points_pin,points_center,pinPoint,outer_name,mirror_dist];exact (net.pins i).2.1.trans hU
  · intro i;change sqDist (points M P hk hb two p fs _) (points M P hk hb two p fs _)≤_
    rw [points_pin,points_center,pinPoint,outer_name,mirror_dist];exact (net.pins i).2.2.trans hU
  · intro i j;change sqDist (points M P hk hb two p fs _) (points M P hk hb two p fs _)≤_
    rw [points_face,points_center,mirror_dist]
    apply (M.diagram.witness_rods (fs i) _).trans hU
    rw [congrArg base same]
    exact (f i).choose_spec j
  · simpa only [z,points_pin] using pin_area M P hk hb p

include hk hb in
/-- Every genuine regular eleven-shell model would realize a strictly overspent
certified 88-point network. Thus the exhaustive receiver search may use a low vertex. -/
theorem eleven_low (hm : M.diagram.m=30) (whole : originalBlock M.root=Q D) (S : Classification.OriginalShape.Shape M P) :
    ∃v∈Q D,(neighbors M.diagram.center v).card≤5:=by
  obtain ⟨two',a,q,w,places,central,sync,net⟩:=original_mesh M P hk hm hb whole S
  let C:=rebase P a
  have h:=degree_rules M C hk two' q whole hm hb places w sync
  have eq:=physical_degree M C hk two' q whole hm hb places w sync
  rcases low_or_regular h with low|⟨no,six⟩
  · obtain ⟨v,lo⟩:=low
    exact ⟨name M C hk two' q v,owned M C hk two' (q.vertices v),(eq v).symm ▸ lo⟩
  · let g:=base q.model
    have sh (i : Rim) : g.inner (.inl i)+advance w i+1=6:=by
      simpa only [degree,widthAt,fee,no,Nat.sub_zero] using six (.inl i)
    have word (i : Rim) : advance w i=g.word i:=by
      have s:=sh i;change _=5-g.inner (.inl i);omega
    have total:=(sync.total)
    have reg : regular q.model=true:=by
      apply decide_eq_true
      refine ⟨six (.inr 0),six (.inr 1),fun i=>?_,?_⟩
      · have cap:=(w.step i).isLt
        have sum : (base q.model).inner (.inl i)+advance w i+1=6:=sh i
        have same : advance w i=(base q.model).word i:=word i
        change advance w i<4 at cap
        omega
      · exact (Finset.sum_congr rfl fun i _=>(word i).symm).trans total
    exact (regular_eliminated M C hk hb two' q w net central no word reg).elim

end
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenHigh
