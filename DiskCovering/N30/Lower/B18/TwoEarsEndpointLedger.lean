module

public import DiskCovering.N30.Lower.B18.TwoEarsEndpointCut
public import DiskCovering.N30.Lower.B18.TwoEarsCoreLimit

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars.Endpoints
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.N30.Lower.B18.OriginalEars Classification.BoundaryFacePrices B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
def ends (i : Fin D.B) : Finset (Fin D.B):={i,N D i,N D (N D i)}
def common (i j : Fin D.B):=ends D i∩ends D j

theorem account_count (v : Fin D.B→ℝ) (m b k : ℝ) (nonneg : ∀z,0≤v z)
    (regular : ∀j, m*edgeTurn D j-b+v j+v (N D j)≤edgeCross D j/(2*upperRadius^2)-chordCapacity (1/2) (Classification.B17Profile.Switch.SeventeenProfile.chord D j))
    (priced : ∀(f : Subscribers D) (j : Fin D.B),Ear D f.val j→
      m*(edgeTurn D j+edgeTurn D (N D j))-k-v j-v (N D (N D j))≤
        cross (D.center (O D j)) (D.center (O D (N D (N D j))))/(2*upperRadius^2)-H D f.val)
    {span : MixedSpan D} (A : TwoCuts D span) (count : ℕ) (hb : D.B=count+4) :
    m*(2*Real.pi)-(count:ℝ)*b-2*k-2*(∑ t∈common D A.i A.j,v t)+
      (∑ f∈layer D (Q D) 1,H D f)+(∑ f∈layer D (Q D) 0,area f upperRadius)≤∑ f : D.Face,area f upperRadius:=by
  let E:=(Finset.univ : Finset (Fin D.B))\slots D A.i A.j
  let V:=fun j=>edgeCross D j/(2*upperRadius^2)
  let C:=fun j=>cross (D.center (O D j)) (D.center (O D (N D (N D j))))/(2*upperRadius^2)
  let K:=fun j=>chordCapacity (1/2) (Classification.B17Profile.Switch.SeventeenProfile.chord D j)
  let v':=fun j=>v (N D j)
  have dis:=Classification.B17Profile.Outer.SeventeenProfile.disjoint_edges D span A.diff
  rw [A.lx,A.ly] at dis
  have ne (j : Fin D.B) : j≠N D j:=fun e=>(boundary_labels D j).2.2 (congrArg (O D) e)
  have ec : E.card=count:=by
    dsimp only [E]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),slots,
      Finset.card_union_of_disjoint dis,Finset.card_pair (ne A.i),Finset.card_pair (ne A.j),Finset.card_univ,Fintype.card_fin,hb]
    omega
  have allSum (k : Fin D.B→ℝ) :
      (∑t∈E,k t)+((k A.i+k (N D A.i))+(k A.j+k (N D A.j)))=∑t,k t:=by
    simpa only [E,slots,Finset.sum_union dis,Finset.sum_pair (ne A.i),Finset.sum_pair (ne A.j)] using
      Finset.sum_sdiff (Finset.subset_univ (slots D A.i A.j)) (f:=k)
  have same : (∑t,v' t)=∑t,v t:=by
    simpa only [v',N,DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary] using Equiv.sum_comp (finRotate D.B) v
  have bill (j : Fin D.B) : m*edgeTurn D j-b+v j+v' j≤V j-K j:=regular j
  have normal:=Finset.sum_le_sum (s:=E) (fun j _=>bill j)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,ec] at normal
  have cut1:=priced A.x A.i A.first
  have cut2:=priced A.y A.j A.second
  change m*(edgeTurn D A.i+edgeTurn D (N D A.i))-k-v A.i-v (N D (N D A.i))≤C A.i-H D A.x.val at cut1
  change m*(edgeTurn D A.j+edgeTurn D (N D A.j))-k-v A.j-v (N D (N D A.j))≤C A.j-H D A.y.val at cut2
  have earsArea (f : Subscribers D) (j : Fin D.B) (link : Ear D f.val j) :
      area (face D j) upperRadius=V j+V (N D j)-C j:=by
    dsimp only [V,C,edgeCross]
    rw [←add_div,←sub_div]
    exact (eq_div_iff (by norm_num [upperRadius,upperRadiusQ] : 2*upperRadius^2≠0)).mpr (by simpa only [mul_comm] using ear_identity D link)
  have single (f : Subscribers D) (j : Fin D.B) (link : Ear D f.val j) :
      (∑t∈ends D j,v t)=v j+v (N D j)+v (N D (N D j)):=by
    have separate : j≠N D (N D j):=fun e=>link.distinct (congrArg (O D) e)
    rw [ends,Finset.sum_insert (by simp [ne j,separate]),Finset.sum_pair (ne (N D j))]
    ring
  have guard : (∑t∈ends D A.i∪ends D A.j,v t)≤∑ t,v t:=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun t _ _=>nonneg t)
  have joined : (∑t∈ends D A.i∪ends D A.j,v t)+(∑t∈common D A.i A.j,v t)=
      (∑t∈ends D A.i,v t)+(∑t∈ends D A.j,v t):=Finset.sum_union_inter
  rw [single A.x A.i A.first,single A.y A.j A.second] at joined
  have turn:=allSum (edgeTurn D)
  rw [full_turns] at turn
  have weighted:=congrArg (fun t : ℝ=>m*t) turn
  have rot:=allSum v'
  rw [same] at rot
  dsimp only [v'] at rot normal
  have allV : (∑t,V t)=∑f : D.Face,area f upperRadius:=by
    change (∑t,edgeCross D t/(2*upperRadius^2))=_
    rw [total,←Finset.sum_div]
    rfl
  have sources:=original_soo D A
  change _≤H D A.x.val+H D A.y.val+(∑t∈E,K t) at sources
  rw [A.original,Finset.sum_pair A.distinct]
  linarith only [normal,cut1,cut2,guard,joined,weighted,rot,allSum v,allSum V,allV,
    earsArea A.x A.i A.first,earsArea A.y A.j A.second,sources]

theorem account (v : Fin D.B→ℝ) (m b k : ℝ) (nonneg : ∀z,0≤v z)
    (regular : ∀j, m*edgeTurn D j-b+v j+v (N D j)≤edgeCross D j/(2*upperRadius^2)-chordCapacity (1/2) (Classification.B17Profile.Switch.SeventeenProfile.chord D j))
    (priced : ∀(f : Subscribers D) (j : Fin D.B),Ear D f.val j→
      m*(edgeTurn D j+edgeTurn D (N D j))-k-v j-v (N D (N D j))≤
        cross (D.center (O D j)) (D.center (O D (N D (N D j))))/(2*upperRadius^2)-H D f.val)
    {span : MixedSpan D} (A : TwoCuts D span) (hb : D.B=18) :
    m*(2*Real.pi)-14*b-2*k-2*(∑ t∈common D A.i A.j,v t)+
      (∑ f∈layer D (Q D) 1,H D f)+(∑ f∈layer D (Q D) 0,area f upperRadius)≤∑ f : D.Face,area f upperRadius:=
  account_count D v m b k nonneg regular priced A 14 (by omega)

theorem boundary {span : MixedSpan D} (A : TwoCuts D span) (hb : D.B=18) (hU : D.rho<upperRadius) :
    19*Real.pi-14*2.3245-2*3.28-2*(∑ t∈common D A.i A.j,value D t)+
      (∑ f∈layer D (Q D) 1,H D f)+(∑ f∈layer D (Q D) 0,area f upperRadius)≤∑ f : D.Face,area f upperRadius:=by
  have paid:=account D (value D) 9.5 2.3245 3.28 (fun _=>nonneg thresholds _) (ordinary D hU)
    (fun f j link=>ear D hU f.property link) A hb
  linarith only [paid]

private theorem canonical : ∀ s : I,Disjoint ({0,1}:Finset I) {s,s+1} →
    (({0,1,2}:Finset I)∩{s,s+1,s+2}=∅ ∨
      (2=s ∧ ({0,1,2}:Finset I)∩{s,s+1,s+2}={s}) ∨
      (s+2=0 ∧ ({0,1,2}:Finset I)∩{s,s+1,s+2}={0})):=by decide +kernel

theorem intersections {span : MixedSpan D} (A : TwoCuts D span) (hb : D.B=18) :
    common D A.i A.j=∅ ∨
    (N D (N D A.i)=A.j ∧ common D A.i A.j={A.j}) ∨
    (N D (N D A.j)=A.i ∧ common D A.i A.j={A.i}) :=by
  let rot:=rotate D A.i
  have inj:=rotate_inj D hb A.i
  obtain ⟨s,eq⟩:=rotate_onto D hb A.i A.j
  have z : rot 0=A.i:=rfl
  have step (k : I) : rot (k+1)=N D (rot k):=(shift D hb A.i k 1).symm.trans (path_step D (rot k) 0)
  have a : rot 1=N D A.i:=step 0
  have b : rot 2=N D (N D A.i):=by rw [show (2:I)=1+1 by rfl,step 1,a]
  have c : rot s=A.j:=eq
  have d : rot (s+1)=N D A.j:=by rw [step,c]
  have e : rot (s+2)=N D (N D A.j):=by rw [show s+2=(s+1)+1 by abel,step,d]
  have old:=Classification.B17Profile.Outer.SeventeenProfile.disjoint_edges D span A.diff
  rw [A.lx,A.ly] at old
  have disjoint : Disjoint ({0,1}:Finset I) {s,s+1}:=by
    apply Finset.disjoint_left.mpr
    intro t left right
    have hl : rot t ∈ ({A.i, N D A.i} : Finset (Fin D.B)) := by
      rcases Finset.mem_insert.mp left with ht | ht
      · simp [ht, z]
      · simp [Finset.mem_singleton.mp ht, a]
    have hr : rot t ∈ ({A.j, N D A.j} : Finset (Fin D.B)) := by
      rcases Finset.mem_insert.mp right with ht | ht
      · simp [ht, c]
      · simp [Finset.mem_singleton.mp ht, d]
    exact Finset.disjoint_left.mp old hl hr
  let U:Finset I:={0,1,2}
  let W:Finset I:={s,s+1,s+2}
  have lift : (U∩W).image rot=common D A.i A.j:=by
    rw [Finset.image_inter _ _ inj]
    dsimp only [rot] at z a b c d e
    simp only [U,W,Finset.image_insert,Finset.image_singleton,z,a,b,c,d,e,common,ends]
  rcases canonical s disjoint with flat|⟨base,touch⟩|⟨base,touch⟩
  · left
    change U∩W=∅ at flat
    rw [←lift,flat,Finset.image_empty]
  · right;left
    refine ⟨b.symm.trans ((congrArg rot base).trans c),?_⟩
    change U∩W={s} at touch
    rw [←lift,touch,Finset.image_singleton,c]
  · right;right
    refine ⟨e.symm.trans ((congrArg rot base).trans z),?_⟩
    change U∩W={0} at touch
    rw [←lift,touch,Finset.image_singleton,z]

end
end DiskCovering.N30.Lower.B18.TwoEars.Endpoints
