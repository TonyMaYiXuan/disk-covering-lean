module

public import DiskCovering.N24.Lower.B15.Circle.SixBlockChord
public import DiskCovering.N24.Lower.B15.OuterSizes
meta import DiskCovering.N24.Lower.B15.Circle.SixBlockChord
meta import DiskCovering.N24.Lower.B15.OuterSizes

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle.SixWheel
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B15.Circle.CoreLabels DiskCovering.N24.Lower.B15.Circle.CoreCatalogue DiskCovering.N24.Lower.B14 B14.OwnerFan DiskCovering.N24.Lower.B15.Circle.SixBlock DiskCovering.N24.Lower.B15.GuardRuns DiskCovering.N24.Lower.B15.ZeroFans
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open B13.OriginalTriangle DiskCovering.N24.Lower.B15.OuterPrices DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D) (V : Cut D C) (L : Labels D C)
private abbrev rot := finRotate 8
def shell (i : Fin 8) := C.rim.vertex (V.site i)
def deep := L.site 8
def idx (i : Fin 8) : Fin 14 := if i∈zeros D C V then 11 else 8
def w (i : Fin 8) : ℝ := (B14.SharedPacket.price (idx D C V i):ℚ)
def coreFace (i : Fin 8) := C.rim.insideFace (V.site i)
def rimFace (i : Fin 8) := C.rim.outsideFace (V.site i)
def shellFee (f : D.Face) := ∑ i : Fin 8,w D C V i*B13.OriginalTriangle.corner f (shell D C V i)
def fee (f : D.Face) := shellFee D C V f-(1/8)*B13.OriginalTriangle.corner f (deep D C L)
def areaFee (f : D.Face) := area f/comparisonRadius^2+fee D C V L f

private theorem deep_mem : deep D C L∈deepSites D.center := L.deep 0
private theorem internal (i : Fin 8) : shell D C V i∈interiorSites D.center :=
  originalBlock_subset C.root (Finset.mem_inter.mp (C.rim.vertex_mem (V.site i))).1
private theorem distinct (i : Fin 8) : shell D C V i≠deep D C L := fun e=>
  (Finset.mem_sdiff.mp (deep_mem D C L)).2 (e ▸ (Finset.mem_inter.mp (C.rim.vertex_mem (V.site i))).2)
private theorem inj : Function.Injective (shell D C V) := C.rim.vertex.injective.comp V.site.injective
private theorem ne_next (i : Fin 8) : i≠rot i := by fin_cases i <;> decide +kernel

private theorem deep38 : ∀ f : Port,(8:Site)∈bits 38 f := by native_decide

private theorem shape (a : Action) (hit : (family D C L).image vertices=pattern 38 a) (i : Fin 8) :
    (coreFace D C V i).val={shell D C V i,shell D C V (rot i),deep D C L} := by
  let s:=V.site i
  let f:=coreFace D C V i
  have core : f∈DiskCovering.N24.Lower.B15.Circle.CoreLabels.original D C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,C.rim.inside_subset s⟩
  have enc:=Finset.mem_image_of_mem (encoded D C L) core
  have tag:=Finset.mem_image_of_mem vertices enc
  change vertices (encoded D C L f)∈(family D C L).image vertices at tag
  rw [hit] at tag
  obtain ⟨k,_,ek⟩:=Finset.mem_image.mp tag
  have present:=Finset.mem_image_of_mem (act a) (deep38 k)
  change (act a 8)∈(bits 38 k).image (act a) at present
  change (bits 38 k).image (act a)=_ at ek
  rw [ek,show act a 8=8 by simp [act]] at present
  have deep_in:= (DiskCovering.N24.Lower.B15.Circle.CoreIncidence.occurs D C L core 8).mp present
  obtain ⟨_,_,left,right,_,_⟩:=directed_edge_owners D.normalizedCover _ (C.rim.inside_edge s)
  apply B14.M23Ledger.shape D left _ deep_in ((inj D C V).ne (ne_next i)) (distinct D C V L _) (distinct D C V L _)
  simpa only [s,shell,V.next] using right

private theorem outer (i : Fin 8) : (rimFace D C V i).val=
    {shell D C V i,shell D C V (rot i),C.rim.support (V.site i)} := by
  simpa only [rimFace,shell,V.next] using C.rim.outside_vertices (V.site i)

private theorem notOwner (i : Fin 8) : ∀ j,shell D C V j≠C.rim.support (V.site i) := fun j e=>
  (mem_interiorSites.mp (internal D C V j)) (e.symm ▸ C.rim.support_outer (V.site i))

private theorem pairFee (i : Fin 8) {t : Fin D.m} {f : D.Face}
    (sh : f.val={shell D C V i,shell D C V (rot i),t})
    (no : ∀ j,shell D C V j≠t) :
    shellFee D C V f=w D C V i*B13.OriginalTriangle.corner f (shell D C V i)+w D C V (rot i)*B13.OriginalTriangle.corner f (shell D C V (rot i)) := by
  let P : Finset (Fin 8):={i,rot i}
  have vr : (∑ j : Fin 8,w D C V j*B13.OriginalTriangle.corner f (shell D C V j))=
      ∑ j∈P,w D C V j*B13.OriginalTriangle.corner f (shell D C V j) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ missing
    have off : shell D C V j∉f.val := by
      rw [sh]
      simpa only [P,Finset.mem_insert,Finset.mem_singleton,(inj D C V).eq_iff,no j,or_false] using missing
    rw [B13.OriginalTriangle.corner,dite_eq_right off,mul_zero]
  simpa [shellFee,P,ne_next] using vr

private theorem core_sum (H : ActualLayer D C) (a : Action) (hit : (family D C L).image vertices=pattern 38 a)
    (g : D.Face→ℝ) : (∑ f∈original D C,g f)=∑ i : Fin 8,g (coreFace D C V i) := by
  let f:=coreFace D C V
  have no (i : Fin 8) : rot (rot i)≠i := by fin_cases i <;> decide +kernel
  have one : Function.Injective f := by
    intro i j e
    have sets:=congrArg Subtype.val e
    change (coreFace D C V i).val=(coreFace D C V j).val at sets
    rw [shape D C V L a hit,shape D C V L a hit] at sets
    have x : shell D C V i∈({shell D C V j,shell D C V (rot j),deep D C L}:Finset _) := sets ▸ Finset.mem_insert_self _ _
    have y : shell D C V (rot i)∈({shell D C V j,shell D C V (rot j),deep D C L}:Finset _) :=
      sets ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    simp only [Finset.mem_insert,Finset.mem_singleton,(inj D C V).eq_iff,distinct,or_false] at x y
    rcases x with eq|eq
    · exact eq
    · rw [eq] at y
      rcases y with h|h
      · exact False.elim (no j h)
      · exact False.elim ((ne_next j) (rot.injective h).symm)
  have img : Finset.univ.image f=DiskCovering.N24.Lower.B15.Circle.CoreLabels.original D C := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,C.rim.inside_subset _⟩
    · rw [Finset.card_image_of_injective _ one,DiskCovering.N24.Lower.B15.OuterCapacity.coreCard D C H];simp
  rw [←img,Finset.sum_image (fun _ _ _ _ e=>one e)]

private theorem price_book :
    (B14.Leaf.actual.triangle 8 8 3=2288271954700 ∧ B14.Leaf.actual.triangle 8 8 4=2393086833322) ∧
    (B14.Leaf.actual.triangle 11 8 3=2757095673053 ∧ B14.Leaf.actual.triangle 11 8 4=2852005633123) ∧
    (B14.Leaf.actual.triangle 8 11 3=2757095673053 ∧ B14.Leaf.actual.triangle 8 11 4=2852005633123) ∧
    (B16.CapIntervals.ordinaryIntercept 2 8= -213081/125000 ∧
      B16.CapIntervals.earIntercept 2 8= -2815439/1000000) := by native_decide

private def small : ℝ := (2288271954700+2393086833322)/10^12
private def big : ℝ := (2757095673053+2852005633123)/10^12

private theorem price_pair (hr : R≤comparisonRadius) (H : ActualLayer D C) (hb : D.B=15)
    (six : (B14.SupportCircle.used D C.rim).card=6) (a : Action) (hit : (family D C L).image vertices=pattern 38 a)
    (i : Fin 8) : areaFee D C V L (coreFace D C V i)+areaFee D C V L (rimFace D C V i)≤
      if i∈zeros D C V ∨ rot i∈zeros D C V then big else small := by
  let f:=coreFace D C V i
  let g:=rimFace D C V i
  let j:=rot i
  let x:=shell D C V i
  let y:=shell D C V j
  let o:=C.rim.support (V.site i)
  let d:=deep D C L
  have F:=shape D C V L a hit i
  have G:=outer D C V i
  have xy : x≠y := (inj D C V).ne (ne_next i)
  have hu:=D.rho_lt.le.trans hr
  have rp:=B13.Degree.positive_radius D
  have fi:=B14.FacePrices.single (idx D C V i) (idx D C V j) 3 D.normalizedCover rp (rp.trans_le hu) hu
    F xy (distinct D C V L _) (distinct D C V L _)
  have gi:=B14.FacePrices.single (idx D C V i) (idx D C V j) 4 D.normalizedCover rp (rp.trans_le hu) hu
    G xy (notOwner D C V i _) (notOwner D C V i _)
  have off : d∉g.val := by
    rw [G]
    have do' : d ≠ o := by
      intro e
      have internalD := mem_interiorSites.mp (Finset.mem_sdiff.mp (deep_mem D C L)).1
      apply internalD
      change d ∈ unitBoundaryCells D.center
      rw [e]
      exact C.rim.support_outer (V.site i)
    change d ∉ ({x, y, o} : Finset _)
    have dx : d ≠ x := (distinct D C V L i).symm
    have dy : d ≠ y := (distinct D C V L j).symm
    simp [dx, dy, do']
  have cg : B13.OriginalTriangle.corner g d=0 := dite_eq_right off
  have cf:=pairFee D C V i F (distinct D C V L)
  have rg:=pairFee D C V i G (notOwner D C V i)
  have both := separated D C H hr hb six V i
  change (area f/comparisonRadius^2+(shellFee D C V f-1/8*B13.OriginalTriangle.corner f d))+
      (area g/comparisonRadius^2+(shellFee D C V g-1/8*B13.OriginalTriangle.corner g d))≤_
  rw [cf,rg,cg]
  by_cases l : i∈zeros D C V <;> by_cases r : j∈zeros D C V
  · exact False.elim (both l r)
  all_goals
    have turn : rot i = j := rfl
    simp only [turn] at ⊢
    norm_num [w, idx, l, r, B14.SharedPacket.price, small, big, f, g, d] at fi gi ⊢
    first
    | rw [price_book.1.1] at fi; rw [price_book.1.2] at gi
    | rw [price_book.2.1.1] at fi; rw [price_book.2.1.2] at gi
    | rw [price_book.2.2.1.1] at fi; rw [price_book.2.2.1.2] at gi
    norm_num at fi gi
    have next : j = (i + 1 : Fin 8) := finRotate_apply i
    rw [next]
    linarith only [fi, gi]

private theorem boundary_lower (H : ActualLayer D C) (hr : R≤comparisonRadius)
    (hb : D.B=15) (hm : D.m=24) :
    15*(-213081/125000)+6*(2*Real.pi)≤∑ p : positions D C,charge D C H p (1/2) := by
  have ps:=DiskCovering.N24.Lower.B15.OuterPrices.prices D C H hr hb
  have sh:=DiskCovering.N24.Lower.B15.OuterSizes.actual D C H hr hb hm
  obtain ⟨spans,angles⟩:=DiskCovering.N24.Lower.B15.OuterTotals.both D C H hr hb
  have row (p : positions D C) : (-213081/125000)*(DiskCovering.N24.Lower.B15.OuterPrices.span D C H p:ℝ)+
      6*DiskCovering.N24.Lower.B15.OuterPrices.angle D C H p≤charge D C H p (1/2) := by
    have m0:=(DiskCovering.N24.Lower.B15.OuterPrices.short D C H hr hb p).1
    have m1:=sh.short p
    rcases (show DiskCovering.N24.Lower.B15.OuterPrices.span D C H p=1 ∨ DiskCovering.N24.Lower.B15.OuterPrices.span D C H p=2 by omega) with one|two
    · have pr:=(ps p 2 8).1 one
      rw [price_book.2.2.2.1] at pr
      norm_num [one,B16.CapIntervals.price,B16.CapIntervals.rate] at pr ⊢
      exact pr
    · have pr:=(ps p 2 8).2 two
      rw [price_book.2.2.2.2] at pr
      norm_num [two,B16.CapIntervals.price,B16.CapIntervals.rate] at pr ⊢
      linarith
  have acc:=Finset.sum_le_sum (s:=Finset.univ) (fun p _=>row p)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Nat.cast_sum,spans,angles] at acc
  convert acc using 1
  norm_num

private theorem middle_fee (H : ActualLayer D C) (_hr : R≤comparisonRadius) (_hb : D.B=15)
    (p : positions D C) : fee D C V L (DiskCovering.N24.Lower.B15.OuterPrices.face D C p)=
      (1/2)*B13.OriginalTriangle.corner (DiskCovering.N24.Lower.B15.OuterPrices.face D C p) (C.rim.vertex p.1) := by
  let f:=DiskCovering.N24.Lower.B15.OuterPrices.face D C p
  let i:=V.site.symm p.1
  let a:=D.boundary.owner (ends D C H p).1
  let b:=D.boundary.owner (ends D C H p).2
  have z : V.site i=p.1 := V.site.apply_symm_apply _
  have F:f.val={shell D C V i,a,b} := by
    simpa only [shell,z,a,b,f] using (DiskCovering.N24.Lower.B15.OuterPrices.labels D C H p).1
  have no (v : Fin D.B) (k : Fin 8) : shell D C V k≠D.boundary.owner v := fun e=>
    (mem_interiorSites.mp (internal D C V k)) (e.symm ▸ D.boundary.owner_boundary _)
  have dn (v : Fin D.B) : deep D C L≠D.boundary.owner v := fun e=>
    (mem_interiorSites.mp (Finset.mem_sdiff.mp (deep_mem D C L)).1) (e.symm ▸ D.boundary.owner_boundary _)
  have ddef : deep D C L∉f.val := by rw [F];simp [a,b,Ne.symm (distinct D C V L i),dn]
  have sf : shellFee D C V f=w D C V i*B13.OriginalTriangle.corner f (shell D C V i) := by
    apply Finset.sum_eq_single i
    · intro k _ ne
      have off : shell D C V k∉f.val := by rw [F];simp [a,b,(inj D C V).ne ne,no]
      rw [B13.OriginalTriangle.corner,dite_eq_right off,mul_zero]
    · simp
  have nz : i∉zeros D C V := by
    intro zero
    have h:=(Finset.mem_filter.mp zero).2
    have prev : V.site (rot.symm i)=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous C.rim (V.site i) := by
      apply (finRotate _).injective
      rw [←V.next,Equiv.apply_symm_apply,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous]
    change guard D C (V.site (rot.symm i))=guard D C (V.site i) at h
    rw [prev,z] at h
    have len:=(zero_degree D C p.1 h).1
    have len2:=p.2.isLt
    omega
  change shellFee D C V f-1/8*B13.OriginalTriangle.corner f (deep D C L)=_
  rw [sf,show B13.OriginalTriangle.corner f (deep D C L)=0 from dite_eq_right ddef]
  norm_num [w,idx,nz,B14.SharedPacket.price,shell,z,f]

private theorem pure_fee {f : D.Face} (pure : f∈B16.FanCount.pure D) : fee D C V L f=0 := by
  have off {v} (inside : v∈interiorSites D.center) : v∉f.val := by
    intro m
    have t : v∈B16.FanCount.marks D f := Finset.mem_filter.mpr ⟨m,inside⟩
    rw [(Finset.mem_filter.mp pure).2] at t
    exact Finset.notMem_empty _ t
  have per (i) : w D C V i*B13.OriginalTriangle.corner f (shell D C V i)=0 := by
    rw [B13.OriginalTriangle.corner,dite_eq_right (off (internal D C V i)),mul_zero]
  have d : B13.OriginalTriangle.corner f (deep D C L)=0 := dite_eq_right (off (Finset.mem_sdiff.mp (deep_mem D C L)).1)
  simp only [fee,shellFee,d,per,mul_zero,sub_zero,Finset.sum_const_zero]

private theorem full_stars (H : ActualLayer D C) (six : (B14.SupportCircle.used D C.rim).card=6) :
    (∑ f : D.Face,fee D C V L f)= (37/8)*(2*Real.pi) := by
  let Z:=zeros D C V
  have cnt : Z.card=2 := by
    have h := zero_count D C H V
    change Z.card + (B14.SupportCircle.used D C.rim).card = 8 at h
    omega
  have shape (i : Fin 8) : w D C V i=1/2+(if i∈Z then 3/8 else 0) := by
    by_cases h : i∈Z <;> norm_num [w,idx,show zeros D C V=Z by rfl,h,B14.SharedPacket.price]
  have sw : (∑ i : Fin 8,w D C V i)=19/4 := by
    simp_rw [shape]
    rw [Finset.sum_add_distrib,←Finset.sum_filter]
    norm_num [cnt]
  have sh (i : Fin 8) : (∑ f : D.Face,B13.OriginalTriangle.corner f (shell D C V i))=2*Real.pi :=
    sum_star D.normalizedCover (mem_interiorSites.mp (internal D C V i))
  have dp:=sum_star D.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp (deep_mem D C L)).1)
  unfold fee shellFee
  rw [Finset.sum_sub_distrib,Finset.sum_comm]
  simp only [←Finset.mul_sum,sh,dp,←Finset.sum_mul,sw]
  ring

private theorem priced_sum (H : ActualLayer D C) (hr : R≤comparisonRadius) (hb : D.B=15)
    (six : (B14.SupportCircle.used D C.rim).card=6) (a : Action) (hit : (family D C L).image vertices=pattern 38 a) :
    (∑ i : Fin 8, (areaFee D C V L (coreFace D C V i) + areaFee D C V L (rimFace D C V i)))≤4*small+4*big := by
  let Z:=zeros D C V
  let A:=Z.image rot.symm
  have cnt : Z.card=2 := by
    have h := zero_count D C H V
    change Z.card + (B14.SupportCircle.used D C.rim).card = 8 at h
    omega
  have mem (k : Fin 8) : k∈A ↔ rot k∈Z := by
    constructor
    · intro m
      obtain ⟨z,h,rfl⟩:=Finset.mem_image.mp m
      simpa only [Equiv.apply_symm_apply] using h
    · intro m
      exact Finset.mem_image.mpr ⟨rot k,m,rot.symm_apply_apply _⟩
  have dis : Disjoint Z A := Finset.disjoint_left.mpr (fun i zi ai=>separated D C H hr hb six V i zi ((mem i).mp ai))
  have card : (Z∪A).card=4 := by
    rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ rot.symm.injective,cnt]
  have pointwise (i : Fin 8) := price_pair D C V L hr H hb six a hit i
  have upper (i : Fin 8) : areaFee D C V L (coreFace D C V i)+areaFee D C V L (rimFace D C V i)≤
      small+(if i∈Z∪A then big-small else 0) := by
    have eq : (i∈Z ∨ rot i∈Z) ↔ i∈Z∪A := by rw [Finset.mem_union,mem]
    have h:=pointwise i
    change _ ≤ (if i ∈ Z ∨ rot i ∈ Z then big else small) at h
    by_cases on : i∈Z∪A <;> simp only [eq,on,ite_true,ite_false] at h ⊢ <;> linarith
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>upper i)
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,show Finset.univ.filter (·∈Z∪A)=Z∪A by ext i;simp,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,Fintype.card_fin,card,Nat.cast_ofNat] at h
  rw [Finset.sum_add_distrib]
  linarith

include V in
theorem excludes (H : ActualLayer D C) (hr : R≤comparisonRadius) (hb : D.B=15) (hm : D.m=24)
    (six : (B14.SupportCircle.used D C.rim).card=6) (a : Action) (hit : (family D C L).image vertices=pattern 38 a) : False := by
  let I:=DiskCovering.N24.Lower.B15.Circle.CoreLabels.original D C
  let P:=DiskCovering.N24.Lower.B15.OuterPrices.positions D C
  let den:=comparisonRadius^2
  have total:=DiskCovering.N24.Lower.B15.OuterPartition.parts D C H (fee D C V L)
  rw [full_stars D C V L H six,Finset.sum_eq_zero (fun f hf=>pure_fee D C V L hf),add_zero] at total
  simp_rw [middle_fee D C V L H hr hb] at total
  have area:=congrArg (fun x : ℝ=>x/den) (DiskCovering.N24.Lower.B15.OuterPartition.area_balance D C H)
  rw [add_div] at area
  let geom (p : P):=B16.CapBoundary.edgeCross D
    (D.boundary.owner (ends D C H p).1,D.boundary.owner (ends D C H p).2)/2-
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area (DiskCovering.N24.Lower.B15.OuterPrices.face D C p)
  let theta (p : P):=B13.OriginalTriangle.corner (DiskCovering.N24.Lower.B15.OuterPrices.face D C p) (C.rim.vertex p.1)
  change (∑ p : P,geom p)/den=(∑ f∈I,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f)/den+
    (∑ s,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area (C.rim.outsideFace s))/den at area
  change (37/8)*(2*Real.pi)=(∑ f∈I,fee D C V L f)+(∑ s,fee D C V L (C.rim.outsideFace s))+
    ∑ p : P,(1/2)*theta p at total
  rw [←Finset.mul_sum] at total
  have balance : (∑ p : P,charge D C H p (1/2))+(37/8)*(2*Real.pi)=
      (∑ f∈I,areaFee D C V L f)+∑ s,areaFee D C V L (C.rim.outsideFace s) := by
    change (∑ p : P,(geom p/den-(1/2)*theta p))+(37/8)*(2*Real.pi)=
      (∑ f∈I,(DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f/den+fee D C V L f))+
      ∑ s,(DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area (C.rim.outsideFace s)/den+fee D C V L (C.rim.outsideFace s))
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum]
    linarith only [area,total]
  rw [core_sum D C V L H a hit,←V.site.sum_comp (fun s=>areaFee D C V L (C.rim.outsideFace s))] at balance
  have up:=priced_sum D C V L H hr hb six a hit
  rw [Finset.sum_add_distrib] at up
  have lo:=boundary_lower D C H hr hb hm
  norm_num [small,big] at up
  change (∑ p : P, charge D C H p (1 / 2)) + (37 / 8) * (2 * Real.pi) =
      (∑ i : Fin 8, areaFee D C V L (coreFace D C V i)) +
      ∑ i : Fin 8, areaFee D C V L (rimFace D C V i) at balance
  linarith only [up, lo, balance, Real.pi_gt_d20]

end
end DiskCovering.N24.Lower.B15.Circle.SixWheel

