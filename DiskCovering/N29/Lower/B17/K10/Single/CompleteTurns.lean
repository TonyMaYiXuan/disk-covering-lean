module

public import DiskCovering.N29.Lower.B17.K10.Single.Seams
meta import DiskCovering.N29.Lower.B17.K10.Single.Seams
public import DiskCovering.N29.Lower.B17.K10.Single.ProviderArc
meta import DiskCovering.N29.Lower.B17.K10.Single.ProviderArc
public import DiskCovering.N29.Lower.B17.K10.Single.CompleteRingBank
meta import DiskCovering.N29.Lower.B17.K10.Single.CompleteRingBank

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.CompleteFrontier
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (outside)
open Geometry.Basic (blend cross dot length length_sq sqNorm sqNorm_nonneg vsub)
open Geometry.Rod (orient)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle B17Unit22.DeepCircle B17Unit22.SecondFrontier Geometry.Basic.OrthogonalPhase
open scoped BigOperators Classical
noncomputable section
variable {n:Nat} {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cover:covers n d r}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

def event (W:Drawn C) (Z:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C) (i:Fin Z.row.walk.length):Point:=
  reflected W.direction (Z.point i)

theorem shell (W:Drawn C) (j:Slot10) :
    W.V (shellNode j)=reflected W.direction (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.circleSites C j):=by
  change W.V (coreNode (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j))=_
  rw [W.raw _ (node_index.2.1 _).2.1,(original_sites C).2];rfl

theorem mirror_dot (s:Bool) (x y:Point) :
    dot (reflected s x) (reflected s y)=dot x y:=by cases s <;> simp [reflected,reflect,dot]
theorem mirror_blend (s:Bool) (x y:Point) (t:ℝ) :
    reflected s (blend t x y)=blend t (reflected s x) (reflected s y):=by
  cases s <;> apply Prod.ext
  all_goals dsimp [reflected,reflect,blend]
  ring

structure Incidence (x y inside outside z:Point) (V:Node→Point) : Prop where
  circle : length z=B17Unit22.SecondFrontier.boundary
  innerCap : length inside<B17Unit22.SecondFrontier.boundary
  outerCap : B17Unit22.SecondFrontier.boundary≤length outside
  tangent : sqNorm z≤dot z outside
  equal : sqDist z x=sqDist z y
  unit : sqDist z x≤1
  nearest : ∀ k,k.val<22 → sqDist z x≤sqDist z (V k)
  segment : ∃ t∈Set.Ioc (0:ℝ) 1,z=blend t outside inside

theorem geometry (W:Drawn C) (Z:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C) (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ))
    (i:Fin Z.row.walk.length) :
    let a:=Z.row.walk.get i
    Incidence (W.V (shellNode a.a)) (W.V (shellNode a.b)) (W.V (faceNode (faceCore a.inner)))
      (W.V (faceNode a.outer)) (event W Z i) W.V:=by
  let e:=Z.row.walk.get i
  obtain ⟨t,limits,point,ray,eq,nearest⟩:=Z.cut i
  obtain ⟨inner,outer,_⟩:=Z.contact e (List.get_mem ..)
  have core : originalFace C (faceCore e.inner)=coreFace C e.inner:=by
    obtain ⟨l,p⟩:=node_index.2.2.2.2.1 e.inner;simp [originalFace,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.realizedFace,l,p]
  have raw:=nearest (shellPoint C e.a) (by simp [e])
  dsimp only
  rw [W.witnesses,W.witnesses,core,shell,shell]
  constructor
  · rw [event,reflected_length,Z.onCircle]
  · rwa [reflected_length]
  · rwa [reflected_length]
  · rw [event,←length_sq,reflected_length,length_sq,mirror_dot];exact ray
  · rw [event,reflected_distance,reflected_distance];exact eq
  · rw [event,reflected_distance];exact raw.2.trans (global_scale M cap)
  · intro k hk;rw [event,W.raw _ hk,reflected_distance,reflected_distance];exact raw.1 _
  · exact ⟨t,limits,by rw [event,point,mirror_blend];rfl⟩

theorem order_along {x y u v z:Point} {V:Node→Point} (h:Incidence x y u v z V) :
    0≤dot (vsub z u) (vsub v z):=by
  obtain ⟨t,p,rfl⟩:=h.segment
  have eq:dot (vsub (blend t v u) u) (vsub v (blend t v u))=t*(1-t)*sqNorm (vsub v u):=by
    dsimp [dot,vsub,blend,sqNorm];ring
  rw [eq];exact mul_nonneg (mul_nonneg p.1.le (sub_nonneg.mpr p.2)) (sqNorm_nonneg _)

theorem bisector_area {x y u z:Point} (separate:x≠y)
    (lower:sqDist u x=sqDist u y) (top:sqDist z x=sqDist z y) :
    orient u x z+orient u y z=0:=by
  let e:=vsub x y
  let m:Point:=(x.1+y.1-2*u.1,x.2+y.2-2*u.2)
  let w:=vsub z u
  have pos:0<sqNorm e:=by
    by_contra! bad
    have ax : (x.1-y.1)^2+(x.2-y.2)^2≤0:=by simpa [e,sqNorm,vsub,pow_two] using bad
    have a:(x.1-y.1)^2=0:=le_antisymm (by linarith only [ax,sq_nonneg (x.2-y.2)]) (sq_nonneg _)
    have b:(x.2-y.2)^2=0:=le_antisymm (by linarith only [ax,sq_nonneg (x.1-y.1)]) (sq_nonneg _)
    exact separate (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp a)) (sub_eq_zero.mp (sq_eq_zero_iff.mp b)))
  have first:dot e m=0:=by dsimp [e,m,vsub,dot];dsimp [sqDist] at lower;nlinarith only [lower]
  have second:dot e w=0:=by dsimp [e,w,vsub,dot];dsimp [sqDist] at lower top;nlinarith only [lower,top]
  have id:sqNorm e*cross m w=dot e m*cross e w-cross e m*dot e w:=by dsimp [sqNorm,cross,dot];ring
  rw [first,second,zero_mul,mul_zero,sub_zero] at id
  have zero:cross m w=0:=(mul_eq_zero.mp id).resolve_left pos.ne'
  convert zero using 1
  dsimp [m,w,orient,cross,vsub];ring
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.CompleteFrontier
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.CompleteFrontier
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Inner inner)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource K11.Classification.SeventeenEleven.Ear
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle
open scoped BigOperators Classical

def cycle (a:Fin 4) : List DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Step:=
  (if a.val/2=0 then [⟨0,2,1,0⟩] else [⟨0,1,0,12⟩,⟨1,2,0,13⟩])++
    [⟨2,3,3,14⟩]++
    (if a.val%2=0 then [⟨3,5,5,4⟩] else [⟨3,4,4,15⟩,⟨4,5,4,16⟩])++
    [⟨5,6,6,17⟩,⟨6,7,8,18⟩,⟨7,8,9,19⟩,⟨8,9,10,20⟩,⟨9,0,2,21⟩]
def knownCycle (z:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Row):=(List.finRange 4).any (fun a=>decide (cycle a=z.walk))
theorem cycles : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.books.all (fun b=>if b.key=421 then b.rows.all knownCycle else true)=true:=by native_decide

noncomputable section
variable {n:Nat} {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cover:covers n d r}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

theorem actual_cycle (W:Drawn C) (Z:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C) (k:C.key=421):
    ∃ a:Fin 4,cycle a=Z.row.walk:=by
  obtain ⟨b,bm,eq,mem⟩:=Z.catalogued
  have test:=List.all_eq_true.mp cycles b bm
  rw [ite_eq_left (eq.trans k)] at test
  obtain ⟨a,_,h⟩:=List.any_eq_true.mp (List.all_eq_true.mp test _ mem)
  exact ⟨a,of_decide_eq_true h⟩

theorem common (W:Drawn C) (Z:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C) (M:CappedMinimum 29 n r d)
    (A:Autonomous d m r D.labels S) (hn:n=29) (full:S=Finset.univ\positiveOwners d)
    (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (inner:Inner D S) (one:(origins D hb).card=1)
    (k:C.key=421) (swap:W.swap=false) :
    ¬∃ s∈rings,∃ v∈s.leaves,v.window.contains (boxPoint W):=by
  rintro ⟨s,sm,v,vm,inBox⟩
  have h:=List.all_eq_true.mp ringAudit.2 s sm
  obtain ⟨t,chk⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨ok,id⟩:=Bool.and_eq_true_iff.mp t
  obtain ⟨key,near⟩:=of_decide_eq_true id
  have le:=List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 v vm
  have known : 5≤Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low (421 : Fin 471) ∧ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high 421≤7 ∧ 5<Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high 421 := by native_decide
  have grades : 5≤Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key ∧ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key≤7 ∧ 5<Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key := by
    rw [k]
    exact known
  exact leaf_closed W Z M A hn full coarse cap inner one grades.1 grades.2.1 grades.2.2 s v
    (key.trans k.symm) (near.trans swap.symm) inBox le (List.all_eq_true.mp chk v vm)
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.CompleteFrontier
end

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SecondCircle.Atlas
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas (Winding order oriented subarc_price trace)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle (Frame)
open Geometry.Basic (length)
open Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SecondFrontier Geometry.Basic.PrincipalAngleLift
open scoped BigOperators Classical
noncomputable section
variable {n:Nat} {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cover:covers n d r}
variable {F:Frame D S} {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

theorem ordered_walk (W:Winding F C) (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ))
    (i j:Fin W.row.walk.length) (k:Nat)
    (endpoint:trace W.row i k=j)
    (simple:∀ a b:Fin k,trace W.row i a.val=trace W.row i b.val → a=b) :
    ∃ u:ℝ,max 0 (1-((W.row.walk.length-k:Nat):ℝ)*(gap:ℝ))≤u ∧
      u≤min 1 ((k:ℝ)*(gap:ℝ)) ∧ (turnRotation (W.sign*u)).apply (W.point i)=W.point j:=by
  let path:=trace W.row i
  let I:=(Finset.range k).image path
  have inj:Set.InjOn path (Finset.range k:Set Nat):=by
    intro a ha b hb h;exact congrArg Fin.val (simple ⟨a,Finset.mem_range.mp ha⟩ ⟨b,Finset.mem_range.mp hb⟩ h)
  have next (q:Nat) (_:q<k):path (q+1)=finRotate W.row.walk.length (path q):=Function.iterate_succ_apply' _ q _
  have first:path 0=i:=rfl
  let price:=∑ a∈I,oriented W a
  have total : (∑ a,oriented W a)=1:=W.turnSum
  have nonneg (J : Finset (Fin W.row.walk.length)):0≤∑ a∈J,oriented W a:=
    Finset.sum_nonneg (fun j _=>order W M cap j)
  have card : I.card=k:=by dsimp [I];rw [Finset.card_image_of_injOn inj,Finset.card_range]
  have count : (Finset.univ\I).card=W.row.walk.length-k:=by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,card]
  have pair:=Finset.sum_sdiff (f:=oriented W) (Finset.subset_univ I)
  rw [total] at pair
  have right:price≤1:=by dsimp [price];linarith only [pair,nonneg (Finset.univ\I)]
  have fees:=subarc_price W I
  have plus : 0≤(gap:ℝ):=by norm_num [gap]
  have upper:price≤(k:ℝ)*(gap:ℝ):=by simpa only [card] using fees.2.trans (min_le_left ..)
  have lower:1-((W.row.walk.length-k:Nat):ℝ)*(gap:ℝ)≤price:=by
    simpa only [count] using (le_max_right ..).trans fees.1
  refine ⟨price,max_le (nonneg I) lower,le_min right upper,?_⟩
  let X:=fun k=>W.point (path k)
  let L:=Geometry.Basic.PrincipalAngleLift.actual (n:=k) X (fun a _=>by change 0<length (W.point _);rw [W.onCircle];norm_num [boundary])
  let u:=L.angle k-L.angle 0
  have id : W.sign*u=price:=by
    dsimp only [u,price,I]
    rw [L.total,Finset.sum_image inj]
    unfold Geometry.Basic.PrincipalAngleLift.«prefix»;rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro b mem
    dsimp only [X,oriented];rw [next b (Finset.mem_range.mp mem)]
  have ss : W.sign*price=u:=by rw [←id];rcases W.unitSign with k|k <;> simp [k]
  rw [ss]
  have start:=L.polar 0 (Nat.zero_le _)
  have finish:=L.polar k le_rfl
  change W.point (path 0)=_ at start
  change W.point (path k)=_ at finish
  rw [show length (X 0)=boundary from W.onCircle _,first] at start
  rw [show length (X k)=boundary from W.onCircle _,show path k=j from endpoint] at finish
  rw [start,turnRotation_polar,show L.angle 0+u=L.angle k by dsimp [u];ring]
  exact finish.symm
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SecondCircle.Atlas
