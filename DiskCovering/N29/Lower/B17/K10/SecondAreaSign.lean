module

public import DiskCovering.N29.Lower.B17.K10.SecondLimit
public import DiskCovering.Energy.Analytic.AffineCosineEnvelope

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length)
open Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SecondFrontier Geometry.Basic.PrincipalAngleLift
open scoped BigOperators Classical Fin.NatCast
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {S : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {F : Frame D S} {C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

theorem locate (W : Winding F C) (j : RimIndex) (f : Face) (direct : faceDirect C.key j f) :
    ∃ i,represents W.row i j f:=(of_decide_eq_true W.ranges_valid).1 j f direct

theorem direct_window (W : Winding F C) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    {i j : Fin W.row.walk.length} (h : Fin 6) (pos : 0<h.val)
    (endAt : (W.row.walk.get j).a=(W.row.walk.get i).a+(h.val:RimIndex)) :
    ∃ u:ℝ, max 0 (1-((10-h.val:Nat):ℝ)*(gap:ℝ))≤u ∧
      u≤min 1 (h.val*(gap:ℝ)) ∧ (turnRotation (W.sign*u)).apply (W.point i)=W.point j := by
  obtain ⟨l,lh,compl,full,back,one⟩:=(of_decide_eq_true W.ranges_valid).2 i j h pos endAt
  let path:=trace W.row i
  let I:=(Finset.range l.val).image path
  have inj : Set.InjOn path (Finset.range l.val : Set Nat):=by
    intro a ha b hb₀ eq
    let aa : Fin l.val:=⟨a,Finset.mem_range.mp ha⟩
    let bb : Fin l.val:=⟨b,Finset.mem_range.mp hb₀⟩
    exact congrArg Fin.val (one (a₁:=aa) (a₂:=bb) eq)
  have next (q : Nat) (_ : q<l.val) : path (q+1)=finRotate W.row.walk.length (path q):=
    Function.iterate_succ_apply' _ q _
  have first : path 0=i:=rfl
  have endpoint : path l.val=j:=back
  let price:=∑ a∈I,oriented W a
  have total : (∑ a,oriented W a)=1:=W.turnSum
  have nonneg (J : Finset (Fin W.row.walk.length)):0≤∑ a∈J,oriented W a:=
    Finset.sum_nonneg (fun j _=>order W M cap j)
  have card : I.card=l.val:=by dsimp [I];rw [Finset.card_image_of_injOn inj,Finset.card_range]
  have count : (Finset.univ\I).card=W.row.walk.length-l.val:=by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,card]
  have pair:=Finset.sum_sdiff (f:=oriented W) (Finset.subset_univ I)
  rw [total] at pair
  have right:price≤1:=by dsimp [price];linarith only [pair,nonneg (Finset.univ\I)]
  have fees:=subarc_price W I
  have plus : 0≤(gap:ℝ):=by norm_num [gap]
  have cost : price≤h.val*(gap:ℝ):=by
    have q:price≤I.card*(gap:ℝ):=fees.2.trans (min_le_left ..)
    rw [card] at q;exact q.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast lh) plus)
  have left : 1-((10-h.val:Nat):ℝ)*(gap:ℝ)≤price:=by
    have q:1-((Finset.univ\I).card:ℝ)*(gap:ℝ)≤price:=(le_max_right ..).trans fees.1
    rw [count] at q
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right (by exact_mod_cast compl) plus) 1).trans q
  refine ⟨price,max_le (nonneg I) left,le_min right cost,?_⟩
  let X:=fun k=>W.point (path k)
  let L:=Geometry.Basic.PrincipalAngleLift.actual (n:=l.val) X (fun a _=>by change 0<length (W.point _);rw [W.onCircle];norm_num [boundary])
  let u:=L.angle l.val-L.angle 0
  have id : W.sign*u=price:=by
    dsimp only [u,price,I]
    rw [L.total,Finset.sum_image inj]
    unfold Geometry.Basic.PrincipalAngleLift.«prefix»;rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro b mem
    dsimp only [X,oriented];rw [next b (Finset.mem_range.mp mem)]
  have ss : W.sign*price=u:=by rw [←id];rcases W.unitSign with k|k <;> simp [k]
  rw [ss]
  have start:=L.polar 0 (Nat.zero_le _)
  have finish:=L.polar l.val le_rfl
  change W.point (path 0)=_ at start
  change W.point (path l.val)=_ at finish
  rw [show length (X 0)=boundary from W.onCircle _,first] at start
  rw [show length (X l.val)=boundary from W.onCircle _,endpoint] at finish
  rw [start,turnRotation_polar,show L.angle 0+u=L.angle l.val by dsimp [u];ring]
  exact finish.symm
end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas
end

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross length length_nonneg length_sq vsmul)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SecondFrontier
open scoped BigOperators Classical
noncomputable section

private theorem half_sine {t : ℝ} (lo : 0≤t) (hi : t≤82/100) :
    (887/1000:ℝ)*t≤Real.sin t ∧ Real.sin t≤(68/100:ℝ)*t+174/1000 := by
  have lower:=Real.sin_ge_sub_cube lo
  have square:=pow_le_pow_left₀ lo hi 2
  have cube:=mul_le_mul_of_nonneg_right square lo
  have hi5:=pow_le_pow_left₀ lo hi 5
  have up:=(abs_le.mp (DiskCovering.Energy.Analytic.AffineCosineEnvelope.sin_cubic_error t)).2
  rw [abs_of_nonneg lo] at up
  have contact:=mul_nonneg (sq_nonneg (t-4/5)) (show 0≤t+8/5 by linarith)
  constructor <;> nlinarith only [lower,cube,lo,up,contact,hi5]

theorem circumference_credit {a weight : RimIndex→ℝ}
    (turn : (∑ i,a i)=2*Real.pi) (bound : ∀ i,|a i|≤82/100)
    (low : ∀ i,(3349/10000:ℝ)^2≤weight i) (high : ∀ i,weight i≤959/1000) :
    0<∑ i,weight i*Real.sin (a i) := by
  let K : Finset RimIndex:=Finset.univ.filter fun i=>a i<0
  let L:=Finset.univ\K
  let Y:=∑ i∈L,a i
  let Z:=∑ i∈K,-a i
  let plus:=∑ i∈L,weight i*Real.sin (a i)
  let minus:=∑ i∈K,weight i*Real.sin (a i)
  have outside (i) (hi:i∈L) : 0≤a i:=by simpa [L,K] using (Finset.mem_sdiff.mp hi).2
  have inside (i) (hi:i∈K) : a i<0:=(Finset.mem_filter.mp hi).2
  have split : Y-Z=2*Real.pi:=by
    have z:=Finset.sum_sdiff (f:=a) (Finset.subset_univ K)
    rw [turn] at z;simpa [Y,Z,L,Finset.sum_neg_distrib] using z
  have fee : plus+minus=∑ i,weight i*Real.sin (a i):=Finset.sum_sdiff (Finset.subset_univ K)
  have good : (99/1000:ℝ)*Y≤plus:=by
    dsimp only [Y,plus];rw [Finset.mul_sum]
    apply Finset.sum_le_sum;intro i mem
    have t:=outside _ mem
    have small:=(half_sine t (abs_le.mp (bound i)).2).1
    have pos:=le_trans (mul_nonneg (by norm_num) t) small
    have lb:=mul_le_mul (low i) small (mul_nonneg (by norm_num) t) (by linarith only [low i] : 0≤weight i)
    nlinarith only [t,lb]
  have cheap (i) (hi:i∈K) :
      -(959/1000:ℝ)*(-a i)≤weight i*Real.sin (a i) ∧
      -(959/1000:ℝ)*(68/100*(-a i)+174/1000)≤weight i*Real.sin (a i):=by
    have t:0≤ -a i:=neg_nonneg.mpr (inside i hi).le
    have cap: -a i≤82/100 := by linarith only [(abs_le.mp (bound i)).1]
    have l:=Real.sin_le (x:= -a i) t
    have p:=(half_sine t cap).2
    have one:=mul_le_mul (high i) l (Real.sin_nonneg_of_nonneg_of_le_pi t (by linarith only [cap,Real.pi_gt_three])) (by norm_num : (0:ℝ)≤959/1000)
    have two:=mul_le_mul (high i) p (Real.sin_nonneg_of_nonneg_of_le_pi t (by linarith only [cap,Real.pi_gt_three])) (by norm_num : (0:ℝ)≤959/1000)
    rw [Real.sin_neg] at one two
    constructor <;> linarith only [one,two]
  have c1:=Finset.sum_le_sum (s:=K) fun i h=>(cheap i h).1
  have c2:=Finset.sum_le_sum (s:=K) fun i h=>(cheap i h).2
  change _≤minus at c1 c2
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at c1 c2
  change -(959/1000:ℝ)*Z≤minus at c1
  change -(959/1000:ℝ)*(68/100*Z+K.card*(174/1000))≤minus at c2
  have hZ: Z≤(K.card:ℝ)*(82/100):=by
    dsimp [Z];calc
      _≤∑ _i∈K,(82/100:ℝ):=Finset.sum_le_sum (fun i _=>by linarith only [(abs_le.mp (bound i)).1])
      _=_:=by simp [nsmul_eq_mul]
  have hY:Y≤(L.card:ℝ)*(82/100):=by
    dsimp [Y];calc
      _≤∑ _i∈L,(82/100:ℝ):=Finset.sum_le_sum (fun i _=>(abs_le.mp (bound i)).2)
      _=_:=by simp [nsmul_eq_mul]
  have ans : 0<plus+minus:=by
    by_cases small : K.card≤1
    · have size:(K.card:ℝ)≤1:=by exact_mod_cast small
      linarith only [good,c2,split,hZ,size,Real.pi_gt_d2]
    · have sz : L.card≤8:=by
        dsimp [L];rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
        omega
      have rr:(L.card:ℝ)≤8:=by exact_mod_cast sz
      linarith only [good,c1,split,hY,rr,Real.pi_gt_d2]
  exact fee ▸ ans

variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {S : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {F : Frame D S} {C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

theorem canonical_area (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) :
    0<∑ i : RimIndex,cross (canonicalSites C i) (canonicalSites C (i+1)) := by
  obtain ⟨a,geom,rad,short⟩:=C.shellAngles
  let x:=fun i=>d (C.labels.core (shellSite i))
  let w:=fun i=>length (x i)*length (x (finRotate 10 i))
  have l (i) : (3349/10000:ℝ)^2≤w i:=by
    rw [pow_two];exact mul_le_mul (rad _) (rad _) (by norm_num) (length_nonneg _)
  have u (i) : w i≤959/1000:=by
    have each (j):length (x j)^2≤1-r^2:=by rw [length_sq];exact M.radial_wall _
    have qr:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10/49) coarse 2
    dsimp [w];nlinarith only [each i,each (finRotate 10 i),sq_nonneg (length (x i)-length (x (finRotate 10 i))),qr]
  have paid:=circumference_credit (weight:=w) geom.1 short l u
  have row (i : RimIndex) : cross (canonicalSites C i) (canonicalSites C (i+1))=
      B17Unit22.DeepCircle.Q^2*(w i*Real.sin (a i).val):=by
    rw [show w i*Real.sin (a i).val=cross (x i) (x (finRotate 10 i)) from (geom.2.1 i).symm,rotate_labels]
    dsimp [canonicalSites,rho,x,vsmul,cross];ring
  simp_rw [row];rw [←Finset.mul_sum];exact mul_pos (by norm_num) paid

theorem posed_area (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) :
    (∑ i : RimIndex,cross (circleSites C i) (circleSites C (i+1)))=
      poseSign C.pose*(∑ i : RimIndex,cross (canonicalSites C i) (canonicalSites C (i+1))) := by
  let line:=fun i=>cross (canonicalSites C i) (canonicalSites C (i+1))
  simp_rw [movedSite]
  cases rev:C.pose.2.1 with
  | false=>
    have z (i : RimIndex):cross (canonicalSites C (orbit C.pose i)) (canonicalSites C (orbit C.pose (i+1)))=
        line (C.pose.1+i):=by simp [orbit,rev,line,add_assoc]
    simp_rw [z];simpa [poseSign,rev,line] using Equiv.sum_comp (Equiv.addLeft C.pose.1) line
  | true=>
    let dst : RimIndex→RimIndex:=fun i=>C.pose.1-(i+1)
    have inj : ∀ p : RimIndex,Function.Injective (fun j : RimIndex=>p-(j+1)):=by decide
    let E:=Equiv.ofBijective dst (Finite.injective_iff_bijective.mp (inj C.pose.1))
    have z (i : RimIndex):cross (canonicalSites C (orbit C.pose i)) (canonicalSites C (orbit C.pose (i+1)))= -line (E i):=by
      have plus : dst i+1=C.pose.1-i:=by dsimp [dst];abel
      change _= -cross (canonicalSites C (dst i)) (canonicalSites C (dst i+1))
      rw [plus];simp [orbit,rev,dst,cross];ring
    simp_rw [z];rw [Finset.sum_neg_distrib,Equiv.sum_comp]
    simp [poseSign,rev,line]
theorem correct_sign (W : Winding F C) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) :
    W.sign=poseSign C.pose := by
  let t:=finRotate W.row.walk.length
  let Y:=fun i=>circleSites C (W.row.walk.get i).a
  have far (i): (1:ℝ)<length (W.point i):=by rw [W.onCircle];norm_num [boundary]
  have a (i) : sqDist (W.point i) (Y i)≤1:=by
    obtain ⟨_,_,_,_,_,q⟩:=W.cut i
    exact (q (shellPoint C (W.row.walk.get i).a) List.mem_cons_self).2.trans (fee M cap)
  have b (i) : sqDist (W.point i) (Y (t i))≤1:=by
    obtain ⟨_,_,_,_,_,q⟩:=W.cut i
    dsimp only [Y,t];rw [←W.next i]
    exact (q (shellPoint C (W.row.walk.get i).b) (List.mem_cons.mpr (Or.inr List.mem_cons_self))).2.trans (fee M cap)
  have swap:=Geometry.Basic.CyclicCarrierWinding.turn_sum_eq_of_disks t Y W.point (fun _=>1) (by simp) far (by simpa using a) (by simpa using b)
  have edge (i):Y (t i)=circleSites C (W.row.walk.get i).b:=by dsimp only [Y,t];rw [W.next]
  have price:=W.turnSum
  rw [←Finset.mul_sum,swap] at price
  simp_rw [edge] at price
  rw [border_sum C F W.toRealized (fee M cap),wind_signed] at price
  cases h:C.pose.2.1 <;> simp [poseSign,h] at price ⊢ <;> linarith only [price]

theorem handedness (W : Winding F C) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (coarse : 10/49≤r)
    (b : Bool) (area : 0≤Geometry.Basic.OrthogonalPhase.orientation b*(∑ i : RimIndex,cross (circleSites C i) (circleSites C (i+1)))) :
    W.sign=Geometry.Basic.OrthogonalPhase.orientation b := by
  have pos:=canonical_area C M coarse
  rw [correct_sign W M cap]
  rw [posed_area C] at area
  cases b <;> cases h:C.pose.2.1 <;> simp [poseSign,Geometry.Basic.OrthogonalPhase.orientation,h] at area ⊢ <;> linarith


end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas
