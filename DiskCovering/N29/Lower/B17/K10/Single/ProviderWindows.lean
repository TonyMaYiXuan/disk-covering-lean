module

public import DiskCovering.N29.Lower.B17.K10.Single.ProviderOrder
public import DiskCovering.N29.Lower.Exact.CirclePhaseSupport
meta import DiskCovering.N29.Lower.B17.K10.Single.ProviderOrder

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross dot dot_comm length length_nonneg length_sq length_vsub_swap length_vsub_triangle vsub)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster
open DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SecondFrontier DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle Geometry.Basic.OrthogonalPhase Geometry.Wheel.PolarChordDistance
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength.ZeroSource Geometry.Basic.PrincipalAngleLift
open scoped BigOperators Classical Fin.NatCast
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {S : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

def ownerCap : ℚ:=19291/100000
def owners (A : Drawn C) (i : Slot10) := A.V (ownerNode i)
def ownerGap (A : Drawn C) (i : Slot10) := Geometry.Basic.SignedAngle.turn (owners A i) (owners A (i+1))

private theorem short_chord {x y : Point} (rx : (q:ℝ)-1≤length x) (ry : (q:ℝ)-1≤length y)
    (rod : sqDist x y≤16) : Geometry.Basic.VectorAngle.angle x y/(2*Real.pi)≤(ownerCap:ℝ) := by
  let t:=Geometry.Basic.VectorAngle.angle x y
  have Qpos : 0<(q:ℝ)-1:=by norm_num [q]
  have xpos:=Qpos.trans_le rx
  have ypos:=Qpos.trans_le ry
  obtain ⟨a,_,repr⟩:=Geometry.FiniteComplex.FiniteSectorPacking.exists_phase xpos
  have repy:=Geometry.Basic.SignedAngle.second_endpoint_phase (q:=y) xpos repr
  have cos : Real.cos t=Real.cos ((a+Geometry.Basic.SignedAngle.value x y)-a):=by simp [t,Geometry.Basic.SignedAngle.cos_value]
  have sig:=DiskCovering.Exact.Interval.RationalTrig50.checkSinPi_sound (by native_decide :
      DiskCovering.Exact.Interval.RationalTrig50.checkSinPi ownerCap ⟨56962/100000,56963/100000⟩=true)
  have margin : (4:ℝ)<2*((q:ℝ)-1)*Real.sin ((2*Real.pi*(ownerCap:ℝ))/2):=by
    rw [show 2*Real.pi*(ownerCap:ℝ)/2=Real.pi*(ownerCap:ℝ) by ring]
    have bound:=sig.1
    norm_num [q] at bound ⊢
    linarith only [bound]
  apply (div_le_iff₀ (by positivity)).mpr
  by_contra! big
  have span:=Geometry.Basic.VectorAngle.angle_mem_Icc x y
  have capL : (0:ℝ)≤2*Real.pi*(ownerCap:ℝ):=mul_nonneg (by positivity) (by norm_num [ownerCap])
  have capU : 2*Real.pi*(ownerCap:ℝ)≤Real.pi:=by norm_num [ownerCap];linarith only [Real.pi_pos]
  have conflict:=sqDist_gt_of_radial_sum (eta:=t) (r:=2) (H:=(q:ℝ)-1) repr repy cos (by norm_num) Qpos.le
    (by linarith only [rx,ry]) capL capU ⟨by linarith only [big],by linarith only [capU,span.2]⟩ (by norm_num;exact margin)
  norm_num at conflict
  linarith only [conflict,rod]

theorem edge_bill (A : Drawn C) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (E : EarOffset (origins D hb) C.frame C.cumulative) (short : ∀ j,paidRun C.cumulative j≤3) :
    (∀ j,0≤ownerGap A j ∧ ownerGap A j≤(ownerCap:ℝ)) ∧ (∑ j,ownerGap A j)=1 := by
  let o:=fun j : Slot10=>rho d (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose j)
  let s:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.circleSites C
  let t:=finRotate 10
  obtain ⟨os,rad,rods⟩:=owner_incidence A M coarse cap
  have vn (j) : owners A j=reflected A.direction (o j):=os j
  have nxt (j : Slot10) : t j=j+1:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.rotate_labels j
  have qpos:(0:ℝ)<(q:ℝ)-1:=by norm_num [q]
  have src (j):0<length (o j):=qpos.trans_le (rad j).1
  have dist (j):sqDist (o j) (o (j+1))≤16:=by
    let y:=s (j+1)
    have left:=Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le (r:=2) (by norm_num)
      (show sqDist y (o j)≤(2:ℝ)^2 from by norm_num;exact (rods j).2)
    have right:=Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le (r:=2) (by norm_num)
      (show sqDist y (o (j+1))≤(2:ℝ)^2 from by norm_num;exact (rods (j+1)).1)
    have tr:=length_vsub_triangle (o j) y (o (j+1))
    rw [length_vsub_swap (o j) y] at tr
    have sum:length (vsub (o j) (o (j+1)))≤4:=by linarith only [left,right,tr]
    have sq:=pow_le_pow_left₀ (length_nonneg _) sum 2
    rw [length_sq] at sq
    exact sq.trans_eq (by norm_num)
  have rel (j) := short_chord (rad j).1 (rad (j+1)).1 (dist j)
  have proper (j):Geometry.Basic.VectorAngle.angle (o j) (o (j+1))<Real.pi:=by
    have h:=(div_le_iff₀ (by positivity : (0:ℝ)<2*Real.pi)).mp (rel j)
    norm_num [ownerCap] at h;linarith only [h,Real.pi_pos]
  have angle (j):Geometry.Basic.VectorAngle.angle (owners A j) (owners A (j+1))=Geometry.Basic.VectorAngle.angle (o j) (o (j+1)):=by
    rw [vn,vn];cases A.direction <;> simp [reflected,reflect_angle]
  have pos:=provider_order A M coarse cap E short
  constructor
  · intro j
    change 0≤Geometry.Basic.SignedAngle.value _ _/(2*Real.pi) ∧ Geometry.Basic.SignedAngle.value _ _/(2*Real.pi)≤_
    have non : 0≤cross (owners A j) (owners A (j+1)) := pos j
    have value : Geometry.Basic.SignedAngle.value (owners A j) (owners A (j+1))=Geometry.Basic.VectorAngle.angle (o j) (o (j+1)) := by
      rw [Geometry.Basic.SignedAngle.value,ite_eq_left non,angle]
    rw [value]
    exact ⟨div_nonneg (Geometry.Basic.VectorAngle.angle_mem_Icc ..).1 (by positivity),rel j⟩
  have large (j) : 2<length (o j):= (by norm_num [q] : (2:ℝ)<(q:ℝ)-1).trans_le (rad j).1
  have old (j):0<dot (o j) (s j):=by
    rw [dot_comm];apply Geometry.Basic.SignedAngle.dot_pos_of_common_disk (r:=2) (by norm_num) (large j);norm_num;exact (rods j).1
  have new' (j):0<dot (o j) (s (t j)):=by
    rw [dot_comm];apply Geometry.Basic.SignedAngle.dot_pos_of_common_disk (r:=2) (by norm_num) (large j);rw [nxt];norm_num;exact (rods j).2
  have pay:=Geometry.Basic.CyclicCarrierWinding.turn_sum_eq t s o old new'
  simp_rw [nxt] at pay
  have sgn : orientation A.direction=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.poseSign C.pose:=by
    have sum:=chain_area A
    rw [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.posed_area C] at sum
    have good:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.canonical_area C M coarse
    cases b:A.direction <;> cases h:C.pose.2.1 <;> simp [b,h,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.poseSign,orientation] at sum ⊢ <;> linarith
  have around : (∑ j,Geometry.Basic.SignedAngle.turn (o j) (o (j+1)))=orientation A.direction:=by
    rw [pay,sgn];exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.wind_signed C
  have gap (j):ownerGap A j=orientation A.direction*Geometry.Basic.SignedAngle.turn (o j) (o (j+1)):=by
    dsimp only [ownerGap];rw [vn,vn];exact reflected_turn _ (src _) (src _) (proper j)
  simp_rw [gap];rw [←Finset.mul_sum,around];cases A.direction <;> simp [orientation]

def ownerWalk (j : Slot10) (h : Nat) (f : Slot10→ℝ) := ∑ i∈Finset.range h,f (j+(i:Slot10))

theorem provider_window (A : Drawn C) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (E : EarOffset (origins D hb) C.frame C.cumulative) (short : ∀ j,paidRun C.cumulative j≤3)
    (j : Slot10) (h : Fin 11) :
    let x:=owners A j
    let y:=owners A (j+(h.val:Slot10))
    let g:=ownerWalk j h.val (ownerGap A)
    max 0 (1-((10-h.val:Nat):ℝ)*(ownerCap:ℝ))≤g ∧ g≤min 1 (h.val*(ownerCap:ℝ)) ∧
      dot x y=length x*length y*Real.cos (2*Real.pi*g) ∧ cross x y=length x*length y*Real.sin (2*Real.pi*g) := by
  let w:=ownerGap A
  let P:=fun i : Nat=>owners A (j+(i:Slot10))
  have inc:=edge_bill A M coarse cap E short
  have pay (v:Slot10) (k:Nat):0≤ownerWalk v k w ∧ ownerWalk v k w≤(k:ℝ)*(ownerCap:ℝ):=by
    refine ⟨Finset.sum_nonneg (fun i _=>(inc.1 _).1),?_⟩
    have h:=Finset.sum_le_sum (s:=Finset.range k) (fun i _=>(inc.1 (v+(i:Slot10))).2)
    simpa [ownerWalk,w,nsmul_eq_mul] using h
  have total : ownerWalk j 10 w=1:=by
    rw [ownerWalk,←Fin.sum_univ_eq_sum_range]
    simp only [Fin.cast_val_eq_self]
    exact (Equiv.sum_comp (Equiv.addLeft j) w).trans inc.2
  have sz:h.val+(10-h.val)=10:=by omega
  have complement : ownerWalk j h.val w+ownerWalk (j+(h.val:Slot10)) (10-h.val) w=1:=by
    rw [←sz] at total
    dsimp only [ownerWalk] at total ⊢
    rw [Finset.sum_range_add] at total
    simpa only [Nat.cast_add,add_assoc] using total
  have front:=pay j h.val;have back:=pay (j+(h.val:Slot10)) (10-h.val)
  refine ⟨max_le front.1 (by linarith only [back.2,complement]),le_min (by linarith only [back.1,complement]) front.2,?_⟩
  obtain ⟨os,rad,_⟩:=owner_incidence A M coarse cap
  have pos (i):0<length (P i):=by
    change 0<length (A.V (ownerNode _));rw [os,reflected_length]
    exact (by norm_num [q] : (0:ℝ)<(q:ℝ)-1).trans_le (rad _).1
  let L:=Geometry.Basic.PrincipalAngleLift.actual (n:=h.val) P (fun i _=>pos i)
  have phase : L.angle h.val-L.angle 0=ownerWalk j h.val w:=by
    rw [L.total];dsimp only [Geometry.Basic.PrincipalAngleLift.«prefix»,ownerWalk,w,ownerGap,P]
    simp only [Nat.cast_add,Nat.cast_one,add_assoc]
  have X:=L.polar 0 (Nat.zero_le _);have Y:=L.polar h.val le_rfl
  let a:=2*Real.pi*L.angle 0;let b:=2*Real.pi*L.angle h.val
  have angle:b-a=2*Real.pi*ownerWalk j h.val w:=by dsimp [a,b];rw [←mul_sub,phase]
  have cos:=congrArg₂ dot X Y
  rw [dot_polarPoint] at cos
  have det (u v α β:ℝ):cross (polarPoint u α) (polarPoint v β)=u*v*Real.sin (β-α):=by
    dsimp [polarPoint,cross];rw [Real.sin_sub];ring
  have sin:=congrArg₂ cross X Y
  rw [det] at sin
  change dot (P 0) (P h.val)=length (P 0)*length (P h.val)*Real.cos (b-a) at cos
  change cross (P 0) (P h.val)=length (P 0)*length (P h.val)*Real.sin (b-a) at sin
  rw [angle] at cos sin
  simpa [P,w] using And.intro cos sin

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
