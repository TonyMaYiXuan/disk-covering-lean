module

public import DiskCovering.N29.Lower.B17.K10.Single.SevenLayout
public import DiskCovering.N29.Lower.B17.K10.Single.Arc
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
meta import DiskCovering.N29.Lower.B17.K10.Single.SevenLayout
meta import DiskCovering.N29.Lower.B17.K10.Single.Arc

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross length)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Zero.Classification.SeventeenTen.FanLength.ZeroSource DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Geometry.Basic.OrthogonalPhase
open DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SecondFrontier DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped BigOperators Classical

private def cut:ℚ := 1-7*gap
private def sc:ℚ := 73054948/100000000
private def sr:ℚ := 52209134/100000000
private def slope:ℚ := (sc-sr)/(gap-cut)
private def bonus:ℚ := sr/cut-slope
private theorem trig : DiskCovering.Exact.Interval.RationalTrig50.checkSinPi (2*gap) ⟨sc,1⟩=true ∧
    DiskCovering.Exact.Interval.RationalTrig50.checkSinPi (2*cut) ⟨sr,1⟩=true := by native_decide

noncomputable section
private theorem segment {a b x m t:ℝ} (positive:0≤a) (ends:a<b) (top:b≤1/2) (left:a≤x) (right:x≤b)
    (pay:m*a+t≤Real.sin (2*Real.pi*a)) (paid:m*b+t≤Real.sin (2*Real.pi*b)) :
    m*x+t≤Real.sin (2*Real.pi*x):=by
  let s:=(x-a)/(b-a)
  have non : 0≤s:=div_nonneg (sub_nonneg.mpr left) (sub_nonneg.mpr ends.le)
  have atMost : s≤1:=by apply (div_le_iff₀ (sub_pos.mpr ends)).mpr;linarith
  have mix:(1-s)*a+s*b=x:=by dsimp [s];field_simp [sub_ne_zero.mpr ends.ne'];ring
  have mix' : (1-s)*(2*Real.pi*a)+s*(2*Real.pi*b)=2*Real.pi*x:=by rw [←mix];ring
  have interval (y:ℝ) (lo:0≤y) (hi:y≤1/2):2*Real.pi*y∈Set.Icc (0:ℝ) Real.pi :=
    ⟨by positivity,by nlinarith only [mul_le_mul_of_nonneg_left hi (show 0≤2*Real.pi by positivity)]⟩
  have conc:=strictConcaveOn_sin_Icc.concaveOn.2 (interval a positive (ends.le.trans top))
    (interval b (positive.trans ends.le) top) (sub_nonneg.mpr atMost) non (show 1-s+s=1 by ring)
  simp only [smul_eq_mul,mix'] at conc
  have le:=add_le_add (mul_le_mul_of_nonneg_left pay (sub_nonneg.mpr atMost)) (mul_le_mul_of_nonneg_left paid non)
  have q := congrArg (fun z:ℝ=>m*z+t) mix
  nlinarith only [q,le,conc]

private theorem support {x:ℝ} (lo:0≤x) (hi:x≤(gap:ℝ)) :
    (slope:ℝ)*x+(bonus:ℝ)*min x (cut:ℝ)≤Real.sin (2*Real.pi*x):=by
  have e0: (sc:ℝ)≤Real.sin (2*Real.pi*(gap:ℝ)):=by
    have h:=(DiskCovering.Exact.Interval.RationalTrig50.checkSinPi_sound trig.1).1;push_cast at h;convert h using 2;ring
  have e1: (sr:ℝ)≤Real.sin (2*Real.pi*(cut:ℝ)):=by
    have h:=(DiskCovering.Exact.Interval.RationalTrig50.checkSinPi_sound trig.2).1;push_cast at h;convert h using 2;ring
  by_cases small:x≤(cut:ℝ)
  · rw [min_eq_left small,←add_mul]
    have q:=segment (a:=0) (b:=(cut:ℝ)) (x:=x) (m:=(slope:ℝ)+(bonus:ℝ)) (t:=0) (by norm_num)
      (by norm_num [cut,gap]) (by norm_num [cut,gap]) lo small (by simp)
      (by convert e1 using 1;norm_num [bonus,slope,sr,sc,cut,gap])
    simpa using q
  · rw [min_eq_right (not_le.mp small).le]
    exact segment (a:=(cut:ℝ)) (b:=(gap:ℝ)) (by norm_num [cut,gap]) (by norm_num [cut,gap])
      (by norm_num [gap]) (not_le.mp small).le hi
      (by convert e1 using 1;norm_num [bonus,slope,sr,sc,cut,gap])
      (by convert e0 using 1;norm_num [bonus,slope,sr,sc,cut,gap])

/-- On a positive turn of total one, at least eight pieces of length
1-7*gap remain after each individual turn is truncated at this length. -/
private theorem sine_mass {ι:Type*} [Fintype ι] (x:ι→ℝ) (lo:∀ i,0≤x i) (hi:∀ i,x i≤(gap:ℝ)) (all:(∑ i,x i)=1) :
    (slope:ℝ)+8*(bonus:ℝ)*(cut:ℝ)≤∑ i,Real.sin (2*Real.pi*x i):=by
  let I:=Finset.univ.filter (fun i=> (cut:ℝ)≤x i)
  let z:=fun i=>min (x i) (cut:ℝ)
  have piece (i): (if (cut:ℝ)≤x i then (cut:ℝ) else 0)≤z i:=by
    dsimp [z];split_ifs with h
    · rw [min_eq_right h]
    · exact le_min (lo i) (by norm_num [cut,gap])
  have loss (i):x i-z i≤(if (cut:ℝ)≤x i then (gap:ℝ)-(cut:ℝ) else 0):=by
    dsimp [z];split_ifs with h
    · rw [min_eq_right h];exact sub_le_sub_right (hi i) _
    · rw [min_eq_left (not_le.mp h).le,sub_self]
  have count (r:ℝ):(∑ i,if (cut:ℝ)≤x i then r else 0)=(I.card:ℝ)*r:=by
    rw [←Finset.sum_filter];simp [I,nsmul_eq_mul]
  have a:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>piece i)
  have b:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>loss i)
  rw [count] at a;rw [Finset.sum_sub_distrib,all,count] at b
  have eight : 8*(cut:ℝ)≤∑ i,z i:=by
    by_cases many:8≤I.card
    · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast many) (by norm_num [cut,gap] : 0≤(cut:ℝ))).trans a
    · have lim:(I.card:ℝ)≤7:=by exact_mod_cast (show I.card≤7 by omega)
      norm_num [cut,gap] at b ⊢;linarith only [lim,b]
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>support (lo i) (hi i))
  change (∑ i,((slope:ℝ)*x i+(bonus:ℝ)*z i))≤_ at h
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,all,mul_one] at h
  have p:=mul_le_mul_of_nonneg_left eight (by norm_num [bonus,slope,sr,sc,cut,gap] : 0≤(bonus:ℝ))
  linarith only [h,p]

variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv} {F:Frame D S}

theorem winding_area (W:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding F C) (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ)) :
    (177711/10000:ℝ)≤ W.sign*(∑ i,cross (W.point i) (W.point (finRotate W.row.walk.length i)))/2:=by
  let x:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.oriented W
  have sum:=sine_mass x (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.order W M cap) (fun i=>(le_abs_self _).trans (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.oriented_abs W i)) W.turnSum
  let Z:=fun i=>W.point (finRotate W.row.walk.length i)
  have volume (i): W.sign*cross (W.point i) (Z i)=(B17Unit22.SecondFrontier.boundary:ℝ)^2*Real.sin (2*Real.pi*x i):=by
    rw [Geometry.Basic.SignedAngle.cross_value,W.onCircle,show length (Z i)=B17Unit22.SecondFrontier.boundary from W.onCircle _]
    have scale : 2*Real.pi*x i=W.sign*Geometry.Basic.SignedAngle.value (W.point i) (Z i):=by
      dsimp [x,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.oriented,Geometry.Basic.SignedAngle.turn,Z];field_simp [Real.pi_ne_zero]
    rw [scale];rcases W.unitSign with s|s <;> rw [s] <;> simp [sq,Real.sin_neg]
  change _≤W.sign*(∑ i,cross (W.point i) (Z i))/2
  rw [Finset.mul_sum];simp_rw [volume];rw [←Finset.mul_sum]
  have positive:=mul_le_mul_of_nonneg_left sum (sq_nonneg (B17Unit22.SecondFrontier.boundary:ℝ))
  norm_num [B17Unit22.SecondFrontier.boundary,B17Unit22.DeepCircle.Q,slope,bonus,cut,gap,sc,sr] at positive ⊢
  linarith only [positive]

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven
