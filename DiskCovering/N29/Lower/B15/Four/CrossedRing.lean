module

public import DiskCovering.N29.Lower.B15.Four.CrossedPhysical
public import DiskCovering.Geometry.Basic.OrthogonalPhase

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cover_radius_pos cycleNext positiveOwners switchPoint)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (S hit price)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (total)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Index Measured side)
open Geometry.Basic (length length_nonneg length_sq sqNorm vsmul vsub)
open Geometry.Radial (length_vsmul_nonneg sqDist_swap sqDist_vsmul)
open Geometry.Rod.TwoLayerBoundaryCount Geometry.Basic.VectorAngle DiskCovering.N29.Lower.Classification.OriginalArea
open scoped BigOperators Classical
noncomputable section

theorem support_at (slope intercept : ℚ) (positive : 0<slope) (fuel : Nat) (receipt : priceRun slope intercept 0 1 fuel=true) {A B H W S : Point} {q : ℝ} (lower : (Q0:ℝ)≤q) (hand : length H=q)
    (a : sqDist A H≤1) (b : sqDist B H≤1) (c : sqDist A W≤1) (d : sqDist B W≤1) (e : sqDist S W≤1) :
    sqDist H S+(slope:ℝ)*angle A B<(intercept:ℝ) := by
  let t:=angle A B/2
  let u:=q*Real.sin t
  let v:=(Q0:ℝ)*Real.sin t
  let s:=Real.sqrt (length A*length B)
  have q1 : 1<(Q0:ℝ) := by norm_num [Q0,Root.cap]
  have qp := (by linarith [q1] : (0:ℝ)<Q0).trans_le lower
  have qz : (0:ℝ)<Q0 := by linarith only [q1]
  obtain ⟨up,uh,sp,obs,leg,phase⟩:=polar (q1.trans_le lower) hand a b
  change 0≤u at up;change u≤1 at uh;change 0≤s at sp
  change Real.sqrt (q^2-u^2)-Real.sqrt (1-u^2)≤s at obs
  change (s*u/q)^2≤sqDist A B/4 at leg
  have tt : angle A B=2*t := by dsimp [t];ring
  have ang:=angle_mem_Icc A B
  have tn : 0≤t := by linarith only [tt,ang.1]
  have ts : t≤Real.pi/2 := by linarith only [tt,ang.2]
  have sn := Real.sin_nonneg_of_nonneg_of_le_pi tn (ts.trans (by linarith [Real.pi_pos]))
  have cs := Real.cos_nonneg_of_mem_Icc (show t∈Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos,tn],ts⟩)
  have sv : 0≤v := mul_nonneg qz.le sn
  have uv : v≤u := mul_le_mul_of_nonneg_right lower sn
  have order := pow_le_pow_left₀ sv uv 2
  have roots := Real.sqrt_le_sqrt (by linarith only [order] : 1-u^2≤1-v^2)
  have co (x : ℝ) (xp : 0≤x) : Real.sqrt (x^2-(x*Real.sin t)^2)=x*Real.cos t := by
    have id:=congrArg (fun z : ℝ=>x^2*z) (Real.sin_sq_add_cos_sq t)
    rw [show x^2-(x*Real.sin t)^2=(x*Real.cos t)^2 by nlinarith only [id],Real.sqrt_sq (mul_nonneg xp cs)]
  have projection : Real.sqrt ((Q0:ℝ)^2-v^2)≤Real.sqrt (q^2-u^2) := by
    dsimp [v,u];rw [co _ qz.le,co _ qp.le];exact mul_le_mul_of_nonneg_right lower cs
  have realObs : Real.sqrt ((Q0:ℝ)^2-v^2)-Real.sqrt (1-v^2)≤s := by linarith only [projection,roots,obs]
  have same : s*v/(Q0:ℝ)=s*u/q := by dsimp [u,v];field_simp [qp.ne',qz.ne']
  have vn : v/(Q0:ℝ)=Real.sin t := by dsimp [v];field_simp [qz.ne']
  have ref : angle A B=2*Real.arcsin (v/(Q0:ℝ)) := by
    rw [vn,Real.arcsin_sin (by linarith [Real.pi_pos,tn]) ts];exact tt
  have lens0:=lens (by norm_num : (0:ℝ)≤1) (by simpa using a) (by simpa using b) (by simpa using c) (by simpa using d) (by simpa using e)
  have p:=priced_sound slope intercept positive (a:=0) (b:=1) (h:=sqDist A B/4) (by simpa using sv) (by simpa using uv.trans uh) sp realObs
    (by simpa only [same] using leg) (by simpa only [one_pow] using lens0.2) (length_nonneg (vsub H S)) ref fuel receipt
  rw [length_sq] at p;exact p

theorem original_at (slope intercept : ℚ) (positive : 0<slope) (fuel : Nat) (receipt : priceRun slope intercept 0 1 fuel=true) {A B H W S : Point} {r : ℝ} (rp : 0<r) (cap : r≤(Root.cap:ℝ))
    (unit : sqNorm H=1) (a : sqDist A H≤r^2) (b : sqDist B H≤r^2) (c : sqDist A W≤r^2)
    (d : sqDist B W≤r^2) (e : sqDist S W≤r^2) : (1/r)^2*sqDist H S+(slope:ℝ)*angle A B<(intercept:ℝ) := by
  let q:=1/r
  have qp : 0<q:=one_div_pos.mpr rp
  have lower : (Q0:ℝ)≤q := by simpa [Q0,q] using (one_div_le_one_div_of_le rp cap)
  have scaled {x y : Point} (bound : sqDist x y≤r^2) : sqDist (vsmul q x) (vsmul q y)≤1 := by
    rw [sqDist_vsmul]
    have m:=mul_le_mul_of_nonneg_left bound (sq_nonneg q)
    convert m using 1; dsimp [q]; field_simp [rp.ne']
  have u : length (vsmul q H)=q := by
    rw [length_vsmul_nonneg _ _ qp.le];change q*Real.sqrt (sqNorm H)=_
    rw [unit,Real.sqrt_one,mul_one]
  have price:=support_at slope intercept positive fuel receipt lower u (scaled a) (scaled b) (scaled c) (scaled d) (scaled e)
  rw [sqDist_vsmul,Geometry.Basic.OrthogonalPhase.scale_angle qp] at price
  exact price

theorem support_ge {A B H W S : Point} {q : ℝ} (lower : (Q0:ℝ)≤q) (hand : length H=q)
    (a : sqDist A H≤1) (b : sqDist B H≤1) (c : sqDist A W≤1) (d : sqDist B W≤1) (e : sqDist S W≤1) :
    sqDist H S+41*angle A B<21453/1000 := by
  simpa using support_at 41 (21453/1000) (by decide) 16 checked lower hand a b c d e

theorem original_step {A B H W S : Point} {r : ℝ} (rp : 0<r) (cap : r≤(Root.cap:ℝ))
    (unit : sqNorm H=1) (a : sqDist A H≤r^2) (b : sqDist B H≤r^2) (c : sqDist A W≤r^2)
    (d : sqDist B W≤r^2) (e : sqDist S W≤r^2) : (1/r)^2*sqDist H S+41*angle A B<21453/1000 := by
  simpa using original_at 41 (21453/1000) (by decide) 16 checked rp cap unit a b c d e

variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin m→Fin n}

def cost (D : PhysicalDiagram d mark r) (A : Full D Q v o) (i : Index d) :=
  sqDist (switchPoint D.turns i) (d (A.third i))

theorem original (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=15)
    (A : Full D Q v o) (P : Measured A) : (∑ i,cost D A i)<15*(107/25)*r^2 := by
  let q:=1/r
  have rp:=cover_radius_pos M.covering
  have qp : 0<q:=one_div_pos.mpr rp
  let a:=fun i=>d (D.owner i)
  let H:=switchPoint D.turns
  let W:=P.rimWitness
  let S:=fun i=>d (A.third i)
  have each (i : Index d) : q^2*cost D A i+41*angle (a i) (a (cycleNext i))<21453/1000 := by
    obtain ⟨unit,equal,hit⟩:=P.anchor i
    have hi:=P.rimRods i
    have aa : sqDist (a i) (H i)≤r^2 := (sqDist_swap _ _).trans_le hit
    have bb : sqDist (a (cycleNext i)) (H i)≤r^2 := (sqDist_swap _ _).trans_le (equal.symm.trans_le hit)
    have c : sqDist (a i) (W i)≤r^2 := (sqDist_swap _ _).trans_le (hi.2.1 _ (by simp [side]))
    have d' : sqDist (a (cycleNext i)) (W i)≤r^2 := (sqDist_swap _ _).trans_le (hi.2.1 _ (by simp [side]))
    have s : sqDist (S i) (W i)≤r^2 := (sqDist_swap _ _).trans_le (hi.2.1 _ (by simp [side]))
    exact original_step rp cap unit aa bb c d' s
  have total:=Finset.sum_lt_sum (s:=Finset.univ) (fun i _=>(each i).le)
    (show ∃ i∈(Finset.univ : Finset (Index d)),q^2*cost D A i+41*angle (a i) (a (cycleNext i))<21453/1000 from
      ⟨⟨0,by omega⟩,Finset.mem_univ _,each _⟩)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Index,hb,nsmul_eq_mul,Nat.cast_ofNat] at total
  have turns:=DiskCovering.N29.Lower.Classification.AnnularPrice.owner_turns D M (by omega)
  simp only [p,Geometry.Basic.OrthogonalPhase.scale_angle (show 0<(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ) by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q])] at turns
  have average : q^2*(∑ i,cost D A i)<15*(107/25) := by
    change 2*Real.pi≤∑ i,angle (a i) (a (cycleNext i)) at turns
    linarith only [turns,total,Real.pi_gt_d4]
  have pay:=mul_lt_mul_of_pos_right average (sq_pos_of_pos rp)
  have one : q^2*r^2=1 := by dsimp [q];field_simp [rp.ne']
  calc
    _=q^2*(∑ i,cost D A i)*r^2 := by rw [mul_right_comm (q^2) _ (r^2),one,one_mul]
    _<_:=pay

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed
