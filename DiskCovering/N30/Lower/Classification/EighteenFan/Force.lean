module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Angles
public import DiskCovering.N30.Lower.Classification.EighteenFan.Data
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.N30.Lower.Classification.EighteenFan.Angles
meta import DiskCovering.N30.Lower.Classification.EighteenFan.Data
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan
open Energy.Graph (divergence force_work_upper scalarDivergence)
open DiskCovering.Geometry.Basic (dot dot_comm length length_le_of_sq_le vsmul vsub)
open TwoFan.Prices.Radial DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators
namespace Force
structure Row (e : ℕ) where
  fx : Fin e→ℤ
  fy : Fin e→ℤ
  capRod : Fin e→ℤ
  multiplicity : I→ℤ
  touch : I→ℤ
  rate : ℤ

variable {n e : ℕ} (edge : Fin e→Fin (9+n)×Fin (9+n)) (R : Row e)
def net (f : Fin e→ℤ) (v : Fin (9+n)) : ℤ :=
  (∑ e,if (edge e).1=v then f e else 0)-(∑ e,if (edge e).2=v then f e else 0)
def tangentAt (i : I) : ℚ := (R.touch i:ℚ)/1000000
def constant (i : I) : ℚ := intercept (0.925*(R.multiplicity i:ℚ)) (R.rate:ℚ) (tangentAt R i) 0.219806
def turnQ (i : I) : ℚ := (i.val:ℚ)/9

private theorem circles : ∀ i : I,
    Exact.Interval.RationalTrig.checkCosTurn (turnQ i) (((axisX i:ℚ)-1)/1000000) (((axisX i:ℚ)+1)/1000000)=true ∧
    Exact.Interval.RationalTrig.checkSinTurn (turnQ i) (((axisY i:ℚ)-1)/1000000) (((axisY i:ℚ)+1)/1000000)=true := by native_decide

structure Accept : Prop where
  component : ∀ i : I,
    |1000000*net edge R.fx (Fin.castAdd n i)-R.multiplicity i*axisX i|+R.multiplicity i≤32000000 ∧
    |1000000*net edge R.fy (Fin.castAdd n i)-R.multiplicity i*axisY i|+R.multiplicity i≤32000000
  shape : (∀ j,0≤R.capRod j ∧ (R.fx j)^2+(R.fy j)^2≤(R.capRod j)^2) ∧
    (∀ j : Fin n,net edge R.fx (Fin.natAdd 9 j)=0 ∧ net edge R.fy (Fin.natAdd 9 j)=0) ∧
    (∀ i : I,0≤R.multiplicity i ∧ 0≤tangentAt R i)
  full_price : ∀ j : I,(∑ i : Fin e,(R.capRod i:ℚ))+3500≤
    L*(∑ i,(R.multiplicity i:ℚ)*minor i j)+(R.rate:ℚ)*0.943532+(∑ i,constant R i)
  positive_rate : 0≤R.rate

noncomputable section
def strain (e : Fin e) : Point := (R.fx e,R.fy e)
def loadAt (v : Fin (9+n)) : Point := (net edge R.fx v,net edge R.fy v)
theorem div_eq (v : Fin (9+n)) : divergence (fun e=>(edge e).1) (fun e=>(edge e).2) (strain R) v=loadAt edge R v := by
  ext <;> simp [divergence,scalarDivergence,strain,loadAt,net,Int.cast_ite]

theorem rounded {x c m d : ℝ} (hm : 0≤m) (hx : (c-1)/1000000≤x ∧ x≤(c+1)/1000000)
    (hd : |1000000*d-m*c|+m≤32000000) : |d-m*x|≤32 := by
  rw [abs_le]
  have bound:=abs_le.mp (show |1000000*d-m*c|≤32000000-m by linarith only [hd])
  constructor <;> linarith only [bound.1,bound.2,mul_le_mul_of_nonneg_left hx.1 hm,mul_le_mul_of_nonneg_left hx.2 hm]

theorem alignment (accept : Accept edge R) (i : I) : |(loadAt edge R (Fin.castAdd n i)).1-(R.multiplicity i:ℝ)*(boundaryPoint (base i)).1|≤32 ∧
    |(loadAt edge R (Fin.castAdd n i)).2-(R.multiplicity i:ℝ)*(boundaryPoint (base i)).2|≤32 := by
  have c:=Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ (circles i).1
  have s:=Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ (circles i).2
  have e : (turnQ i:ℝ)=base i:=by norm_num [turnQ,base]
  push_cast at c s
  rw [e] at c s
  have hm : 0≤(R.multiplicity i:ℝ):=by exact_mod_cast (accept.shape.2.2 i).1
  have h1 : |(1000000:ℝ)*(loadAt edge R (Fin.castAdd n i)).1-(R.multiplicity i:ℝ)*(axisX i:ℝ)|+(R.multiplicity i:ℝ)≤32000000 := by
    simpa only [loadAt] using (show |(1000000:ℝ)*(net edge R.fx (Fin.castAdd n i):ℝ)-(R.multiplicity i:ℝ)*(axisX i:ℝ)|+(R.multiplicity i:ℝ)≤32000000 by exact_mod_cast (accept.component i).1)
  have h2 : |(1000000:ℝ)*(loadAt edge R (Fin.castAdd n i)).2-(R.multiplicity i:ℝ)*(axisY i:ℝ)|+(R.multiplicity i:ℝ)≤32000000 := by
    simpa only [loadAt] using (show |(1000000:ℝ)*(net edge R.fy (Fin.castAdd n i):ℝ)-(R.multiplicity i:ℝ)*(axisY i:ℝ)|+(R.multiplicity i:ℝ)≤32000000 by exact_mod_cast (accept.component i).2)
  exact ⟨rounded hm c h1, rounded hm s h2⟩

theorem cost {X Y u v t q r : ℝ} (hx : |X-t*u|≤32) (hy : |Y-t*v|≤32) (hq : |q|≤6) (hr : |r|≤6) :
    t*(u*q+v*r)-384≤X*q+Y*r := by
  have part {m n z : ℝ} (d : |m-t*n|≤32) (w : |z|≤6) : -(m-t*n)*z≤192:=by
    calc
      _ ≤ |-(m-t*n)*z|:=le_abs_self _
      _ = |m-t*n| * |z| := by rw [abs_mul, abs_neg]
      _ ≤ 32*6:=mul_le_mul d w (abs_nonneg _) (by norm_num)
      _ = _:=by norm_num
  linarith only [part hx hq,part hy hr]

theorem paid (accept : Accept edge R) (g a t : I→ℝ) (cap : ∀ i,g i≤0.794) (sum : ∑ i,g i=2*Real.pi)
    (ap : ∀ i,0≤a i ∧ a i≤0.219806) (all : 0.943532≤∑ i,a i)
    (load_le : ∀ i,load (a i)≤t i) (limit : ∀ i,(L:ℝ)+t i≤6)
    (z : Fin (9+n)→Point) (pin : ∀i,z (Fin.castAdd n i)=vsmul ((L:ℝ)+t i) (boundaryPoint (base i+deviation g i)))
    (rods : ∀ e,length (vsub (z (edge e).1) (z (edge e).2))≤1) : False := by
  let m:=fun i=>(R.multiplicity i:ℝ)
  let w:=weights g
  have sep:=force_work_upper (fun e=>(edge e).1) (fun e=>(edge e).2) (strain R) z rods
  simp_rw [div_eq] at sep
  have zero (i : Fin n) : dot (loadAt edge R (Fin.natAdd 9 i)) (z (Fin.natAdd 9 i))=0:=by
    simp [dot,loadAt,(accept.shape.2.1 i).1,(accept.shape.2.1 i).2]
  rw [Fin.sum_univ_add (a:=9) (b:=n)] at sep
  simp_rw [zero] at sep
  simp only [Finset.sum_const_zero,add_zero,one_mul] at sep
  have norm (e : Fin e) : length (strain R e)≤(R.capRod e:ℝ):=by
    apply length_le_of_sq_le (by exact_mod_cast (accept.shape.1 e).1)
    change (R.fx e:ℝ)^2+(R.fy e:ℝ)^2≤(R.capRod e:ℝ)^2
    exact_mod_cast (accept.shape.1 e).2
  have bound:=sep.trans (Finset.sum_le_sum (fun e _=>norm e))
  have Lpos : 0≤(L:ℝ):=by norm_num [L,Q]
  have indiv (i : I) : (L:ℝ)*(∑ j,w j*(m i*(minor i j:ℝ)))+(R.rate:ℝ)*a i+(constant R i:ℝ)-384≤
      dot (loadAt edge R (Fin.castAdd n i)) (z (Fin.castAdd n i)):=by
    let q:=boundaryPoint (base i+deviation g i)
    have hm : 0≤m i:=by dsimp only [m]; exact_mod_cast (accept.shape.2.2 i).1
    have hl : 0≤load (a i):=by unfold load;positivity
    have tr : 0≤(L:ℝ)+t i:=by linarith only [Lpos,hl,load_le i]
    have component (x : ℝ) (h : |x|≤1) : |((L:ℝ)+t i)*x|≤6:=by
      rw [abs_mul,abs_of_nonneg tr];exact (mul_le_mul_of_nonneg_left h tr).trans (by simpa using limit i)
    have approx:=cost (alignment edge R accept i).1 (alignment edge R accept i).2 (component q.1 (Real.abs_cos_le_one _)) (component q.2 (Real.abs_sin_le_one _))
    have Y:=mul_le_mul_of_nonneg_left (angular cap sum i) (mul_nonneg Lpos hm)
    have radialBill:=mul_le_mul (load_le i) (angular_floor cap sum i) (by norm_num) ((load_le i).trans' hl)
    have T:=priced (0.925*m i) (R.rate:ℝ) (tangentAt R i:ℝ) (a i) 0.219806
      (by positivity) (by exact_mod_cast (accept.shape.2.2 i).2) (ap i).1 (ap i).2
    have price : (R.rate:ℝ)*a i+(constant R i:ℝ)≤(0.925*m i)*load (a i):=by
      simpa [constant,intercept,load,TwoFan.Prices.Radial.slope,m] using T
    have M:=mul_le_mul_of_nonneg_left radialBill hm
    have cub : ∑ j,w j*(m i*(minor i j:ℝ))=m i*(∑ j,w j*(minor i j:ℝ)):=by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
    have unitprice : dot (boundaryPoint (base i)) q=Real.cos (2*Real.pi*deviation g i):=by
      rw [dot_comm,boundaryPoint_dot,show base i+deviation g i-base i=deviation g i by ring]
    rw [cub,pin]
    dsimp only [dot,vsmul] at approx unitprice ⊢
    change _≤(loadAt edge R (Fin.castAdd n i)).1*(((L:ℝ)+t i)*q.1)+(loadAt edge R (Fin.castAdd n i)).2*(((L:ℝ)+t i)*q.2)
    have eq:=congrArg (fun v=>m i*((L:ℝ)+t i)*v) unitprice
    linarith only [Y,M,price,approx,eq]
  have summed:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>indiv i)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at summed
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun i j=>w j*(m i*(minor i j:ℝ)))] at summed
  simp_rw [←Finset.mul_sum] at summed
  have col (j : I) : (∑ e : Fin e,(R.capRod e:ℝ))+3500≤
      (L:ℝ)*(∑ i,m i*(minor i j:ℝ))+(R.rate:ℝ)*0.943532+∑ i,(constant R i:ℝ):=by
    have hq := accept.full_price j
    have hr : (((∑ e : Fin e, R.capRod e + 3500 : ℤ) : ℚ) : ℝ) ≤
        ((L * ∑ i, (R.multiplicity i : ℚ) * minor i j + (R.rate : ℚ) * 0.943532 + ∑ i, constant R i : ℚ) : ℝ) := by
      exact_mod_cast hq
    simpa only [m, Rat.cast_add, Rat.cast_mul, Rat.cast_sum, Rat.cast_intCast, Int.cast_add, Int.cast_sum,
      Int.cast_ofNat, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofScientific] using hr
  have G:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>mul_le_mul_of_nonneg_left (col j) (positive cap j))
  change (∑ j,w j*((∑ e : Fin e,(R.capRod e:ℝ))+3500))≤_ at G
  have W : ∑ j,w j=1:=mass sum
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, W, one_mul] at G
  have Gw : ∑ j, w j * ((L : ℝ) * ∑ i, m i * (minor i j : ℝ)) =
      (L : ℝ) * ∑ j, w j * ∑ i, m i * (minor i j : ℝ) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  rw [Gw, show (∑ i, weights g i) = 1 from W] at G
  simp only [one_mul] at G
  have aprice:=mul_le_mul_of_nonneg_left all (by exact_mod_cast accept.positive_rate : (0:ℝ)≤R.rate)
  norm_num only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at summed
  linarith only [summed,bound,G,aprice]
end
end Force
end DiskCovering.N30.Lower.Classification.EighteenFan
