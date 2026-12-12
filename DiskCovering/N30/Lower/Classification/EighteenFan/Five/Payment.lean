module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Five.Catalog
meta import DiskCovering.N30.Lower.Classification.EighteenFan.Five.Catalog

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Five
open Energy.Graph (force_work_upper)
open DiskCovering.Geometry.Basic (dot dot_comm length length_le_of_sq_le vsmul vsub)
open TwoFan.Prices.Radial TwoFan.Radial.Prices DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

theorem paid_oriented {n e : ℕ} {J : Type*} [Fintype J]
    (edges : Fin e→Fin (9+n)×Fin (9+n)) (r : Role) (c : Stress e) (g a t : I→ℝ)
    (aim floorAt : I→ℚ) (aligned : ∀i : I,
      let V:=DiskCovering.N30.Lower.Classification.EighteenFan.Force.loadAt edges c.toRow (Fin.castAdd n i)
      let q:=boundaryPoint (aim i:ℝ)
      |V.1-(c.multiplicity i:ℝ)*q.1|≤32 ∧ |V.2-(c.multiplicity i:ℝ)*q.2|≤32)
    (sh : Geometry edges c) (price0 : 0≤c.rate) (base0 : ∀i,0≤floorAt i)
    (w : J→ℝ) (quote : I→J→ℚ) (wp : ∀j,0≤w j) (W : ∑j,w j=1)
    (floorQ : ∀i j,floorAt i≤quote i j)
    (proj : ∀ i,(∑j,w j*(quote i j:ℝ))≤Real.cos (2*Real.pi*(base i+deviation g i-(aim i:ℝ))))
    (charged : ∀ j,w j≠0 → (∑ e : Fin e,(c.capRod e:ℚ))+3500≤
      L*(∑i,(c.multiplicity i:ℚ)*quote i j)+(c.rate:ℚ)*supply r+∑i,groupBonus r c floorAt i)
    (range : ∀ i,0≤a i ∧ a i≤0.219806) (inactive : ∀ i,i∉active r → a i=0)
    (budget : (supply r:ℝ)≤∑ i,a i) (radial : ∀ i,poly (a (group r i))≤t i)
    (bounded : ∀ i,(L:ℝ)+t i≤6)
    (z : Fin (9+n)→Point) (pin : ∀i,z (Fin.castAdd n i)=vsmul ((L:ℝ)+t i) (boundaryPoint (base i+deviation g i)))
    (rods : ∀ e : Fin e,length (vsub (z (edges e).1) (z (edges e).2))≤1) : False := by
  let m:=fun i=>(c.multiplicity i:ℝ)
  let V:=DiskCovering.N30.Lower.Classification.EighteenFan.Force.loadAt (n:=n) edges c.toRow
  have positive (i : I) : 0≤m i:=by dsimp only [m]; exact_mod_cast (sh.2.2 i).1
  have bot (i : I) : 0≤(floorAt i:ℝ):=by exact_mod_cast base0 i
  have Lpos : 0≤(L:ℝ):=by norm_num [L,Q]
  have sep:=force_work_upper (fun e=>(edges e).1) (fun e=>(edges e).2) (DiskCovering.N30.Lower.Classification.EighteenFan.Force.strain c.toRow) z rods
  simp_rw [DiskCovering.N30.Lower.Classification.EighteenFan.Force.div_eq] at sep
  have zero (j : Fin n) : dot (V (Fin.natAdd 9 j)) (z (Fin.natAdd 9 j))=0:=by
    simp [V,dot,DiskCovering.N30.Lower.Classification.EighteenFan.Force.loadAt,(sh.2.1 j).1,(sh.2.1 j).2]
  rw [Fin.sum_univ_add (a:=9) (b:=n)] at sep
  change (∑ i : I,dot (V (Fin.castAdd n i)) (z (Fin.castAdd n i)))+
    (∑ j : Fin n,dot (V (Fin.natAdd 9 j)) (z (Fin.natAdd 9 j)))≤_ at sep
  simp_rw [zero] at sep
  simp only [Finset.sum_const_zero,add_zero,one_mul] at sep
  have norms (e : Fin e) : length (DiskCovering.N30.Lower.Classification.EighteenFan.Force.strain c.toRow e)≤(c.capRod e:ℝ):=by
    apply length_le_of_sq_le (by exact_mod_cast (sh.1 e).1)
    change (c.fx e:ℝ)^2+(c.fy e:ℝ)^2≤(c.capRod e:ℝ)^2
    exact_mod_cast (sh.1 e).2
  have cost:=sep.trans (Finset.sum_le_sum (fun j _=>norms j))
  have indiv (i : I) : (L:ℝ)*(∑ j,w j*(m i*(quote i j:ℝ)))+
      m i*(floorAt i:ℝ)*poly (a (group r i))-384≤dot (V (Fin.castAdd n i)) (z (Fin.castAdd n i)):=by
    let q:=boundaryPoint (base i+deviation g i)
    let p:=boundaryPoint (aim i:ℝ)
    let C:=Real.cos (2*Real.pi*(base i+deviation g i-(aim i:ℝ)))
    have T : 0≤poly (a (group r i)):=by have := (range (group r i)).1;unfold poly;positivity
    have tr : 0≤(L:ℝ)+t i:=by linarith only [Lpos,T,radial i]
    have component (x : ℝ) (h : |x|≤1) : |((L:ℝ)+t i)*x|≤6:=by
      rw [abs_mul,abs_of_nonneg tr];exact (mul_le_mul_of_nonneg_left h tr).trans (by simpa using bounded i)
    have approx:=DiskCovering.N30.Lower.Classification.EighteenFan.Force.cost (aligned i).1 (aligned i).2
      (component q.1 (Real.abs_cos_le_one _)) (component q.2 (Real.abs_sin_le_one _))
    have main : (∑ j,w j*(quote i j:ℝ))≤C:=proj i
    have baseline : (floorAt i:ℝ)≤C:=by
      have B:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>mul_le_mul_of_nonneg_left
        (show (floorAt i:ℝ)≤(quote i j:ℝ) by exact_mod_cast floorQ i j) (wp j))
      rw [←Finset.sum_mul,W,one_mul] at B;exact B.trans main
    have A:=mul_le_mul_of_nonneg_left main (mul_nonneg Lpos (positive i))
    have B:=mul_le_mul_of_nonneg_left (mul_le_mul (radial i) baseline (bot i) (T.trans (radial i))) (positive i)
    have cub : (∑ j,w j*(m i*(quote i j:ℝ)))=m i*(∑ j,w j*(quote i j:ℝ)):=by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
    have dotEq : dot p q=C:=by rw [dot_comm,boundaryPoint_dot]
    have eq:=congrArg (fun b=>m i*((L:ℝ)+t i)*b) dotEq
    rw [cub,pin];dsimp only [dot,vsmul] at eq ⊢
    change _≤(V (Fin.castAdd n i)).1*(((L:ℝ)+t i)*q.1)+(V (Fin.castAdd n i)).2*(((L:ℝ)+t i)*q.2)
    change m i*(p.1*(((L:ℝ)+t i)*q.1)+p.2*(((L:ℝ)+t i)*q.2))-384≤
      (V (Fin.castAdd n i)).1*(((L:ℝ)+t i)*q.1)+(V (Fin.castAdd n i)).2*(((L:ℝ)+t i)*q.2) at approx
    linarith only [A,B,approx,eq]
  have summed:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>indiv i)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at summed
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun i j=>w j*(m i*(quote i j:ℝ)))] at summed
  simp_rw [←Finset.mul_sum] at summed
  have assign (i : I) : (groupFee r c floorAt i:ℝ)=bucket (group r) (fun j=>m j*(floorAt j:ℝ)) i:=by
    simp [groupFee,bucket,m,apply_ite (Rat.cast : ℚ→ℝ)]
  have fee0 (i : I) : 0≤(groupFee r c floorAt i:ℝ):=by
    rw [assign];apply Finset.sum_nonneg;intro j _
    split <;> first | exact mul_nonneg (positive j) (bot j) | exact le_rfl
  have tariff (i : I) : (c.rate:ℝ)*a i+(groupBonus r c floorAt i:ℝ)≤(groupFee r c floorAt i:ℝ)*poly (a i):=by
    by_cases on:i∈active r
    · simpa [groupBonus,on,intercept10,poly,deriv] using support (groupFee r c floorAt i:ℝ) (c.rate:ℝ) (DiskCovering.N30.Lower.Classification.EighteenFan.Force.tangentAt c.toRow i:ℝ) (a i)
        (fee0 i) (by exact_mod_cast (sh.2.2 i).2) (range i).1 (range i).2
    · simp [inactive i on,groupBonus,on,poly]
  have tariffs:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>tariff i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,assign,bucket_charge] at tariffs
  have col (j : J) (hj : w j≠0) : (∑ e : Fin e,(c.capRod e:ℝ))+3500≤
      (L:ℝ)*(∑ i,m i*(quote i j:ℝ))+(c.rate:ℝ)*(supply r:ℝ)+∑ i,(groupBonus r c floorAt i:ℝ):=by
    dsimp only [m]; have h:=Rat.cast_le (K:=ℝ).mpr (charged j hj); push_cast at h; exact h
  have each (j : J) : w j*((∑ e : Fin e,(c.capRod e:ℝ))+3500)≤w j*((L:ℝ)*(∑ i,m i*(quote i j:ℝ))+
      (c.rate:ℝ)*(supply r:ℝ)+∑i,(groupBonus r c floorAt i:ℝ)):=by
    by_cases zero:w j=0
    · simp only [zero,zero_mul,le_refl]
    · exact mul_le_mul_of_nonneg_left (col j zero) (wp j)
  have G:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>each j)
  simp_rw [show ∀ j,w j*((L:ℝ)*(∑ i,m i*(quote i j:ℝ))+(c.rate:ℝ)*(supply r:ℝ)+∑ i,(groupBonus r c floorAt i:ℝ))=
      (L:ℝ)*(w j*(∑ i,m i*(quote i j:ℝ)))+w j*((c.rate:ℝ)*(supply r:ℝ)+∑ i,(groupBonus r c floorAt i:ℝ)) by intro j;ring] at G
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,W,one_mul] at G
  have scaled:=mul_le_mul_of_nonneg_left budget (by exact_mod_cast price0 : (0:ℝ)≤c.rate)
  norm_num only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at summed
  linarith only [summed,tariffs,cost,G,scaled]

theorem paid_moments {n e : ℕ} {J : Type*} [Fintype J]
    (edges : Fin e→Fin (9+n)×Fin (9+n)) (r : Role) (c : Stress e) (g a t : I→ℝ)
    (co : Components edges c) (axesOK : Directions r c) (sh : Geometry edges c) (price0 : 0≤c.rate)
    (w : J→ℝ) (quote : I→J→ℚ) (wp : ∀j,0≤w j) (W : ∑j,w j=1)
    (floorQ : ∀i j,bottom r≤quote i j)
    (proj : ∀ i,(∑j,w j*(quote i j:ℝ))≤Real.cos (2*Real.pi*(base i+deviation g i-(axis r i:ℝ))))
    (charged : ∀ j,w j≠0 → (∑ e : Fin e,(c.capRod e:ℚ))+3500≤
      L*(∑i,(c.multiplicity i:ℚ)*quote i j)+(c.rate:ℚ)*supply r+∑i,bonus r c i)
    (range : ∀ i,0≤a i ∧ a i≤0.219806) (inactive : ∀ i,i∉active r → a i=0)
    (budget : (supply r:ℝ)≤∑ i,a i) (radial : ∀ i,poly (a (group r i))≤t i)
    (bounded : ∀ i,(L:ℝ)+t i≤6)
    (z : Fin (9+n)→Point) (pin : ∀i,z (Fin.castAdd n i)=vsmul ((L:ℝ)+t i) (boundaryPoint (base i+deviation g i)))
    (rods : ∀ e : Fin e,length (vsub (z (edges e).1) (z (edges e).2))≤1) : False :=
  paid_oriented edges r c g a t (axis r) (fun _=>bottom r) (alignment_of edges r c co axesOK sh) sh price0
    (fun _=>(show ∀r : Role,0≤bottom r by native_decide) r) w quote wp W floorQ proj charged
    range inactive budget radial bounded z pin rods

theorem paid_net {n e : ℕ} (edges : Fin e→Fin (9+n)×Fin (9+n)) (r : Role) (c : Stress e) (ok : Checked edges r c) (g a t : I→ℝ)
    (cap : ∀ i,g i≤(gapCap r i:ℝ)) (uniform : ∀ i,g i≤0.794) (turn : ∑ i,g i=2*Real.pi)
    (range : ∀ i,0≤a i ∧ a i≤0.219806) (inactive : ∀ i,i∉active r → a i=0)
    (budget : (supply r:ℝ)≤∑ i,a i) (radial : ∀ i,poly (a (group r i))≤t i)
    (bounded : ∀ i,(L:ℝ)+t i≤6)
    (z : Fin (9+n)→Point) (pin : ∀i,z (Fin.castAdd n i)=vsmul ((L:ℝ)+t i) (boundaryPoint (base i+deviation g i)))
    (rods : ∀ e : Fin e,length (vsub (z (edges e).1) (z (edges e).2))≤1) : False :=by
  apply paid_moments edges r c g a t ok.component ok.trig ok.shape ok.positive_rate
    (residualWeight r g) (lo r) (weight_nonneg r cap uniform) (weight_sum r turn)
    _ (fun i=>cosine_minor r cap uniform turn i _ (values r i)) (fun j _=>ok.full_price j)
    range inactive budget radial bounded z pin rods
  exact (show ∀r : Role,∀ i j : I,bottom r≤lo r i j by native_decide) r

theorem paid (r : Role) (c : Cert) (ok : Accept r c) (g a t : I→ℝ)
    (cap : ∀ i,g i≤(gapCap r i:ℝ)) (uniform : ∀ i,g i≤0.794) (turn : ∑ i,g i=2*Real.pi)
    (range : ∀ i,0≤a i ∧ a i≤0.219806) (inactive : ∀ i,i∉active r → a i=0)
    (budget : (supply r:ℝ)≤∑ i,a i) (radial : ∀ i,poly (a (group r i))≤t i)
    (bounded : ∀ i,(L:ℝ)+t i≤6)
    (z : DiskCovering.N30.Lower.Classification.EighteenFan.N→Point) (pin : ∀i,z (Fin.castAdd 16 i)=vsmul ((L:ℝ)+t i) (boundaryPoint (base i+deviation g i)))
    (rods : ∀ e : E5,length (vsub (z (firstEdge e).1) (z (firstEdge e).2))≤1) : False :=
  paid_net (n:=16) firstEdge r c ok g a t cap uniform turn range inactive budget radial bounded z pin rods

end
end DiskCovering.N30.Lower.Classification.EighteenFan.Five
