module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles
public import DiskCovering.N30.Lower.B17.Ears.EarTangent
public import DiskCovering.Energy.Analytic.TrigonometricCubic
meta import DiskCovering.N30.Lower.B17.Ears.EarTangent
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles
meta import DiskCovering.Energy.Analytic.TrigonometricCubic

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCircleCredit
open Root (radius)
open DiskCovering.Geometry.Basic (cross dot sqDist_eq sqNorm)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open BareCollar.ChordFloor Leaves.K9.LeafNineMount Leaves.K9.LeafNineTariff Energy.Schur.Exact.HermitianSchur
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi Classification.UnifiedKernels DiskCovering.N30.Lower.Classification B16.Individual.Classification
open scoped BigOperators
noncomputable section

def a : ℝ:=2*Real.pi/17
def rate : ℚ:=39/2000
def A : ℝ:=Real.cos a/4-Real.sin a/2
def B : ℝ:=Real.cos a/2+Real.sin a/4

private theorem samples :
    Exact.Interval.RationalTrig50.checkSinPi (2/17) ⟨0.36124166618715,0.36124166618716⟩=true ∧
    Exact.Interval.RationalTrig50.checkCosPi (2/17) ⟨0.93247222940435,0.93247222940436⟩=true:=by native_decide

def c : ℚ:=0.93247222940436
def s : ℚ:=0.36124166618716
def err : ℚ:=1/10^14

theorem centerBounds : Exact.Interval.Contains ⟨0.36124166618715,s⟩ (Real.sin a) ∧
    Exact.Interval.Contains ⟨0.93247222940435,c⟩ (Real.cos a):=by
  have hsin:=Exact.Interval.RationalTrig50.checkSinPi_sound samples.1
  have hcos:=Exact.Interval.RationalTrig50.checkCosPi_sound samples.2
  have center : Real.pi*(((2/17:ℚ):ℝ))=a:=by push_cast;unfold a;ring
  rw [center] at hsin hcos
  exact ⟨hsin,hcos⟩

theorem numbers : (lower:ℝ)≤17*charge a ∧ 0.0524≤A ∧ 0≤B ∧ B≤0.56:=by
  obtain ⟨hs,hc⟩:=centerBounds
  norm_num only [Exact.Interval.Contains,c,s,Rat.cast_ofScientific] at hs hc
  norm_num only [A,B,charge,lower,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat]
  exact ⟨by linarith only [hs.1,hc.2],by linarith only [hc.1,hs.2],
    by linarith only [hc.1,hs.1],by linarith only [hc.2,hs.2]⟩

theorem at_gap (x : ℝ) (upper : x≤11/25) :
    charge a+B*(x-a)+(rate:ℝ)*(2-2*Real.cos (x-a))≤charge x:=by
  let t:=x-a
  have ca : 0.0134≤A-2*(rate:ℝ):=by norm_num [rate];linarith only [numbers.2.1]
  have ac:=Real.cos_le_one t
  have coef:=mul_le_mul_of_nonneg_right ca (sub_nonneg.mpr ac)
  have formula: charge x=charge a+B*Real.sin t+A*(1-Real.cos t):=by
    conv_lhs=>rw [show x=a+t by dsimp [t];ring]
    dsimp [charge,A,B];rw [Real.cos_add,Real.sin_add];ring
  rw [formula]
  change _+B*t+(rate:ℝ)*(2-2*Real.cos t)≤_
  by_cases ht:0≤t
  · have hi : t≤0.071:=by dsimp [t,a];linarith only [upper,Real.pi_gt_d6]
    have small:=pow_le_pow_left₀ ht hi 2
    have c:=(abs_le.mp (Energy.Analytic.TrigonometricCubic.cosine_error 0 t)).2
    simp only [zero_add,Energy.Analytic.TrigonometricCubic.cosine,Real.sin_zero,Real.cos_zero,one_mul,
      zero_mul,sub_zero,abs_of_nonneg ht] at c
    have four:=mul_le_mul_of_nonneg_right small (sq_nonneg t)
    have cost:0.499*t^2≤1-Real.cos t:=by nlinarith only [c,four,sq_nonneg t]
    have s:=mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube ht) numbers.2.2.1
    have s3:=mul_le_mul_of_nonneg_right numbers.2.2.2 (pow_nonneg ht 3)
    have t3:=mul_le_mul_of_nonneg_right hi (sq_nonneg t)
    nlinarith only [coef,cost,s,s3,t3,sq_nonneg t]
  · have h:=Real.sin_le (x:=-t) (by linarith only [lt_of_not_ge ht])
    rw [Real.sin_neg] at h
    have hB:=mul_le_mul_of_nonneg_left (show t≤Real.sin t by linarith only [h]) numbers.2.2.1
    nlinarith only [coef,hB,ac]

theorem summed (g : Fin 17→ℝ) (sum : ∑i,g i=2*Real.pi) (bound : ∀i,g i≤11/25) :
    (lower:ℝ)+(rate:ℝ)*(∑i,(2-2*Real.cos (g i-a)))≤∑i,charge (g i):=by
  have rows:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>at_gap (g i) (bound i))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_sub_distrib,sum,←Finset.mul_sum] at rows
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at rows
  have fixed:2*Real.pi-17*a=0:=by unfold a;ring
  rw [fixed,mul_zero,add_zero] at rows
  linarith only [rows,numbers.1]

theorem physical {n : Nat} (D : RadialStrictVoronoiCover n radius) (hb : D.B=17) {src : Source}
    (C : Chart D hb src) : ∃x : Fin 17→ℝ,
    (∀j,point D hb C (node j.val)=boundaryPoint (x j)) ∧
    (lower:ℝ)+(rate:ℝ)*(∑i,(2-2*Real.cos (2*Real.pi*DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.gaps x i-a)))≤
      eval (point D hb C) DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.objective:=by
  obtain ⟨x,pins,positive,cap⟩:=DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.phases D hb C
  let g (j : Fin 17):=2*Real.pi*DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.gaps x j
  have seam : (∑j : Fin 17,DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.wrap j (j+1))=1:=by native_decide
  have seamR : (∑j : Fin 17,(DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.wrap j (j+1):ℝ))=1:=by exact_mod_cast seam
  have shifted : (∑j,x (j+1))=∑j,x j:=Equiv.sum_comp (Equiv.addRight (1:Fin 17)) x
  have complete : ∑j,g j=2*Real.pi:=by
    simp only [g,DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.gaps,←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      shifted,sub_self,zero_add,seamR,mul_one]
  have upper (j : Fin 17) : g j≤11/25:= (Ears.EarTangent.radians ⟨positive j,
    (cap j).trans (by norm_num [Classification.OwnerWindows.maxTurn])⟩).2
  refine ⟨x,pins,(summed g complete upper).trans_eq ?_⟩
  have edges : DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.pinEdges=(List.finRange 17).map (fun i=>(node i.val,node (i+1).val)):=by decide
  rw [DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.objective,Classification.UnifiedKernels.OriginalTerms.eval_polygon,edges,List.map_map,←List.ofFn_eq_map,List.sum_ofFn]
  simp only [Function.comp_apply,pins]
  apply Finset.sum_congr rfl;intro j _
  let tx:=x (j+1)-x j
  have gs : Real.sin (g j)=Real.sin (2*Real.pi*tx) ∧ Real.cos (g j)=Real.cos (2*Real.pi*tx):=by
    by_cases q:j=16
    · simp [g,DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.gaps,DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.wrap,q,tx,mul_add,Real.sin_add_two_pi,Real.cos_add_two_pi]
    · simp [g,DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.gaps,DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.wrap,q,tx]
  have cr : cross (boundaryPoint (x j)) (boundaryPoint (x (j+1)))=Real.sin (2*Real.pi*tx):=by
    dsimp [cross,boundaryPoint,tx];rw [mul_sub,Real.sin_sub];ring
  have dt : dot (boundaryPoint (x j)) (boundaryPoint (x (j+1)))=Real.cos (2*Real.pi*tx):=by
    rw [boundaryPoint_dot];dsimp only [tx]
    rw [show 2*Real.pi*(x j-x (j+1))= -(2*Real.pi*(x (j+1)-x j)) by ring,Real.cos_neg]
  rw [charge,gs.1,gs.2,cr,sqDist_eq,dt,boundaryPoint_sqNorm,boundaryPoint_sqNorm]
  norm_num; ring

def correctionPair (i : Fin 17) : Terms 88:=
  let u:=node i.val;let v:=node (i+1).val
  [(1-c-2*err,.norm u),(1-c-2*err,.norm v),(c,.rod u v),(-2*s,.cross u v)]

def correction : Terms 88:=(List.finRange 17).flatMap correctionPair
def corrected : Terms 88:=DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.objective++Classification.UnifiedKernels.HermitianBudget.scale (-rate) correction

theorem per_pair (x : Fin 17→ℝ) (z : Fin 88→Point)
    (pins : ∀j,z (node j.val)=boundaryPoint (x j)) (j : Fin 17) :
    eval z (correctionPair j)≤2-2*Real.cos (2*Real.pi*DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.gaps x j-a):=by
  let t:=2*Real.pi*DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.gaps x j
  let v:=2*Real.pi*(x (j+1)-x j)
  have eq : Real.cos t=Real.cos v ∧ Real.sin t=Real.sin v:=by
    by_cases q:j=16
    · simp [t,v,DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.gaps,DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.wrap,q,mul_add,Real.sin_add_two_pi,Real.cos_add_two_pi]
    · simp [t,v,DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.gaps,DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.wrap,q]
  have cr : cross (z (node j.val)) (z (node (j+1).val))=Real.sin t:=by
    rw [pins,pins,eq.2]
    dsimp [v,cross,boundaryPoint];rw [mul_sub,Real.sin_sub];ring
  have dt : dot (z (node j.val)) (z (node (j+1).val))=Real.cos t:=by
    rw [pins,pins,boundaryPoint_dot,eq.1]
    rw [show 2*Real.pi*(x j-x (j+1))= -v by dsimp [v];ring,Real.cos_neg]
  have unit (i : Fin 17):sqNorm (z (node i.val))=1:=by rw [pins,boundaryPoint_sqNorm]
  have band (n a' h : ℝ) (amin : 0≤n-a') (amax : n-a'≤(err:ℝ)) (lo : -1≤h) :
      - (err:ℝ)≤(n-a')*h:=by
    have v:=mul_le_mul_of_nonneg_left lo amin
    nlinarith only [v,amax]
  obtain ⟨sn,co⟩:=centerBounds
  have ec:=band (c:ℝ) (Real.cos a) (Real.cos t) (sub_nonneg.mpr co.2)
    (by norm_num [c,err,Exact.Interval.Contains] at co ⊢;linarith only [co.1]) (Real.neg_one_le_cos t)
  have es:=band (s:ℝ) (Real.sin a) (Real.sin t) (sub_nonneg.mpr sn.2)
    (by norm_num [s,err,Exact.Interval.Contains] at sn ⊢;linarith only [sn.1]) (Real.neg_one_le_sin t)
  change _≤2-2*Real.cos (t-a)
  simp only [correctionPair,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,sqDist_eq,unit,dt,cr,Real.cos_sub]
  push_cast
  nlinarith only [ec,es]

theorem priced {n : Nat} (D : RadialStrictVoronoiCover n radius) (hb : D.B=17) {src : Source}
    (C : Chart D hb src) : (lower:ℝ)≤eval (point D hb C) corrected:=by
  obtain ⟨x,pins,remainder⟩:=physical D hb C
  let z:=point D hb C
  have pieces:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>per_pair x z pins i)
  have collect (L : List (Fin 17)) : eval z (L.flatMap correctionPair)=(L.map fun i=>eval z (correctionPair i)).sum:=by
    induction L with
    | nil=>rfl
    | cons i L ih=>simp [ih]
  have eq : eval z correction=∑i,eval z (correctionPair i):=by
    rw [correction,collect,←List.ofFn_eq_map,List.sum_ofFn]
  rw [corrected,Classification.UnifiedKernels.HermitianBudget.eval_append,Classification.UnifiedKernels.HermitianBudget.eval_scale]
  have weaker:=mul_le_mul_of_nonneg_left pieces (by norm_num [rate] : 0≤(rate:ℝ))
  change _≤eval z DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.objective+((-rate:ℚ):ℝ)*eval z correction
  rw [eq,Rat.cast_neg]
  linarith only [weaker,remainder]

end
end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCircleCredit
