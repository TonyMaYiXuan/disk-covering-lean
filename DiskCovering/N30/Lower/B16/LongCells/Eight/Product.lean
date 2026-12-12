module

public import DiskCovering.N30.Lower.B16.LongCells.Eight.Order

@[expose] public section

namespace DiskCovering.N30.Lower.B16.LongCells.Eight
open scoped BigOperators Classical
noncomputable section

private theorem height {H : Type*} [Fintype H] (w v : H→ℝ) (hw : ∀ h,0≤w h) (total : ∑ h,w h=1)
    {x y : ℝ} (mx : ∑ h,w h*v h=x) (unit : x^2+y^2=1) :
    (∑ h,w h*(1-(v h)^2))≤y^2:=by
  have all:=Finset.sum_nonneg (s:=Finset.univ) (fun h _=>mul_nonneg (hw h) (sq_nonneg (v h-x)))
  have expand (h : H) : w h*(v h-x)^2=w h*(v h)^2-2*x*(w h*v h)+x^2*w h:=by ring
  simp only [expand,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,mx,total,mul_one] at all
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,total]
  nlinarith only [all,unit]

private theorem arc_local (h : Atom) (i j : Fin 8) {c : ℝ} (non : 0≤c) (upper : c≤1) :
    let a:=(value h i:ℝ)
    let b:=(value h j:ℝ)
    let t:=(tangent h i j:ℝ)
    (1-c^2+c^2*t)^2≤(1-(c*a)^2)*(1-(c*b)^2) := by
  let a:=(value h i:ℝ)
  let b:=(value h j:ℝ)
  let t:=(tangent h i j:ℝ)
  have aa : a^2≤1:=by dsimp only [a];exact_mod_cast table.1 h i
  have bb : b^2≤1:=by dsimp only [b];exact_mod_cast table.1 h j
  have tt : t^2=(1-a^2)*(1-b^2):=by dsimp only [a,b,t];exact_mod_cast (table.2.1 h i j).2
  have am : 2*t≤(1-a^2)+(1-b^2):=le_of_sq_le_sq (by nlinarith only [tt,sq_nonneg (a^2-b^2)])
    (add_nonneg (sub_nonneg.mpr aa) (sub_nonneg.mpr bb))
  have cc:=mul_nonneg (sub_nonneg.mpr upper) (by linarith only [non] : 0≤1+c)
  have pay:=mul_nonneg (mul_nonneg (sq_nonneg c) (show 0≤1-c^2 by nlinarith only [cc])) (sub_nonneg.mpr am)
  change (1-c^2+c^2*t)^2≤(1-(c*a)^2)*(1-(c*b)^2)
  nlinarith only [pay,congrArg (fun z : ℝ=>c^4*z) tt]

def tangentHeight (c : ℝ) (h : Atom) (i j : Fin 8) : ℝ:=
  1-c^2+c^2*(tangent h i j:ℝ)

private theorem pair_bound (w : Atom→ℝ) (hw : ∀ h,0≤w h) (total : ∑ h,w h=1)
    {c : ℝ} (hp : 0<c) (hi : c≤1) (x y : Fin 8→ℝ)
    (average : ∀ i,∑ h,w h*(value h i:ℝ)=x i/c)
    (yn : ∀ i,0≤y i) (unit : ∀ i,(x i)^2+(y i)^2=1) (i j : Fin 8) :
    1-c^2+c^2*(∑ h,w h*(tangent h i j:ℝ))≤y i*y j := by
  let a (h : Atom) (k : Fin 8):=c*(value h k:ℝ)
  let b (h : Atom) (k : Fin 8):=1-(a h k)^2
  have cap (h : Atom) (k : Fin 8) : 0≤b h k:=by
    have gate : (value h k:ℝ)^2≤1:=by exact_mod_cast table.1 h k
    have cc:=pow_le_pow_left₀ hp.le hi 2
    dsimp only [b,a]
    rw [mul_pow]
    nlinarith only [mul_le_mul cc gate (sq_nonneg (value h k:ℝ)) (by norm_num : 0≤(1:ℝ)^2)]
  have payment (k : Fin 8) : ∑ h,w h*b h k≤(y k)^2:=by
    apply height w (a · k) hw total _ (unit k)
    calc
      (∑ h,w h*a h k)=c*∑ h,w h*(value h k:ℝ):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        dsimp only [a];ring
      _=x k:=by rw [average];field_simp [hp.ne']
  have amount:=Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s:=Finset.univ)
    (r:=fun h=>w h*tangentHeight c h i j) (f:=fun h=>w h*b h i) (g:=fun h=>w h*b h j)
    (fun h _=>mul_nonneg (hw h) (cap h i)) (fun h _=>mul_nonneg (hw h) (cap h j))
    (fun h _=>by
      have localPrice:=mul_le_mul_of_nonneg_left (arc_local h i j hp.le hi) (sq_nonneg (w h))
      dsimp [a,b,tangentHeight]
      convert localPrice using 1 <;> ring)
  have cmp:=mul_le_mul (payment i) (payment j) (Finset.sum_nonneg (fun h _=>mul_nonneg (hw h) (cap h j))) (sq_nonneg _)
  have result:=le_of_sq_le_sq (amount.trans (cmp.trans_eq (mul_pow _ _ 2).symm)) (mul_nonneg (yn i) (yn j))
  have split (h : Atom) : w h*tangentHeight c h i j=(1-c^2)*w h+c^2*(w h*(tangent h i j:ℝ)):=by
    dsimp only [tangentHeight];ring
  simpa only [split,Finset.sum_add_distrib,←Finset.mul_sum,total,mul_one] using result

/-- Complete ordered product inequality on the original two four-step sums.
Its only discrete arithmetic consists of the 17 vertices of the mean-zero
order polytope, with every intermediate point covered by the weights. -/
theorem product {c : ℝ} (cp : 0<c) (cu : c≤1) (x y : Fin 8→ℝ) (mono : Monotone x)
    (lo : -c≤x 0) (hi : x 7≤c) (zero : ∑ j,x j=0)
    (yn : ∀ i,0≤y i) (unit : ∀ i,(x i)^2+(y i)^2=1) :
    16≤(∑ i : Fin 4,y (left i))*(∑ j : Fin 4,y (right j))-8*c*∑ i : Fin 4,x (left i) := by
  obtain ⟨w,hw,sum,avg⟩:=decompose (fun i=>x i/c) (fun _ _ h=>div_le_div_of_nonneg_right (mono h) cp.le)
    ((le_div_iff₀ cp).mpr (by linarith only [lo])) ((div_le_iff₀ cp).mpr (by linarith only [hi]))
    (by rw [←Finset.sum_div,zero,zero_div])
  have due:=Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin 4) _=>Finset.sum_le_sum (s:=Finset.univ)
    (fun (j : Fin 4) _=>pair_bound w hw sum cp cu x y avg yn unit (left i) (right j)))
  let p (h : Atom):=∑ i : Fin 4,∑ j : Fin 4,(tangent h (left i) (right j):ℝ)
  let q (h : Atom):=∑ i : Fin 4,(value h (left i):ℝ)
  have row (h : Atom) : 16≤p h-8*q h:=by dsimp only [p,q];exact_mod_cast table.2.2 h
  have contribution:=Finset.sum_le_sum (s:=Finset.univ) (fun h _=>mul_le_mul_of_nonneg_left (row h) (hw h))
  have swap (f : Fin 4→Atom→ℝ) :
      (∑ i : Fin 4,∑ h,w h*f i h)=∑ h,w h*∑ i : Fin 4,f i h:=by rw [Finset.sum_comm];simp only [Finset.mul_sum]
  have rates : (∑ i : Fin 4,∑ j : Fin 4,∑ h,w h*(tangent h (left i) (right j):ℝ))=∑ h,w h*p h:=by
    simp_rw [swap];rfl
  have coords : (∑ h,w h*q h)=(∑ i : Fin 4,x (left i))/c:=by
    rw [Finset.sum_div]
    calc
      _=∑ i : Fin 4,∑ h,w h*(value h (left i):ℝ):=(swap _).symm
      _=_:=Finset.sum_congr rfl (fun _ _=>avg _)
  have expand (h : Atom) : w h*(p h-8*q h)=w h*p h-8*(w h*q h):=by ring
  simp only [expand,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.mul_sum,sum,one_mul,coords] at contribution
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←Finset.mul_sum,←Finset.sum_mul,rates] at due
  have pay:=mul_le_mul_of_nonneg_left contribution (sq_nonneg c)
  have form : c^2*((∑ h,w h*p h)-8*((∑ i : Fin 4,x (left i))/c))=
      c^2*(∑ h,w h*p h)-8*c*(∑ i : Fin 4,x (left i)):=by field_simp [cp.ne']
  rw [form] at pay
  have four : ((4 : ℕ) : ℝ) = 4 := by norm_num
  rw [four] at due
  nlinarith only [due,pay]

end
end DiskCovering.N30.Lower.B16.LongCells.Eight
