module

public import DiskCovering.N24.Lower.B15.Circle.RadialCheck

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle.RadiusPrice
open Energy.Simplex.QuinticSimplex
open scoped BigOperators
namespace Tangent


def slope (weight co : Pair → ℚ) (s : Port → ℚ) (i : Port) : ℚ :=
  ∑ p : Pair,
    let l := (pair p).1
    let r := (pair p).2
    (if i=l then weight p*(s l-co p*s r) else 0)+
    (if i=r then weight p*(s r-co p*s l) else 0)
def loss (weight co : Pair → ℚ) := 2*∑ p,weight p*max 0 (|co p|-1)
def need (K : ℕ) : ℚ := 1-(15-(K:ℚ))*Radial.SevenGapData.cap
def score (weight co : Pair → ℚ) (costPrice : ℚ) (K : ℕ) (s : Port → ℚ) :=
  (∑ i : Port,
    let h := slope weight co s i
    minPay (costPrice) h-h*s i)-loss weight co+costPrice*need K
end Tangent

noncomputable section

theorem pair_bound {x y a b t lo : ℝ} (hx : lo≤x ∧ x≤lo+1) (hy : lo≤y ∧ y≤lo+1)
    (ha : lo≤a ∧ a≤lo+1) (hb : lo≤b ∧ b≤lo+1) :
    2*((a-t*b)*x+(b-t*a)*y)-((a-t*b)*a+(b-t*a)*b)-2*max 0 (|t|-1)≤x^2+y^2-2*t*x*y := by
  let u:=x-a
  let v:=y-b
  let e:=max 0 (|t|-1)
  have hu : |u|≤1 := abs_le.mpr ⟨by dsimp [u]; linarith [ha.2,hx.1],by dsimp [u]; linarith [hx.2,ha.1]⟩
  have hv : |v|≤1 := abs_le.mpr ⟨by dsimp [v]; linarith [hb.2,hy.1],by dsimp [v]; linarith [hy.2,hb.1]⟩
  have en : 0≤e := le_max_left _ _
  have tc : |t|≤1+e := by have z : |t|-1≤e:=le_max_right _ _; linarith
  have mag : |u| * |v|≤1 := by simpa using mul_le_mul hu hv (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  have loss := mul_le_mul_of_nonneg_left mag en
  have prod := mul_le_mul_of_nonneg_right tc (mul_nonneg (abs_nonneg u) (abs_nonneg v))
  have term : t*u*v≤|t| * (|u| * |v|) := by simpa only [abs_mul,mul_assoc] using le_abs_self (t*u*v)
  have amgm : 2*(|u| * |v|)≤u^2+v^2 := by
    have q:=sq_nonneg (|u|-|v|)
    rw [sub_sq,sq_abs,sq_abs] at q
    linarith
  have res : 0≤u^2+v^2-2*t*u*v+2*e := by nlinarith only [prod,loss,term,amgm]
  dsimp only [u,v,e] at res
  nlinarith only [res]

namespace Tangent

def quad (weight co : Pair → ℚ) (r : Port → ℝ) : ℝ :=
  ∑ p, (weight p:ℝ)*((r (pair p).1)^2+(r (pair p).2)^2-
    2*(co p:ℝ)*r (pair p).1*r (pair p).2)

theorem slope_work (weight co : Pair → ℚ) (s : Port → ℚ) (y : Port → ℝ) :
    ∑ i,(slope weight co s i:ℝ)*y i = ∑ p,(weight p:ℝ)*
      (((s (pair p).1:ℝ)-(co p:ℝ)*s (pair p).2)*y (pair p).1+
       ((s (pair p).2:ℝ)-(co p:ℝ)*s (pair p).1)*y (pair p).2) := by
  let f := fun p => (weight p:ℝ)*((s (pair p).1:ℝ)-(co p:ℝ)*s (pair p).2)
  let g := fun p => (weight p:ℝ)*((s (pair p).2:ℝ)-(co p:ℝ)*s (pair p).1)
  have h (i) : (slope weight co s i:ℝ)=∑ p,((if i=(pair p).1 then f p else 0)+(if i=(pair p).2 then g p else 0)) := by
    unfold slope
    rw [Rat.cast_sum]
    apply Finset.sum_congr rfl; intro p _
    simp only [Rat.cast_add, apply_ite (fun q : ℚ => (q : ℝ)), Rat.cast_mul,
      Rat.cast_sub, Rat.cast_zero, f, g]
  simp_rw [h]
  rw [Radial.DirectPrice.gather]
  apply Finset.sum_congr rfl; intro p _; dsimp [f,g]; ring

theorem affine (weight co : Pair → ℚ) (weight_nn : ∀ p,0≤(weight p:ℝ)) (s : Port → ℚ) (r : Port → ℝ)
    (hr : ∀ i,2≤r i ∧ r i≤3) (hs : ∀ i,2≤s i ∧ s i≤3) :
    2*(∑ i,(slope weight co s i:ℝ)*r i)-(∑ i,(slope weight co s i:ℝ)*s i)-(loss weight co:ℝ) ≤ quad weight co r := by
  rw [slope_work,slope_work]
  unfold loss quad
  push_cast [Rat.cast_max,Rat.cast_abs]
  simp only [Finset.mul_sum]
  rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_le_sum; intro p _
  have hs' (j) : (2:ℝ)≤(s j:ℝ) ∧ (s j:ℝ)≤3 := by exact_mod_cast hs j
  have hbnd (j) : 2≤r j ∧ r j≤(2:ℝ)+1 := by norm_num; exact hr j
  have hsbd (j) : 2≤(s j:ℝ) ∧ (s j:ℝ)≤(2:ℝ)+1 := by norm_num; exact hs' j
  have z:=pair_bound (hbnd (pair p).1) (hbnd (pair p).2) (hsbd (pair p).1) (hsbd (pair p).2) (t:=(co p:ℝ))
  nlinarith only [mul_le_mul_of_nonneg_left z (weight_nn p)]


theorem accepted (weight co : Pair → ℚ) (weight_nn : ∀ p,0≤(weight p:ℝ)) {K : ℕ} {costPrice goal : ℚ} {z : V → Point} (F : RadialFrame K z)
    (s : Port → ℚ) (hq : 0≤costPrice) (hr : ∀ i,2≤s i ∧ s i≤3)
    (check : goal ≤ score weight co costPrice K s) : (goal:ℝ) ≤ quad weight co F.r := by
  have price0 : (0:ℝ)≤costPrice := by exact_mod_cast hq
  have lower (i : Port) :
      (minPay costPrice (slope weight co s i):ℝ)≤
        2*(slope weight co s i:ℝ)*F.r i-(costPrice:ℝ)*F.a i := by
    obtain ⟨k,hk,ha⟩:=F.bins i
    have t:=grid k
    have a : F.a i≤(hi (coarse k):ℝ) := ha.trans (by exact_mod_cast t.2)
    have r : (lo (coarse k):ℝ)≤F.r i := (show (lo (coarse k):ℝ)≤Radial.DirectPrice.tmin k by exact_mod_cast t.1).trans hk
    have b : (minPay costPrice (slope weight co s i):ℝ)≤(cost costPrice (slope weight co s i) (coarse k):ℝ) := by
      exact_mod_cast minPay_le costPrice (slope weight co s i) (coarse k)
    apply b.trans
    unfold cost
    by_cases hsign : 0≤slope weight co s i
    · rw [ite_eq_left hsign]; push_cast
      have h0 : (0:ℝ)≤slope weight co s i := by exact_mod_cast hsign
      exact sub_le_sub (mul_le_mul_of_nonneg_left r (by positivity)) (mul_le_mul_of_nonneg_left a price0)
    · rw [ite_eq_right hsign]; push_cast
      have h0 : (slope weight co s i:ℝ)≤0 := by exact_mod_cast (le_of_not_ge hsign)
      exact sub_le_sub (mul_le_mul_of_nonpos_left (F.bounds i).2 (by linarith)) (mul_le_mul_of_nonneg_left a price0)
  have sumPay : (∑ i,(minPay costPrice (slope weight co s i):ℝ))≤2*(∑ i,(slope weight co s i:ℝ)*F.r i)-(costPrice:ℝ)*∑ i,F.a i := by
    simpa only [Finset.mul_sum,mul_assoc,Finset.sum_sub_distrib] using Finset.sum_le_sum (fun i _=>lower i)
  have af:=affine weight co weight_nn s F.r F.bounds hr
  have passed : (goal:ℝ)≤(score weight co costPrice K s:ℝ) := by exact_mod_cast check
  unfold score at passed
  push_cast at passed
  rw [Finset.sum_sub_distrib] at passed
  have res : (need K:ℝ)≤∑ i,F.a i := by simpa [need] using F.resource
  linarith [mul_le_mul_of_nonneg_left res price0]

end Tangent
end
end DiskCovering.N24.Lower.B15.Circle.RadiusPrice
