module

public import DiskCovering.N24.Lower.B15.Radial.DirectElevation

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Radial.DirectPrice
open DiskCovering.N24.Lower.B15.Radial.SevenResponseData DiskCovering.N24.Lower.B15.Radial.SevenHessian
open scoped BigOperators
noncomputable section

def weight (m : Pair) : ℝ := (stiffness m:ℝ)/(DiskCovering.N24.Lower.B15.Radial.SevenResponseData.scale:ℝ)
def z0 (i : Port) : ℝ := (seed i:ℝ)/(seedScale:ℝ)
def slope (v : Six) (i : Port) : ℝ :=
  (H v i:ℝ)/((DiskCovering.N24.Lower.B15.Radial.SevenResponseData.scale:ℝ)*(sixScale:ℝ)*(seedScale:ℝ))
def cosine (v : Six) (m : Pair) : ℝ := (clip v m:ℝ)/(sixScale:ℝ)
def excess (v : Six) (m : Pair) : ℝ := (slip v m:ℝ)/(sixScale:ℝ)
def roundedEnergy (v : Six) (r : Port → ℝ) : ℝ :=
  ∑ m : Pair,weight m*((r (pair m).1)^2+(r (pair m).2)^2-
    2*((top v m:ℝ)/(sixScale:ℝ))*r (pair m).1*r (pair m).2)
def minPay (v : Six) (i : Port) : ℝ := (minCost (H v i):ℝ)/((energyScale:ℝ)*(cellScale:ℝ))

theorem weight_nonneg (m : Pair) : 0≤weight m :=
  div_nonneg (Nat.cast_nonneg _) (by norm_num [DiskCovering.N24.Lower.B15.Radial.SevenResponseData.scale])

theorem gather {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (edge : U → V × V) (a b : U → ℝ) (y : V → ℝ) :
    (∑ i : V,(∑ m : U, ((if i=(edge m).1 then a m else 0)+(if i=(edge m).2 then b m else 0)))*y i)=
    ∑ m : U, (a m*y (edge m).1+b m*y (edge m).2) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem slope_work (v : Six) (y : Port → ℝ) :
    ∑ i,slope v i*y i=∑ m : Pair,weight m*((z0 (pair m).1-cosine v m*z0 (pair m).2)*y (pair m).1+
      (z0 (pair m).2-cosine v m*z0 (pair m).1)*y (pair m).2) := by
  let f (m : Pair) := weight m*(z0 (pair m).1-cosine v m*z0 (pair m).2)
  let g (m : Pair) := weight m*(z0 (pair m).2-cosine v m*z0 (pair m).1)
  have id (i : Port) : slope v i=∑ m : Pair, ((if i=(pair m).1 then f m else 0)+(if i=(pair m).2 then g m else 0)) := by
    unfold slope H
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro m _
    unfold localH f g weight z0 cosine
    push_cast
    split_ifs <;> norm_num [sixScale, seedScale, DiskCovering.N24.Lower.B15.Radial.SevenResponseData.scale] <;> ring
  simp_rw [id]
  rw [gather]
  apply Finset.sum_congr rfl; intro m _; dsimp [f,g]; ring

private theorem clipped_bounds (v : Six) (m : Pair) :
    -1≤cosine v m ∧ cosine v m≤1 ∧ 0≤excess v m ∧ (top v m:ℝ)/(sixScale:ℝ)≤cosine v m+excess v m := by
  let t := top v m
  have p : (0:Int)<sixScale := by decide
  have cb : -sixScale≤clip v m ∧ clip v m≤sixScale :=
    ⟨le_max_left _ _,max_le (by omega) (min_le_left _ _)⟩
  have e : 0≤slip v m := le_max_left _ _
  have s : t≤clip v m+slip v m := by unfold clip slip t; omega
  have d : (0:ℝ)<(sixScale:ℝ) := by norm_num [sixScale]
  refine ⟨(le_div_iff₀ d).mpr ?_,(div_le_iff₀ d).mpr ?_,div_nonneg (by exact_mod_cast e) d.le,?_⟩
  · simpa using (show -(sixScale:ℝ)≤(clip v m:ℝ) by exact_mod_cast cb.1)
  · simpa using (show (clip v m:ℝ)≤(sixScale:ℝ) by exact_mod_cast cb.2)
  · unfold cosine excess; rw [←add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast s) d.le

private theorem pair_tangent {l r a b c t e : ℝ} (hl : 0≤l ∧ l≤3) (hr : 0≤r ∧ r≤3)
    (hc : -1≤c ∧ c≤1) (he : 0≤e) (ht : t≤c+e) :
    2*((a-c*b)*l+(b-c*a)*r)-((a-c*b)*a+(b-c*a)*b)-18*e ≤ l^2+r^2-2*t*l*r := by
  have en : 0≤(l-a)^2+(r-b)^2-2*c*(l-a)*(r-b) := by
    have h1 := mul_nonneg (sub_nonneg.mpr hc.2) (sq_nonneg ((l-a)+(r-b)))
    have h2 := mul_nonneg (by linarith : 0≤1+c) (sq_nonneg ((l-a)-(r-b)))
    nlinarith only [h1,h2]
  have prod := mul_le_mul hl.2 hr.2 hr.1 (by norm_num : (0:ℝ)≤3)
  have loss := mul_le_mul_of_nonneg_right ht (mul_nonneg hl.1 hr.1)
  nlinarith only [en,loss,mul_le_mul_of_nonneg_left prod he]

theorem affine_energy (v : Six) (r : Port → ℝ) (hr : ∀ i,0≤r i ∧ r i≤3) :
    2*(∑ i,slope v i*r i)-(∑ i,slope v i*z0 i)-
    18*(∑ m : Pair,weight m*excess v m)≤roundedEnergy v r := by
  rw [slope_work,slope_work,roundedEnergy,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_le_sum; intro m _
  obtain ⟨lo,hi,e,t⟩ := clipped_bounds v m
  have h := pair_tangent (a:=z0 (pair m).1) (b:=z0 (pair m).2) (hr (pair m).1) (hr (pair m).2) ⟨lo,hi⟩ e t
  nlinarith only [mul_le_mul_of_nonneg_left h (weight_nonneg m)]

theorem score_real (v : Six) : (score v:ℝ) =
    (∑ i,minPay v i)-(∑ i,slope v i*z0 i)-18*(∑ m : Pair,weight m*excess v m) := by
  have get (i : Port) : (Array.ofFn (H v)).getD i.val 0=H v i := by
    simp [Array.getD_eq_getD_getElem?,i.isLt]
  have sm : (∑ i,minPay v i)=(∑ i : Port,(minCost (H v i):ℝ))/((energyScale:ℝ)*(cellScale:ℝ)) :=
    by unfold minPay; rw [Finset.sum_div]
  have ss : (∑ i,slope v i*z0 i)=(∑ i : Port,(H v i:ℝ)*(seed i:ℝ))/(energyScale:ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    norm_num [slope,z0,energyScale,seedScale,sixScale,DiskCovering.N24.Lower.B15.Radial.SevenResponseData.scale]
    ring
  have se : (∑ m : Pair,weight m*excess v m)=
      (∑ m : Pair,(stiffness m:ℝ)*(slip v m:ℝ))/((DiskCovering.N24.Lower.B15.Radial.SevenResponseData.scale:ℝ)*(sixScale:ℝ)) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro m _
    norm_num [weight,excess,DiskCovering.N24.Lower.B15.Radial.SevenResponseData.scale,sixScale]; ring
  rw [sm,ss,se]
  simp only [score,get]
  push_cast
  norm_num [energyScale,cellScale,sixScale,seedScale,unit,DiskCovering.N24.Lower.B15.Radial.SevenResponseData.scale]
  ring

theorem minPay_le (v : Six) (i : Port) {r a : ℝ} (k : Bin)
    (hr : (tmin k:ℝ)≤r) (ha : a≤(high k:ℝ)) : minPay v i ≤ 2*slope v i*r-fanPrice*a := by
  have hnon : (0:ℝ)≤(H v i:ℝ) := by exact_mod_cast ((of_decide_eq_true (tests v)).1 i).le
  have lb : (minCost (H v i):ℝ)≤(binCost (H v i) k:ℝ) := by exact_mod_cast minCost_le (H v i) k
  have mul := mul_le_mul_of_nonneg_left hr hnon
  have es : 0<(energyScale:ℝ)*(cellScale:ℝ) := by norm_num [energyScale,cellScale,sixScale,seedScale,unit,DiskCovering.N24.Lower.B15.Radial.SevenResponseData.scale]
  apply (div_le_iff₀ es).mpr
  apply lb.trans
  dsimp [binCost,energyScale,cellScale,sixScale,seedScale,unit,slope,fanPrice,DiskCovering.N24.Lower.B15.Radial.SevenResponseData.scale,tmin,high,DiskCovering.N24.Lower.B15.Radial.SevenGapData.cap] at mul ha ⊢
  push_cast at mul ha ⊢
  norm_num at mul ha ⊢
  linarith

theorem level_six (v : Six) (r a : Port → ℝ) (hr : ∀ i,0≤r i ∧ r i≤3)
    (bins : ∀ i,∃ k : Bin,(tmin k:ℝ)≤r i ∧ a i≤(high k:ℝ)) :
    (goal:ℝ)+35/100000 ≤ roundedEnergy v r-fanPrice*∑ i,a i := by
  have check := tests v
  unfold test at check
  have sc := (Rat.cast_lt (K := ℝ)).mpr (of_decide_eq_true check).2
  have bound : ((goal + 35/100000 : ℚ) : ℝ) = (goal : ℝ) + 35/100000 := by push_cast; norm_num
  rw [bound] at sc
  have pv : ∑ i,minPay v i≤∑ i,(2*slope v i*r i-fanPrice*a i) := Finset.sum_le_sum (fun i _ => by
    obtain ⟨k,h,h'⟩ := bins i; exact minPay_le v i k h h')
  rw [Finset.sum_sub_distrib,←Finset.mul_sum] at pv
  have hm : (∑ i,2*slope v i*r i)=2*∑ i,slope v i*r i := by simp only [mul_assoc,Finset.mul_sum]
  rw [hm] at pv
  rw [score_real] at sc
  linarith [affine_energy v r hr]

end
end DiskCovering.N24.Lower.B15.Radial.DirectPrice
