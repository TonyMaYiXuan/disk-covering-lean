module

public import DiskCovering.N24.Lower.B15.Radial.DirectSound

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Radial.DirectPrice
open DiskCovering.N24.Lower.B15.Radial.SevenResponseData DiskCovering.N24.Lower.B15.Radial.SevenHessian
open scoped BigOperators
noncomputable section

def energyOn (r x : Port → ℝ) : ℝ :=
  ∑ m : Pair,weight m*((r (pair m).1)^2+(r (pair m).2)^2-
    2*cosPhase x m*r (pair m).1*r (pair m).2)

private theorem expect_affine (x : Port → ℝ) (hs : ∑ i,x i=1) (a b : ℝ) (f : Six → ℝ) :
    expect x (fun v => a+b*f v)=a+b*expect x f := by
  rw [expect_add,expect_const _ hs,expect_scale]

theorem mean_energy (x r : Port → ℝ) (hx : ∀i,0≤x i) (hs : ∑ i,x i=1) (hr : ∀ i,0≤r i) :
    expect x (fun v => roundedEnergy v r)≤energyOn r x := by
  simp only [roundedEnergy,energyOn,expect_sum,expect_scale]
  apply Finset.sum_le_sum; intro m _
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg m)
  let l := r (pair m).1
  let h := r (pair m).2
  let f := fun v : Six => (top v m:ℝ)/(sixScale:ℝ)
  have id (v : Six) : l^2+h^2-2*f v*l*h=l^2+h^2+(-(2*l*h))*f v := by ring
  change expect x (fun v : Six => l^2+h^2-2*f v*l*h)≤l^2+h^2-2*cosPhase x m*l*h
  simp_rw [id]
  rw [expect_affine _ hs]
  have hl : 0 ≤ l := hr (pair m).1
  have hh : 0 ≤ h := hr (pair m).2
  have mul := mul_le_mul_of_nonneg_left (top_majorizes x hx hs m)
    (show 0 ≤ 2*l*h from mul_nonneg (mul_nonneg (by norm_num) hl) hh)
  dsimp [l,h,f] at *
  nlinarith only [mul]

theorem direct_lower (x r a : Port → ℝ) (hx : ∀ i,0≤x i) (hs : ∑ i,x i=1)
    (hr : ∀ i,0≤r i ∧ r i≤3) (bins : ∀ i,∃ k : Bin,(tmin k:ℝ)≤r i ∧ a i≤(high k:ℝ)) :
    (goal:ℝ)+35/100000≤energyOn r x-fanPrice*∑ i,a i := by
  have pt (v : Six) : (goal:ℝ)+35/100000+fanPrice*∑ i,a i≤roundedEnergy v r := by
    linarith [level_six v r a hr bins]
  have av := expect_joint x hx pt
  rw [expect_const x hs] at av
  linarith [mean_energy x r hx hs (fun i => (hr i).1)]

end
end DiskCovering.N24.Lower.B15.Radial.DirectPrice
