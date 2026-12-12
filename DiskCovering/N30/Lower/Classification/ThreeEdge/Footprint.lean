module

public import DiskCovering.N30.Lower.Classification.ThreeEdge.Physical
public import DiskCovering.N30.Lower.Classification.ShortCapsFootprint
public import DiskCovering.N30.Lower.Classification.B17Profile.Switch.Prices

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ThreeEdge
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification.ShortCaps
open DiskCovering.N30.Lower.Classification.ShortSeparator (point path)
open scoped BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem turn_sum {i : Fin D.B} {k : ℕ} (P : Chain D i (path D i k))
    (hU : D.rho<upperRadius) (hk : k≤9) :
    (∑ t∈Finset.range k,DiskCovering.Geometry.Basic.SignedAngle.value (point D i t) (point D i (t+1)))=
      DiskCovering.Geometry.Basic.SignedAngle.value (point D i 0) (point D i k) := by
  have H:=no_jump D hU hk P
  unfold DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix» DiskCovering.Geometry.Basic.SignedAngle.turn at H
  rw [←Finset.sum_div] at H
  exact (div_left_inj₀ (by positivity : 2*Real.pi≠0)).mp H

theorem footprint {i : Fin D.B} {k : ℕ} (P : Chain D i (path D i k))
    (hU : D.rho<upperRadius) (hk : 1≤k ∧ k≤9) :
    let a:=point D i 0
    let b:=point D i k
    let d:=DiskCovering.Geometry.Basic.SignedAngle.value a b
    let h:=Real.sqrt (length a*length b)
    0≤d ∧ h^2+1-upperRadius^2≤2*h*Real.cos (max 0 (d/2-(k-1:ℕ)*(11/50))) := by
  let g:=fun t : ℕ=>DiskCovering.Geometry.Basic.SignedAngle.value (point D i t) (point D i (t+1))
  have step (t : ℕ) : 0≤g t ∧ g t≤11/25 := by
    obtain ⟨H⟩:=B17Profile.Switch.SeventeenProfile.physical D (path D i t) hU
    simp only [g,point,path_step]
    exact ⟨H.g_range.1,(le_abs_self _).trans (switch_angle_budget_sharp D hU _).1⟩
  have total:=turn_sum D P hU hk.2
  change (∑ t∈Finset.range k,g t)=_ at total
  have pos:=Finset.sum_nonneg (s:=Finset.range k) (fun j _=>(step j).1)
  rw [total] at pos
  refine ⟨pos,?_⟩
  by_cases one : k=1
  · subst k
    simp only [Nat.sub_self,Nat.cast_zero,zero_mul,sub_zero,max_eq_right (div_nonneg pos zero_le_two)]
    simpa only [point,path_step,Function.iterate_zero_apply] using
      (switch_angle_budget_sharp D hU (path D i 0)).2.2.2.1
  obtain ⟨t,ht⟩ : ∃ t,k=t+2:=⟨k-2,by omega⟩
  subst k
  obtain ⟨α,β,hg,ha,_,hα,hβ,hA,_⟩:=chart D i 0 hU
  obtain ⟨γ,δ,hv,_,hb,hγ,hδ,_,hB⟩:=chart D i (t+1) hU
  have mean:=mean_radius_budget ha hb (hα.trans (by norm_num)) (hδ.trans (by norm_num)) hA hB
  let d:=DiskCovering.Geometry.Basic.SignedAngle.value (point D i 0) (point D i (t+2))
  change g 0=β-α at hg
  change g (t+1)=δ-γ at hv
  have middle := Finset.sum_le_sum (s:=Finset.range t) (fun j _=>(step (j+1)).2)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at middle
  rw [Finset.sum_range_succ g (t+1),Finset.sum_range_succ' g t] at total
  have rest : d≤δ-α+((t:ℝ)+1)*(11/25):=by
    dsimp only [d]
    linarith only [total,hg,hv,middle,(abs_le.mp hβ).2,(abs_le.mp hγ).1]
  have le : max 0 (d/2-((t:ℝ)+1)*(11/50))≤|(δ-α)/2| :=
    max_le (abs_nonneg _) (by linarith only [rest,le_abs_self ((δ-α)/2)])
  have hi : |(δ-α)/2|≤Real.pi:=by
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp hα).1,(abs_le.mp hα).2,(abs_le.mp hδ).1,(abs_le.mp hδ).2,Real.pi_gt_three]
  have cs:=Real.cos_le_cos_of_nonneg_of_le_pi (le_max_left 0 _) hi le
  rw [Real.cos_abs] at cs
  have bound:=mean.trans (mul_le_mul_of_nonneg_left cs (by positivity))
  simpa only [Nat.add_succ_sub_one,Nat.cast_add,Nat.cast_one,d] using bound

end
end DiskCovering.N30.Lower.Classification.ThreeEdge
