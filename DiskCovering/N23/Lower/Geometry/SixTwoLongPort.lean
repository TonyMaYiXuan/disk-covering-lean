module

public import DiskCovering.N23.Lower.Geometry.SixTwoLongPrice
public import DiskCovering.N23.Lower.Geometry.SharedEarPort

@[expose] public section

/-! Original ear ports with their two possible three-step endpoints.
The loss for a root endpoint pays for the common reduced phase constant
once, even when the two short ears have unrelated actual chord phases. -/
namespace DiskCovering.N23.Lower.Geometry.SixTwoLongPort
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length)

open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.N23.Lower.Geometry.SharedEarShadow DiskCovering.N23.Lower.Geometry.SharedEarPort
open scoped BigOperators
noncomputable section

theorem ordinary {A H W : Point} {a p : ℝ}
    (ha : a ∈ physicalDomain U) (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (hw : U*(radialT U a-1) ≤ length W)
    (hA : sqDist W A ≤ U^2) (hH : sqDist W H ≤ U^2) :
    original A H W p ≤ port a-(4/125 : ℝ)*(1-Real.sin (Real.pi*p)) := by
  have h₀ := phase_bound ha hp hw hA hH
  have h₁ := DiskCovering.N23.Lower.Geometry.SharedEarPhase.phasePort_le ha hp
  have h₂ := mul_le_mul_of_nonneg_right (DiskCovering.N23.Lower.Geometry.SharedEarPhase.loss_lower ha)
    (sub_nonneg.mpr (Real.sin_le_one (Real.pi*p)))
  nlinarith only [h₀,h₁,h₂]

theorem tip {A H W : Point} {a p : ℝ}
    (ha : a ∈ physicalDomain U) (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (hw : U*(radialT U a-1) ≤ length W)
    (hA : sqDist W A ≤ U^2) (hH : sqDist W H ≤ U^2) (hHrad : U < length H) :
    original A H W p ≤ port a-(44271/50000 : ℝ)*normal a/4+
      (44271/200000 : ℝ)*radialAngle H-(4/125 : ℝ)*(1-Real.sin (Real.pi*p)) := by
  have h₀ := mixed_tip (ω:=44271/50000) ha hp (by norm_num) hw hA hH hHrad
  have h₁ := mul_le_mul_of_nonneg_right (DiskCovering.N23.Lower.Geometry.SharedEarPhase.loss_lower ha)
    (sub_nonneg.mpr (Real.sin_le_one (Real.pi*p)))
  nlinarith only [h₀,h₁]

theorem endpoint {A H W : Point} {a p : ℝ}
    (ha : a ∈ physicalDomain U) (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (hw : U*(radialT U a-1) ≤ length W)
    (hA : sqDist W A ≤ U^2) (hH : sqDist W H ≤ U^2)
    (hArad : U < length A) (hAnear : length A ≤ 3*U) :
    original A H W p ≤ port a-(44271/50000 : ℝ)*normal a/4+
      (44271/200000 : ℝ)*radialAngle A-
      (27/1000 : ℝ)*(1-Real.sin (Real.pi*p))-1/250 := by
  have h₀ := mixed_endpoint (ω:=44271/50000) ha hp (by norm_num) hw hA hH hArad
  have hx := DiskCovering.N23.Lower.Geometry.SixTwoLongPrice.endpoint_angle_lower (U_pos.trans hArad) hAnear
  change (27/250 : ℝ) ≤ radialAngle A at hx
  have hl := DiskCovering.N23.Lower.Geometry.SharedEarPhase.loss_lower ha
  have hk : (27/1000 : ℝ) ≤
      (1-(44271/50000 : ℝ))*DiskCovering.N23.Lower.Geometry.SharedEarPhase.loss a+(44271/50000 : ℝ)*radialAngle A/4 := by
    linarith only [hx,hl]
  have hm := mul_le_mul_of_nonneg_right hk
    (sub_nonneg.mpr (Real.sin_le_one (Real.pi*p)))
  have hg := DiskCovering.N23.Lower.Geometry.SharedEarPhase.endpoint_gap ha
  nlinarith only [h₀,hm,hg]

theorem pair_phase {v₀ v₁ b₀ b₁ p k e₀ e₁ : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) (1/2)) (hk : 0 < k)
    (he : (16367/200000 : ℝ) ≤ Real.pi*k/2)
    (h₀ : v₀ ≤ b₀-(k/2)*(1-Real.sin (Real.pi*p))-e₀)
    (h₁ : v₁ ≤ b₁-(k/2)*(1-Real.sin (Real.pi*p))-e₁) :
    v₀+v₁-(16367/200000 : ℝ)*p ≤ b₀+b₁-(e₀+e₁)-16367/400000+
      (16367/200000 : ℝ)^2/((96/5)*k) := by
  let w := 1/2-p
  have hw : w ∈ Set.Icc (0 : ℝ) (1/2) := by
    dsimp only [w]
    constructor <;> linarith only [hp.1,hp.2]
  have hc : Real.cos (Real.pi*w)=Real.sin (Real.pi*p) := by
    rw [show Real.pi*w=Real.pi/2-Real.pi*p by dsimp only [w];ring,
      Real.cos_sub,Real.cos_pi_div_two,Real.sin_pi_div_two]
    ring
  have hq := DiskCovering.N23.Lower.Geometry.SharedEarPhase.sharp_quadratic_price
    (η:=16367/200000) hk he hw
  have hden : 5*(16367/200000 : ℝ)^2/(96*k) =
      (16367/200000 : ℝ)^2/((96/5)*k) := by
    field_simp [hk.ne']
  rw [hden] at hq
  rw [hc] at hq
  dsimp only [w] at hq
  nlinarith only [h₀,h₁,hq]

theorem two_ears_phase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι = 2) (p : ι → ℝ) (v b : ι → Fin 2 → ℝ)
    (endpoint : ι → Fin 2 → Bool)
    (hp : ∀ f,p f ∈ Set.Icc (0 : ℝ) (1/2))
    (hv : ∀ f j,v f j ≤ b f j-
      (if endpoint f j then (27/1000 : ℝ) else 4/125)*(1-Real.sin (Real.pi*p f))-
      (if endpoint f j then (1/250 : ℝ) else 0)) :
    (∑ f,(v f 0+v f 1-(16367/200000 : ℝ)*p f)) ≤
      (∑ f,(b f 0+b f 1))-(16367/200000 : ℝ)+
        2*(16367/200000 : ℝ)^2/((96/5)*(8/125)) := by
  classical
  by_cases hex : ∃ f j,endpoint f j = true
  · let e : ι → ℝ := fun f =>
      (if endpoint f 0 then (1/250 : ℝ) else 0)+(if endpoint f 1 then (1/250 : ℝ) else 0)
    have he0 (f : ι) : 0 ≤ e f := by dsimp only [e]; split_ifs <;> norm_num
    obtain ⟨f₀,j₀,h₀⟩ := hex
    have hef : (1/250 : ℝ) ≤ e f₀ := by
      rcases (show ∀ j : Fin 2, j=0 ∨ j=1 by decide +kernel) j₀ with rfl | rfl
      · dsimp only [e]
        rw [h₀]
        norm_num
        split_ifs <;> norm_num
      · dsimp only [e]
        rw [h₀]
        norm_num
        split_ifs <;> norm_num
    have hesum : (1/250 : ℝ) ≤ ∑ f,e f :=
      hef.trans (Finset.single_le_sum (fun f _ => he0 f) (Finset.mem_univ f₀))
    have hpair (f : ι) : v f 0+v f 1-(16367/200000 : ℝ)*p f ≤
        b f 0+b f 1-e f-16367/400000+
          (16367/200000 : ℝ)^2/((96/5)*(27/500)) := by
      have hg (j : Fin 2) : v f j ≤ b f j-
          ((27/500 : ℝ)/2)*(1-Real.sin (Real.pi*p f))-
          (if endpoint f j then (1/250 : ℝ) else 0) := by
        have hh := hv f j
        have hs := Real.sin_le_one (Real.pi*p f)
        split_ifs at hh ⊢ <;> linarith only [hh,hs]
      exact pair_phase (hp f) (by norm_num) DiskCovering.N23.Lower.Geometry.SixTwoLongPrice.phase_price_condition (hg 0) (hg 1)
    have hs := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset ι)) => hpair f)
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,hcard,nsmul_eq_mul,Nat.cast_ofNat] at hs
    have hx := DiskCovering.N23.Lower.Geometry.SixTwoLongPrice.phase_endpoint_extra
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib] at ⊢
    norm_num at hs hx ⊢
    linarith only [hs,hesum,hx]
  · have hall (f : ι) (j : Fin 2) : endpoint f j = false := by
      cases he : endpoint f j with
      | false => rfl
      | true => exact (hex ⟨f,j,he⟩).elim
    have hpair (f : ι) : v f 0+v f 1-(16367/200000 : ℝ)*p f ≤
        b f 0+b f 1-16367/400000+(16367/200000 : ℝ)^2/((96/5)*(8/125)) := by
      have hg (j : Fin 2) : v f j ≤ b f j-
          ((8/125 : ℝ)/2)*(1-Real.sin (Real.pi*p f))-(0:ℝ) := by
        have hh := hv f j
        rw [hall f j] at hh
        norm_num only [Bool.false_eq_true,ite_false] at hh
        convert hh using 1; norm_num
      have he : (16367/200000 : ℝ) ≤ Real.pi*(8/125)/2 := by
        linarith only [Real.pi_gt_d20]
      have hh := pair_phase (hp f) (by norm_num) he (hg 0) (hg 1)
      norm_num at hh ⊢
      exact hh
    have hs := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset ι)) => hpair f)
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,hcard,nsmul_eq_mul,Nat.cast_ofNat] at hs
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib] at ⊢
    norm_num at hs ⊢
    linarith only [hs]

end
end DiskCovering.N23.Lower.Geometry.SixTwoLongPort
