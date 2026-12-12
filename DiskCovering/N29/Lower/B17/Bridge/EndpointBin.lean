module

public import DiskCovering.N29.Lower.B17.Bridge.Endpoint
public import DiskCovering.N29.Lower.B17.Bridge.EndpointTerms

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.AnnularPrice DiskCovering.N29.Lower.Classification.AnnularPrice.Band

noncomputable section

theorem bin_upper (b : Band) {k dl fee : ℚ} (ck : check k dl fee b=true) {d : ℝ} (d0 : 0≤d) (cap : d≤4)
    (hit : (4*(loSq b):ℚ)≤d^2 ∧ d^2≤(4*(hiSq b):ℚ)) : endpoint k d≤(fee:ℝ) := by
  obtain ⟨valid,conditions⟩ := Bool.and_eq_true_iff.mp ck
  obtain ⟨kn,dln,lower,target⟩ := of_decide_eq_true conditions
  let x := Real.arcsin (d/4)
  have span : (loSq b:ℝ)≤(d/2)^2 ∧ (d/2)^2≤(hiSq b:ℝ) := by
    obtain ⟨lo,hi⟩ := hit;push_cast at lo hi
    constructor <;> nlinarith only [lo,hi]
  have enclosed := band_enclosure valid (d:=d/2) (by linarith only [d0]) (by linarith only [cap]) span
  rw [show d/2/2=d/4 by ring] at enclosed
  obtain ⟨du,cl,cu',xl,xu⟩ := enclosed
  change (Cℓ b:ℝ) ≤ Real.cos x at cl
  change Real.cos x ≤ (Cᵤ b:ℝ) at cu'
  change (Aℓ b:ℝ) ≤ x at xl
  change x ≤ (Aᵤ b:ℝ) at xu
  have sx : Real.sin x=d/4 := Real.sin_arcsin (by linarith only [d0]) (by linarith only [cap])
  have cx : 0≤Real.cos x := Real.cos_arcsin_nonneg _
  have x0 : 0≤x := Real.arcsin_nonneg.mpr (by linarith only [d0])
  have kp : 0≤(k:ℝ) := by exact_mod_cast kn
  have dl0 : 0≤(dl:ℝ) := by exact_mod_cast dln
  have low : (dl:ℝ)≤d := by
    apply (sq_le_sq₀ dl0 d0).mp
    have h : (dl:ℝ)^2≤4*(loSq b:ℝ) := by exact_mod_cast lower
    nlinarith only [h,span.1]
  have hpi : Real.pi≤(3927/1250:ℝ) := by linarith only [Real.pi_lt_d6]
  let hi := (3927/1250:ℝ)
  change Real.pi ≤ hi at hpi
  let neg := if 2<dl then (k:ℝ)*(2*hi-2*(Aℓ b:ℝ))-((dl:ℝ)-2)*(dl:ℝ)*(Cℓ b:ℝ)/2 else (k:ℝ)*(2*hi)
  have cast : (ceiling k b dl:ℝ)=max (2*(cu b:ℝ)*(Cᵤ b:ℝ)+(k:ℝ)*(2*(Aᵤ b:ℝ))) (max ((k:ℝ)*hi) neg) := by
    by_cases h : 2<dl <;> simp [ceiling,hi,neg,h]
  have pc := mul_le_mul (show d≤2*(cu b:ℝ) by linarith only [du]) cu' cx (by linarith only [d0,du])
  have front := add_le_add pc (mul_le_mul_of_nonneg_left (show 2*x≤2*(Aᵤ b:ℝ) by linarith only [xu]) kp)
  have mid : (k:ℝ)*Real.pi≤k*hi := mul_le_mul_of_nonneg_left hpi kp
  have back : (if 2<d then (k:ℝ)*(2*Real.pi-2*x)-(d-2)*Real.sin (2*x) else (k:ℝ)*(2*Real.pi))≤neg := by
    have si : Real.sin (2*x)=d*Real.cos x/2 := by rw [Real.sin_two_mul,sx];ring
    have signed : 0≤Real.sin (2*x) := by rw [si];positivity
    by_cases h : 2<dl
    · have lt : (2:ℝ)<dl := by exact_mod_cast h
      rw [ite_eq_left (lt.trans_le low)]
      dsimp only [neg];rw [ite_eq_left h]
      have hr := of_decide_eq_true valid
      have cl0 : 0≤(Cℓ b:ℝ) := by exact_mod_cast hr.2.2.1
      have core := mul_le_mul low cl cl0 d0
      have sub := mul_le_mul (sub_le_sub_right low 2) core (mul_nonneg dl0 cl0) (by linarith only [lt,low])
      have fee := mul_le_mul_of_nonneg_left (show 2*Real.pi-2*x≤2*hi-2*(Aℓ b:ℝ) by linarith only [hpi,xl]) kp
      rw [si]
      apply sub_le_sub fee
      calc
        ((dl:ℝ)-2)*(dl:ℝ)*(Cℓ b:ℝ)/2 = ((dl:ℝ)-2)*((dl:ℝ)*(Cℓ b:ℝ))/2 := by ring
        _ ≤ ((d-2)*(d*Real.cos x))/2 := div_le_div_of_nonneg_right sub (by norm_num)
        _ = (d-2)*(d*Real.cos x/2) := by ring
    · dsimp only [neg];rw [ite_eq_right h]
      by_cases large : 2<d
      · rw [ite_eq_left large]
        have le := mul_le_mul_of_nonneg_left (show 2*Real.pi-2*x≤2*hi by linarith only [hpi,x0]) kp
        linarith only [le,mul_nonneg (sub_nonneg.mpr large.le) signed]
      · rw [ite_eq_right large];exact mul_le_mul_of_nonneg_left (by linarith only [hpi]) kp
  apply le_trans _ (show (ceiling k b dl:ℝ)≤(fee:ℝ) by exact_mod_cast target)
  rw [cast];exact max_le_max front (max_le_max mid back)

theorem bin_sound {P A Z B : Point} (m : Metric P A Z B) (b : Band) {k dl fee : ℚ} (ck : check k dl fee b=true)
    (hit : (4*(loSq b):ℚ)≤sqDist A B ∧ sqDist A B≤(4*(hiSq b):ℚ)) :
    orient P A B/2+(k:ℝ)*omega P A Z B≤(fee:ℝ) := by
  have kp : 0≤(k:ℝ) := by exact_mod_cast (of_decide_eq_true (Bool.and_eq_true_iff.mp ck).2).1
  have sum : length (vsub A B)≤length (vsub A P)+length (vsub B P) := by simpa only [length_vsub_swap P B] using length_vsub_triangle A P B
  exact (endpoint_sound m kp).trans (bin_upper b ck (length_nonneg _) (by linarith only [sum,m.leftRod,m.rightRod])
      (by rw [length_sq]; exact hit))

end
end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price
