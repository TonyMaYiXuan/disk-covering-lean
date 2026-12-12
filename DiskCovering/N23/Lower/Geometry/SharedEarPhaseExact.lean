module

public import DiskCovering.N23.Lower.Geometry.SharedEarPhaseLower
public import DiskCovering.Energy.Analytic.ConcaveSupportCertificate

@[expose] public section

/-! Exact maximization of the common short-ear phase loss. The same
physical root chord supplies the phase on both ports; their two loss
coefficients are added before taking the one-variable maximum. -/

namespace DiskCovering.N23.Lower.Geometry.SharedEarPhase
open Root (U)

open Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.SharedEarShadow
noncomputable section

def phaseMaximum (η k : ℝ) : ℝ :=
  η/Real.pi*Real.arcsin (η/(Real.pi*k))-
    k*(1-Real.sqrt (1-(η/(Real.pi*k))^2))

def exactPort (η k a : ℝ) : ℝ :=
  port a-η/4+phaseMaximum η k/2

theorem exact_phase_maximum {η k w : ℝ}
    (hk : 0 < k) (hη : 0 ≤ η) (hηk : η ≤ Real.pi*k)
    (hw : w ∈ Set.Icc (0 : ℝ) (1/2)) :
    η*w-k*(1-Real.cos (Real.pi*w)) ≤ phaseMaximum η k := by
  let f : ℝ → ℝ := fun x => η*x-k*(1-Real.cos (Real.pi*x))
  let x := η/(Real.pi*k)
  let w₀ := Real.arcsin x/Real.pi
  have hx : x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hη (mul_pos Real.pi_pos hk).le,
      (div_le_one (mul_pos Real.pi_pos hk)).mpr hηk⟩
  have hw₀ : w₀ ∈ Set.Icc (0 : ℝ) (1/2) := by
    refine ⟨div_nonneg ?_ Real.pi_pos.le,?_⟩
    · simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hx.1
    · exact (div_le_iff₀ Real.pi_pos).mpr (by
        have h := Real.arcsin_le_pi_div_two x
        linarith only [h])
  have hfirst (u : ℝ) : HasDerivAt f (η-k*Real.pi*Real.sin (Real.pi*u)) u := by
    have h := ((hasDerivAt_id u).const_mul η).sub
      (((Real.hasDerivAt_cos (Real.pi*u)).comp u
        ((hasDerivAt_id u).const_mul Real.pi)).const_sub 1 |>.const_mul k)
    convert h using 1 <;> first | rfl | ring
  have hsecond (u : ℝ) : HasDerivAt
      (fun v => η-k*Real.pi*Real.sin (Real.pi*v))
      (-k*Real.pi^2*Real.cos (Real.pi*u)) u := by
    have h := (((Real.hasDerivAt_sin (Real.pi*u)).comp u
      ((hasDerivAt_id u).const_mul Real.pi)).const_mul (k*Real.pi)).const_sub η
    convert h using 1 <;> first | rfl | ring
  have hc : ConcaveOn ℝ (Set.Icc (0 : ℝ) (1/2)) f := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      (fun u _ => (hfirst u).continuousAt.continuousWithinAt)
      (fun u _ => (hfirst u).hasDerivWithinAt)
      (fun u _ => (hsecond u).hasDerivWithinAt)
    intro u hu
    have hi : u ∈ Set.Icc (0 : ℝ) (1/2) := interior_subset hu
    have hcos : 0 ≤ Real.cos (Real.pi*u) := Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith only [hi.1,Real.pi_pos],
        by nlinarith only [hi.2,Real.pi_pos]⟩
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (sq_nonneg Real.pi)) hcos
  have harg : Real.pi*w₀=Real.arcsin x := by
    dsimp only [w₀]
    field_simp [Real.pi_ne_zero]
  have hsine : η-k*Real.pi*Real.sin (Real.pi*w₀)=0 := by
    rw [harg,Real.sin_arcsin (by linarith only [hx.1]) hx.2]
    dsimp only [x]
    field_simp [Real.pi_ne_zero,hk.ne']
    ring
  have h := Energy.Analytic.ConcaveSupportCertificate.le_tangent hc hw₀ hw (hfirst w₀)
  rw [hsine,zero_mul,add_zero] at h
  have he : f w₀=phaseMaximum η k := by
    dsimp only [f]
    rw [harg,Real.cos_arcsin]
    dsimp only [phaseMaximum,w₀,x]
    ring
  exact h.trans_eq he

theorem exact_phase_price {a b p v η k : ℝ}
    (ha : a ∈ physicalDomain U) (hb : b ∈ physicalDomain U)
    (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (hv : v ≤ phasePort a p+phasePort b p)
    (hk : 0 < k) (hη : 0 ≤ η) (hηk : η ≤ Real.pi*k)
    (hkl : k ≤ loss a+loss b) :
    v-η*p ≤ exactPort η k a+exactPort η k b := by
  let w := 1/2-p
  have hw : w ∈ Set.Icc (0 : ℝ) (1/2) := by
    dsimp only [w]
    constructor <;> linarith only [hp.1,hp.2]
  have hcos : Real.cos (Real.pi*w)=Real.sin (Real.pi*p) := by
    rw [show Real.pi*w=Real.pi/2-Real.pi*p by dsimp only [w];ring,
      Real.cos_sub,Real.cos_pi_div_two,Real.sin_pi_div_two]
    ring
  have hprice := exact_phase_maximum hk hη hηk hw
  rw [hcos] at hprice
  have hloss := add_le_add (phasePort_le ha hp) (phasePort_le hb hp)
  have hpay := mul_le_mul_of_nonneg_left hkl
    (sub_nonneg.mpr (Real.sin_le_one (Real.pi*p)))
  dsimp only [w] at hprice
  dsimp only [exactPort]
  nlinarith only [hv,hloss,hpay,hprice]

theorem uniform_exact_phase_price {a b p v η : ℝ}
    (ha : a ∈ physicalDomain U) (hb : b ∈ physicalDomain U)
    (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (hv : v ≤ phasePort a p+phasePort b p)
    (hη : 0 ≤ η) (hηk : η ≤ Real.pi*(8/125)) :
    v-η*p ≤ exactPort η (8/125) a+exactPort η (8/125) b := by
  apply exact_phase_price ha hb hp hv (by norm_num) hη hηk
  have ha' := loss_lower ha
  have hb' := loss_lower hb
  linarith only [ha',hb']

end
end DiskCovering.N23.Lower.Geometry.SharedEarPhase
