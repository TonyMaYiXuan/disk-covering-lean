module

public import DiskCovering.N18.Lower.Classification.CapacityMonotone

@[expose] public section

/-! Repeated-guard capacity in the radial variable.

The universal inequality G-F<1/15 is certified by a complete finite closed
chain on [2,10] and an analytic monotone tail. This avoids importing a
concavity assertion, a numerical optimizer, or an unproved derivative sign.
The real functions remain exactly the original F and G.
-/

namespace DiskCovering.N18.Lower.Classification.GuardCapacity

open DiskCovering.N18.Lower.Classification.Capacity Exact.Interval

noncomputable def radialF (T : ℝ) : ℝ := Real.arcsin ((T-1)⁻¹)/Real.pi
noncomputable def radialG (T : ℝ) : ℝ := Real.arcsin (2/T)/Real.pi
noncomputable def valueG (a : ℝ) : ℝ := radialG (scaledRadius a)

theorem radialF_nonneg {T : ℝ} (hT : 2<T) : 0≤radialF T := by
  have hi : 0≤(T-1)⁻¹ := inv_nonneg.mpr (by linarith)
  have ha := Real.arcsin_le_arcsin hi
  rw [Real.arcsin_zero] at ha
  exact div_nonneg ha Real.pi_pos.le

theorem radialG_nonneg {T : ℝ} (hT : 0<T) : 0≤radialG T := by
  have ha := Real.arcsin_le_arcsin (show (0 : ℝ)≤2/T by positivity)
  rw [Real.arcsin_zero] at ha
  exact div_nonneg ha Real.pi_pos.le

theorem radialG_le_half (T : ℝ) : radialG T≤1/2 := by
  unfold radialG
  apply (div_le_iff₀ Real.pi_pos).2
  nlinarith [Real.arcsin_le_pi_div_two (2/T)]

theorem radialF_antitone {S T : ℝ} (hS : 2<S) (hT : 2<T) (hST : S≤T) :
    radialF T≤radialF S := by
  have hi : (T-1)⁻¹≤(S-1)⁻¹ :=
    (inv_le_inv₀ (by linarith) (by linarith)).2 (by linarith)
  exact div_le_div_of_nonneg_right (Real.arcsin_le_arcsin hi) Real.pi_pos.le

theorem radialG_antitone {S T : ℝ} (hS : 0<S) (_hT : 0<T) (hST : S≤T) :
    radialG T≤radialG S := by
  have hi : (2 : ℝ)/T≤2/S := div_le_div_of_nonneg_left (by norm_num) hS hST
  exact div_le_div_of_nonneg_right (Real.arcsin_le_arcsin hi) Real.pi_pos.le

theorem radialF_le_G {T : ℝ} (hT : 2<T) : radialF T≤radialG T := by
  have hT0 : 0<T := by linarith
  have hT1 : 0<T-1 := by linarith
  have hi : (T-1)⁻¹≤2/T := by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ hT1 hT0).2
    nlinarith
  exact div_le_div_of_nonneg_right (Real.arcsin_le_arcsin hi) Real.pi_pos.le

theorem valueG_antitone : AntitoneOn valueG (domain .F) := by
  intro a ha b hb hab
  exact radialG_antitone (by linarith [ha.2.2.2.1])
    (by linarith [hb.2.2.2.1]) (scaledRadius_monotone ha hb hab)

@[simp] theorem radialF_scaled (a : ℝ) : radialF (scaledRadius a)=value .F a := rfl

structure GapInterval where
  left : ℚ
  right : ℚ
  fRange : Bounds
  gRange : Bounds
  deriving Repr

def GapInterval.Valid (s : GapInterval) : Prop :=
  2≤s.left ∧ s.left<s.right ∧
  CheckAsinPi (pointBounds ((s.right-1)⁻¹)) s.fRange ∧
  ((s.left=2 ∧ s.gRange.hi=1/2) ∨
    (2<s.left ∧ CheckAsinPi (pointBounds (2/s.left)) s.gRange)) ∧
  s.gRange.hi-s.fRange.lo<1/15

instance (s : GapInterval) : Decidable s.Valid := by
  unfold GapInterval.Valid
  infer_instance

def GapInterval.check (s : GapInterval) : Bool := decide s.Valid

theorem GapInterval.sound (s : GapInterval) (hc : s.check=true)
    (T : ℝ) (hT : 2<T) (hl : (s.left : ℝ)≤T) (hr : T≤(s.right : ℝ)) :
    radialG T-radialF T<1/15 := by
  have hv : s.Valid := of_decide_eq_true hc
  obtain ⟨hl2,hlr,hf,hg,hgap⟩ := hv
  have hl2R : (2 : ℝ)≤(s.left : ℝ) := by exact_mod_cast hl2
  have hlrR : (s.left : ℝ)<(s.right : ℝ) := by exact_mod_cast hlr
  have hr2 : (2 : ℝ)<(s.right : ℝ) := lt_of_le_of_lt hl2R hlrR
  have hfpoint : Contains (pointBounds ((s.right-1)⁻¹))
      (((s.right : ℝ)-1)⁻¹) := by
    simpa only [Rat.cast_inv,Rat.cast_sub,Rat.cast_one] using
      pointBounds_contains ((s.right-1)⁻¹)
  have hfr := asinPi_sound hf hfpoint
  change Contains s.fRange (radialF (s.right : ℝ)) at hfr
  have hFlo : (s.fRange.lo : ℝ)≤radialF T :=
    hfr.1.trans (radialF_antitone hT hr2 hr)
  have hGhi : radialG T≤(s.gRange.hi : ℝ) := by
    rcases hg with ⟨hleft,hupper⟩ | ⟨hleft,hcert⟩
    · have hh : (s.gRange.hi : ℝ)=1/2 := by
        simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
          congrArg (fun x : ℚ => (x : ℝ)) hupper
      rw [hh]
      exact radialG_le_half T
    · have hleftR : (2 : ℝ)<(s.left : ℝ) := by exact_mod_cast hleft
      have hgpoint : Contains (pointBounds (2/s.left)) (2/(s.left : ℝ)) := by
        simpa only [Rat.cast_div,Rat.cast_ofNat] using pointBounds_contains (2/s.left)
      have hgr := asinPi_sound hcert hgpoint
      change Contains s.gRange (radialG (s.left : ℝ)) at hgr
      exact (radialG_antitone (by linarith) (by linarith) hl).trans hgr.2
  have hgapR : (s.gRange.hi : ℝ)-(s.fRange.lo : ℝ)<1/15 := by
    have h : ((s.gRange.hi-s.fRange.lo : ℚ) : ℝ) < ((1/15 : ℚ) : ℝ) :=
      Rat.cast_lt.mpr hgap
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
  linarith

/-- The endpoints are chained literally. Each closed interval has its own
checked extrema bounds, and both adjacent intervals retain their seam. -/
def gapChainCheck (left right : ℚ) : List GapInterval → Bool
  | [] => false
  | s :: tail =>
      decide (s.left=left ∧ s.right≤right) && s.check &&
      match tail with
      | [] => decide (s.right=right)
      | _ :: _ => gapChainCheck s.right right tail

theorem gapChain_sound (steps : List GapInterval) {left right : ℚ}
    (hc : gapChainCheck left right steps=true) :
    ∀ (T : ℝ), 2<T → (left : ℝ)≤T → T≤(right : ℝ) →
      radialG T-radialF T<1/15 := by
  induction steps generalizing left with
  | nil => simp [gapChainCheck] at hc
  | cons s tail ih =>
      simp only [gapChainCheck,Bool.and_eq_true] at hc
      obtain ⟨⟨hhead,hs⟩,htail⟩ := hc
      have hhead' : s.left=left ∧ s.right≤right := of_decide_eq_true hhead
      intro T hT hl hr
      by_cases hright : T≤(s.right : ℝ)
      · apply s.sound hs T hT
        · simpa only [hhead'.1] using hl
        · exact hright
      · cases tail with
        | nil =>
            have heq : s.right=right := of_decide_eq_true htail
            exact False.elim (hright (by simpa only [heq] using hr))
        | cons t rest =>
            exact ih (left := s.right) htail T hT (le_of_lt (lt_of_not_ge hright)) hr

def tailCheck (b : Bounds) : Bool :=
  decide (CheckAsinPi (pointBounds (1/5)) b ∧ b.hi<1/15)

theorem tail_sound (b : Bounds) (hc : tailCheck b=true) (T : ℝ) (hT : 10≤T) :
    radialG T-radialF T<1/15 := by
  have hv : CheckAsinPi (pointBounds (1/5)) b ∧ b.hi<1/15 :=
    of_decide_eq_true hc
  have hp : Contains (pointBounds (1/5)) (1/5 : ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      pointBounds_contains (1/5)
  have hg := asinPi_sound hv.1 hp
  have heq : radialG 10=Real.arcsin (1/5 : ℝ)/Real.pi := by
    unfold radialG
    norm_num
  have hlo := radialG_antitone (by norm_num : (0 : ℝ)<10) (by linarith) hT
  have hbound : (b.hi : ℝ)<1/15 := by
    have h : (b.hi : ℝ) < ((1/15 : ℚ) : ℝ) := Rat.cast_lt.mpr hv.2
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
  have hn := radialF_nonneg (show 2<T by linarith)
  rw [heq] at hlo
  linarith [hg.2]

end DiskCovering.N18.Lower.Classification.GuardCapacity
