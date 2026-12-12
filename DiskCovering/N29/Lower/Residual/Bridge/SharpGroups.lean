module

public import DiskCovering.N29.Lower.Residual.Bridge.SharpPrice
meta import DiskCovering.N29.Lower.Residual.Bridge.SharpPrice

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Classification.BridgeSharp
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.SharpShell DiskCovering.N29.Lower.Classification.TenInnerRadial Exact.Interval
open DiskCovering.N29.Lower.Classification.EightPrice (radialAt footprintAt owner_domain_at target_sum_at)
open scoped BigOperators Classical

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem singleton_checked : DiskCovering.N29.Lower.Residual.Bridge.Classification.BridgeFour.six.run single vDomain dDomain 47=true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem band8_checked : run (dual 8) (band 8) dDomain 47=true := by native_decide

noncomputable section

theorem bandCover {v : ℝ} (h : Contains vDomain v) : ∃ j : Fin 64,Contains (band j) v := by
  have low : (scale:ℝ)-1≤v := by simpa [vDomain] using h.1
  have high : v≤(scale:ℝ) := h.2
  have search (k : Nat) (bound : k<64) (up : v≤(scale:ℝ)-1+((k:ℝ)+1)/64) :
      ∃ j : Fin 64,Contains (band j) v := by
    induction k with
    | zero => exact ⟨0,by simpa [band,Contains] using And.intro low up⟩
    | succ k ih =>
      by_cases left : v≤(scale:ℝ)-1+((k:ℝ)+1)/64
      · exact ih (by omega) left
      · refine ⟨⟨k+1,bound⟩,?_⟩
        simp only [band,Contains,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,
          Rat.cast_ofNat,Nat.cast_add,Nat.cast_one]
        push_cast at up
        exact ⟨le_of_lt (lt_of_not_ge left),up⟩
  exact search 63 (by decide) (by norm_num; linarith only [high])

def CoverPrice (v : ℝ) : Prop := ∃ j : Fin 64,Contains (band j) v ∧ run (dual j) (band j) dDomain 47=true

theorem singleton {x W v δ : ℝ} (hv : Contains vDomain v) (ha : Contains dDomain δ) (F : Face x W v δ) :
    (p:ℝ)*beta scale v+(g:ℝ)*δ/2-x^2*Real.sin δ/2≤(p:ℝ)*footCap+singleFee := by
  have b := DiskCovering.N29.Lower.Residual.Bridge.Classification.BridgeFour.six.run_sound DiskCovering.N29.Lower.Residual.Bridge.Classification.BridgeFour.six_sound (P:=single) (by norm_num [single,g,p]) (by norm_num [single,p])
    47 singleton_checked hv ha F
  unfold Charge at b
  norm_num [single,p,g,singleFee] at b ⊢
  linarith only [b]

/-- One multiplier is chosen for the actual common owner and both of its
faces; its cone is paid once for their combined positive half turns. -/
theorem doubled {I : Type*} [Fintype I] (J : Finset I) (size : J.card=2) (v : ℝ)
    (x W δ : I→ℝ) (paid : CoverPrice v) (ha : ∀ i∈J,Contains dDomain (δ i))
    (faces : ∀ i∈J,Face (x i) (W i) v (δ i)) (cap : (∑ i∈J,δ i/2)≤cone v) :
    (p:ℝ)*beta scale v+∑ i∈J,((g:ℝ)*δ i/2-(x i)^2*Real.sin (δ i)/2)≤(p:ℝ)*footCap+jointFee := by
  obtain ⟨j,hv,check⟩ := paid
  have each (i) (hi : i∈J) := run_sound (dualBounds j).1 (dualBounds j).2 47 check hv (ha i hi) (faces i hi)
  have bound := Finset.sum_le_sum (s:=J) (fun i hi => each i hi)
  have sign : (0:ℝ)≤dual j := by exact_mod_cast (dualBounds j).1
  have conePaid := mul_le_mul_of_nonneg_left cap sign
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    Finset.sum_const,size,nsmul_eq_mul,Nat.cast_ofNat] at bound
  simp only [←Finset.sum_div] at conePaid
  simp only [Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum]
  linarith only [bound,conePaid]

end
end DiskCovering.N29.Lower.Residual.Bridge.Classification.BridgeSharp
