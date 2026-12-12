module

public import DiskCovering.N30.Lower.Candidate.Bernstein.RootAngles
meta import DiskCovering.N30.Lower.Candidate.Bernstein.RootAngles

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Bernstein
open Root (radius)
open Geometry.Basic (length vsub)

open DiskCovering.N30.Lower.Candidate.Stress Force.Stress
open scoped BigOperators
noncomputable section

def Capped (θ : Anchor → ℝ) : Prop := ∀ i, cyclicGap θ i ≤ (originalCap : ℝ)
def slacks (θ : Anchor → ℝ) (i : Anchor) := ((originalCap : ℝ)-cyclicGap θ i)/surplus

theorem surplus_pos : 0<surplus := by norm_num [surplus,originalCap]; linarith [Real.pi_lt_d20]

theorem cyclic_sum (θ : Anchor → ℝ) : ∑ i, cyclicGap θ i = 2*Real.pi := by
  have hh : ∑ i : Anchor, θ (i+1) = ∑ i, θ i := Equiv.sum_comp (Equiv.addRight (1:Anchor)) θ
  have hl (i : Anchor) : i.val=15 ↔ i=(15:Anchor) := by rw [Fin.ext_iff]; rfl
  simp only [cyclicGap,Finset.sum_add_distrib,Finset.sum_sub_distrib,hh,sub_self,zero_add,hl]
  simp

theorem slacks_nonneg {θ : Anchor → ℝ} (hθ : Capped θ) (i : Anchor) : 0≤slacks θ i :=
  div_nonneg (sub_nonneg.mpr (hθ i)) surplus_pos.le

theorem slacks_sum (θ : Anchor → ℝ) : ∑ i, slacks θ i=1 := by
  simp only [slacks,← Finset.sum_div,Finset.sum_sub_distrib,cyclic_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change surplus/surplus=1
  exact div_self surplus_pos.ne'

def earlier (x : Anchor → ℝ) (j : Anchor) := ∑ i : Anchor, if i<j then x i else 0

theorem earlier_succ (x : Anchor → ℝ) (k : Fin 15) :
    earlier x k.succ=earlier x k.castSucc+x k.castSucc := by
  have hh (i : Anchor) : (if i<k.succ then x i else 0) =
      (if i<k.castSucc then x i else 0)+(if i=k.castSucc then x i else 0) := by
    by_cases h1 : i.val<k.val
    · have h2 : i<k.castSucc := h1
      have h3 : i<k.succ := by change i.val<k.val+1; omega
      simp [h2,h3,ne_of_lt h2]
    · by_cases h2 : i=k.castSucc
      · subst i
        simp [show k.castSucc<k.succ by change k.val<k.val+1; omega]
      · have h3 : ¬i<k.succ := by
          have hh : i.val≠k.val := fun hc => h2 (Fin.ext hc)
          change ¬i.val<k.val+1
          omega
        simp [h2,h3,show ¬i<k.castSucc from h1]
  simp only [earlier,hh,Finset.sum_add_distrib]
  simp

theorem theta_reconstruction (θ : Anchor → ℝ) : thetaAt (θ 0) (slacks θ) = θ := by
  funext j
  induction j using Fin.induction with
  | zero => simp [thetaAt]
  | succ k ih =>
    have hn : k.castSucc+1=k.succ := by
      have h : ∀ k : Fin 15, k.castSucc+1=k.succ := by native_decide
      exact h k
    have ht : k.castSucc.val≠15 := by change k.val≠15; omega
    change θ 0+k.castSucc.val*(originalCap : ℝ)-surplus*earlier (slacks θ) k.castSucc=θ k.castSucc at ih
    change θ 0+k.succ.val*(originalCap : ℝ)-surplus*earlier (slacks θ) k.succ=θ k.succ
    rw [earlier_succ,mul_add,slacks,mul_div_cancel₀ _ surplus_pos.ne',cyclicGap,ite_eq_right ht,add_zero,hn]
    simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one] at ih ⊢
    linarith only [ih]

theorem capped_line {θ φ : Anchor → ℝ} (ha : Capped θ) (hb : Capped φ) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : Capped (Energy.Analytic.CosinePolynomial.line θ (φ-θ) t) := by
  intro i
  have h : cyclicGap (Energy.Analytic.CosinePolynomial.line θ (φ-θ) t) i =
      (1-t)*cyclicGap θ i+t*cyclicGap φ i := by
    simp only [cyclicGap,Energy.Analytic.CosinePolynomial.line,Pi.sub_apply]
    ring
  rw [h]
  calc
    _ ≤ (1-t)*(originalCap : ℝ)+t*(originalCap : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left (ha i) (sub_nonneg.mpr ht.2)) (mul_le_mul_of_nonneg_left (hb i) ht.1)
    _ = _ := by ring

theorem capped_curvature {θ : Anchor → ℝ} (hθ : Capped θ) (h : Anchor → ℝ) (hh : h 0=0) :
    (1/6000 : ℝ)*tailNorm h ≤ Energy.Analytic.CosinePolynomial.second Energy.Harmonic.HarmonicFourier.rawFrequencyReal exactCoeffs θ h := by
  simpa only [theta_reconstruction] using true_curvature (θ 0) (slacks θ) h (slacks_nonneg hθ) (slacks_sum θ) hh

theorem capped_length {θ : Anchor → ℝ} (hθ : Capped θ) (e : Rod) :
    (length (vsub (responseAt θ (rod e).1) (responseAt θ (rod e).2)))^2 ≤ 5/2*radius^2 := by
  simpa only [theta_reconstruction] using true_rod_bound e (θ 0) (slacks θ) (slacks_nonneg hθ) (slacks_sum θ)

end
end DiskCovering.N30.Lower.Candidate.Bernstein
