module

public import DiskCovering.N29.Lower.B18.PortOriginal
public import DiskCovering.Energy.Analytic.TrigonometricQuadratic
public import DiskCovering.Exact.Interval.ScalarTrigInterval
meta import DiskCovering.N29.Lower.B18.PortOriginal
meta import DiskCovering.Energy.Analytic.TrigonometricQuadratic
meta import DiskCovering.Exact.Interval.ScalarTrigInterval

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord
open scoped BigOperators

def gapCap : ℚ := 8192/10000
def surplusApprox : ℚ := 1089615/1000000
def eps : ℚ := 1/100000
def hcell : ℚ := 1/32
def midpoint (k : Fin 16) : ℚ := (2*(k.val:ℚ)+1)/32
def steps (p : Fin 36) := (portData.get p).2.val-(portData.get p).1.val
def ceilingAngle (p : Fin 36) : ℚ := (steps p:ℚ)*gapCap
def amp (p : Fin 36) : ℚ := 2*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q^2*conductance.get p
def mask (p : Fin 36) := Finset.univ.filter fun i : Fin 9 => (portData.get p).1 ≤ i ∧ i < (portData.get p).2
def lowerCell (p : Fin 36) (k : Fin 16) : ℚ :=
  let m := midpoint k
  let c := ceilingAngle p-surplusApprox*m
  let a := amp p
  let b := affineSlope.get p
  let sn := Exact.Interval.RationalTrig.sinRadianBounds c
  let d := max |a*surplusApprox*sn.1+b| |a*surplusApprox*sn.2+b|
  a*(1-(Exact.Interval.RationalTrig.cosRadianBounds c).2-(surplusApprox*hcell)^2/2-eps)-b*m-d*hcell

theorem affine_tests :
    (∀ p k,|ceilingAngle p-surplusApprox*midpoint k|≤7 ∧ affineBase.get p ≤ lowerCell p k) ∧
    (∀ i : Fin 9,1458/1000 < ∑ p, (affineBase.get p + (if i∈mask p then affineSlope.get p else 0))) ∧
    (∀ p,0≤amp p ∧ (portData.get p).1 < (portData.get p).2) := by native_decide

noncomputable section
def surplus : ℝ := 9*(gapCap:ℝ)-2*Real.pi

theorem approx : |surplus-(surplusApprox:ℝ)|≤(eps:ℝ) := by
  unfold surplus surplusApprox gapCap eps
  push_cast
  apply abs_le.mpr
  constructor <;> linarith only [Real.pi_gt_d6,Real.pi_lt_d6]

private theorem in_cell {s : ℝ} (h : 0≤s ∧ s≤1) :
    ∃ k : Fin 16,|s-(midpoint k:ℝ)|≤(hcell:ℝ) := by
  let c : ℕ := min 15 ⌊16*s⌋₊
  let k : Fin 16 := ⟨c,by dsimp [c]; omega⟩
  have hl := Nat.floor_le (show 0≤16*s by linarith [h.1])
  have hu := Nat.lt_floor_add_one (16*s)
  by_cases hd : ⌊16*s⌋₊≤15
  · have eqn : k.val=⌊16*s⌋₊ := min_eq_right hd
    refine ⟨k,abs_le.mpr ?_⟩
    simp only [midpoint,hcell,eqn,Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat]
    constructor <;> linarith
  · have eqn : k.val=15 := min_eq_left (by omega)
    have hh : 16≤⌊16*s⌋₊ := by omega
    have hs : (16:ℝ)≤(⌊16*s⌋₊:ℝ) := by exact_mod_cast hh
    have e : s=1 := by linarith [h.2]
    exact ⟨k,by norm_num [midpoint,hcell,eqn,e]⟩

/-- A scalar lower bound for one genuine port chord, over every convex
simplex coordinate mass s in [0,1]. -/
theorem affine_chord (p : Fin 36) {s : ℝ} (hs : 0≤s ∧ s≤1) :
    (affineBase.get p:ℝ)+(affineSlope.get p:ℝ)*s ≤
      (amp p:ℝ)*(1-Real.cos ((ceilingAngle p:ℝ)-surplus*s)) := by
  obtain ⟨k,hk⟩ := in_cell hs
  let a := amp p
  let b := affineSlope.get p
  let m := midpoint k
  let c := ceilingAngle p-surplusApprox*m
  let u := surplusApprox
  let z : ℝ := s-(m:ℝ)
  have a0 : 0≤(a:ℝ) := by exact_mod_cast (affine_tests.2.2 p).1
  have u0 : 0≤(u:ℝ) := by norm_num [u,surplusApprox]
  have h0 : 0≤(hcell:ℝ) := by norm_num [hcell]
  have checks := affine_tests.1 p k
  have cs := (Exact.Interval.RationalTrig.cosRadian_enclosed c checks.1).2
  have sn := Exact.Interval.RationalTrig.sinRadian_enclosed c checks.1
  let l := a*u*(Exact.Interval.RationalTrig.sinRadianBounds c).1+b
  let t := a*u*(Exact.Interval.RationalTrig.sinRadianBounds c).2+b
  let d := max |l| |t|
  let slope : ℝ := (a:ℝ)*(u:ℝ)*Real.sin (c:ℝ)+(b:ℝ)
  have hl : (l:ℝ)≤slope := by
    dsimp [slope,l]; push_cast; exact add_le_add_left (mul_le_mul_of_nonneg_left sn.1 (mul_nonneg a0 u0)) _
  have ht : slope≤(t:ℝ) := by
    dsimp [slope,t]; push_cast; exact add_le_add_left (mul_le_mul_of_nonneg_left sn.2 (mul_nonneg a0 u0)) _
  have hd : |slope|≤(d:ℝ) := by
    have h₁ : |(l:ℝ)|≤(d:ℝ) := by exact_mod_cast (le_max_left |l| |t|)
    have h₂ : |(t:ℝ)|≤(d:ℝ) := by exact_mod_cast (le_max_right |l| |t|)
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h₁).1],by linarith [(abs_le.mp h₂).2]⟩
  have dz : slope*z≤(d:ℝ)*hcell := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul hd hk (abs_nonneg _) ((abs_nonneg _).trans hd))
  have pert : |((ceilingAngle p:ℝ)-surplus*s)-((c:ℝ)-(u:ℝ)*z)|≤(eps:ℝ) := by
    have id : ((ceilingAngle p:ℝ)-surplus*s)-((c:ℝ)-(u:ℝ)*z) = -((surplus-(u:ℝ))*s) := by
      dsimp [c,u,z]; push_cast; ring
    rw [id,abs_neg,abs_mul,abs_of_nonneg hs.1]
    simpa only [mul_one] using mul_le_mul approx hs.2 hs.1 (by norm_num [eps]:0≤(eps:ℝ))
  have lip := (Real.abs_cos_sub_cos_le ((ceilingAngle p:ℝ)-surplus*s) ((c:ℝ)-(u:ℝ)*z)).trans pert
  have err := (abs_le.mp (Energy.Analytic.TrigonometricQuadratic.affine_error (c:ℝ) (-((u:ℝ)*z)))).2
  have ez : |-((u:ℝ)*z)|≤(u:ℝ)*hcell := by rw [abs_neg,abs_mul,abs_of_nonneg u0]; exact mul_le_mul_of_nonneg_left hk u0
  have err' : Real.cos ((ceilingAngle p:ℝ)-surplus*s) ≤
      ((Exact.Interval.RationalTrig.cosRadianBounds c).2:ℝ)+Real.sin (c:ℝ)*(u:ℝ)*z+((u:ℝ)*hcell)^2/2+(eps:ℝ) := by
    unfold Energy.Analytic.TrigonometricQuadratic.affine at err
    simp only [←sub_eq_add_neg] at err
    nlinarith only [err,(abs_le.mp lip).2,cs,pow_le_pow_left₀ (abs_nonneg _) ez 2]
  have budget : (affineBase.get p:ℝ)≤(a:ℝ)*(1-((Exact.Interval.RationalTrig.cosRadianBounds c).2:ℝ)-
      ((u:ℝ)*hcell)^2/2-eps)-(b:ℝ)*m-(d:ℝ)*hcell := by exact_mod_cast checks.2
  change (affineBase.get p:ℝ)+(b:ℝ)*s≤(a:ℝ)*(1-_)
  dsimp only [slope] at dz
  have split : s=z+(m:ℝ) := by dsimp [z]; ring
  nlinarith only [budget,dz,mul_le_mul_of_nonneg_left err' a0,congrArg (fun x : ℝ => (b:ℝ)*x) split]

def share (p : Fin 36) (x : Fin 9→ℝ) := ∑ i∈mask p,x i

theorem angular_lower (x : Fin 9→ℝ) (hx : ∀ i,0≤x i) (one : ∑ i,x i=1) :
    1458/1000 ≤ ∑ p : Fin 36,(amp p:ℝ)*(1-Real.cos ((ceilingAngle p:ℝ)-surplus*share p x)) := by
  have unit (p) : 0≤share p x ∧ share p x≤1 :=
    ⟨Finset.sum_nonneg (fun i _ => hx i),one ▸ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (mask p)) (fun i _ _ => hx i)⟩
  have lower (i : Fin 9) : (1458/1000:ℝ)≤∑ p, ((affineBase.get p:ℝ)+
      (if i∈mask p then (affineSlope.get p:ℝ) else 0)) := by
    have b : ((1458 / 1000 : ℚ) : ℝ) ≤
        ((∑ p : Fin 36, (affineBase.get p + (if i ∈ mask p then affineSlope.get p else 0)) : ℚ) : ℝ) :=
      Rat.cast_le.mpr (affine_tests.2.1 i).le
    push_cast at b
    simpa only [Rat.cast_zero, apply_ite] using b
  have l := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (lower i) (hx i))
  rw [←Finset.sum_mul,one,one_mul] at l
  simp_rw [Finset.mul_sum] at l
  rw [Finset.sum_comm] at l
  have inner (p : Fin 36) : (∑ i,x i*((affineBase.get p:ℝ)+(if i∈mask p then (affineSlope.get p:ℝ) else 0))) =
      (affineBase.get p:ℝ)+(affineSlope.get p:ℝ)*share p x := by
    simp only [mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,←Finset.sum_filter,←Finset.sum_mul,one,one_mul,Finset.filter_univ_mem,share]
    ring
  simp_rw [inner] at l
  exact l.trans (Finset.sum_le_sum (fun p _ => affine_chord p (unit p)))
end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
