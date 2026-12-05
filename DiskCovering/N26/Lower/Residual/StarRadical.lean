module

public import DiskCovering.N26.Lower.Residual.StarCircleCheck
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace DiskCovering.N26.Residual.Star.Radical

open _root_.DiskCovering.Interval
open scoped Classical
noncomputable section

def cosineHat (a : ℚ) : ℚ :=
  let u := a/4
  let s := u-u^3/6
  2*(1-2*s^2)^2-1

private theorem cosineHat_sound {a : ℚ} (ha : 0≤a ∧ a≤3/2) :
    Real.cos (a:ℝ)≤(cosineHat a:ℝ) := by
  let u := (a:ℝ)/4
  have ur : u∈Set.Icc (0:ℝ) (3/8) := by
    obtain ⟨lo,hi⟩ := ha
    have h₀ : (0:ℝ)≤a := by exact_mod_cast lo
    have h₁ : (a:ℝ)≤3/2 := by
      simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hi
    dsimp [u]; constructor <;> linarith
  have s := Real.sin_ge_sub_cube ur.1
  have s0 : 0≤u-u^3/6 := by
    have h₁ := mul_self_le_mul_self ur.1 ur.2
    nlinarith only [mul_le_mul_of_nonneg_right h₁ ur.1,ur.1]
  have h2 : Real.cos (2*u)≤1-2*(u-u^3/6)^2 := by
    rw [Real.cos_two_mul_eq_one_sub]
    nlinarith only [mul_self_le_mul_self s0 s]
  have h0 : 0≤Real.cos (2*u) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [ur.1,Real.pi_pos],by linarith [ur.2,Real.pi_gt_three]⟩
  have hc := Real.cos_two_mul (2*u)
  have hsum := Real.sin_sq_add_cos_sq (2*u)
  have a4 : 2*(2*u)=(a:ℝ) := by dsimp [u]; ring
  rw [a4] at hc
  dsimp [cosineHat]
  push_cast
  change Real.cos (a:ℝ)≤2*(1-2*(u-u^3/6)^2)^2-1
  nlinarith only [mul_self_le_mul_self h0 h2,hc,hsum]

/-- One lookup table of rational majorants for cosine. Its outward rounding is
checked at every use by the final exact rational comparison. -/
def cosineTable : Array ℚ := Array.ofFn (fun i : Fin 49153 =>
  let u := cosineHat ((i.val:ℚ)/32768)
  ((⌈u*1000000000⌉:ℤ):ℚ)/1000000000)

def binary (x : ℚ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,hi => hi
  | k+1,lo,hi =>
    let mid := (lo+hi)/2
    if cosineTable[mid]!≤x then binary x k lo mid else binary x k mid hi

def arccosUp (x : ℚ) : ℚ :=
  if 1≤x then 0 else
    let a : ℚ := (binary x 16 0 49152:ℚ)/32768
    if 0≤a ∧ a≤3/2 ∧ cosineHat a≤x then a else 4

theorem arccosUp_sound {x : ℚ} {y : ℝ} (hy : (x:ℝ)≤y) :
    Real.arccos y≤(arccosUp x:ℝ) := by
  unfold arccosUp
  by_cases h1 : 1 ≤ x
  · rw [ite_eq_left h1]
    have hx : (1:ℝ)≤x := by exact_mod_cast h1
    rw [Real.arccos_of_one_le (hx.trans hy)]
    norm_num
  · rw [ite_eq_right h1]
    let a : ℚ := (binary x 16 0 49152:ℚ)/32768
    dsimp only
    by_cases h2 : 0≤a ∧ a≤3/2 ∧ cosineHat a≤x
    · rw [ite_eq_left h2]
      have hu : 0≤a ∧ a≤3/2 := ⟨h2.1,h2.2.1⟩
      have hl : (cosineHat a:ℝ)≤(x:ℝ) := by exact_mod_cast h2.2.2
      have bound := Real.antitone_arccos ((cosineHat_sound hu).trans (hl.trans hy))
      have lo : (0:ℝ)≤a := by exact_mod_cast hu.1
      have hi : (a:ℝ)≤3/2 := by
        simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hu.2
      rw [Real.arccos_cos lo (by linarith [Real.pi_gt_three] : (a:ℝ)≤Real.pi)] at bound
      exact bound
    · rw [ite_eq_right h2, Rat.cast_ofNat]
      exact (Real.arccos_le_pi y).trans Real.pi_lt_four.le

def rootLo (a : ℚ) : ℚ :=
  (Nat.sqrt (Int.toNat ⌊a*10^16⌋):ℚ)/10^8

def rootI (a : Bounds) : Bounds :=
  let l := rootLo a.lo
  let h := rootLo a.hi+1/10^8
  ⟨if 0≤l ∧ l^2≤a.lo then l else 0,
   if 0≤h ∧ a.hi≤h^2 then h else max 1 a.hi⟩

theorem rootI_sound {a : Bounds} {x : ℝ} (hx : Contains a x) : Contains (rootI a) (Real.sqrt x) := by
  have nn := Real.sqrt_nonneg x
  have lo := hx.1
  have hi := hx.2
  constructor
  · dsimp [rootI]
    split_ifs with check
    · have h₀ : (0:ℝ)≤rootLo a.lo := by exact_mod_cast check.1
      have h₁ : (rootLo a.lo:ℝ)^2≤(a.lo:ℝ) := by exact_mod_cast check.2
      exact (Real.le_sqrt h₀ ((sq_nonneg _).trans (h₁.trans lo))).2 (h₁.trans lo)
    · simpa only [Rat.cast_zero] using nn
  · dsimp [rootI]
    split_ifs with check
    · exact Real.sqrt_le_iff.mpr ⟨by exact_mod_cast check.1,hi.trans (by exact_mod_cast check.2)⟩
    · have ha : (a.hi:ℝ)≤(max 1 a.hi:ℚ) := by exact_mod_cast le_max_right (1:ℚ) a.hi
      have h1 : (1:ℝ)≤(max 1 a.hi:ℚ) := by exact_mod_cast le_max_left (1:ℚ) a.hi
      exact Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith only [hi,ha,h1,sq_nonneg (((max 1 a.hi:ℚ):ℝ)-1)]⟩

def reciprocal (a : Bounds) : Bounds := ⟨1/a.hi,1/a.lo⟩

theorem reciprocal_sound {a : Bounds} {x : ℝ} (ha : 0<a.lo) (hx : Contains a x) :
    Contains (reciprocal a) (1/x) := by
  have hp : (0:ℝ)<a.lo := by exact_mod_cast ha
  dsimp [Contains,reciprocal]
  push_cast
  exact ⟨one_div_le_one_div_of_le (hp.trans_le hx.1) hx.2,one_div_le_one_div_of_le hp hx.1⟩

end
end DiskCovering.N26.Residual.Star.Radical
