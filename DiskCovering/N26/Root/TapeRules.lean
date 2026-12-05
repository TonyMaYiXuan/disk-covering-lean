module

public import DiskCovering.N26.Root.Isolation
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

namespace DiskCovering.N26.Root.Tape
open _root_.DiskCovering.Interval

abbrev Fn := Variables → ℝ

abbrev along (f : Fn) (z : Variables) (j : Fin 3) (d : ℝ) : Prop :=
  HasDerivAt (fun u => f (Function.update z j u)) d (z j)

theorem along.changeValue {f : Fn} {z : Variables} {j : Fin 3} {a b : ℝ}
    (h : along f z j a) (hab : a = b) : along f z j b := hab ▸ h

theorem along.const (z : Variables) (j : Fin 3) (c : ℝ) :
    along (fun _ => c) z j 0 := hasDerivAt_const _ _

theorem along.var (z : Variables) (i j : Fin 3) :
    along (fun x => x i) z j (if i = j then 1 else 0) := by
  by_cases h : i = j
  · subst j
    simpa [along] using (hasDerivAt_id' (z i))
  · simpa [along,Function.update_of_ne h,h] using (hasDerivAt_const (z j) (z i))

theorem along.plus {f g : Fn} {z : Variables} {j : Fin 3} {a b : ℝ}
    (hf : along f z j a) (hg : along g z j b) :
    along (fun x => f x + g x) z j (a+b) := hf.add hg

theorem along.minus {f g : Fn} {z : Variables} {j : Fin 3} {a b : ℝ}
    (hf : along f z j a) (hg : along g z j b) :
    along (fun x => f x - g x) z j (a-b) := hf.sub hg

theorem along.negative {f : Fn} {z : Variables} {j : Fin 3} {a : ℝ}
    (hf : along f z j a) : along (fun x => -f x) z j (-a) := hf.neg

theorem along.product {f g : Fn} {z : Variables} {j : Fin 3} {a b : ℝ}
    (hf : along f z j a) (hg : along g z j b) :
    along (fun x => f x * g x) z j (a*g z+f z*b) := by
  simpa only [along,Function.update_eq_self] using (HasDerivAt.fun_mul hf hg)

theorem along.quotient {f g : Fn} {z : Variables} {j : Fin 3} {a b : ℝ}
    (hf : along f z j a) (hg : along g z j b) (hne : g z ≠ 0) :
    along (fun x => f x / g x) z j ((a*g z-f z*b)/(g z)^2) := by
  have hn : g (Function.update z j (z j)) ≠ 0 := by simpa using hne
  simpa only [along,Function.update_eq_self] using (HasDerivAt.fun_div hf hg hn)

theorem along.square {f : Fn} {z : Variables} {j : Fin 3} {a : ℝ}
    (hf : along f z j a) : along (fun x => (f x)^2) z j ((2*f z)*a) := by
  simpa [along] using (HasDerivAt.fun_pow hf 2)

theorem along.radical {f : Fn} {z : Variables} {j : Fin 3} {a : ℝ}
    (hf : along f z j a) (hne : f z ≠ 0) :
    along (fun x => Real.sqrt (f x)) z j (a/(2*Real.sqrt (f z))) := by
  have hn : f (Function.update z j (z j)) ≠ 0 := by simpa using hne
  simpa only [along,Function.update_eq_self] using (HasDerivAt.sqrt hf hn)

def bound (lo hi : ℤ) : Bounds := ⟨(lo : ℚ)/10^60,(hi : ℚ)/10^60⟩
theorem bsub {a b c : Bounds} {x y : ℝ}
    (h : CheckSubset (subBounds a b) c) (hx : Contains a x) (hy : Contains b y) :
    Contains c (x-y) := subset h (subBounds_contains hx hy)
theorem bdiv {a b c : Bounds} {x y : ℝ} (hn : 0 < b.lo ∨ b.hi < 0)
    (h : CheckMul a ⟨b.hi⁻¹,b.lo⁻¹⟩ c) (hx : Contains a x) (hy : Contains b y) :
    Contains c (x/y) := by
  have hi : CheckInv b ⟨b.hi⁻¹,b.lo⁻¹⟩ := ⟨hn,le_rfl,le_rfl⟩
  simpa only [div_eq_mul_inv] using mul h hx (inv hi hy)
theorem bsq {a c : Bounds} {x : ℝ} (h : CheckMul a a c) (hx : Contains a x) :
    Contains c (x^2) := by simpa only [pow_two] using mul h hx hx

theorem bounded_abs {a : Bounds} {u : ℝ} {m : ℚ} (h : Contains a u)
    (hl : -m ≤ a.lo) (hh : a.hi ≤ m) : |u| ≤ (m : ℝ) := by
  apply _root_.abs_le.mpr
  apply And.intro
  · exact (show -(m : ℝ) ≤ (a.lo : ℝ) by exact_mod_cast hl).trans h.1
  · exact h.2.trans (by exact_mod_cast hh)

end DiskCovering.N26.Root.Tape
