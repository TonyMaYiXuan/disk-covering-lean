module

public import DiskCovering.N11.Lower.Exact.DualNormClosure

@[expose] public section

/-!
A shared scalar/dual semantic core for the 104-row rational quadratic trace.
Each row states only value * D = A + C*w.  The supplied normalization factor
is checked by multiplication; neither gcd nor polynomial division is trusted.

The finite checker still has to establish each stored polynomial equality,
its source operation, and the scalar nonzero tests.  This file proves the
algebra those checks imply, including the often missed inverse-unit step.
-/
namespace DiskCovering.N11.Lower.Exact.QuadraticTraceCore

section Ring
variable {K : Type*} [CommRing K]

structure Triple (K : Type*) where
  A : K
  C : K
  D : K

def Represents (w value : K) (t : Triple K) : Prop :=
  value*t.D = t.A+t.C*w

def negTriple (t : Triple K) : Triple K := ⟨-t.A,-t.C,t.D⟩
def addTriple (t u : Triple K) : Triple K :=
  ⟨t.A*u.D+u.A*t.D,t.C*u.D+u.C*t.D,t.D*u.D⟩
def mulTriple (W : K) (t u : Triple K) : Triple K :=
  ⟨t.A*u.A+W*t.C*u.C,t.A*u.C+t.C*u.A,t.D*u.D⟩
def inverseTriple (W : K) (t : Triple K) : Triple K :=
  ⟨t.A*t.D,-t.C*t.D,t.A^2-W*t.C^2⟩

theorem represents_atom (w inverseD : K) (t : Triple K)
    (hD : inverseD*t.D = 1) :
    Represents w ((t.A+t.C*w)*inverseD) t := by
  unfold Represents
  calc
    _ = (t.A+t.C*w)*(inverseD*t.D) := by ring
    _ = _ := by rw [hD,mul_one]

theorem represents_neg {w value : K} {t : Triple K}
    (h : Represents w value t) : Represents w (-value) (negTriple t) := by
  change (-value)*t.D = -t.A+(-t.C)*w
  change value*t.D = t.A+t.C*w at h
  linear_combination -h

theorem represents_add {w value other : K} {t u : Triple K}
    (ht : Represents w value t) (hu : Represents w other u) :
    Represents w (value+other) (addTriple t u) := by
  change (value+other)*(t.D*u.D) =
    (t.A*u.D+u.A*t.D)+(t.C*u.D+u.C*t.D)*w
  change value*t.D = t.A+t.C*w at ht
  change other*u.D = u.A+u.C*w at hu
  linear_combination u.D*ht+t.D*hu

theorem represents_mul {w W value other : K} {t u : Triple K}
    (hw : w^2 = W) (ht : Represents w value t) (hu : Represents w other u) :
    Represents w (value*other) (mulTriple W t u) := by
  change (value*other)*(t.D*u.D) =
    (t.A*u.A+W*t.C*u.C)+(t.A*u.C+t.C*u.A)*w
  calc
    _ = (value*t.D)*(other*u.D) := by ring
    _ = (t.A+t.C*w)*(u.A+u.C*w) := by rw [ht,hu]
    _ = _ := by rw [← hw]; ring

theorem norm_factor {w W : K} (hw : w^2 = W) (t : Triple K) :
    t.A^2-W*t.C^2 = (t.A+t.C*w)*(t.A-t.C*w) := by
  rw [← hw]
  ring

theorem represents_inverse {w W value inverseValue : K} {t : Triple K}
    (hw : w^2 = W) (ht : Represents w value t)
    (hinv : inverseValue*value = 1) :
    Represents w inverseValue (inverseTriple W t) := by
  change inverseValue*(t.A^2-W*t.C^2) = t.A*t.D+(-t.C*t.D)*w
  calc
    _ = inverseValue*((t.A+t.C*w)*(t.A-t.C*w)) := by rw [norm_factor hw t]
    _ = inverseValue*((value*t.D)*(t.A-t.C*w)) := by rw [ht]
    _ = (inverseValue*value)*(t.D*(t.A-t.C*w)) := by ring
    _ = _ := by rw [hinv]; ring

/-- The normalized triple is sound as soon as the supplied common factor
is cancellable.  The hypothesis has exactly the strength needed for dual
numbers; it does not incorrectly assume they form a field. -/
theorem represents_cancel {w value factor : K} {raw normalized : Triple K}
    (hraw : Represents w value raw)
    (hA : raw.A = factor*normalized.A)
    (hC : raw.C = factor*normalized.C)
    (hD : raw.D = factor*normalized.D)
    (hcancel : ∀ z : K, z*factor = 0 → z = 0) :
    Represents w value normalized := by
  apply sub_eq_zero.mp
  apply hcancel
  have h : value*raw.D = raw.A+raw.C*w := hraw
  rw [hA,hC,hD] at h
  linear_combination h

end Ring

section Dual
open DiskCovering.N11.Lower.Exact.DualNormClosure

/-- Nonzero norm guarantees the represented value is a unit. This is the
premise needed for the inverse operation in the dual ring. -/
theorem represented_fst_ne_zero {w W value : Jet} {t : Triple Jet}
    (hw : w^2 = W) (ht : Represents w value t)
    (hn : (t.A^2-W*t.C^2).fst ≠ 0) : value.fst ≠ 0 := by
  intro hv
  apply hn
  rw [norm_factor hw t,TrivSqZeroExt.fst_mul]
  have hz : (t.A+t.C*w).fst = 0 := by
    rw [← ht,TrivSqZeroExt.fst_mul,hv,zero_mul]
  rw [hz,zero_mul]

theorem represents_inverse_dual {w W value : Jet} {t : Triple Jet}
    (hw : w^2 = W) (ht : Represents w value t)
    (hn : (t.A^2-W*t.C^2).fst ≠ 0) :
    Represents w value⁻¹ (inverseTriple W t) := by
  exact represents_inverse hw ht
    (TrivSqZeroExt.inv_mul_cancel (represented_fst_ne_zero hw ht hn))

theorem represents_cancel_dual {w value factor : Jet} {raw normalized : Triple Jet}
    (hraw : Represents w value raw)
    (hA : raw.A = factor*normalized.A)
    (hC : raw.C = factor*normalized.C)
    (hD : raw.D = factor*normalized.D) (hf : factor.fst ≠ 0) :
    Represents w value normalized := by
  exact represents_cancel hraw hA hC hD
    (fun _ hz => DiskCovering.N11.Lower.Exact.DualNormClosure.zero_of_mul_right hz hf)

/-- The stored nonzero normalized denominator and normalization factor
already imply the raw denominator is nonzero, including at inverse rows. -/
theorem raw_denominator_fst_ne_zero {raw normalized : Triple Jet} {factor : Jet}
    (hD : raw.D = factor*normalized.D)
    (hg : factor.fst ≠ 0) (hn : normalized.D.fst ≠ 0) : raw.D.fst ≠ 0 := by
  rw [hD,TrivSqZeroExt.fst_mul]
  exact mul_ne_zero hg hn

end Dual


end DiskCovering.N11.Lower.Exact.QuadraticTraceCore
