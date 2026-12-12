module

public import DiskCovering.N27.Lower.Classification.OneDeepPriceData
public import DiskCovering.Geometry.Circle.HarmonicCapTree
public import DiskCovering.N27.Lower.Classification.NativeKernelBridge

@[expose] public section

/-! Pointwise star bounds on entire retained shell-radius intervals.
All four extremal branches in the squared deep radius are checked.  The
shell radius remains one fixed real throughout every polynomial and
derivative enclosure. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepStarChecker
open DiskCovering.Exact.Interval DiskCovering.Exact.Interval.IntervalPolynomial DiskCovering.Geometry.Circle.HarmonicCapTree DiskCovering.Geometry.Circle.HarmonicCapEnvelope
open DiskCovering.Geometry.Circle.HarmonicCircleMass DiskCovering.N27.Lower.Classification.OneDeepPriceData

def lowerCoefficients (r : Row) (t : Bounds) : Fin 4 → Bounds :=
  ![scaleBounds t r.linear,
    subBounds (scaleBounds (nonnegativePowBounds t 2) (r.quadratic / 2))
      (pointBounds r.linear),
    scaleBounds t (-r.quadratic), pointBounds (r.quadratic / 2)]

def fixedCoefficients (r : Row) (t : Bounds) : Fin 4 → Bounds :=
  ![pointBounds 0,
    scaleBounds (addBounds (pointBounds r.linear)
      (scaleBounds (nonnegativePowBounds t 2) r.quadratic)) (-1 / 2),
    pointBounds 0, pointBounds (r.quadratic / 4)]

def fixedInverse (r : Row) (t : Bounds) (x : ℚ) : Bounds :=
  let d := subBounds (nonnegativePowBounds t 2) (pointBounds (x ^ 2))
  scaleBounds (mulBounds d
    (addBounds (pointBounds (2 * r.linear)) (scaleBounds d r.quadratic))) (1 / 4)

def branchBox (r : Row) (t : Bounds) : Fin 4 → Bounds :=
  ![⟨t.lo - r.high, min 2 (t.hi - r.low)⟩,
    ⟨t.lo + r.low, min 2 (t.hi + r.high)⟩,
    ⟨t.lo - r.low, min 2 (t.hi + r.low)⟩,
    ⟨t.lo - r.high, min 2 (t.hi + r.high)⟩]

def branchCoefficients (r : Row) (t : Bounds) (i : Fin 4) : Fin 4 → Bounds :=
  if i.val < 2 then lowerCoefficients r t else fixedCoefficients r t
def branchInverse (r : Row) (t : Bounds) (i : Fin 4) : Bounds :=
  if i.val < 2 then pointBounds 0
  else fixedInverse r t (if i.val = 2 then r.low else r.high)

theorem lowerCoefficients_sound (r : Row) {box : Bounds} {t : ℝ}
    (hb : 0 ≤ box.lo) (ht : Contains box t) :
    ∀ i, Contains (lowerCoefficients r box i)
      (![r.linear * t, r.quadratic * t ^ 2 / 2 - r.linear,
        -r.quadratic * t, r.quadratic / 2] i : ℝ) := by
  have hs := nonnegativePowBounds_contains hb ht 2
  intro i
  fin_cases i
  · simpa [lowerCoefficients] using scale_left_sound ht r.linear
  · have h := subBounds_contains (scale_left_sound hs (r.quadratic / 2))
      (pointBounds_contains r.linear)
    rw [show ((r.quadratic / 2 : ℚ) : ℝ) * t ^ 2 - ((r.linear : ℚ) : ℝ) =
        (r.quadratic : ℝ) * t ^ 2 / 2 - r.linear by push_cast; ring] at h
    simpa only [lowerCoefficients, Fin.reduceFinMk, Fin.reduceSucc, Matrix.cons_val] using h
  · simpa [lowerCoefficients] using scale_left_sound ht (-r.quadratic)
  · simpa [lowerCoefficients] using pointBounds_contains (r.quadratic / 2)

theorem fixedCoefficients_sound (r : Row) {box : Bounds} {t : ℝ}
    (hb : 0 ≤ box.lo) (ht : Contains box t) :
    ∀ i, Contains (fixedCoefficients r box i)
      (![(0 : ℝ), -(r.linear + r.quadratic * t ^ 2) / 2, 0, (r.quadratic : ℝ) / 4] i) := by
  have hs := nonnegativePowBounds_contains hb ht 2
  intro i
  fin_cases i
  · simpa [fixedCoefficients] using pointBounds_contains 0
  · have h := scale_left_sound (addBounds_contains (pointBounds_contains r.linear)
      (scale_left_sound hs r.quadratic)) (-1 / 2)
    rw [show ((-1 / 2 : ℚ) : ℝ) * (((r.linear : ℚ) : ℝ) + (r.quadratic : ℝ) * t ^ 2) =
        -(r.linear + r.quadratic * t ^ 2) / 2 by push_cast; ring] at h
    simpa only [fixedCoefficients, Fin.reduceFinMk, Fin.reduceSucc, Matrix.cons_val] using h
  · simpa [fixedCoefficients] using pointBounds_contains 0
  · simpa [fixedCoefficients] using pointBounds_contains (r.quadratic / 4)

theorem fixedInverse_sound (r : Row) {box : Bounds} {t : ℝ} (x : ℚ)
    (hb : 0 ≤ box.lo) (ht : Contains box t) :
    Contains (fixedInverse r box x)
      ((t ^ 2 - (x : ℝ) ^ 2) * (2 * r.linear + r.quadratic * (t ^ 2 - (x : ℝ) ^ 2)) / 4) := by
  have hd := subBounds_contains (nonnegativePowBounds_contains hb ht 2)
    (pointBounds_contains (x ^ 2))
  have h := scale_left_sound (mulBounds_contains hd
    (addBounds_contains (pointBounds_contains (2 * r.linear))
      (scale_left_sound hd r.quadratic))) (1 / 4)
  rw [show ((1 / 4 : ℚ) : ℝ) * ((t ^ 2 - ((x ^ 2 : ℚ) : ℝ)) *
      (((2 * r.linear : ℚ) : ℝ) + (r.quadratic : ℝ) * (t ^ 2 - ((x ^ 2 : ℚ) : ℝ)))) =
      (t ^ 2 - (x : ℝ) ^ 2) * (2 * r.linear + r.quadratic * (t ^ 2 - (x : ℝ) ^ 2)) / 4 by
    push_cast; ring] at h
  exact h

structure Certificate where
  shell : Bounds
  bound : ℚ
  branches : Fin 4 → Option Tree

def branchCheck (r : Row) (c : Certificate) (i : Fin 4) : Bool :=
  let box := branchBox r c.shell i
  if box.hi < box.lo then true
  else match c.branches i with
    | none => false
    | some tree => tree.check (branchCoefficients r c.shell i)
        (branchInverse r c.shell i) box c.bound

def Certificate.check (r : Row) (c : Certificate) : Bool :=
  decide (0 ≤ r.low ∧ r.low ≤ r.high ∧ 0 ≤ r.quadratic ∧
    0 ≤ c.bound ∧ r.high < c.shell.lo ∧ c.shell.lo ≤ c.shell.hi) &&
  if 2 + r.high ≤ c.shell.lo then true
  else (List.finRange 4).all (branchCheck r c)

theorem Certificate.branch_sound {r : Row} {c : Certificate}
    (h : c.check r = true) (hnear : ¬ 2 + r.high ≤ c.shell.lo) (i : Fin 4)
    {actual : Fin 4 → ℝ} {z s : ℝ}
    (ha : ∀ j, Contains (branchCoefficients r c.shell i j) (actual j))
    (hz : Contains (branchInverse r c.shell i) z)
    (hs : Contains (branchBox r c.shell i) s) : value actual z s ≤ (c.bound : ℝ) := by
  have hall := (Bool.and_eq_true_iff.mp h).2
  simp only [ite_eq_right hnear] at hall
  have hi := (List.all_eq_true.mp hall) i (List.mem_finRange i)
  unfold branchCheck at hi
  have horder : ¬ (branchBox r c.shell i).hi < (branchBox r c.shell i).lo := by
    exact_mod_cast (not_lt.mpr (hs.1.trans hs.2))
  simp only [ite_eq_right horder] at hi
  cases he : c.branches i with
  | none => simp [he] at hi
  | some tree =>
    rw [he] at hi
    exact tree.sound hi ha hz hs

theorem Certificate.sound {r : Row} {c : Certificate}
    (h : c.check r = true) {t s v : ℝ}
    (ht : Contains c.shell t) (hv : (r.low : ℝ) ≤ v ∧ v ≤ (r.high : ℝ))
    (hs : 0 < s) (htriangle : |t - s| ≤ v) :
    capMass r.linear r.quadratic t s (v ^ 2) ≤ (c.bound : ℝ) := by
  obtain ⟨hl, hlh, hc, hb, hh, hbox⟩ :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have hlR : (0 : ℝ) ≤ r.low := by exact_mod_cast hl
  have hhR : (r.high : ℝ) < c.shell.lo := by exact_mod_cast hh
  have hlhR : (r.low : ℝ) ≤ r.high := by exact_mod_cast hlh
  have hbR : (0 : ℝ) ≤ c.bound := by exact_mod_cast hb
  have hcR : (0 : ℝ) ≤ r.quadratic := by exact_mod_cast hc
  have ht0Q : 0 ≤ c.shell.lo := (hl.trans hlh).trans hh.le
  have hv0 := hlR.trans hv.1
  by_cases hs2 : 2 ≤ s
  · simpa only [DiskCovering.Geometry.Circle.HarmonicCircleMass.capMass_zero hs2] using hbR
  have hsle : s ≤ 2 := (lt_of_not_ge hs2).le
  have hnear : ¬ 2 + r.high ≤ c.shell.lo := by
    intro hfar
    have hf : (2 : ℝ) + r.high ≤ c.shell.lo := by exact_mod_cast hfar
    have htminus := (abs_le.mp htriangle).2
    linarith [ht.1, hv.2]
  have habs := abs_le.mp (htriangle.trans hv.2)
  have hfixedHigh : Contains (branchBox r c.shell 3) s := by
    simp only [branchBox, Matrix.cons_val, Contains, Rat.cast_sub,
      Rat.cast_add, Rat.cast_min, Rat.cast_ofNat, le_min_iff]
    exact ⟨by linarith [ht.1], hsle, by linarith [ht.2]⟩
  have hhigh : capMass r.linear r.quadratic t s ((r.high : ℝ) ^ 2) ≤ c.bound := by
    rw [fixed_y_formula _ _ _ _ hs.ne']
    exact c.branch_sound h hnear 3
      (by simpa [branchCoefficients] using fixedCoefficients_sound r ht0Q ht)
      (by simpa [branchInverse] using fixedInverse_sound r r.high ht0Q ht) hfixedHigh
  let low : ℝ := max ((r.low : ℝ) ^ 2) ((t - s) ^ 2)
  have hlowle : low ≤ v ^ 2 := by
    apply max_le
    · nlinarith [hv.1]
    · have hsq := (sq_le_sq₀ (abs_nonneg (t - s)) hv0).mpr htriangle
      simpa only [sq_abs] using hsq
  have hyle : v ^ 2 ≤ (r.high : ℝ) ^ 2 := by nlinarith [hv.2]
  have hlow : capMass r.linear r.quadratic t s low ≤ c.bound := by
    by_cases hsmall : |t - s| ≤ (r.low : ℝ)
    · have hloweq : low = (r.low : ℝ) ^ 2 := by
        apply max_eq_left
        have hh' := (sq_le_sq₀ (abs_nonneg (t - s)) hlR).mpr hsmall
        simpa only [sq_abs] using hh'
      rw [hloweq, fixed_y_formula _ _ _ _ hs.ne']
      apply c.branch_sound h hnear 2
        (by simpa [branchCoefficients] using fixedCoefficients_sound r ht0Q ht)
        (by simpa [branchInverse] using fixedInverse_sound r r.low ht0Q ht)
      have hp := abs_le.mp hsmall
      simp only [branchBox, Matrix.cons_val, Contains, Rat.cast_sub,
        Rat.cast_add, Rat.cast_min, Rat.cast_ofNat, le_min_iff]
      exact ⟨by linarith [ht.1], hsle, by linarith [ht.2]⟩
    · have hlarge := (lt_of_not_ge hsmall).le
      have hloweq : low = (t - s) ^ 2 := by
        apply max_eq_right
        have hh' := (sq_le_sq₀ hlR (abs_nonneg (t - s))).mpr hlarge
        simpa only [sq_abs] using hh'
      rw [hloweq, lower_y_formula _ _ _ hs.ne']
      by_cases hst : s ≤ t
      · apply c.branch_sound h hnear 0
          (by simpa [branchCoefficients] using lowerCoefficients_sound r ht0Q ht)
          (by simpa [branchInverse] using pointBounds_contains 0)
        rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hlarge
        simp only [branchBox, Matrix.cons_val, Contains, Rat.cast_sub,
          Rat.cast_min, Rat.cast_ofNat, le_min_iff]
        exact ⟨by linarith [ht.1], hsle, by linarith [ht.2]⟩
      · apply c.branch_sound h hnear 1
          (by simpa [branchCoefficients] using lowerCoefficients_sound r ht0Q ht)
          (by simpa [branchInverse] using pointBounds_contains 0)
        rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hst))] at hlarge
        simp only [branchBox, Matrix.cons_val, Contains, Rat.cast_add,
          Rat.cast_min, Rat.cast_ofNat, le_min_iff]
        exact ⟨by linarith [ht.1], hsle, by linarith [ht.2]⟩
  exact capMass_le_of_y_endpoints hcR hs ⟨hlowle, hyle⟩ hlow hhigh

/-! ## Soundness bridge to `NativeKernel.capTreeCheck` -/

@[no_expose, noinline] def branchCheckFast (r : Row) (c : Certificate) (i : Fin 4) : Bool :=
  let box := branchBox r c.shell i
  if box.hi < box.lo then true
  else match c.branches i with
    | none => false
    | some tree =>
        let a := branchCoefficients r c.shell i
        DiskCovering.N27.Lower.NativeKernel.capTreeCheck
          (DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB (a 0)) (DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB (a 1))
          (DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB (a 2)) (DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB (a 3))
          (DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB (branchInverse r c.shell i))
          (DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB box) c.bound (DiskCovering.N27.Lower.Classification.NativeKernelBridge.compileCapTree tree)

theorem branchCheckFast_eq (r : Row) (c : Certificate) (i : Fin 4) :
    branchCheckFast r c i = branchCheck r c i := by
  unfold branchCheckFast branchCheck
  dsimp only
  split_ifs
  · rfl
  · cases c.branches i with
    | none => rfl
    | some tree => exact DiskCovering.N27.Lower.Classification.NativeKernelBridge.capTreeCheck_eq _ _ _ _ tree

@[csimp] theorem branchCheck_csimp : @branchCheck = @branchCheckFast := by
  funext r c i
  exact (branchCheckFast_eq r c i).symm

end DiskCovering.N27.Lower.Classification.OneDeepStarChecker
