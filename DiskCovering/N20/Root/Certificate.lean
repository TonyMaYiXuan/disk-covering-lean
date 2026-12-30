module

public import DiskCovering.N20.Root.Checker
public import DiskCovering.N20.Root.PolynomialEvaluation
public import DiskCovering.N20.Root.Data

@[expose] public section

/-! The original 198-dimensional root data assembled into the sound checker.
The theorems in this module take the two finite checks as explicit hypotheses;
they are discharged by `IntegerRuntime.actualTwoBoxRoot` in
`DiskCovering/N20/Root/IntegerCertificate.lean`. -/
namespace DiskCovering.N20.Root.Actual

def certificate (ρ : ℚ) : Checker.Certificate 198 where
  polynomials := PolynomialData.polynomials
  midpoint := Data.midpoint
  inverse := Data.inverse
  radius := ρ

def certificate80 : Checker.Certificate 198 := certificate Data.tinyRadius
def certificate60 : Checker.Certificate 198 := certificate Data.largeRadius

noncomputable def midpointReal : Vector := fun i => (Data.midpoint i : ℝ)
noncomputable def tinyBox : Set Vector := Exact.Root.BoxContraction.box midpointReal (Data.tinyRadius : ℝ)
noncomputable def largeBox : Set Vector := Exact.Root.BoxContraction.box midpointReal (Data.largeRadius : ℝ)

/-- Conditional zero existence and uniqueness for the actual original system
and any supplied radius; the checker computation remains a premise. -/
theorem exists_root_of_check (ρ : ℚ) (hc : Checker.check (certificate ρ) = true) :
    ∃ x : Vector, x ∈ Exact.Root.BoxContraction.box midpointReal (ρ : ℝ) ∧ equations x = 0 ∧
      ∀ y ∈ Exact.Root.BoxContraction.box midpointReal (ρ : ℝ), equations y = 0 → y = x := by
  obtain ⟨x, hx, hzero, hunique⟩ := Checker.check_sound (certificate ρ) hc
  have heq (z : Vector) : Quadratic.evaluate PolynomialData.polynomials z = equations z :=
    PolynomialData.evaluate_eq_equations z
  have hcenter : Checker.center (certificate ρ) = midpointReal := rfl
  rw [hcenter] at hx hunique
  refine ⟨x, hx, ?_, ?_⟩
  · simpa only [certificate, heq] using hzero
  · intro y hy hyzero
    apply hunique y hy
    simpa only [certificate, heq] using hyzero

theorem exists_root80_of_check (hc : Checker.check certificate80 = true) :
    ∃ x : Vector, x ∈ tinyBox ∧ equations x = 0 ∧
      ∀ y ∈ tinyBox, equations y = 0 → y = x := by
  exact exists_root_of_check Data.tinyRadius hc

theorem exists_root60_of_check (hc : Checker.check certificate60 = true) :
    ∃ x : Vector, x ∈ largeBox ∧ equations x = 0 ∧
      ∀ y ∈ largeBox, equations y = 0 → y = x := by
  exact exists_root_of_check Data.largeRadius hc

theorem tinyBox_subset_largeBox : tinyBox ⊆ largeBox := by
  intro x hx i
  exact (hx i).trans (by exact_mod_cast Data.tinyRadius_le_largeRadius)

/-- If both actual checks pass, the tiny-box root is also the unique large-box
root. Both checks are discharged unconditionally by
`DiskCovering.N20.Root.IntegerRuntime.actualTwoBoxRoot` in
`DiskCovering/N20/Root/IntegerCertificate.lean`. -/
theorem exists_same_root_of_checks
    (h80 : Checker.check certificate80 = true)
    (h60 : Checker.check certificate60 = true) :
    ∃ x : Vector, x ∈ tinyBox ∧ x ∈ largeBox ∧ equations x = 0 ∧
      (∀ y ∈ tinyBox, equations y = 0 → y = x) ∧
      (∀ y ∈ largeBox, equations y = 0 → y = x) := by
  obtain ⟨x, hx, hz, hsmall⟩ := exists_root80_of_check h80
  obtain ⟨y, hy, hyz, hlarge⟩ := exists_root60_of_check h60
  have hxlarge : x ∈ largeBox := tinyBox_subset_largeBox hx
  have hxy : x = y := hlarge x hxlarge hz
  refine ⟨x, hx, hxlarge, hz, hsmall, ?_⟩
  intro z hzlarge hzzero
  exact (hlarge z hzlarge hzzero).trans hxy.symm

end DiskCovering.N20.Root.Actual
