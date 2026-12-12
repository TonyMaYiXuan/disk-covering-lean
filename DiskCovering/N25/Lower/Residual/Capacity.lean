module

public import DiskCovering.Energy.SupportCapacity.SupportCapacity
public import DiskCovering.N25.Lower.Classification.AngularCaps

@[expose] public section

/-!
The five basic support capacities at the original N25 rational upper
threshold U. This instantiates the parameter-uniform theorem; it does not
pretend that the separate E/J phase-price envelopes or their geometric
responsibility assignments have already been proved.
-/

namespace DiskCovering.N25.Lower.Residual.Capacity
open Root (radius radius_lt_upper)

open Energy.SupportCapacity
open scoped BigOperators

theorem upper_parameters :
    0 < Classification.AngularCaps.upper ∧
      17*Classification.AngularCaps.upper^2 < 1 := by decide +kernel

noncomputable section

/-- U is an outer threshold for the same radius, not a second optimum. -/
def upper : ℝ := Classification.AngularCaps.upper

theorem upper_pos : 0 < upper := by
  unfold upper
  exact_mod_cast upper_parameters.1

theorem upper_sq : 17*upper^2 ≤ 1 := by
  have h : 17*upper^2 < 1 := by
    unfold upper
    exact_mod_cast upper_parameters.2
  exact h.le

theorem actual_radius_lt_upper : radius < upper := by
  simpa [upper, Classification.AngularCaps.upper] using radius_lt_upper

def basic (kind : BasicKind) : ℝ → ℝ := basicCapacity kind upper

def slope (kind : BasicKind) : ℝ → ℝ := basicFirst kind upper

theorem basic_concave (kind : BasicKind) :
    ConcaveOn ℝ (physicalDomain upper) (basic kind) :=
  basicCapacity_concaveOn_of_sq kind upper_pos upper_sq

theorem tangent (kind : BasicKind) {a₀ a : ℝ}
    (ha₀ : a₀ ∈ Set.Ico 0 (maxArc upper)) (ha : a ∈ physicalDomain upper) :
    basic kind a ≤ basic kind a₀+slope kind a₀*(a-a₀) :=
  basicCapacity_le_tangent_of_sq kind upper_pos upper_sq ha₀ ha

/-- Rational proposals can bound the value and negative slope of one actual
tangent. The conclusion then holds on the entire physical interval. -/
theorem affine_upper (kind : BasicKind) {a₀ : ℝ} {P Q : ℚ}
    (ha₀ : a₀ ∈ Set.Ico 0 (maxArc upper))
    (hvalue : basic kind a₀-slope kind a₀*a₀ ≤ (P : ℝ))
    (hslope : slope kind a₀ ≤ -(Q : ℝ)) :
    ∀ a ∈ physicalDomain upper, basic kind a ≤ (P : ℝ)-(Q : ℝ)*a := by
  intro a ha
  have ht := tangent kind ha₀ ha
  have hm := mul_le_mul_of_nonneg_right hslope ha.1
  linarith

theorem resource_bound {n : ℕ} (kind : BasicKind) {a₀ : ℝ}
    (ha₀ : a₀ ∈ Set.Ico 0 (maxArc upper)) (a : Fin n → ℝ)
    (ha : ∀ i, a i ∈ physicalDomain upper)
    (hresource : (n : ℝ)*a₀ ≤ ∑ i, a i) :
    (∑ i, basic kind (a i)) ≤ (n : ℝ)*basic kind a₀ :=
  basicCapacity_resource_bound kind upper_pos upper_sq ha₀ a ha hresource

/-- This is a scalar budget consequence, with its actual geometric budget
still explicit. It does not assert a wheel or interface classification. -/
theorem exclude_of_resource_budget {n : ℕ} (kind : BasicKind) {a₀ budget : ℝ}
    (ha₀ : a₀ ∈ Set.Ico 0 (maxArc upper)) (a : Fin n → ℝ)
    (ha : ∀ i, a i ∈ physicalDomain upper)
    (hresource : (n : ℝ)*a₀ ≤ ∑ i, a i)
    (hneeded : budget ≤ ∑ i, basic kind (a i))
    (hstrict : (n : ℝ)*basic kind a₀ < budget) : False := by
  have h := resource_bound kind ha₀ a ha hresource
  linarith


end
end DiskCovering.N25.Lower.Residual.Capacity
