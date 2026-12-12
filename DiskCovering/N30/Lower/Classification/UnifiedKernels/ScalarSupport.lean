module

public import DiskCovering.Geometry.Circle.HarmonicCapTree

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.UnifiedKernels.ScalarSupport

open Exact.Interval

/-- The two extremal squared eccentricities of a neighbor of radius s. -/
noncomputable def endpointY (upper : Bool) (E t s : ℝ) : ℝ :=
  if upper then E^2 else (t-s)^2

def coefficients (upper : Bool) (b c t : ℚ) : Fin 4 → ℚ :=
  if upper then ![0, -(b+c*t^2)/2, 0, c/4]
  else ![b*t, c*t^2/2-b, -c*t, c/2]

def inverseTerm (upper : Bool) (b c E t : ℚ) : ℚ :=
  if upper then (t^2-E^2)*(2*b+c*(t^2-E^2))/4 else 0

def radialBox (E t : ℚ) : Bounds := ⟨t-E, min 2 (t+E)⟩

theorem endpoint_eq (upper : Bool) (b c E t : ℚ) {s : ℝ} (hs : 0 < s) :
    Geometry.Circle.HarmonicCircleMass.capMass b c t s (endpointY upper E t s) =
      Geometry.Circle.HarmonicCapEnvelope.value (fun i => (coefficients upper b c t i : ℝ))
        (inverseTerm upper b c E t) s := by
  cases upper with
  | false =>
    simpa [endpointY, coefficients, inverseTerm, Geometry.Circle.HarmonicCapEnvelope.value,
      Geometry.Circle.HarmonicCapEnvelope.series, Matrix.cons_val] using
      (Geometry.Circle.HarmonicCapEnvelope.lower_y_formula (b : ℝ) (c : ℝ) (t : ℝ) hs.ne')
  | true =>
    simpa [endpointY, coefficients, inverseTerm, Geometry.Circle.HarmonicCapEnvelope.value,
      Geometry.Circle.HarmonicCapEnvelope.series, Matrix.cons_val] using
      (Geometry.Circle.HarmonicCapEnvelope.fixed_y_formula (b : ℝ) (c : ℝ) (t : ℝ) (E : ℝ) hs.ne')

structure Pair where
  lower : Geometry.Circle.HarmonicCapTree.Tree
  upper : Geometry.Circle.HarmonicCapTree.Tree
  deriving Repr

def checkOne (upper : Bool) (b c E t limit : ℚ) (tree : Geometry.Circle.HarmonicCapTree.Tree) : Bool :=
  tree.check (fun i => pointBounds (coefficients upper b c t i))
    (pointBounds (inverseTerm upper b c E t)) (radialBox E t) limit

def check (b c E t limit : ℚ) (p : Pair) : Bool :=
  checkOne false b c E t limit p.lower && checkOne true b c E t limit p.upper

theorem one_sound {upper : Bool} {b c E t limit : ℚ} {tree : Geometry.Circle.HarmonicCapTree.Tree}
    (ok : checkOne upper b c E t limit tree = true) {s : ℝ} (hs : 0 < s)
    (inside : Contains (radialBox E t) s) :
    Geometry.Circle.HarmonicCircleMass.capMass b c t s (endpointY upper E t s) ≤ (limit : ℝ) := by
  rw [endpoint_eq upper b c E t hs]
  exact Geometry.Circle.HarmonicCapTree.Tree.sound tree ok
    (fun i => pointBounds_contains (coefficients upper b c t i))
    (pointBounds_contains (inverseTerm upper b c E t)) inside

/-- One pair of trees pays every radius in its closed interval, including its right endpoint. -/
theorem endpoints_sound {b c E t limit : ℚ} {p : Pair} (ok : check b c E t limit p = true)
    {s : ℝ} (hs : 0 < s) (inside : Contains (radialBox E t) s) :
    max (Geometry.Circle.HarmonicCircleMass.capMass b c t s (((t : ℝ)-s)^2))
      (Geometry.Circle.HarmonicCircleMass.capMass b c t s ((E : ℝ)^2)) ≤ (limit : ℝ) := by
  obtain ⟨low, high⟩ := Bool.and_eq_true_iff.mp ok
  exact max_le (one_sound low hs inside) (one_sound high hs inside)

theorem eccentricity_sound {b c E t limit : ℚ} {p : Pair}
    (ok : check b c E t limit p = true) (hc : 0 ≤ c)
    {s y : ℝ} (hs : 0 < s) (inside : Contains (radialBox E t) s)
    (ecc : y ∈ Set.Icc (((t : ℝ)-s)^2) ((E : ℝ)^2)) :
    Geometry.Circle.HarmonicCircleMass.capMass b c t s y ≤ (limit : ℝ) := by
  have h := endpoints_sound ok hs inside
  exact Geometry.Circle.HarmonicCapEnvelope.capMass_le_of_y_endpoints (by exact_mod_cast hc) hs ecc
    ((le_max_left _ _).trans h) ((le_max_right _ _).trans h)

end DiskCovering.N30.Lower.Classification.UnifiedKernels.ScalarSupport
