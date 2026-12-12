module

public import DiskCovering.N17.Lower.Candidate.IsolationCriterion
public import DiskCovering.N17.Lower.Candidate.LocalizationData

@[expose] public section

/-! Local isolation in the full original competitor space.

Only the eleven movable anchors must lie in the stated Frobenius ball.
The other thirty nodes can be anywhere in the plane.  The competitors need
not satisfy the reference KKT equations and need not possess any symmetry.
-/

namespace DiskCovering.N17.Lower.Candidate
open Geometry.Basic (dot sqNorm vsub)

open scoped BigOperators
open DiskCovering.N17.Lower.Candidate.IsolationForm

def KKTWork (x : Fin 157 → ℝ) : Prop :=
  ∀ q : Fin 42 → Point, q 0 = Root.OriginalData.node x 0 →
    (∑ e, weight x e * Energy.Graph.AnchorIsolation.rodLinear Root.OriginalData.edges
      (Root.OriginalData.node x) q e) +
    (∑ a, mu x a * (2*dot (Root.OriginalData.node x (anchor a))
      (vsub (q (anchor a)) (Root.OriginalData.node x (anchor a))))) = 0

theorem isolate_original
    (hcheck : IsolationCriterion.check = true)
    (x : Fin 157 → ℝ) (hx : Root.OriginalData.Box x)
    (href : ∀ e, sqDist (Root.OriginalData.node x (Root.OriginalData.edges e).1)
      (Root.OriginalData.node x (Root.OriginalData.edges e).2) = x 82)
    (hrefUnit : ∀ a, sqNorm (Root.OriginalData.node x (anchor a)) = 1)
    (hwork : KKTWork x)
    (q : Fin 42 → Point) (hq0 : q 0 = Root.OriginalData.node x 0)
    (hrods : ∀ e, sqDist (q (Root.OriginalData.edges e).1)
      (q (Root.OriginalData.edges e).2) ≤ x 82)
    (hunit : ∀ a, sqNorm (q (anchor a)) = 1)
    (hball : (∑ a, sqDist (q (anchor a))
      (Root.OriginalData.node x (anchor a))) ≤ (27/250 : ℝ)^2) :
    q = Root.OriginalData.node x := by
  apply Energy.Graph.AnchorIsolation.realization_eq_of_augmented_positive
    Root.OriginalData.edges anchor (Root.OriginalData.node x) q (weight x) (mu x)
    (x 82) (gamma : ℝ) (nu : ℝ) (lam : ℝ) (ballSquared : ℝ)
  · exact IsolationCriterion.weights_nonnegative x hx
  · exact IsolationCriterion.mu_lower x hx
  · norm_num [gamma]
  · norm_num [nu]
  · exact href
  · exact hrods
  · exact hrefUnit
  · exact hunit
  · exact hwork q hq0
  · simpa [Energy.Graph.AnchorIsolation.anchorVariation, sqDist, sqNorm, vsub,
      ballSquared] using hball
  · have hm := IsolationCriterion.isolation_margin.le
    exact_mod_cast hm
  · intro hne
    have hp := IsolationCriterion.positive hcheck x hx
      (flatten (fun v => vsub (q v) (Root.OriginalData.node x v)))
      (flatten_ne_zero (Root.OriginalData.node x) q hq0 hne)
    rwa [matrix_augmented x q hq0] at hp

/-- The actual final eleven phase intervals imply the ball used above.
The proof treats these phases as independent real numbers. -/
theorem isolate_in_final_box
    (hcheck : IsolationCriterion.check = true)
    (x : Fin 157 → ℝ) (hx : Root.OriginalData.Box x)
    (href : ∀ e, sqDist (Root.OriginalData.node x (Root.OriginalData.edges e).1)
      (Root.OriginalData.node x (Root.OriginalData.edges e).2) = x 82)
    (hrefUnit : ∀ a, sqNorm (Root.OriginalData.node x (anchor a)) = 1)
    (hwork : KKTWork x)
    (q : Fin 42 → Point) (hq0 : q 0 = Root.OriginalData.node x 0)
    (hrods : ∀ e, sqDist (q (Root.OriginalData.edges e).1)
      (q (Root.OriginalData.edges e).2) ≤ x 82)
    (u : Fin 11 → ℝ) (hu : Localization.PhaseBox u)
    (hanchors : ∀ a, q (anchor a) = Geometry.Circle.CirclePhaseBall.point (u a)) :
    q = Root.OriginalData.node x := by
  apply isolate_original hcheck x hx href hrefUnit hwork q hq0 hrods
  · intro a
    rw [hanchors a]
    simp [Geometry.Circle.CirclePhaseBall.point,sqNorm]
  · have h := Localization.final_box_in_ball x hx u hu
    simp_rw [hanchors]
    simpa [anchor, Root.OriginalData.anchors] using h.le

/-- Once the universally quantified final-box theorem is supplied, no
strictly smaller realization of the candidate's rods is possible. -/
theorem no_smaller_in_final_box
    (hcheck : IsolationCriterion.check = true)
    (x : Fin 157 → ℝ) (hx : Root.OriginalData.Box x)
    (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hsr : s < r) (ht : x 82 = r^2)
    (href : ∀ e, sqDist (Root.OriginalData.node x (Root.OriginalData.edges e).1)
      (Root.OriginalData.node x (Root.OriginalData.edges e).2) = x 82)
    (hrefUnit : ∀ a, sqNorm (Root.OriginalData.node x (anchor a)) = 1)
    (hwork : KKTWork x)
    (q : Fin 42 → Point) (hq0 : q 0 = Root.OriginalData.node x 0)
    (hrods : ∀ e, sqDist (q (Root.OriginalData.edges e).1)
      (q (Root.OriginalData.edges e).2) ≤ s^2)
    (u : Fin 11 → ℝ) (hu : Localization.PhaseBox u)
    (hanchors : ∀ a, q (anchor a) = Geometry.Circle.CirclePhaseBall.point (u a)) : False := by
  have hsq : s^2 < r^2 := (sq_lt_sq₀ hs hr).2 hsr
  have hle : ∀ e, sqDist (q (Root.OriginalData.edges e).1)
      (q (Root.OriginalData.edges e).2) ≤ x 82 := by
    intro e
    rw [ht]
    exact (hrods e).trans hsq.le
  have he := isolate_in_final_box hcheck x hx href hrefUnit hwork q hq0 hle u hu hanchors
  have hbound := hrods (0 : Fin 63)
  rw [he,href,ht] at hbound
  linarith

end DiskCovering.N17.Lower.Candidate
