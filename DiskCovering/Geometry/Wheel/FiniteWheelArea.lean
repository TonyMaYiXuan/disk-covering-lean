module

public import DiskCovering.Geometry.Wheel.WheelTriangleGeometry

@[expose] public section

/-!

Finite wheel area reduction using actual points, actual determinant triangle
areas, and actual circle-arc endpoints. `WheelGeometry` records local geometric
facts and an angular packing bound that must be extracted from the real clipped Voronoi
diagram. It does not contain a lower-bound conclusion, an area upper bound,
an optimization theorem, or a supplied concavity/derivative assertion.

The module proves totalArea < pi for a strictly smaller normalized wheel.
An independent signed-area telescoping identity proves pi <= totalArea,
without any measure/partition theorem. Thus the finite geometry is impossible.
The remaining global bridge is to extract this finite geometry from every
purported covering in the relevant wheel class; that step is not asserted here.

-/

namespace DiskCovering.Geometry.Wheel.FiniteWheelArea
open DiskCovering.Geometry.Basic (cross dot length sqNorm vsub)

open scoped BigOperators
open DiskCovering.Geometry.Wheel.WheelAreaCalculus DiskCovering.Geometry.Wheel.WheelPriceSupport DiskCovering.Geometry.Wheel.WheelAnchor DiskCovering.Geometry.Wheel.WheelTriangleGeometry
noncomputable section

theorem sin_concaveOn : ConcaveOn ℝ (Set.Icc (0 : ℝ) Real.pi) Real.sin := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    Real.continuous_sin.continuousOn
    (fun a _ => (Real.hasDerivAt_sin a).hasDerivWithinAt)
    (fun a _ => (Real.hasDerivAt_cos a).hasDerivWithinAt)
  intro a ha
  have ha' : 0 < a ∧ a < Real.pi := by simpa only [interior_Icc, Set.mem_Ioo] using ha
  exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi ha'.1.le ha'.2.le)

theorem sin_le_tangent {a x : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) Real.pi) (hx : x ∈ Set.Icc (0 : ℝ) Real.pi) :
    Real.sin x ≤ Real.sin a + Real.cos a * (x - a) := by
  by_cases hright : a < x
  · have hs := sin_concaveOn.slope_le_of_hasDerivAt ha hx hright (Real.hasDerivAt_sin a)
    rw [slope_def_field] at hs
    have hnum := (div_le_iff₀ (sub_pos.mpr hright)).mp hs
    linarith
  · by_cases hleft : x < a
    · have hs := sin_concaveOn.le_slope_of_hasDerivAt hx ha hleft (Real.hasDerivAt_sin a)
      rw [slope_def_field] at hs
      have hnum := (le_div_iff₀ (sub_pos.mpr hleft)).mp hs
      nlinarith
    · have heq : x = a := le_antisymm (le_of_not_gt hright) (le_of_not_gt hleft)
      rw [heq]
      simp

theorem sum_sin_le_tangent {k : ℕ} (x : Fin k → ℝ) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) Real.pi)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) Real.pi) :
    (∑ i, Real.sin (x i)) ≤ (k : ℝ) * Real.sin a +
      Real.cos a * ((∑ i, x i) - (k : ℝ) * a) := by
  calc
    _ ≤ ∑ i, (Real.sin a + Real.cos a * (x i - a)) :=
      Finset.sum_le_sum (fun i _ => sin_le_tangent ha (hx i))
    _ = _ := by
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum]
      ring

def nextIndex {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩

theorem nextIndex_bijective {k : ℕ} (hk : 0 < k) :
    Function.Bijective (nextIndex hk) := by
  constructor
  · intro i j h
    have hiLt := i.isLt
    have hjLt := j.isLt
    apply Fin.ext
    have hv := congrArg Fin.val h
    change (i.val + 1) % k = (j.val + 1) % k at hv
    by_cases hi : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt hi] at hv
      by_cases hj : j.val + 1 < k
      · rw [Nat.mod_eq_of_lt hj] at hv
        omega
      · have hj' : j.val + 1 = k := by omega
        rw [hj', Nat.mod_self] at hv
        omega
    · have hi' : i.val + 1 = k := by omega
      rw [hi', Nat.mod_self] at hv
      by_cases hj : j.val + 1 < k
      · rw [Nat.mod_eq_of_lt hj] at hv
        omega
      · have hj' : j.val + 1 = k := by omega
        omega
  · intro j
    have hjLt := j.isLt
    by_cases hj : j.val = 0
    · refine ⟨⟨k - 1, by omega⟩, ?_⟩
      apply Fin.ext
      change ((k - 1) + 1) % k = j.val
      rw [show k - 1 + 1 = k by omega, Nat.mod_self, hj]
    · refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
      apply Fin.ext
      change ((j.val - 1) + 1) % k = j.val
      rw [show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]

theorem sum_nextIndex {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ) :
    (∑ i, f (nextIndex hk i)) = ∑ i, f i := by
  exact Equiv.sum_comp (Equiv.ofBijective (nextIndex hk) (nextIndex_bijective hk)) f

/-- Actual finite point data. The angular fields are tied to the same point
vectors by Gram identities in `WheelGeometry`. -/
structure WheelData (k : ℕ) where
  central : Point
  inner : Fin k → Point
  boundary : Fin k → Point
  ring : Fin k → Point
  arcMid : Fin k → Point
  epsilon : Fin k → ℝ
  alpha : Fin k → ℝ
  beta : Fin k → ℝ
  gamma : Fin k → ℝ
  halfArc : Fin k → ℝ

namespace WheelData

def innerArea {k : ℕ} (D : WheelData k) (hk : 0 < k) : ℝ :=
  ∑ i, triangleArea D.central (D.inner i) (D.inner (nextIndex hk i))

def sharedArea {k : ℕ} (D : WheelData k) (hk : 0 < k) : ℝ :=
  ∑ i, triangleArea (D.ring i) (D.inner i) (D.inner (nextIndex hk i))

def sideArea {k : ℕ} (D : WheelData k) (hk : 0 < k) : ℝ :=
  ∑ i, (triangleArea (D.ring i) (D.inner i) (D.boundary i) +
    triangleArea (D.ring i) (D.inner (nextIndex hk i)) (D.boundary (nextIndex hk i)))

def curvedArea {k : ℕ} (D : WheelData k) : ℝ :=
  ∑ i, DiskCovering.Geometry.Wheel.WheelTriangleGeometry.arcContribution (D.arcMid i) (D.halfArc i) (D.ring i)

def totalArea {k : ℕ} (D : WheelData k) (hk : 0 < k) : ℝ :=
  D.innerArea hk + D.sharedArea hk + D.sideArea hk + D.curvedArea

def signedTotalArea {k : ℕ} (D : WheelData k) (hk : 0 < k) : ℝ :=
  ∑ i, (-signedTriangleArea D.central (D.inner i) (D.inner (nextIndex hk i)) +
    signedTriangleArea (D.ring i) (D.inner i) (D.inner (nextIndex hk i)) -
    signedTriangleArea (D.ring i) (D.inner i) (D.boundary i) +
    signedTriangleArea (D.ring i) (D.inner (nextIndex hk i)) (D.boundary (nextIndex hk i)) +
    DiskCovering.Geometry.Wheel.WheelTriangleGeometry.arcContribution (D.arcMid i) (D.halfArc i) (D.ring i))

end WheelData

/-- The finite facts required of a real normalized Voronoi wheel.
All distances and angles refer to the explicit points in `D`. The strict
covering slack is required only at the central polygon's vertices; the other
pieces use weak target-radius containment. -/
structure WheelGeometry {k : ℕ} (D : WheelData k) (hk : 0 < k) (r : ℝ) : Prop where
  epsilon_mem : ∀ i, D.epsilon i ∈ Set.Icc (0 : ℝ) Real.pi
  epsilon_nondegenerate : ∃ i, 0 < D.epsilon i ∧ D.epsilon i < Real.pi
  alpha_mem : ∀ i, D.alpha i ∈ Set.Icc (0 : ℝ) Real.pi
  beta_mem : ∀ i, D.beta i ∈ Set.Icc (0 : ℝ) Real.pi
  gamma_mem : ∀ i, D.gamma i ∈ Set.Icc (0 : ℝ) Real.pi
  halfArc_mem : ∀ i, D.halfArc i ∈ Set.Icc (0 : ℝ) (Real.pi / 2)
  epsilon_sum_le : (∑ i, D.epsilon i) ≤ 2 * Real.pi
  halfArc_sum : (∑ i, D.halfArc i) = Real.pi
  side_angle_sum : (∑ i, D.beta i) + (∑ i, D.gamma i) =
    2 * (k : ℝ) * Real.pi - (∑ i, D.epsilon i) - (∑ i, D.alpha i)
  inner_gram : ∀ i,
    dot (vsub (D.inner i) D.central) (vsub (D.inner (nextIndex hk i)) D.central) =
      length (vsub (D.inner i) D.central) *
        length (vsub (D.inner (nextIndex hk i)) D.central) * Real.cos (D.epsilon i)
  alpha_gram : ∀ i,
    dot (vsub (D.boundary i) (D.ring i))
        (vsub (D.boundary (nextIndex hk i)) (D.ring i)) =
      length (vsub (D.boundary i) (D.ring i)) *
        length (vsub (D.boundary (nextIndex hk i)) (D.ring i)) * Real.cos (D.alpha i)
  beta_gram : ∀ i,
    dot (vsub (D.inner i) (D.ring i)) (vsub (D.boundary i) (D.ring i)) =
      length (vsub (D.inner i) (D.ring i)) *
        length (vsub (D.boundary i) (D.ring i)) * Real.cos (D.beta i)
  gamma_gram : ∀ i,
    dot (vsub (D.inner (nextIndex hk i)) (D.ring i))
        (vsub (D.boundary (nextIndex hk i)) (D.ring i)) =
      length (vsub (D.inner (nextIndex hk i)) (D.ring i)) *
        length (vsub (D.boundary (nextIndex hk i)) (D.ring i)) * Real.cos (D.gamma i)
  shared_left : ∀ i, sqDist (D.inner i) D.central = sqDist (D.inner i) (D.ring i)
  shared_right : ∀ i, sqDist (D.inner (nextIndex hk i)) D.central =
    sqDist (D.inner (nextIndex hk i)) (D.ring i)
  arcMid_unit : ∀ i, sqNorm (D.arcMid i) = 1
  boundary_plus : ∀ i, D.boundary i = arcPlus (D.arcMid i) (D.halfArc i)
  boundary_minus : ∀ i, D.boundary (nextIndex hk i) = arcMinus (D.arcMid i) (D.halfArc i)
  ring_normalized : ∀ i, sqNorm (D.ring i) ≤ 1 - r ^ 2
  inner_strict : ∀ i, sqDist (D.inner i) D.central < r ^ 2
  inner_ring : ∀ i, sqDist (D.inner i) (D.ring i) ≤ r ^ 2
  next_inner_ring : ∀ i, sqDist (D.inner (nextIndex hk i)) (D.ring i) ≤ r ^ 2
  boundary_ring : ∀ i, sqDist (D.boundary i) (D.ring i) ≤ r ^ 2
  next_boundary_ring : ∀ i, sqDist (D.boundary (nextIndex hk i)) (D.ring i) ≤ r ^ 2

/-- Exact cyclic cancellation of the signed finite expression. Only the
actual arc endpoints and the half-arc sum are used. -/
theorem signedTotalArea_eq_pi {k : ℕ} {D : WheelData k} {hk : 0 < k} {r : ℝ}
    (G : WheelGeometry D hk r) : D.signedTotalArea hk = Real.pi := by
  have hc := sum_nextIndex hk (fun i => cross D.central (D.inner i))
  have hs := sum_nextIndex hk (fun i => cross (D.inner i) (D.boundary i))
  calc
    _ = ∑ i, (D.halfArc i +
        (cross D.central (D.inner (nextIndex hk i)) - cross D.central (D.inner i) +
          cross (D.inner (nextIndex hk i)) (D.boundary (nextIndex hk i)) -
          cross (D.inner i) (D.boundary i)) / 2) := by
      apply Finset.sum_congr rfl
      intro i _
      exact signed_cell_identity (G.boundary_plus i) (G.boundary_minus i)
    _ = (∑ i, D.halfArc i) +
        ((∑ i, cross D.central (D.inner (nextIndex hk i))) -
          (∑ i, cross D.central (D.inner i)) +
          (∑ i, cross (D.inner (nextIndex hk i)) (D.boundary (nextIndex hk i))) -
          (∑ i, cross (D.inner i) (D.boundary i))) / 2 := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib]
    _ = Real.pi := by rw [hc, hs, G.halfArc_sum]; ring

/-- Absolute triangle areas dominate every signed triangle term separately;
no orientation or polygon-containment premise is needed for this inequality. -/
theorem signedTotalArea_le_totalArea {k : ℕ} (D : WheelData k) (hk : 0 < k) :
    D.signedTotalArea hk ≤ D.totalArea hk := by
  calc
    _ ≤ ∑ i, (triangleArea D.central (D.inner i) (D.inner (nextIndex hk i)) +
        triangleArea (D.ring i) (D.inner i) (D.inner (nextIndex hk i)) +
        triangleArea (D.ring i) (D.inner i) (D.boundary i) +
        triangleArea (D.ring i) (D.inner (nextIndex hk i)) (D.boundary (nextIndex hk i)) +
        DiskCovering.Geometry.Wheel.WheelTriangleGeometry.arcContribution (D.arcMid i) (D.halfArc i) (D.ring i)) := by
      apply Finset.sum_le_sum
      intro i _
      have h0 := neg_signedTriangleArea_le D.central (D.inner i) (D.inner (nextIndex hk i))
      have h1 := signedTriangleArea_le (D.ring i) (D.inner i) (D.inner (nextIndex hk i))
      have h2 := neg_signedTriangleArea_le (D.ring i) (D.inner i) (D.boundary i)
      have h3 := signedTriangleArea_le (D.ring i) (D.inner (nextIndex hk i))
        (D.boundary (nextIndex hk i))
      linarith
    _ = D.totalArea hk := by
      unfold WheelData.totalArea WheelData.innerArea WheelData.sharedArea
        WheelData.sideArea WheelData.curvedArea
      simp only [Finset.sum_add_distrib]
      ring

theorem pi_le_totalArea {k : ℕ} {D : WheelData k} {hk : 0 < k} {r : ℝ}
    (G : WheelGeometry D hk r) : Real.pi ≤ D.totalArea hk := by
  rw [← signedTotalArea_eq_pi G]
  exact signedTotalArea_le_totalArea D hk

theorem inner_pair_area_lt {k : ℕ} {D : WheelData k} {hk : 0 < k} {r t : ℝ}
    (hr0 : 0 < r) (ht0 : 0 ≤ t) (hthi : t ≤ Real.pi / 6)
    (hkt : (k : ℝ) * t = Real.pi) (G : WheelGeometry D hk r) :
    D.innerArea hk + D.sharedArea hk < (k : ℝ) * r ^ 2 * Real.sin (2 * t) +
      r ^ 2 * Real.cos (2 * t) * ((∑ i, D.epsilon i) - 2 * Real.pi) := by
  have hshared : D.sharedArea hk = D.innerArea hk := by
    apply Finset.sum_congr rfl
    intro i _
    exact (triangleArea_eq_of_shared_equidistance (G.shared_left i) (G.shared_right i)).symm
  have hterms (i : Fin k) : triangleArea D.central (D.inner i) (D.inner (nextIndex hk i)) ≤
      r ^ 2 * Real.sin (D.epsilon i) / 2 :=
    triangleArea_le_of_radius hr0.le (G.epsilon_mem i).1 (G.epsilon_mem i).2
      (G.inner_strict i).le (G.inner_strict (nextIndex hk i)).le (G.inner_gram i)
  obtain ⟨j, hj0, hjpi⟩ := G.epsilon_nondegenerate
  have hj : triangleArea D.central (D.inner j) (D.inner (nextIndex hk j)) <
      r ^ 2 * Real.sin (D.epsilon j) / 2 :=
    triangleArea_lt_of_strict_radius hr0 hj0 hjpi (G.inner_strict j)
      (G.inner_strict (nextIndex hk j)).le (G.inner_gram j)
  have hstrict : D.innerArea hk < ∑ i, r ^ 2 * Real.sin (D.epsilon i) / 2 := by
    exact Finset.sum_lt_sum (fun i _ => hterms i) ⟨j, Finset.mem_univ j, hj⟩
  have hmean : (∑ i, Real.sin (D.epsilon i)) ≤ (k : ℝ) * Real.sin (2 * t) +
      Real.cos (2 * t) * ((∑ i, D.epsilon i) - 2 * Real.pi) := by
    have h := sum_sin_le_tangent (a := 2 * t) D.epsilon
      ⟨by linarith, by linarith [Real.pi_pos]⟩ G.epsilon_mem
    have hsum : (k : ℝ) * (2 * t) = 2 * Real.pi := by nlinarith [hkt]
    rwa [hsum] at h
  have hweighted : (∑ i, r ^ 2 * Real.sin (D.epsilon i) / 2) ≤
      ((k : ℝ) * r ^ 2 * Real.sin (2 * t) +
        r ^ 2 * Real.cos (2 * t) * ((∑ i, D.epsilon i) - 2 * Real.pi)) / 2 := by
    calc
      _ = r ^ 2 / 2 * (∑ i, Real.sin (D.epsilon i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ r ^ 2 / 2 * ((k : ℝ) * Real.sin (2 * t) +
          Real.cos (2 * t) * ((∑ i, D.epsilon i) - 2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hmean (by positivity)
      _ = _ := by ring
  rw [hshared]
  linarith [hstrict, hweighted]

theorem side_area_le {k : ℕ} {D : WheelData k} {hk : 0 < k} {r t : ℝ}
    (hr0 : 0 ≤ r) (ht0 : 0 ≤ t) (hthi : t ≤ Real.pi / 6)
    (hkt : (k : ℝ) * t = Real.pi)
    (hroot : r * (1 + 2 * Real.cos (2 * t)) = 1) (G : WheelGeometry D hk r) :
    D.sideArea hk ≤ (k : ℝ) * r ^ 2 * Real.sin (Real.pi - 4 * t) +
      priceLambda r * (8 * Real.pi - (∑ i, D.epsilon i) - (∑ i, D.alpha i)) := by
  let b0 := Real.pi - 4 * t
  have hb0 : b0 ∈ Set.Icc (0 : ℝ) Real.pi := by
    dsimp [b0]
    constructor <;> linarith [Real.pi_pos]
  have hbeta := sum_sin_le_tangent D.beta hb0 G.beta_mem
  have hgamma := sum_sin_le_tangent D.gamma hb0 G.gamma_mem
  have hdeviation : (∑ i, D.beta i) + (∑ i, D.gamma i) - 2 * (k : ℝ) * b0 =
      8 * Real.pi - (∑ i, D.epsilon i) - (∑ i, D.alpha i) := by
    dsimp [b0]
    nlinarith [G.side_angle_sum, hkt]
  have hsin : (∑ i, Real.sin (D.beta i)) + (∑ i, Real.sin (D.gamma i)) ≤
      2 * (k : ℝ) * Real.sin b0 + Real.cos b0 * (8 * Real.pi - (∑ i, D.epsilon i) - (∑ i, D.alpha i)) := by
    calc
      _ ≤ ((k : ℝ) * Real.sin b0 + Real.cos b0 * ((∑ i, D.beta i) - (k : ℝ) * b0)) +
          ((k : ℝ) * Real.sin b0 + Real.cos b0 * ((∑ i, D.gamma i) - (k : ℝ) * b0)) :=
        add_le_add hbeta hgamma
      _ = 2 * (k : ℝ) * Real.sin b0 + Real.cos b0 *
          ((∑ i, D.beta i) + (∑ i, D.gamma i) - 2 * (k : ℝ) * b0) := by ring
      _ = _ := by rw [hdeviation]
  have hside : D.sideArea hk ≤ r ^ 2 / 2 *
      ((∑ i, Real.sin (D.beta i)) + (∑ i, Real.sin (D.gamma i))) := by
    calc
      _ ≤ ∑ i, (r ^ 2 * Real.sin (D.beta i) / 2 + r ^ 2 * Real.sin (D.gamma i) / 2) := by
        apply Finset.sum_le_sum
        intro i _
        exact add_le_add
          (triangleArea_le_of_radius hr0 (G.beta_mem i).1 (G.beta_mem i).2
            (G.inner_ring i) (G.boundary_ring i) (G.beta_gram i))
          (triangleArea_le_of_radius hr0 (G.gamma_mem i).1 (G.gamma_mem i).2
            (G.next_inner_ring i) (G.next_boundary_ring i) (G.gamma_gram i))
      _ = _ := by
        simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]; ring
  have hweighted := hside.trans (mul_le_mul_of_nonneg_left hsin (by positivity))
  have hlambda : r ^ 2 * Real.cos b0 / 2 = priceLambda r := anchor_lambda hroot
  have heq : r ^ 2 / 2 * (2 * (k : ℝ) * Real.sin b0 +
      Real.cos b0 * (8 * Real.pi - (∑ i, D.epsilon i) - (∑ i, D.alpha i))) =
      (k : ℝ) * r ^ 2 * Real.sin b0 + priceLambda r *
        (8 * Real.pi - (∑ i, D.epsilon i) - (∑ i, D.alpha i)) := by
    calc
      _ = (k : ℝ) * r ^ 2 * Real.sin b0 + (r ^ 2 * Real.cos b0 / 2) *
          (8 * Real.pi - (∑ i, D.epsilon i) - (∑ i, D.alpha i)) := by ring
      _ = _ := by rw [hlambda]
  exact hweighted.trans_eq heq

theorem curved_area_le {k : ℕ} {D : WheelData k} {hk : 0 < k} {r t : ℝ}
    (hrlo : (789 : ℝ) / 2000 ≤ r) (hrhalf : r < 1 / 2)
    (ht0 : 0 ≤ t) (hthi : t ≤ Real.pi / 6) (hkt : (k : ℝ) * t = Real.pi)
    (hroot : r * (1 + 2 * Real.cos (2 * t)) = 1) (G : WheelGeometry D hk r) :
    D.curvedArea ≤ (k : ℝ) * curvedSector r (6 * t) +
      priceLambda r * ((∑ i, D.alpha i) - 6 * Real.pi) := by
  calc
    _ ≤ ∑ i, (curvedSector r (6 * t) + priceLambda r * (D.alpha i - 6 * t) +
        priceMu r * (D.halfArc i - t)) := by
      apply Finset.sum_le_sum
      intro i _
      exact DiskCovering.Geometry.Wheel.WheelTriangleGeometry.arcContribution_le_regular_support hrlo hrhalf ht0 hthi hroot
        (G.alpha_mem i).1 (G.alpha_mem i).2 (G.halfArc_mem i).1 (G.halfArc_mem i).2
        (G.arcMid_unit i) (G.boundary_plus i) (G.boundary_minus i) (G.ring_normalized i)
        (G.boundary_ring i) (G.next_boundary_ring i) (G.alpha_gram i)
    _ = (k : ℝ) * curvedSector r (6 * t) +
        priceLambda r * ((∑ i, D.alpha i) - 6 * ((k : ℝ) * t)) +
        priceMu r * ((∑ i, D.halfArc i) - (k : ℝ) * t) := by
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum]
      ring
    _ = _ := by rw [G.halfArc_sum, hkt]; ring

/-- Full finite area estimate. The input is actual geometric data and local
covering/angle identities. The central angular input is only a packing
bound, not a once-around or winding assertion; no area inequality is among the assumptions. -/
theorem totalArea_lt_pi {k : ℕ} {D : WheelData k} {hk : 0 < k} {r t : ℝ}
    (hrlo : (789 : ℝ) / 2000 ≤ r) (hrhalf : r < 1 / 2)
    (ht0 : 0 ≤ t) (hthi : t ≤ Real.pi / 6) (hkt : (k : ℝ) * t = Real.pi)
    (hroot : r * (1 + 2 * Real.cos (2 * t)) = 1) (G : WheelGeometry D hk r) :
    D.totalArea hk < Real.pi := by
  have hr0 : 0 < r := by linarith
  have hi := inner_pair_area_lt hr0 ht0 hthi hkt G
  have hs := side_area_le hr0.le ht0 hthi hkt hroot G
  have hc := curved_area_le hrlo hrhalf ht0 hthi hkt hroot G
  have hidentity := congrArg (fun x : ℝ => (k : ℝ) * x)
    (anchor_area_identity ht0 hthi hroot)
  rw [hkt] at hidentity
  have hcoef : r ^ 2 * Real.cos (2 * t) - priceLambda r = (1 - 3 * r ^ 2) / 4 := by
    have hrmul := congrArg (fun x : ℝ => r * x) hroot
    unfold priceLambda
    nlinarith [hrmul]
  have hcoef0 : 0 ≤ r ^ 2 * Real.cos (2 * t) - priceLambda r := by
    rw [hcoef]
    have hsq := mul_pos (sub_pos.mpr hrhalf) (show 0 < r + 1 / 2 by linarith)
    nlinarith [hsq]
  have hcorrection := mul_nonpos_of_nonneg_of_nonpos hcoef0
    (sub_nonpos.mpr G.epsilon_sum_le)
  unfold WheelData.totalArea
  nlinarith [hi, hs, hc, hidentity, hcorrection]

/-- The finite actual geometry is impossible. A signed-area identity supplies
the lower bound; no measure decomposition or total-area equality is assumed. -/
theorem no_strict_wheel {k : ℕ} {D : WheelData k} {hk : 0 < k} {r t : ℝ}
    (hrlo : (789 : ℝ) / 2000 ≤ r) (hrhalf : r < 1 / 2)
    (ht0 : 0 ≤ t) (hthi : t ≤ Real.pi / 6) (hkt : (k : ℝ) * t = Real.pi)
    (hroot : r * (1 + 2 * Real.cos (2 * t)) = 1) (G : WheelGeometry D hk r) : False := by
  have h := totalArea_lt_pi hrlo hrhalf ht0 hthi hkt hroot G
  exact (not_lt_of_ge (pi_le_totalArea G)) h

/-- A wheel with a regular-ring candidate takes its half-angle from the
side count. The disk supplies the scalar threshold and its own root equation. -/
theorem no_strict_regular_wheel {k : ℕ} {D : WheelData k} {hk : 0 < k} {r : ℝ}
    (hk6 : 6 ≤ k) (hrlo : (789 : ℝ) / 2000 ≤ r) (hrhalf : r < 1 / 2)
    (hroot : r * (1 + 2 * Real.cos (2 * Real.pi / k)) = 1)
    (G : WheelGeometry D hk r) : False := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk6' : (6 : ℝ) ≤ k := by exact_mod_cast hk6
  have ht0 : 0 ≤ Real.pi / (k : ℝ) := div_nonneg Real.pi_pos.le hk0.le
  have hthi : Real.pi / (k : ℝ) ≤ Real.pi / 6 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hk6'
  have hkt : (k : ℝ) * (Real.pi / (k : ℝ)) = Real.pi := by
    field_simp [ne_of_gt hk0]
  exact no_strict_wheel hrlo hrhalf ht0 hthi hkt (by simpa only [mul_div_assoc] using hroot) G

end
end DiskCovering.Geometry.Wheel.FiniteWheelArea
