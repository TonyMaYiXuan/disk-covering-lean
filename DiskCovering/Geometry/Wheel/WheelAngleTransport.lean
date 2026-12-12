module

public import DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking
public import DiskCovering.Geometry.Wheel.FiniteWheelArea

@[expose] public section

/-!
Coordinate geometry to the finite wheel area theorem.

The input table contains actual points and boundary half-arcs. All four
angle families are defined from those points; their domains, Gram identities,
central packing inequality and side-angle budget are proved here. The
geometric interface has determinant signs and separation of genuine positive
cones, not supplied angles, an angle sum, a winding assertion, or an area bound.
-/

namespace DiskCovering.Geometry.Wheel.WheelAngleTransport
open DiskCovering.Geometry.Basic (blend cross sqNorm vadd vsmul vsub)

open Basic.VectorAngle FiniteComplex.FiniteSectorPacking DiskCovering.Geometry.Wheel.FiniteWheelArea DiskCovering.Geometry.Wheel.WheelTriangleGeometry
open scoped BigOperators
noncomputable section

structure WheelPoints (k : ℕ) where
  central : Point
  inner : Fin k → Point
  boundary : Fin k → Point
  ring : Fin k → Point
  arcMid : Fin k → Point
  halfArc : Fin k → ℝ

def WheelPoints.withAngles {k : ℕ} (P : WheelPoints k) (hk : 0 < k) : WheelData k where
  central := P.central
  inner := P.inner
  boundary := P.boundary
  ring := P.ring
  arcMid := P.arcMid
  halfArc := P.halfArc
  epsilon := fun i => angle (vsub (P.inner i) P.central)
    (vsub (P.inner (nextIndex hk i)) P.central)
  alpha := fun i => angle (vsub (P.boundary i) (P.ring i))
    (vsub (P.boundary (nextIndex hk i)) (P.ring i))
  beta := fun i => angle (vsub (P.inner i) (P.ring i))
    (vsub (P.boundary i) (P.ring i))
  gamma := fun i => angle (vsub (P.inner (nextIndex hk i)) (P.ring i))
    (vsub (P.boundary (nextIndex hk i)) (P.ring i))

def FourRays (u v w z : Point) : Prop :=
  (0 < cross u v ∧ 0 < cross v w ∧ 0 < cross w z ∧ 0 < cross z u) ∨
  (cross u v < 0 ∧ cross v w < 0 ∧ cross w z < 0 ∧ cross z u < 0)

theorem fourRays_angle_sum {u v w z : Point} (h : FourRays u v w z) :
    angle u v + angle v w + angle w z + angle z u = 2 * Real.pi := by
  rcases h with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · exact four_angles_eq_two_pi h0 h1 h2 h3
  · exact four_angles_eq_two_pi_of_cross_neg h0 h1 h2 h3

/-- All fields are actual coordinate or covering facts. In particular,
`central_cones` can be supplied by uniqueness of the intersection of a
positive ray with two supporting Voronoi edges. -/
structure CoordinateGeometry {k : ℕ} (P : WheelPoints k) (hk : 0 < k) (r : ℝ) : Prop where
  central_cross : ∀ i, cross (vsub (P.inner i) P.central)
    (vsub (P.inner (nextIndex hk i)) P.central) ≠ 0
  central_cones : ∀ i j, i ≠ j → ∀ w,
    PositiveCone (vsub (P.inner i) P.central)
      (vsub (P.inner (nextIndex hk i)) P.central) w →
    PositiveCone (vsub (P.inner j) P.central)
      (vsub (P.inner (nextIndex hk j)) P.central) w → False
  outer_rays : ∀ i, FourRays
    (vsub (P.inner i) (P.ring i))
    (vsub (P.inner (nextIndex hk i)) (P.ring i))
    (vsub (P.boundary (nextIndex hk i)) (P.ring i))
    (vsub (P.boundary i) (P.ring i))
  halfArc_mem : ∀ i, P.halfArc i ∈ Set.Icc (0 : ℝ) (Real.pi / 2)
  halfArc_sum : (∑ i, P.halfArc i) = Real.pi
  shared_left : ∀ i, sqDist (P.inner i) P.central = sqDist (P.inner i) (P.ring i)
  shared_right : ∀ i, sqDist (P.inner (nextIndex hk i)) P.central =
    sqDist (P.inner (nextIndex hk i)) (P.ring i)
  arcMid_unit : ∀ i, sqNorm (P.arcMid i) = 1
  boundary_plus : ∀ i, P.boundary i = arcPlus (P.arcMid i) (P.halfArc i)
  boundary_minus : ∀ i, P.boundary (nextIndex hk i) = arcMinus (P.arcMid i) (P.halfArc i)
  ring_normalized : ∀ i, sqNorm (P.ring i) ≤ 1 - r ^ 2
  inner_strict : ∀ i, sqDist (P.inner i) P.central < r ^ 2
  inner_ring : ∀ i, sqDist (P.inner i) (P.ring i) ≤ r ^ 2
  next_inner_ring : ∀ i, sqDist (P.inner (nextIndex hk i)) (P.ring i) ≤ r ^ 2
  boundary_ring : ∀ i, sqDist (P.boundary i) (P.ring i) ≤ r ^ 2
  next_boundary_ring : ∀ i, sqDist (P.boundary (nextIndex hk i)) (P.ring i) ≤ r ^ 2

theorem local_angle_budget {k : ℕ} {P : WheelPoints k} {hk : 0 < k} {r : ℝ}
    (G : CoordinateGeometry P hk r) (i : Fin k) :
    (P.withAngles hk).epsilon i + (P.withAngles hk).alpha i +
      (P.withAngles hk).beta i + (P.withAngles hk).gamma i = 2 * Real.pi := by
  have h := fourRays_angle_sum (G.outer_rays i)
  have hshared := angle_eq_of_shared_equidistance (G.shared_left i) (G.shared_right i)
  rw [← hshared, angle_symm (vsub (P.boundary (nextIndex hk i)) (P.ring i))
      (vsub (P.boundary i) (P.ring i)),
    angle_symm (vsub (P.boundary i) (P.ring i)) (vsub (P.inner i) (P.ring i))] at h
  change angle (vsub (P.inner i) P.central) (vsub (P.inner (nextIndex hk i)) P.central) +
    angle (vsub (P.boundary i) (P.ring i))
      (vsub (P.boundary (nextIndex hk i)) (P.ring i)) +
    angle (vsub (P.inner i) (P.ring i)) (vsub (P.boundary i) (P.ring i)) +
    angle (vsub (P.inner (nextIndex hk i)) (P.ring i))
      (vsub (P.boundary (nextIndex hk i)) (P.ring i)) = 2 * Real.pi
  linarith

/-- The exact bridge from point geometry to the finite area reduction.
There are no angular conclusions among its hypotheses. -/
theorem toWheelGeometry {k : ℕ} {P : WheelPoints k} {hk : 0 < k} {r : ℝ}
    (G : CoordinateGeometry P hk r) : WheelGeometry (P.withAngles hk) hk r := by
  refine {
    epsilon_mem := fun i => angle_mem_Icc _ _
    epsilon_nondegenerate := ?_
    alpha_mem := fun i => angle_mem_Icc _ _
    beta_mem := fun i => angle_mem_Icc _ _
    gamma_mem := fun i => angle_mem_Icc _ _
    halfArc_mem := G.halfArc_mem
    epsilon_sum_le := ?_
    halfArc_sum := G.halfArc_sum
    side_angle_sum := ?_
    inner_gram := fun i => gram _ _
    alpha_gram := fun i => gram _ _
    beta_gram := fun i => gram _ _
    gamma_gram := fun i => gram _ _
    shared_left := G.shared_left
    shared_right := G.shared_right
    arcMid_unit := G.arcMid_unit
    boundary_plus := G.boundary_plus
    boundary_minus := G.boundary_minus
    ring_normalized := G.ring_normalized
    inner_strict := G.inner_strict
    inner_ring := G.inner_ring
    next_inner_ring := G.next_inner_ring
    boundary_ring := G.boundary_ring
    next_boundary_ring := G.next_boundary_ring }
  · exact ⟨⟨0, hk⟩, angle_pos_lt_pi_of_cross_ne (G.central_cross ⟨0, hk⟩)⟩
  · exact angle_sum_le_two_pi hk
      (fun i => vsub (P.inner i) P.central)
      (fun i => vsub (P.inner (nextIndex hk i)) P.central)
      G.central_cross G.central_cones
  · have hsum : (∑ i, ((P.withAngles hk).epsilon i + (P.withAngles hk).alpha i +
        (P.withAngles hk).beta i + (P.withAngles hk).gamma i)) =
        (k : ℝ) * (2 * Real.pi) := by
      calc
        _ = ∑ i : Fin k, (2 * Real.pi) := by
          apply Finset.sum_congr rfl
          intro i _
          exact local_angle_budget G i
        _ = _ := by simp
    simp only [Finset.sum_add_distrib] at hsum
    linarith

/-- An open-segment ray separation statement, expressed in the original
point coordinates, discharges `central_cones`. -/
theorem positiveCones_disjoint_of_open_edge_rays
    {o p q p' q' : Point}
    (hsep : ∀ a b s t : ℝ, a ∈ Set.Ioo (0 : ℝ) 1 → b ∈ Set.Ioo (0 : ℝ) 1 →
      0 < s → 0 < t →
      vsmul s (vsub (blend a p q) o) ≠ vsmul t (vsub (blend b p' q') o)) :
    ∀ w, PositiveCone (vsub p o) (vsub q o) w →
      PositiveCone (vsub p' o) (vsub q' o) w → False := by
  intro w hfirst hsecond
  obtain ⟨a, s, ha, hs, hw⟩ := positiveCone_as_open_segment hfirst
  obtain ⟨b, t, hb, ht, hw'⟩ := positiveCone_as_open_segment hsecond
  have hblend (x y : Point) (a : ℝ) :
      vadd (vsmul a (vsub x o)) (vsmul (1 - a) (vsub y o)) =
        vsub (blend a x y) o := by
    unfold vadd vsmul vsub blend
    ext <;> ring
  rw [hblend] at hw hw'
  exact hsep a b s t ha hb hs ht (hw.symm.trans hw')

end
end DiskCovering.Geometry.Wheel.WheelAngleTransport
