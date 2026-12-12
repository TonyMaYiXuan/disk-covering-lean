module

public import DiskCovering.N19.Lower.Energy.Scalar.BasicBounds
public import DiskCovering.N19.Lower.Energy.Scalar.StrictBudget
public import DiskCovering.N19.Lower.Geometry.SupportCapacityWitness
public import DiskCovering.Energy.SupportCapacity.ComplexVectorAngle
public import DiskCovering.N19.Lower.Geometry.TwoRodCapacity
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
Actual-input transport from RawCircle.  The support witness is the existing
faceWitness of the exact canonical face.  Its three Voronoi memberships give
all three rods, and the original responsibility endpoints give the frame.
No fresh circumcenter, point configuration, or independently chosen arc is
introduced.
-/

namespace DiskCovering.N19.Lower.Energy.Scalar.RawSupport
open Root (radius radius_pos)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le sqNorm vadd vsmul vsub)

open Classification.Model DiskCovering.Geometry.Wheel.WheelTriangleGeometry DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators
noncomputable section

def supportFace {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) : Face (raw.B + raw.I) :=
  canonicalFace (boundaryIndex raw.B raw.I (raw.supportOwner j))
    (raw.cycleSiteIndex j) (raw.cycleSiteIndex (raw.next j))

def witness {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) : Point :=
  raw.faceWitness (supportFace raw j)

theorem supportFace_mem {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    supportFace raw j ∈ raw.faces := raw.support_face j

theorem rho_sq_le {ρ : ℝ} (raw : RawCircle ρ) : ρ ^ 2 ≤ radius ^ 2 := by
  nlinarith [raw.radius_pos, raw.radius_lt, radius_pos]

/-- All rods are extracted from one true nearest triple.  The true
circumcenter and its full face membership remain available to later users. -/
theorem witness_rods {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    sqDist (witness raw j) (raw.boundarySite (raw.supportOwner j)) ≤ radius ^ 2 ∧
    sqDist (witness raw j) (raw.cycleNode j) ≤ radius ^ 2 ∧
    sqDist (witness raw j) (raw.cycleNode (raw.next j)) ≤ radius ^ 2 := by
  have hf := raw.face_witness (supportFace raw j) (supportFace_mem raw j)
  change nearestTripleAt raw.sites ρ (supportFace raw j) (witness raw j) at hf
  have hrod {i : Fin (raw.B + raw.I)} (hi : i ∈ faceVertices (supportFace raw j)) :
      sqDist (witness raw j) (raw.sites i) ≤ radius ^ 2 :=
    (cell_distance_le raw.covering (hf.cell hi)).trans (rho_sq_le raw)
  have hvertices : faceVertices (supportFace raw j) =
      {boundaryIndex raw.B raw.I (raw.supportOwner j), raw.cycleSiteIndex j,
        raw.cycleSiteIndex (raw.next j)} := by
    rw [supportFace, canonicalFace_vertices]
  exact ⟨hrod (by rw [hvertices]; simp), hrod (by rw [hvertices]; simp),
    hrod (by rw [hvertices]; simp)⟩

def arcAxis {ρ : ℝ} (raw : RawCircle ρ) (i : Fin raw.B) : Point :=
  unitPoint ((leftAngle raw.angles i + rightAngle raw.angles i) / 2)

theorem arcAxis_unit {ρ : ℝ} (raw : RawCircle ρ) (i : Fin raw.B) :
    sqNorm (arcAxis raw i) = 1 := by
  exact Real.cos_sq_add_sin_sq _

theorem arcPlus_unit (mid half : ℝ) :
    arcPlus (unitPoint mid) half = unitPoint (mid + half) := by
  apply Prod.ext <;>
    simp [arcPlus, unitPoint, vadd, vsmul, quarterTurn,
      Real.cos_add, Real.sin_add] <;> ring

theorem arcMinus_unit (mid half : ℝ) :
    arcMinus (unitPoint mid) half = unitPoint (mid - half) := by
  apply Prod.ext <;>
    simp [arcMinus, unitPoint, vsub, vsmul, quarterTurn,
      Real.cos_sub, Real.sin_sub] <;> ring

theorem arc_endpoints {ρ : ℝ} (raw : RawCircle ρ) (i : Fin raw.B) :
    arcPlus (arcAxis raw i) (Real.pi * raw.arc i) =
        unitPoint (rightAngle raw.angles i) ∧
      arcMinus (arcAxis raw i) (Real.pi * raw.arc i) =
        unitPoint (leftAngle raw.angles i) := by
  have hh : Real.pi * raw.arc i =
      (rightAngle raw.angles i - leftAngle raw.angles i) / 2 := by
    unfold Classification.Model.RawCircle.arc responsibility
    field_simp [Real.pi_ne_zero]
  simp only [arcAxis, arcPlus_unit, arcMinus_unit, hh]
  constructor <;> congr 1 <;> ring

theorem anchor_rods {ρ : ℝ} (raw : RawCircle ρ) (i : Fin raw.B) :
    sqDist (arcPlus (arcAxis raw i) (Real.pi * raw.arc i)) (raw.boundarySite i) ≤
        radius ^ 2 ∧
      sqDist (arcMinus (arcAxis raw i) (Real.pi * raw.arc i)) (raw.boundarySite i) ≤
        radius ^ 2 := by
  rw [(arc_endpoints raw i).1, (arc_endpoints raw i).2]
  exact ⟨(raw.anchor_right_bound i).trans (rho_sq_le raw),
    (raw.anchor_left_bound i).trans (rho_sq_le raw)⟩

theorem boundary_length_lower {ρ : ℝ} (raw : RawCircle ρ) (i : Fin raw.B) :
    radius * T (raw.arc i) ≤ length (raw.boundarySite i) := by
  have ha := anchor_rods raw i
  have h := arc_center_norm (arcAxis_unit raw i) ha.1 ha.2
  have he : DiskCovering.Energy.SupportCapacity.outerRadius radius (raw.arc i) = radius * T (raw.arc i) := by
    unfold T DiskCovering.Energy.SupportCapacity.outerRadius DiskCovering.Energy.SupportCapacity.radialRoot
    field_simp [radius_pos.ne']
  rwa [he] at h

theorem boundary_far {ρ : ℝ} (raw : RawCircle ρ) (i : Fin raw.B) :
    2 * radius < length (raw.boundarySite i) := by
  have h := boundary_length_lower raw i
  have hT := (DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds (DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw i)).1
  have hm := mul_pos radius_pos (show 0 < T (raw.arc i) - 2 by linarith)
  nlinarith

theorem witness_length_lower {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    radius * (T (raw.arc (raw.supportOwner j)) - 1) ≤ length (witness raw j) := by
  have ha := anchor_rods raw (raw.supportOwner j)
  exact DiskCovering.N19.Lower.Geometry.SupportCapacityWitness.witness_lower (arcAxis_unit raw _) radius_pos
    ha.1 ha.2 (witness_rods raw j).1

theorem witness_far {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    radius < length (witness raw j) := by
  have h := witness_length_lower raw j
  have hT := (DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds (DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw (raw.supportOwner j))).1
  have hm := mul_pos radius_pos
    (show 0 < T (raw.arc (raw.supportOwner j)) - 2 by linarith)
  nlinarith

theorem two_rods {w p c : Point}
    (hp : sqDist w p ≤ radius ^ 2) (hc : sqDist w c ≤ radius ^ 2) :
    sqDist p c ≤ (2 * radius) ^ 2 := by
  exact DiskCovering.N19.Lower.Geometry.TwoRodCapacity.two_rod radius_pos.le hc (by simpa only [sqDist_swap] using hp)

theorem endpoint_owner_rods {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    sqDist (raw.cycleNode j) (raw.boundarySite (raw.supportOwner j)) ≤
        (2 * radius) ^ 2 ∧
      sqDist (raw.cycleNode (raw.next j)) (raw.boundarySite (raw.supportOwner j)) ≤
        (2 * radius) ^ 2 := by
  have h := witness_rods raw j
  exact ⟨two_rods h.2.1 h.1, two_rods h.2.2 h.1⟩

private theorem support_radial_eq (a : ℝ) : DiskCovering.Energy.SupportCapacity.radialT radius a = T a := rfl

private theorem support_F_eq (a : ℝ) : DiskCovering.Energy.SupportCapacity.F radius a = F a := by
  simp only [DiskCovering.Energy.SupportCapacity.F, DiskCovering.Energy.SupportCapacity.basicCapacity, DiskCovering.Energy.SupportCapacity.profile,
    DiskCovering.Energy.SupportCapacity.BasicKind.shift, DiskCovering.Energy.SupportCapacity.BasicKind.span, Nat.cast_one,
    support_radial_eq, Classification.Model.F]

theorem edge_F {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    viewShare (raw.cycleNode j) (raw.cycleNode (raw.next j)) ≤
      F (raw.arc (raw.supportOwner j)) := by
  have hr := witness_rods raw j
  have ha := anchor_rods raw (raw.supportOwner j)
  have hT := (DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds (DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw (raw.supportOwner j))).1
  have hT' : 2 < DiskCovering.Energy.SupportCapacity.radialT radius (raw.arc (raw.supportOwner j)) := by
    rw [support_radial_eq]
    linarith
  have h := DiskCovering.N19.Lower.Geometry.SupportCapacityWitness.single (arcAxis_unit raw _) radius_pos
    hT' ha.1 ha.2 hr.1 hr.2.1 hr.2.2
  simpa only [support_F_eq] using h

theorem edge_J {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k)
    (hsmall : length (raw.cycleNode j) ≤ radius ∨
      length (raw.cycleNode (raw.next j)) ≤ radius) :
    T (raw.arc (raw.supportOwner j)) ≤ 3 ∧
      viewShare (raw.cycleNode j) (raw.cycleNode (raw.next j)) ≤
        (F (raw.arc (raw.supportOwner j)) +
          Real.arccos ((T (raw.arc (raw.supportOwner j)) - 1) / 2) / Real.pi) / 2 := by
  have hr := witness_rods raw j
  have ha := anchor_rods raw (raw.supportOwner j)
  have hT := (DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds (DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw (raw.supportOwner j))).1
  have hT' : (5 / 2 : ℝ) ≤ DiskCovering.Energy.SupportCapacity.radialT radius (raw.arc (raw.supportOwner j)) := by
    simpa only [support_radial_eq] using hT
  rcases hsmall with hp | hq
  · have h := DiskCovering.N19.Lower.Geometry.SupportCapacityWitness.origin_endpoint (arcAxis_unit raw _) radius_pos
      hT' ha.1 ha.2 hr.1 hr.2.1 hr.2.2 hp
    simpa only [support_radial_eq, support_F_eq] using h
  · have h := DiskCovering.N19.Lower.Geometry.SupportCapacityWitness.origin_endpoint (arcAxis_unit raw _) radius_pos
      hT' ha.1 ha.2 hr.1 hr.2.2 hr.2.1 hq
    simpa only [support_radial_eq, support_F_eq, viewShare, DiskCovering.Geometry.Basic.VectorAngle.angle_symm (raw.cycleNode (raw.next j))
      (raw.cycleNode j)] using h

theorem cycleNode_pos {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    0 < length (raw.cycleNode j) := by
  have hr := witness_rods raw j
  have ha := anchor_rods raw (raw.supportOwner j)
  have hlow := DiskCovering.N19.Lower.Geometry.SupportCapacityWitness.witness_lower (arcAxis_unit raw _) radius_pos
    ha.1 ha.2 hr.1
  have hT := (DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds (DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw (raw.supportOwner j))).1
  change radius * (T (raw.arc (raw.supportOwner j)) - 1) ≤ length (witness raw j) at hlow
  have hprod := mul_pos radius_pos
    (show 0 < T (raw.arc (raw.supportOwner j)) - 2 by linarith)
  have hfar : radius < length (witness raw j) := by nlinarith
  exact DiskCovering.Geometry.Rod.AngularWitness.endpoint_length_pos radius_pos.le hfar
    (by simpa only [sqDist_swap] using hr.2.1)

theorem one_le_edge_sum {ρ : ℝ} (raw : RawCircle ρ) :
    1 ≤ ∑ j : Fin raw.k, viewShare (raw.cycleNode j) (raw.cycleNode (raw.next j)) := by
  exact DiskCovering.Energy.SupportCapacity.AngleIncrement.one_le_sum_view_of_winding raw.next raw.cycleNode raw.winding
    raw.winding_pos (cycleNode_pos raw) raw.cycle_turn

theorem increment_lt_pi {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    DiskCovering.Geometry.Basic.AngleIncrement.signedIncrement (raw.cycleNode j) (raw.cycleNode (raw.next j)) <
      Real.pi := by
  have hwr := witness_far raw j
  have hw : 0 < length (witness raw j) := radius_pos.trans hwr
  have hratio : radius / length (witness raw j) < 1 := (div_lt_one hw).mpr hwr
  have hasin := Real.arcsin_lt_pi_div_two.mpr hratio
  have hr := witness_rods raw j
  have hangle := DiskCovering.Geometry.Rod.AngularWitness.common_witness_angle radius_pos.le hwr
    (by simpa only [sqDist_swap] using hr.2.1)
    (by simpa only [sqDist_swap] using hr.2.2)
  have hinc := DiskCovering.Energy.SupportCapacity.AngleIncrement.signedIncrement_le_angle (cycleNode_pos raw j)
    (cycleNode_pos raw (raw.next j))
  linarith

theorem next_ne {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) : raw.next j ≠ j := by
  intro h
  have hv : (j.val + 1) % raw.k = j.val := congrArg Fin.val h
  have hk := raw.cycle_min
  by_cases hj : j.val + 1 < raw.k
  · rw [Nat.mod_eq_of_lt hj] at hv
    omega
  · have he : j.val + 1 = raw.k := by omega
    rw [he, Nat.mod_self] at hv
    omega

theorem next_injective {ρ : ℝ} (raw : RawCircle ρ) : Function.Injective raw.next := by
  intro i j h
  have hv : (i.val + 1) % raw.k = (j.val + 1) % raw.k := congrArg Fin.val h
  apply Fin.ext
  by_cases hi : i.val + 1 < raw.k
  · rw [Nat.mod_eq_of_lt hi] at hv
    by_cases hj : j.val + 1 < raw.k
    · rw [Nat.mod_eq_of_lt hj] at hv
      omega
    · have he : j.val + 1 = raw.k := by omega
      rw [he, Nat.mod_self] at hv
      omega
  · have he : i.val + 1 = raw.k := by omega
    rw [he, Nat.mod_self] at hv
    by_cases hj : j.val + 1 < raw.k
    · rw [Nat.mod_eq_of_lt hj] at hv
      omega
    · omega

theorem next_surjective {ρ : ℝ} (raw : RawCircle ρ) : Function.Surjective raw.next :=
  Finite.surjective_of_injective (next_injective raw)

theorem origin_cycle_node {ρ : ℝ} (raw : RawCircle ρ) (huses : raw.k = raw.I) :
    ∃ j : Fin raw.k, length (raw.cycleNode j) ≤ radius := by
  have hs : Function.Surjective raw.cycleIndex :=
    ((Fintype.bijective_iff_injective_and_card raw.cycleIndex).mpr
      ⟨raw.cycle_injective, by simp only [Fintype.card_fin, huses]⟩).2
  obtain ⟨i, hi⟩ := raw.inner_core_cover (0, 0) (by
    simpa [sqDist] using sq_nonneg radius)
  obtain ⟨j, hj⟩ := hs i
  refine ⟨j, ?_⟩
  change length (raw.sites (innerIndex raw.B raw.I (raw.cycleIndex j))) ≤ radius
  rw [hj]
  apply length_le_of_sq_le radius_pos.le
  have hh := hi.trans (rho_sq_le raw)
  simpa [sqNorm, sqDist] using hh

end
end DiskCovering.N19.Lower.Energy.Scalar.RawSupport
