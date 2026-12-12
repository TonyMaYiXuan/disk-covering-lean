module

public import DiskCovering.N19.Lower.Energy.Scalar.RadialResource
public import DiskCovering.Energy.Analytic.RadialEndpointCapacity
public import DiskCovering.N19.Lower.Geometry.TwoRodCapacity

@[expose] public section

/-!
Actual E and EG geometry.  A singleton uses its original face witness;
a repeated two-edge block uses its actual common boundary owner.  The
block is charged by its SIGNED telescoping turn, preserving the middle
vertex and both true face witnesses.
-/

namespace DiskCovering.N19.Lower.Energy.Scalar.RawTriangleCapacity
open Root (radius radius_pos)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open DiskCovering.Geometry.Radial (sqDist_swap)

open Classification.Model DiskCovering.N19.Lower.Energy.Scalar.TriangleProfiles DiskCovering.N19.Lower.Energy.Scalar.RadialResource
open scoped BigOperators
noncomputable section

def signedEdge {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) : ℝ :=
  DiskCovering.Geometry.Basic.AngleIncrement.signedIncrement (raw.cycleNode j) (raw.cycleNode (raw.next j)) /
    (2 * Real.pi)

theorem sum_signedEdge {ρ : ℝ} (raw : RawCircle ρ) :
    (∑ j : Fin raw.k, signedEdge raw j) = (raw.winding : ℝ) := by
  unfold signedEdge
  rw [← Finset.sum_div]
  change (∑ j : Fin raw.k, Complex.arg
    (toComplex (raw.cycleNode (raw.next j)) / toComplex (raw.cycleNode j))) /
      (2 * Real.pi) = _
  have ht : (∑ j : Fin raw.k, Complex.arg
      (toComplex (raw.cycleNode (raw.next j)) / toComplex (raw.cycleNode j))) =
      2 * Real.pi * (raw.winding : ℝ) := by
    simpa only [Classification.Model.RawCircle.cycleNode, Classification.Model.RawCircle.cycleSiteIndex, Classification.Model.RawCircle.next] using raw.cycle_turn
  rw [ht]
  field_simp [Real.pi_ne_zero]

theorem one_le_sum_signedEdge {ρ : ℝ} (raw : RawCircle ρ) :
    1 ≤ ∑ j : Fin raw.k, signedEdge raw j := by
  rw [sum_signedEdge]
  exact_mod_cast (show 1 ≤ raw.winding from raw.winding_pos)

theorem profile_E (a d : ℝ) : DiskCovering.Energy.Analytic.RadialEndpointCapacity.profile (T a - 1) d = E a d := rfl

theorem profile_EG (a d : ℝ) :
    DiskCovering.Energy.Analytic.RadialEndpointCapacity.profile (T a / 2) (d / 2) = EG a d := by
  have hcond : (T a / 2) ^ 2 ≤ (d / 2) ^ 2 + 1 ↔ (T a) ^ 2 ≤ d ^ 2 + 4 := by
    constructor <;> intro h <;> nlinarith
  simp only [DiskCovering.Energy.Analytic.RadialEndpointCapacity.profile, EG, hcond, DiskCovering.Energy.Analytic.TriangleCapacity.cap,
    one_div_div, G, EGbody]

theorem cycle_radius_pos {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    0 < cycleRadius raw j := div_pos (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.cycleNode_pos raw j) radius_pos

theorem cycle_length {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    length (raw.cycleNode j) = radius * cycleRadius raw j := by
  unfold cycleRadius
  field_simp [radius_pos.ne']

theorem E_mono_radius {a d D : ℝ} (ha : a ∈ domain d) (hd : 0 < d) (hdD : d ≤ D) :
    E a d ≤ E a D :=
  DiskCovering.Energy.Analytic.RadialEndpointCapacity.profile_mono_radius
    (by linarith [(DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds ha.1).1]) hd (by linarith [ha.2]) hdD

theorem EG_mono_radius {a d D : ℝ} (ha : a ∈ domain d) (hd : 0 < d) (hdD : d ≤ D) :
    EG a d ≤ EG a D := by
  rw [← profile_EG, ← profile_EG]
  exact DiskCovering.Energy.Analytic.RadialEndpointCapacity.profile_mono_radius
    (by linarith [(DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds ha.1).1]) (by positivity)
    (by linarith [ha.2]) (by linarith)

theorem edge_E {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    signedEdge raw j ≤
      (E (raw.arc (raw.supportOwner j)) (cycleRadius raw j) +
        E (raw.arc (raw.supportOwner j)) (cycleRadius raw (raw.next j))) / 2 := by
  have hu : 1 < T (raw.arc (raw.supportOwner j)) - 1 := by
    linarith [(DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds (DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw (raw.supportOwner j))).1]
  have hr := DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness_rods raw j
  exact DiskCovering.Energy.Analytic.RadialEndpointCapacity.pair radius_pos hu
    (cycle_radius_pos raw j) (cycle_radius_pos raw (raw.next j))
    (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness_length_lower raw j)
    (cycle_length raw j).le (cycle_length raw (raw.next j)).le
    (by simpa only [sqDist_swap] using hr.2.1)
    (by simpa only [sqDist_swap] using hr.2.2)

/-- General upper radial endpoints are useful for direct source-cell
consumption, without a separately assumed radial monotonicity theorem. -/
theorem edge_E_upper {ρ d e : ℝ} (raw : RawCircle ρ) (j : Fin raw.k)
    (hd : cycleRadius raw j ≤ d) (he : cycleRadius raw (raw.next j) ≤ e) :
    signedEdge raw j ≤
      (E (raw.arc (raw.supportOwner j)) d + E (raw.arc (raw.supportOwner j)) e) / 2 := by
  have hu : 1 < T (raw.arc (raw.supportOwner j)) - 1 := by
    linarith [(DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds (DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw (raw.supportOwner j))).1]
  have hr := DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness_rods raw j
  have hdl : length (raw.cycleNode j) ≤ radius * d := by
    rw [cycle_length]
    exact mul_le_mul_of_nonneg_left hd radius_pos.le
  have hel : length (raw.cycleNode (raw.next j)) ≤ radius * e := by
    rw [cycle_length]
    exact mul_le_mul_of_nonneg_left he radius_pos.le
  exact DiskCovering.Energy.Analytic.RadialEndpointCapacity.pair radius_pos hu
    ((cycle_radius_pos raw j).trans_le hd) ((cycle_radius_pos raw (raw.next j)).trans_le he)
    (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness_length_lower raw j) hdl hel
    (by simpa only [sqDist_swap] using hr.2.1)
    (by simpa only [sqDist_swap] using hr.2.2)

theorem block_rods {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k)
    (hs : raw.supportOwner (raw.next j) = raw.supportOwner j) :
    sqDist (raw.cycleNode j) (raw.boundarySite (raw.supportOwner j)) ≤ (2 * radius) ^ 2 ∧
    sqDist (raw.cycleNode (raw.next j)) (raw.boundarySite (raw.supportOwner j)) ≤
      (2 * radius) ^ 2 ∧
    sqDist (raw.cycleNode (raw.next (raw.next j))) (raw.boundarySite (raw.supportOwner j)) ≤
      (2 * radius) ^ 2 := by
  have h₁ := DiskCovering.N19.Lower.Energy.Scalar.RawSupport.endpoint_owner_rods raw j
  have h₂ := DiskCovering.N19.Lower.Energy.Scalar.RawSupport.endpoint_owner_rods raw (raw.next j)
  rw [hs] at h₂
  exact ⟨h₁.1, h₁.2, h₂.2⟩

theorem block_turn {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k)
    (hs : raw.supportOwner (raw.next j) = raw.supportOwner j) :
    signedEdge raw j + signedEdge raw (raw.next j) =
      DiskCovering.Geometry.Basic.AngleIncrement.signedIncrement (raw.cycleNode j)
        (raw.cycleNode (raw.next (raw.next j))) / (2 * Real.pi) := by
  have hr := block_rods raw j hs
  have hfar := DiskCovering.N19.Lower.Energy.Scalar.RawSupport.boundary_far raw (raw.supportOwner j)
  have hsq : (2 * radius) ^ 2 < sqNorm (raw.boundarySite (raw.supportOwner j)) := by
    rw [← length_sq]
    nlinarith [radius_pos]
  unfold signedEdge
  rw [DiskCovering.Geometry.Basic.AngleIncrement.signedIncrement_common_disk hsq hr.1 hr.2.1,
    DiskCovering.Geometry.Basic.AngleIncrement.signedIncrement_common_disk hsq hr.2.1 hr.2.2,
    DiskCovering.Geometry.Basic.AngleIncrement.signedIncrement_common_disk hsq hr.1 hr.2.2]
  ring

theorem block_EG {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k)
    (hs : raw.supportOwner (raw.next j) = raw.supportOwner j) :
    signedEdge raw j + signedEdge raw (raw.next j) ≤
      (EG (raw.arc (raw.supportOwner j)) (cycleRadius raw j) +
        EG (raw.arc (raw.supportOwner j)) (cycleRadius raw (raw.next (raw.next j)))) / 2 := by
  have hu : 1 < T (raw.arc (raw.supportOwner j)) / 2 := by
    linarith [(DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds (DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw (raw.supportOwner j))).1]
  have hr := block_rods raw j hs
  have hw : (2 * radius) * (T (raw.arc (raw.supportOwner j)) / 2) ≤
      length (raw.boundarySite (raw.supportOwner j)) := by
    nlinarith [DiskCovering.N19.Lower.Energy.Scalar.RawSupport.boundary_length_lower raw (raw.supportOwner j)]
  have hd : length (raw.cycleNode j) ≤ (2 * radius) * (cycleRadius raw j / 2) := by
    rw [cycle_length]
    nlinarith
  have he : length (raw.cycleNode (raw.next (raw.next j))) ≤
      (2 * radius) * (cycleRadius raw (raw.next (raw.next j)) / 2) := by
    rw [cycle_length]
    nlinarith
  rw [block_turn raw j hs]
  have hh := DiskCovering.Energy.Analytic.RadialEndpointCapacity.pair (by nlinarith [radius_pos] : 0 < 2 * radius) hu
    (half_pos (cycle_radius_pos raw j))
    (half_pos (cycle_radius_pos raw (raw.next (raw.next j)))) hw hd he hr.1 hr.2.2
  simpa only [profile_EG] using hh

theorem block_EG_upper {ρ d e : ℝ} (raw : RawCircle ρ) (j : Fin raw.k)
    (hs : raw.supportOwner (raw.next j) = raw.supportOwner j)
    (hd : cycleRadius raw j ≤ d)
    (he : cycleRadius raw (raw.next (raw.next j)) ≤ e) :
    signedEdge raw j + signedEdge raw (raw.next j) ≤
      (EG (raw.arc (raw.supportOwner j)) d + EG (raw.arc (raw.supportOwner j)) e) / 2 := by
  have hleft := EG_mono_radius
    ⟨DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw _, DiskCovering.N19.Lower.Energy.Scalar.RadialResource.cycle_physical raw j⟩
    (cycle_radius_pos raw j) hd
  have hphysical := DiskCovering.N19.Lower.Energy.Scalar.RadialResource.next_cycle_physical raw (raw.next j)
  rw [hs] at hphysical
  have hright := EG_mono_radius ⟨DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw _, hphysical⟩
    (cycle_radius_pos raw (raw.next (raw.next j))) he
  linarith [block_EG raw j hs]

theorem witness_upper_first {ρ z : ℝ} (raw : RawCircle ρ) (j : Fin raw.k)
    (hz : cycleRadius raw j ≤ z) : length (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) ≤ radius * (z + 1) := by
  have hw : length (vsub (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) (raw.cycleNode j)) ≤ radius :=
    length_le_of_sq_le radius_pos.le (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness_rods raw j).2.1
  have ht := length_vsub_triangle (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) (raw.cycleNode j) (0, 0)
  rw [DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero, DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,
    cycle_length raw j] at ht
  have hz' := mul_le_mul_of_nonneg_left hz radius_pos.le
  linarith

theorem witness_upper_next {ρ z : ℝ} (raw : RawCircle ρ) (j : Fin raw.k)
    (hz : cycleRadius raw (raw.next j) ≤ z) :
    length (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) ≤ radius * (z + 1) := by
  have hw : length (vsub (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) (raw.cycleNode (raw.next j))) ≤ radius :=
    length_le_of_sq_le radius_pos.le (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness_rods raw j).2.2
  have ht := length_vsub_triangle (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) (raw.cycleNode (raw.next j)) (0, 0)
  rw [DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero, DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,
    cycle_length raw (raw.next j)] at ht
  have hz' := mul_le_mul_of_nonneg_left hz radius_pos.le
  linarith

theorem endpoint_M_upper {ρ z : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) (x : Point)
    (hx : sqDist x (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) ≤ radius ^ 2)
    (hw : length (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) ≤ radius * (z + 1)) :
    DiskCovering.Geometry.Basic.VectorAngle.angle (raw.boundarySite (raw.supportOwner j)) x / Real.pi ≤
      M (raw.arc (raw.supportOwner j)) z := by
  have hu : 2 < T (raw.arc (raw.supportOwner j)) := by
    linarith [(DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds (DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw (raw.supportOwner j))).1]
  have hrods := (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness_rods raw j).1
  unfold M
  split_ifs with hcap
  · exact DiskCovering.N19.Lower.Geometry.TwoRodCapacity.cap_endpoint radius_pos hu (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.boundary_length_lower raw _)
      hrods hx
  · exact DiskCovering.N19.Lower.Geometry.TwoRodCapacity.lens_endpoint radius_pos hu (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.boundary_length_lower raw _)
      hrods hx hw (by linarith)

theorem endpoint_N_upper {ρ d z : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) (x : Point)
    (hd : 0 < d) (hx : sqDist x (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) ≤ radius ^ 2)
    (hw : length (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) ≤ radius * (z + 1))
    (hxupper : length x ≤ radius * d) :
    DiskCovering.Geometry.Basic.VectorAngle.angle (raw.boundarySite (raw.supportOwner j)) x / Real.pi ≤
      N (raw.arc (raw.supportOwner j)) d z := by
  have hu : 2 < T (raw.arc (raw.supportOwner j)) := by
    linarith [(DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds (DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw (raw.supportOwner j))).1]
  have hrods := (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness_rods raw j).1
  have htwo := DiskCovering.N19.Lower.Geometry.TwoRodCapacity.two_rod radius_pos.le hrods hx
  unfold N
  split_ifs with hC hBC
  · exact endpoint_M_upper raw j x hx hw
  · have howner : (2 * radius) * (T (raw.arc (raw.supportOwner j)) / 2) ≤
        length (raw.boundarySite (raw.supportOwner j)) := by
      nlinarith [DiskCovering.N19.Lower.Energy.Scalar.RawSupport.boundary_length_lower raw (raw.supportOwner j)]
    have hxp : length x ≤ (2 * radius) * (d / 2) := by nlinarith
    have hh := DiskCovering.Energy.Analytic.RadialEndpointCapacity.endpoint (by nlinarith [radius_pos] : 0 < 2 * radius)
      (by linarith : 1 < T (raw.arc (raw.supportOwner j)) / 2)
      (by positivity : 0 < d / 2) howner hxp htwo
    simpa only [profile_EG] using hh
  · have hnorm : length (vsub (raw.boundarySite (raw.supportOwner j)) x) ≤ 2 * radius := by
      rw [length_vsub_swap]
      exact length_le_of_sq_le (by nlinarith [radius_pos]) htwo
    have ht := length_vsub_triangle (raw.boundarySite (raw.supportOwner j)) x (0, 0)
    rw [DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero, DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero] at ht
    have hphysical : T (raw.arc (raw.supportOwner j)) ≤ d + 2 := by
      have hh : radius * T (raw.arc (raw.supportOwner j)) ≤ radius * (d + 2) := by
        linarith [DiskCovering.N19.Lower.Energy.Scalar.RawSupport.boundary_length_lower raw (raw.supportOwner j)]
      exact (mul_le_mul_iff_right₀ radius_pos).mp hh
    exact DiskCovering.N19.Lower.Geometry.TwoRodCapacity.linked_endpoint radius_pos hu hd
      (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.boundary_length_lower raw _) hrods hx hw hxupper hphysical
      (by unfold linkedC at hC; linarith)
      (by unfold linkedB linkedC at hBC; linarith)

theorem block_of_endpoint_bounds {ρ l r : ℝ} (raw : RawCircle ρ) (j : Fin raw.k)
    (hs : raw.supportOwner (raw.next j) = raw.supportOwner j)
    (hl : DiskCovering.Geometry.Basic.VectorAngle.angle (raw.boundarySite (raw.supportOwner j)) (raw.cycleNode j) /
      Real.pi ≤ l)
    (hr : DiskCovering.Geometry.Basic.VectorAngle.angle (raw.boundarySite (raw.supportOwner j))
      (raw.cycleNode (raw.next (raw.next j))) / Real.pi ≤ r) :
    signedEdge raw j + signedEdge raw (raw.next j) ≤ (l + r) / 2 := by
  have hrods := block_rods raw j hs
  have hfar := DiskCovering.N19.Lower.Energy.Scalar.RawSupport.boundary_far raw (raw.supportOwner j)
  have ho : 0 < length (raw.boundarySite (raw.supportOwner j)) := by linarith [radius_pos]
  have hsq : (2 * radius) ^ 2 < sqNorm (raw.boundarySite (raw.supportOwner j)) := by
    rw [← length_sq]
    nlinarith [radius_pos]
  have htel := DiskCovering.Geometry.Basic.AngleIncrement.signedIncrement_common_disk hsq hrods.1 hrods.2.2
  change DiskCovering.Geometry.Basic.AngleIncrement.signedIncrement (raw.cycleNode j) (raw.cycleNode (raw.next (raw.next j))) =
    DiskCovering.Geometry.Basic.AngleIncrement.signedIncrement (raw.boundarySite (raw.supportOwner j))
      (raw.cycleNode (raw.next (raw.next j))) -
    DiskCovering.Geometry.Basic.AngleIncrement.signedIncrement (raw.boundarySite (raw.supportOwner j)) (raw.cycleNode j) at htel
  have hleft := neg_abs_le (DiskCovering.Geometry.Basic.AngleIncrement.signedIncrement
    (raw.boundarySite (raw.supportOwner j)) (raw.cycleNode j))
  have hright := le_abs_self (DiskCovering.Geometry.Basic.AngleIncrement.signedIncrement
    (raw.boundarySite (raw.supportOwner j)) (raw.cycleNode (raw.next (raw.next j))))
  rw [DiskCovering.Energy.SupportCapacity.AngleIncrement.abs_signedIncrement ho (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.cycleNode_pos raw j)] at hleft
  rw [DiskCovering.Energy.SupportCapacity.AngleIncrement.abs_signedIncrement ho
    (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.cycleNode_pos raw (raw.next (raw.next j)))] at hright
  have hl' := (div_le_iff₀ Real.pi_pos).mp hl
  have hr' := (div_le_iff₀ Real.pi_pos).mp hr
  rw [block_turn raw j hs]
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
  nlinarith

theorem block_M_upper {ρ z : ℝ} (raw : RawCircle ρ) (j : Fin raw.k)
    (hs : raw.supportOwner (raw.next j) = raw.supportOwner j)
    (hz : cycleRadius raw (raw.next j) ≤ z) :
    signedEdge raw j + signedEdge raw (raw.next j) ≤ M (raw.arc (raw.supportOwner j)) z := by
  have h₁ := endpoint_M_upper raw j (raw.cycleNode j)
    (by simpa only [sqDist_swap] using (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness_rods raw j).2.1)
    (witness_upper_next raw j hz)
  have h₂ := endpoint_M_upper raw (raw.next j) (raw.cycleNode (raw.next (raw.next j)))
    (by simpa only [sqDist_swap] using (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness_rods raw (raw.next j)).2.2)
    (witness_upper_first raw (raw.next j) hz)
  rw [hs] at h₂
  have hh := block_of_endpoint_bounds raw j hs h₁ h₂
  linarith

theorem block_M {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k)
    (hs : raw.supportOwner (raw.next j) = raw.supportOwner j) :
    signedEdge raw j + signedEdge raw (raw.next j) ≤
      M (raw.arc (raw.supportOwner j)) (cycleRadius raw (raw.next j)) :=
  block_M_upper raw j hs le_rfl

theorem block_N_upper {ρ d e z : ℝ} (raw : RawCircle ρ) (j : Fin raw.k)
    (hs : raw.supportOwner (raw.next j) = raw.supportOwner j)
    (hd : cycleRadius raw j ≤ d) (he : cycleRadius raw (raw.next (raw.next j)) ≤ e)
    (hz : cycleRadius raw (raw.next j) ≤ z) :
    signedEdge raw j + signedEdge raw (raw.next j) ≤
      (N (raw.arc (raw.supportOwner j)) d z + N (raw.arc (raw.supportOwner j)) e z) / 2 := by
  have hdl : length (raw.cycleNode j) ≤ radius * d := by
    rw [cycle_length]
    exact mul_le_mul_of_nonneg_left hd radius_pos.le
  have hel : length (raw.cycleNode (raw.next (raw.next j))) ≤ radius * e := by
    rw [cycle_length]
    exact mul_le_mul_of_nonneg_left he radius_pos.le
  have h₁ := endpoint_N_upper raw j (raw.cycleNode j) ((cycle_radius_pos raw j).trans_le hd)
    (by simpa only [sqDist_swap] using (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness_rods raw j).2.1)
    (witness_upper_next raw j hz) hdl
  have h₂ := endpoint_N_upper raw (raw.next j) (raw.cycleNode (raw.next (raw.next j)))
    ((cycle_radius_pos raw (raw.next (raw.next j))).trans_le he)
    (by simpa only [sqDist_swap] using (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness_rods raw (raw.next j)).2.2)
    (witness_upper_first raw (raw.next j) hz) hel
  rw [hs] at h₂
  exact block_of_endpoint_bounds raw j hs h₁ h₂

theorem block_N {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k)
    (hs : raw.supportOwner (raw.next j) = raw.supportOwner j) :
    signedEdge raw j + signedEdge raw (raw.next j) ≤
      (N (raw.arc (raw.supportOwner j)) (cycleRadius raw j) (cycleRadius raw (raw.next j)) +
        N (raw.arc (raw.supportOwner j)) (cycleRadius raw (raw.next (raw.next j)))
          (cycleRadius raw (raw.next j))) / 2 :=
  block_N_upper raw j hs le_rfl le_rfl le_rfl

end
end DiskCovering.N19.Lower.Energy.Scalar.RawTriangleCapacity
