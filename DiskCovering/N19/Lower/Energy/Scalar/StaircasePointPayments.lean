module

public import DiskCovering.N19.Lower.Energy.Scalar.StaircasePointActual
public import DiskCovering.N19.Lower.Energy.Scalar.StaircaseBudgets

@[expose] public section

/-!
Every original staircase row is consumed by the actual original edge or
two-edge block.  The two endpoints may lie in different source rows.
For the linked family, each endpoint retains its own true face witness
and the same actual middle center.  No global N-radius monotonicity or
unproved comparison between N, M and EG is used.
-/

namespace DiskCovering.N19.Lower.Energy.Scalar.StaircasePointPayments
open Root (radius radius_pos)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (sqDist_swap)

open Classification.Model DiskCovering.N19.Lower.Energy.Scalar.TriangleProfiles DiskCovering.N19.Lower.Energy.Scalar.StaircaseInput DiskCovering.N19.Lower.Energy.Scalar.StaircasePointProfiles
open DiskCovering.N19.Lower.Energy.Scalar.StaircasePointRows DiskCovering.N19.Lower.Energy.Scalar.StaircasePointActual DiskCovering.N19.Lower.Energy.Scalar.RawTriangleCapacity DiskCovering.N19.Lower.Energy.Scalar.RadialResource
open DiskCovering.N19.Lower.Energy.Scalar.StaircasePotentials
noncomputable section

private theorem E_le_cell {row : Cell} {a d : ℝ}
    (ha : a ∈ domain d) (hd : 0 < d) (hrow : row.range.Contains d) :
    E a d ≤ target (cellParameters .ordinaryEdge row) a := by
  cases hm : row.majorant <;>
    simp only [cellParameters, roleKind, hm, target, ↓reduceIte]
  · exact E_mono_radius ha hd hrow.2
  · exact E_le_F hd ha

private theorem EG_le_cell {row : Cell} {role : CapacityRole} {a d : ℝ}
    (hrole : role = .blockEndpoint ∨ role = .linkedEndpoint)
    (ha : a ∈ domain d) (hd : 0 < d) (hrow : row.range.Contains d) :
    EG a d ≤ target (cellParameters role row) a := by
  rcases hrole with rfl | rfl <;> cases hm : row.majorant <;>
    simp only [cellParameters, roleKind, hm, target, ↓reduceIte]
  · exact EG_mono_radius ha hd hrow.2
  · exact EG_le_G hd ha
  · exact EG_mono_radius ha hd hrow.2
  · exact EG_le_G hd ha

theorem E_line7 {a d : ℝ} (ha : a ∈ domain d) (hd : (3 / 5 : ℝ) < d) :
    E a d + (7 / 2 : ℝ) * a + phi7 d ≤ 45183 / 100000 := by
  rcases StaircaseData.B12K7.ordinaryEdge_coverage hd.le with ⟨row, hr, hcell⟩ | htail
  · have h := StaircasePointActual.B12K7.OrdinaryEdge.cell hr ha hcell
    have hm := E_le_cell ha (by linarith) hcell
    change _ + _ + phi7 d ≤ _ at h
    linarith
  · have h := StaircasePointActual.B12K7.OrdinaryEdge.tail ha.1 htail
    have hm := E_le_F (by linarith : 0 < d) ha
    change _ + _ + phi7 d ≤ _ at h
    linarith

theorem E_line5 {a d : ℝ} (ha : a ∈ domain d) (hd : (3 / 5 : ℝ) < d) :
    E a d + (17 / 15 : ℝ) * a + phi5 d ≤ 6393 / 25000 := by
  rcases StaircaseData.B13K5.ordinaryEdge_coverage hd.le with ⟨row, hr, hcell⟩ | htail
  · have h := StaircasePointActual.B13K5.OrdinaryEdge.cell hr ha hcell
    have hm := E_le_cell ha (by linarith) hcell
    change _ + _ + phi5 d ≤ _ at h
    linarith
  · have h := StaircasePointActual.B13K5.OrdinaryEdge.tail ha.1 htail
    have hm := E_le_F (by linarith : 0 < d) ha
    change _ + _ + phi5 d ≤ _ at h
    linarith

theorem E_line6 {a d : ℝ} (ha : a ∈ domain d) (hd : (3 / 5 : ℝ) < d) :
    E a d + (23093 / 10000 : ℝ) * a + phi6 d ≤ 34879 / 100000 := by
  rcases StaircaseData.B12K6.ordinaryEdge_coverage hd.le with ⟨row, hr, hcell⟩ | htail
  · have h := StaircasePointActual.B12K6.OrdinaryEdge.cell hr ha hcell
    have hm := E_le_cell ha (by linarith) hcell
    change _ + _ + phi6 d ≤ _ at h
    linarith
  · have h := StaircasePointActual.B12K6.OrdinaryEdge.tail ha.1 htail
    have hm := E_le_F (by linarith : 0 < d) ha
    change _ + _ + phi6 d ≤ _ at h
    linarith

theorem EG_line5 {a d : ℝ} (ha : a ∈ domain d) (hd : (3 / 5 : ℝ) < d) :
    (2 / 5 : ℝ) * EG a d + (1 / 3 : ℝ) * a + phi5 d ≤ 12119 / 100000 := by
  rcases StaircaseData.B13K5.blockEndpoint_coverage hd.le with ⟨row, hr, hcell⟩ | htail
  · have h := StaircasePointActual.B13K5.BlockEndpoint.cell hr ha hcell
    have hm := EG_le_cell (role := .blockEndpoint) (Or.inl rfl) ha (by linarith) hcell
    change _ + _ + phi5 d ≤ _ at h
    linarith
  · have h := StaircasePointActual.B13K5.BlockEndpoint.tail ha.1 htail
    have hm := EG_le_G (by linarith : 0 < d) ha
    change _ + _ + phi5 d ≤ _ at h
    linarith

theorem EG_line6 {a d : ℝ} (ha : a ∈ domain d) (hd : (3 / 5 : ℝ) < d) :
    EG a d + (23093 / 10000 : ℝ) * a + phi6 d ≤ 4481 / 10000 := by
  rcases StaircaseData.B12K6.linkedEndpoint_coverage hd.le with ⟨row, hr, hcell⟩ | htail
  · have h := StaircasePointActual.B12K6.LinkedEndpoint.cell hr ha hcell
    have hm := EG_le_cell (role := .linkedEndpoint) (Or.inr rfl) ha (by linarith) hcell
    change _ + _ + phi6 d ≤ _ at h
    linarith
  · have h := StaircasePointActual.B12K6.LinkedEndpoint.tail ha.1 htail
    have hm := EG_le_G (by linarith : 0 < d) ha
    change _ + _ + phi6 d ≤ _ at h
    linarith

def endpointAngle {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) (x : Point) : ℝ :=
  DiskCovering.Geometry.Basic.VectorAngle.angle (raw.boundarySite (raw.supportOwner j)) x / Real.pi

theorem endpoint_G {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) (x : Point)
    (hx : sqDist x (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) ≤ radius ^ 2) :
    endpointAngle raw j x ≤ G (raw.arc (raw.supportOwner j)) :=
  DiskCovering.N19.Lower.Geometry.TwoRodCapacity.cap_endpoint radius_pos
    (by linarith [(DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds (DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw (raw.supportOwner j))).1])
    (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.boundary_length_lower raw _) (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness_rods raw j).1 hx

theorem endpoint_EG {ρ d : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) (x : Point)
    (hd : 0 < d) (hx : sqDist x (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) ≤ radius ^ 2)
    (hxd : length x ≤ radius * d) :
    endpointAngle raw j x ≤ EG (raw.arc (raw.supportOwner j)) d := by
  have htwo := DiskCovering.N19.Lower.Geometry.TwoRodCapacity.two_rod radius_pos.le (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness_rods raw j).1 hx
  have howner : (2 * radius) * (T (raw.arc (raw.supportOwner j)) / 2) ≤
      length (raw.boundarySite (raw.supportOwner j)) := by
    nlinarith [DiskCovering.N19.Lower.Energy.Scalar.RawSupport.boundary_length_lower raw (raw.supportOwner j)]
  have hxp : length x ≤ (2 * radius) * (d / 2) := by nlinarith
  have h := DiskCovering.Energy.Analytic.RadialEndpointCapacity.endpoint (by nlinarith [radius_pos] : 0 < 2 * radius)
    (by linarith [(DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds (DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw (raw.supportOwner j))).1] :
      1 < T (raw.arc (raw.supportOwner j)) / 2)
    (by positivity : 0 < d / 2) howner hxp htwo
  simpa only [endpointAngle, profile_EG] using h

theorem witness_physical {ρ z : ℝ} (raw : RawCircle ρ) (j : Fin raw.k)
    (hw : length (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) ≤ radius * (z + 1)) :
    T (raw.arc (raw.supportOwner j)) - 2 ≤ z := by
  have h : radius * (T (raw.arc (raw.supportOwner j)) - 2) ≤ radius * z := by
    linarith [DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness_length_lower raw j]
  exact (mul_le_mul_iff_right₀ radius_pos).mp h

theorem endpoint_M_cell {ρ z : ℝ} {row : Cell}
    (raw : RawCircle ρ) (j : Fin raw.k) (x : Point)
    (hx : sqDist x (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) ≤ radius ^ 2)
    (hw : length (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) ≤ radius * (z + 1))
    (hz : row.range.Contains z) :
    endpointAngle raw j x ≤ target (cellParameters .markedEndpoint row) (raw.arc (raw.supportOwner j)) := by
  cases hm : row.majorant <;>
    simp only [cellParameters, roleKind, hm, target, ↓reduceIte]
  · apply endpoint_M_upper raw j x hx
    have hmul := mul_le_mul_of_nonneg_left hz.2 radius_pos.le
    linarith
  · exact endpoint_G raw j x hx

theorem endpoint_M_payment5 {ρ z : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) (x : Point)
    (hx : sqDist x (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) ≤ radius ^ 2)
    (hw : length (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) ≤ radius * (z + 1))
    (hz : (3 / 5 : ℝ) < z) :
    (3 / 5 : ℝ) * endpointAngle raw j x + (4 / 5 : ℝ) * raw.arc (raw.supportOwner j) +
      phi5 z ≤ 10827 / 50000 := by
  have ha : raw.arc (raw.supportOwner j) ∈ domain z :=
    ⟨DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw _, witness_physical raw j hw⟩
  rcases StaircaseData.B13K5.markedEndpoint_coverage hz.le with ⟨row, hr, hcell⟩ | htail
  · have h := StaircasePointActual.B13K5.MarkedEndpoint.cell hr ha hcell
    have he := endpoint_M_cell raw j x hx hw hcell
    change _ + _ + phi5 z ≤ _ at h
    linarith
  · have h := StaircasePointActual.B13K5.MarkedEndpoint.tail ha.1 htail
    have he := endpoint_G raw j x hx
    change _ + _ + phi5 z ≤ _ at h
    linarith

theorem endpoint_M_payment6 {ρ z : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) (x : Point)
    (hx : sqDist x (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) ≤ radius ^ 2)
    (hw : length (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) ≤ radius * (z + 1))
    (hz : (3 / 5 : ℝ) < z) :
    endpointAngle raw j x + (23093 / 10000 : ℝ) * raw.arc (raw.supportOwner j) +
      phi6 z ≤ 4481 / 10000 := by
  have ha : raw.arc (raw.supportOwner j) ∈ domain z :=
    ⟨DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw _, witness_physical raw j hw⟩
  rcases StaircaseData.B12K6.markedEndpoint_coverage hz.le with ⟨row, hr, hcell⟩ | htail
  · have h := StaircasePointActual.B12K6.MarkedEndpoint.cell hr ha hcell
    have he := endpoint_M_cell raw j x hx hw hcell
    change _ + _ + phi6 z ≤ _ at h
    linarith
  · have h := StaircasePointActual.B12K6.MarkedEndpoint.tail ha.1 htail
    have he := endpoint_G raw j x hx
    change _ + _ + phi6 z ≤ _ at h
    linarith

theorem phi6_empty {d : ℝ} (hd : (33 / 20 : ℝ) ≤ d) : phi6 d = 0 := by
  exact empty_sound (by decide +kernel : checkEmpty (33 / 20) (tests .b12k6) = true)
    (by simpa only [Rat.cast_div, Rat.cast_ofNat] using hd)

theorem endpoint_rectangle {ρ d z : ℝ} {row : RectangleRow}
    (raw : RawCircle ρ) (j : Fin raw.k) (x : Point)
    (hd : 0 < d) (hx : sqDist x (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) ≤ radius ^ 2)
    (hxd : length x ≤ radius * d)
    (hw : length (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) ≤ radius * (z + 1))
    (hrow : row.range.Contains d z) :
    endpointAngle raw j x ≤ target (rectangleParameters row) (raw.arc (raw.supportOwner j)) := by
  have hdhi : 0 < (row.range.first.upper : ℝ) := hd.trans_le hrow.1.2
  have hlength : length x ≤ radius * (row.range.first.upper : ℝ) :=
    hxd.trans (mul_le_mul_of_nonneg_left hrow.1.2 radius_pos.le)
  have hwitness : length (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) ≤ radius * ((row.range.second.upper : ℝ) + 1) := by
    have hmul := mul_le_mul_of_nonneg_left hrow.2.2 radius_pos.le
    linarith
  cases hk : row.kind <;> simp only [rectangleParameters, hk, target]
  · exact endpoint_EG raw j x hdhi hx hlength
  · exact endpoint_M_upper raw j x hx hwitness
  · exact endpoint_N_upper raw j x hdhi hx hwitness hlength

/-- The full unbounded linked radius quadrant.  The finite square uses
all 1798 original rectangles.  Outside it the original role staircases
apply after the other true circle potential has become exactly zero. -/
theorem endpoint_linked_payment {ρ d z : ℝ}
    (raw : RawCircle ρ) (j : Fin raw.k) (x : Point)
    (hd : (3 / 5 : ℝ) < d) (hz : (3 / 5 : ℝ) < z)
    (hx : sqDist x (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) ≤ radius ^ 2)
    (hxd : length x ≤ radius * d)
    (hw : length (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness raw j) ≤ radius * (z + 1))
    (hphysical : T (raw.arc (raw.supportOwner j)) - 2 ≤ d) :
    endpointAngle raw j x + (23093 / 10000 : ℝ) * raw.arc (raw.supportOwner j) +
      (phi6 d + phi6 z) ≤ 4481 / 10000 := by
  by_cases hdhi : d ≤ 33 / 20
  · by_cases hzhi : z ≤ 33 / 20
    · obtain ⟨i, hrow⟩ := DiskCovering.N19.Lower.Energy.Scalar.StaircaseData.linked_coverage ⟨hd.le, hdhi⟩ ⟨hz.le, hzhi⟩
      have h := rectangle_line i
        ⟨DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw _, hphysical, witness_physical raw j hw⟩ hrow
      have he := endpoint_rectangle raw j x (by linarith) hx hxd hw hrow
      change _ + _ + (phi6 d + phi6 z) ≤ _ at h
      linarith
    · have hzero := phi6_empty (le_of_not_ge hzhi)
      have h := EG_line6 ⟨DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw _, hphysical⟩ hd
      have he := endpoint_EG raw j x (by linarith) hx hxd
      rw [hzero]
      linarith
  · have hzero := phi6_empty (le_of_not_ge hdhi)
    have h := endpoint_M_payment6 raw j x hx hw hz
    rw [hzero]
    linarith

theorem ordinary_payment7 {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    signedEdge raw j + DiskCovering.N19.Lower.Energy.Scalar.StaircaseBudgets.average raw (fun i => phi7 (cycleRadius raw i)) j +
      (7 / 2) * raw.arc (raw.supportOwner j) ≤ 45183 / 100000 := by
  have hl := E_line7 ⟨DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw _, cycle_physical raw j⟩ (cycle_radius_lower raw j)
  have hr := E_line7 ⟨DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw _, next_cycle_physical raw j⟩
    (cycle_radius_lower raw (raw.next j))
  have he := edge_E raw j
  dsimp [DiskCovering.N19.Lower.Energy.Scalar.StaircaseBudgets.average]
  linarith

theorem ordinary_payment5 {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    signedEdge raw j + DiskCovering.N19.Lower.Energy.Scalar.StaircaseBudgets.average raw (fun i => phi5 (cycleRadius raw i)) j +
      (17 / 15) * raw.arc (raw.supportOwner j) ≤ 6393 / 25000 := by
  have hl := E_line5 ⟨DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw _, cycle_physical raw j⟩ (cycle_radius_lower raw j)
  have hr := E_line5 ⟨DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw _, next_cycle_physical raw j⟩
    (cycle_radius_lower raw (raw.next j))
  have he := edge_E raw j
  dsimp [DiskCovering.N19.Lower.Energy.Scalar.StaircaseBudgets.average]
  linarith

theorem ordinary_payment6 {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    signedEdge raw j + DiskCovering.N19.Lower.Energy.Scalar.StaircaseBudgets.average raw (fun i => phi6 (cycleRadius raw i)) j +
      (23093 / 10000) * raw.arc (raw.supportOwner j) ≤ 34879 / 100000 := by
  have hl := E_line6 ⟨DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw _, cycle_physical raw j⟩ (cycle_radius_lower raw j)
  have hr := E_line6 ⟨DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw _, next_cycle_physical raw j⟩
    (cycle_radius_lower raw (raw.next j))
  have he := edge_E raw j
  dsimp [DiskCovering.N19.Lower.Energy.Scalar.StaircaseBudgets.average]
  linarith

theorem block_payment5 {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k)
    (hs : raw.supportOwner (raw.next j) = raw.supportOwner j) :
    signedEdge raw j + signedEdge raw (raw.next j) +
      (phi5 (cycleRadius raw j) + phi5 (cycleRadius raw (raw.next (raw.next j)))) / 2 +
      phi5 (cycleRadius raw (raw.next j)) + (17 / 15) * raw.arc (raw.supportOwner j) ≤
        12119 / 100000 + 10827 / 50000 := by
  have hphys := next_cycle_physical raw (raw.next j)
  rw [hs] at hphys
  have hl := EG_line5 ⟨DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw _, cycle_physical raw j⟩ (cycle_radius_lower raw j)
  have hr := EG_line5 ⟨DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw _, hphys⟩
    (cycle_radius_lower raw (raw.next (raw.next j)))
  have he := block_EG raw j hs
  have hml := endpoint_M_payment5 raw j (raw.cycleNode j)
    (by simpa only [sqDist_swap] using (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness_rods raw j).2.1)
    (witness_upper_next raw j le_rfl) (cycle_radius_lower raw (raw.next j))
  have hmr := endpoint_M_payment5 raw (raw.next j) (raw.cycleNode (raw.next (raw.next j)))
    (by simpa only [sqDist_swap] using (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness_rods raw (raw.next j)).2.2)
    (witness_upper_first raw (raw.next j) le_rfl) (cycle_radius_lower raw (raw.next j))
  dsimp only [endpointAngle] at hml hmr
  rw [hs] at hmr
  have hpair := block_of_endpoint_bounds raw j hs (le_refl _ :
    DiskCovering.Geometry.Basic.VectorAngle.angle (raw.boundarySite (raw.supportOwner j)) (raw.cycleNode j) / Real.pi ≤ _)
    (le_refl _ : DiskCovering.Geometry.Basic.VectorAngle.angle (raw.boundarySite (raw.supportOwner j))
      (raw.cycleNode (raw.next (raw.next j))) / Real.pi ≤ _)
  linarith

theorem block_payment6 {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k)
    (hs : raw.supportOwner (raw.next j) = raw.supportOwner j) :
    signedEdge raw j + signedEdge raw (raw.next j) +
      (phi6 (cycleRadius raw j) + phi6 (cycleRadius raw (raw.next (raw.next j)))) / 2 +
      phi6 (cycleRadius raw (raw.next j)) + (23093 / 10000) * raw.arc (raw.supportOwner j) ≤
        4481 / 10000 := by
  have hl := endpoint_linked_payment raw j (raw.cycleNode j)
    (cycle_radius_lower raw j) (cycle_radius_lower raw (raw.next j))
    (by simpa only [sqDist_swap] using (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness_rods raw j).2.1)
    (cycle_length raw j).le (witness_upper_next raw j le_rfl) (cycle_physical raw j)
  have hr := endpoint_linked_payment raw (raw.next j) (raw.cycleNode (raw.next (raw.next j)))
    (cycle_radius_lower raw (raw.next (raw.next j))) (cycle_radius_lower raw (raw.next j))
    (by simpa only [sqDist_swap] using (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.witness_rods raw (raw.next j)).2.2)
    (cycle_length raw (raw.next (raw.next j))).le
    (witness_upper_first raw (raw.next j) le_rfl) (next_cycle_physical raw (raw.next j))
  dsimp only [endpointAngle] at hl hr
  rw [hs] at hr
  have hpair := block_of_endpoint_bounds raw j hs (le_refl _ :
    DiskCovering.Geometry.Basic.VectorAngle.angle (raw.boundarySite (raw.supportOwner j)) (raw.cycleNode j) / Real.pi ≤ _)
    (le_refl _ : DiskCovering.Geometry.Basic.VectorAngle.angle (raw.boundarySite (raw.supportOwner j))
      (raw.cycleNode (raw.next (raw.next j))) / Real.pi ≤ _)
  linarith

theorem exclude_b12k7 {ρ : ℝ} (raw : RawCircle ρ) (filled : FilledCircle raw)
    (hB : raw.B = 12) (hk : raw.k = 7) (hK : raw.supportCount = 7) : False :=
  DiskCovering.N19.Lower.Energy.Scalar.StaircaseBudgets.exclude_b12k7 raw filled hB hk hK (ordinary_payment7 raw)

theorem exclude_b13k5 {ρ : ℝ} (raw : RawCircle ρ) (filled : FilledCircle raw)
    (hB : raw.B = 13) (hk : raw.k = 6) (hK : raw.supportCount = 5) : False :=
  DiskCovering.N19.Lower.Energy.Scalar.StaircaseBudgets.exclude_b13k5 raw filled hB hk hK (ordinary_payment5 raw) (block_payment5 raw)

theorem exclude_b12k6 {ρ : ℝ} (raw : RawCircle ρ) (filled : FilledCircle raw)
    (hB : raw.B = 12) (hk : raw.k = 7) (hK : raw.supportCount = 6) : False :=
  DiskCovering.N19.Lower.Energy.Scalar.StaircaseBudgets.exclude_b12k6 raw filled hB hk hK (ordinary_payment6 raw) (block_payment6 raw)

end
end DiskCovering.N19.Lower.Energy.Scalar.StaircasePointPayments
