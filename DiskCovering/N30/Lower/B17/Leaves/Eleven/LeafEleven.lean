module

public import DiskCovering.N30.Lower.B17.OneDeep.ElevenPaid
public import DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafMixed
public import DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafElevenPrices
public import DiskCovering.N30.Lower.B17.Shape

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafEleven
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (length_vsmul_nonneg)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.N30.Lower.Classification Classification.PhysicalRim Classification.TwoFanFootprints
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N30.Lower.B17.OneDeep OneDeep.Eleven
open scoped BigOperators Classical

noncomputable section

theorem demand_eq : demand = Real.pi * (589777/80000) := by
  norm_num [demand, outerWeight, starWeight, weight, Fin.sum_univ_succ]

/-- Convert the physical angular test and upper prices into the integer account. -/
theorem account_impossible (n₀ n₁ n₂ n₃ : ℕ)
    (owners : n₀ + n₁ + n₂ + n₃ = 17) (edges : n₁ + 2*n₂ + 3*n₃ = 11)
    (window : 13*Real.pi/4 ≤ 0.21981*(n₀:ℝ) + 0.973*(n₁:ℝ) + 1.402*((n₂:ℝ) + n₃))
    (account : demand ≤ 0.6506 + 0.66735*(n₀:ℝ) + 1.6623*(n₁:ℝ) +
      2.7004*(n₂:ℝ) + 3.7818*(n₃:ℝ)) : False := by
  have angle : 4084067 ≤ DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafElevenPrices.mixed n₀ n₁ n₂ n₃ := by
    unfold DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafElevenPrices.mixed
    exact_mod_cast (show (4084067:ℝ) ≤ 87924*(n₀:ℝ) + 389200*(n₁:ℝ) +
      560800*((n₂:ℝ) + n₃) by linarith only [window, Real.pi_gt_d6])
  have paid := DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafElevenPrices.ceiling n₀ n₁ n₂ n₃ owners edges angle
  unfold DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafElevenPrices.charge at paid
  have cap : 13012 + 13347*(n₀:ℝ) + 33246*(n₁:ℝ) + 54008*(n₂:ℝ) +
      75636*(n₃:ℝ) ≤ 463118 := by exact_mod_cast paid
  rw [demand_eq] at account
  linarith only [cap, account, Real.pi_gt_d6]

variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root))

/-- A strict competitor puts each true deep neighbor at scaled distance strictly less than two. -/
theorem neighbor_lt_two (z j : Fin M.diagram.m) (mem : j ∈ neighbors M.diagram.center z) :
    length (vsub (scaledSite M.diagram j) (scaledSite M.diagram z)) < 2 := by
  let D := M.diagram
  obtain ⟨_, w, wz, wj⟩ := mem_neighbors.mp mem
  have distance := Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg
    (cell_distance_le D.covering wj) (cell_distance_le D.covering wz)
  change length (vsub (D.center j) (D.center z)) ≤ 2*D.rho at distance
  rw [vector_eq, length_vsmul_nonneg _ _ (inv_nonneg.mpr u_pos.le)]
  calc
    _ < upperRadius⁻¹ * (2*upperRadius) := mul_lt_mul_of_pos_left
      (by linarith only [distance, D.rho_lt.trans radius_lt_upperRadius]) (inv_pos.mpr u_pos)
    _ = 2 := by rw [mul_left_comm, inv_mul_cancel₀ u_pos.ne', mul_one]

/-- The distant part of the entire shell range has zero deep-star charge, including its lower endpoint. -/
theorem source_zero_of_far {z : Fin M.diagram.m} (single : deepSites M.diagram.center = {z})
    (j : Fin P.size) (far : 2 + E ≤ rad M P j) : sourceBill M P z j = 0 := by
  have inactive : j ∉ near M.diagram P z := by
    intro active
    have dist := neighbor_lt_two M z (P.vertex j) (Finset.mem_filter.mp active).2
    have tri := length_vsub_triangle (scaledSite M.diagram (P.vertex j))
      (scaledSite M.diagram z) (0,0)
    rw [length_vsub_zero, length_vsub_zero] at tri
    change 2 + E ≤ length (scaledSite M.diagram (P.vertex j)) at far
    linarith only [far, tri, dist, z_bound M single]
  simp only [sourceBill, ite_eq_right inactive]

theorem shell_range (j : Fin P.size) :
    rad M P j ∈ Set.Icc (((OneDeep.Eleven.Scalar.Q-3:ℚ):ℝ)) (OneDeep.Eleven.Scalar.Q:ℝ) := by
  rw [Rat.cast_sub, Rat.cast_ofNat, OneDeep.Eleven.Scalar.Qeq]
  refine ⟨shell_lower M P j, ?_⟩
  unfold rad
  rw [scaled_length]
  apply (div_le_iff₀ u_pos).mpr
  rw [inv_mul_cancel₀ u_pos.ne']
  exact length_le_of_sq_le (by norm_num)
    (by linarith only [M.diagram.radial_wall (P.vertex j), sq_nonneg M.diagram.rho])

/-- The owner-to-shell distance traverses the same actual SSO witness at either endpoint of the edge. -/
theorem endpoint_rod (i j : Fin P.size) (atEnd : j = i ∨ j = finRotate P.size i) :
    outer M P i ≤ rad M P j + 2 := by
  let D := M.diagram
  have rods := Classification.TwoFanSupportAngles.outer_rods P i
  have edge : sqDist (D.center (P.vertex j)) (D.center (P.support i)) ≤ (2*D.rho)^2 := by
    rcases atEnd with rfl | rfl
    · exact rods.1
    · exact rods.2
  have dist : length (vsub (D.center (P.vertex j)) (D.center (P.support i))) ≤ 2*D.rho :=
    length_le_of_sq_le (by linarith only [D.radius_nonneg]) edge
  have tri := length_vsub_triangle (D.center (P.support i)) (D.center (P.vertex j)) (0,0)
  rw [length_vsub_zero, length_vsub_zero,
    length_vsub_swap (D.center (P.support i)) (D.center (P.vertex j))] at tri
  unfold outer rad
  rw [scaled_length, scaled_length]
  apply (div_le_iff₀ u_pos).mpr
  rw [add_mul, div_mul_cancel₀ _ u_pos.ne']
  linarith only [tri, dist, D.rho_lt.trans radius_lt_upperRadius]

/-- Apply a frozen joint price to the original SSO endpoint when its star term vanishes. -/
theorem quiet_endpoint {z : Fin M.diagram.m} (i j : Fin P.size)
    (atEnd : j = i ∨ j = finRotate P.size i) (quiet : sourceBill M P z j = 0)
    (k : ℕ) (hk : 0 < k) (multiplicity : h M P (owner M.diagram P i) = k)
    (cap : ℚ) (check : OneDeep.Eleven.Scalar.jointCheck (k:ℚ) cap 29 (OneDeep.Eleven.Scalar.Q-1) OneDeep.Eleven.Scalar.Q (OneDeep.Eleven.Scalar.Q-3) OneDeep.Eleven.Scalar.Q = true) :
    edgeBill M P z i j ≤ (cap:ℝ) := by
  let o := owner M.diagram P i
  have outer_id : length (scaledSite M.diagram (M.diagram.boundary.owner o)) = outer M P i := by
    exact congrArg (fun t => length (scaledSite M.diagram t)) (owner_id M.diagram P i)
  have ob := owner_range M o
  rw [outer_id] at ob
  have tb := shell_range M P j
  have op : 0 < outer M P i :=
    lt_of_lt_of_le (by norm_num [OneDeep.Eleven.Scalar.Q] : (0:ℝ) < ((OneDeep.Eleven.Scalar.Q-1:ℚ):ℝ)) ob.1
  have tp : 0 < rad M P j :=
    lt_of_lt_of_le (by norm_num [OneDeep.Eleven.Scalar.Q] : (0:ℝ) < ((OneDeep.Eleven.Scalar.Q-3:ℚ):ℝ)) tb.1
  have actual := OneDeep.Eleven.Scalar.jointCheck_sound op tp (endpoint_rod M P i j atEnd) 29 ob tb check
  rw [OneDeep.Eleven.Scalar.amount_rings] at actual
  have arc := actual_arc M o
  rw [outer_id] at arc
  have owner_cost : ownerBill M o ≤ OneDeep.Eleven.Scalar.amount OneDeep.Eleven.Scalar.outerRings (outer M P i) := by
    rw [OneDeep.Eleven.Scalar.amount_outer]
    unfold ownerBill sitePhi
    rw [outer_id]
    exact add_le_add (mul_le_mul_of_nonneg_left arc (by norm_num [outerWeight] : (0:ℝ)≤outerWeight)) le_rfl
  have cost := div_le_div_of_nonneg_right owner_cost (show 0 ≤ (k:ℝ) by exact_mod_cast hk.le)
  change endpointFee (outer M P i) (rad M P j) +
    (sitePhi M (P.vertex j) + starWeight * sourceBill M P z j) +
    ownerBill M o / (h M P o:ℝ) ≤ (cap:ℝ)
  rw [quiet, mul_zero, add_zero, multiplicity]
  change endpointFee (outer M P i) (rad M P j) + phi (rad M P j) + ownerBill M o / (k:ℝ) ≤ _
  have same : ((k:ℚ):ℝ) = (k:ℝ) := by norm_cast
  simp only [same] at actual
  exact (add_le_add le_rfl cost).trans actual

/-- Each of the three support multiplicities uses the actual tariff from its original grid. -/
theorem distant_prices {z : Fin M.diagram.m} (single : deepSites M.diagram.center = {z})
    (i j : Fin P.size) (atEnd : j = i ∨ j = finRotate P.size i) (far : 2 + E ≤ rad M P j) :
    (h M P (owner M.diagram P i) = 1 → edgeBill M P z i j ≤ 25961/15625) ∧
    (h M P (owner M.diagram P i) = 2 → edgeBill M P z i j ≤ 2699037/2000000) ∧
    (h M P (owner M.diagram P i) = 3 → edgeBill M P z i j ≤ 3779687/3000000) := by
  have quiet := source_zero_of_far M P single j far
  refine ⟨?_, ?_, ?_⟩
  · intro hk
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      quiet_endpoint M P i j atEnd quiet 1 (by decide) hk _ OneDeep.Eleven.Scalar.joint1
  · intro hk
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      quiet_endpoint M P i j atEnd quiet 2 (by decide) hk _ OneDeep.Eleven.Scalar.joint2
  · intro hk
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      quiet_endpoint M P i j atEnd quiet 3 (by decide) hk _ OneDeep.Eleven.Scalar.joint3

end
end DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafEleven
