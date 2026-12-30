module

public import DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable
public import DiskCovering.N30.Lower.Residual.FlowDuality.SliceHooks

@[expose] public section

/-!
Closes the `TopoB` `a = 0` corner gaps, the `m = 29` routing gaps
(`hNoK7`, `hC1ZeroK8`, `hB17D1DegGe6`), and the `m = 30, d = 1, a = 0`
`k* = 5` gaps via exact `OB3 (k*, h, j)` winding on `DeepCoreRing` and
`outerCoreApex` pocket counting (using the verified `Frontend.IntervalChecks` `OB3` intervals):

1. **Exact `OB3 (k*, h, j)` winding on `DeepCoreRing D`**:
   - Proves `signedAngle_abs_le_arcsin_of_dist_le` and
     `ob3_deepCoreRing_winding_bound` on EVERY `ResidualTarget D` with
     `DeepGraphConnected D` (`CR.R = (deepShellSites D).card`,
     `h = #{j: CR.outerCoreApex j ∈ pureShellSites D}`):
     `2π ≤ 2 * ob3CoreWindingRHS Q0 CR.R h jT`.
   - Extends `Frontend.IntervalChecks.ob3ExcludedTuples` with `(7, 0, 0)` and
     `(7, 1, 1)` (`decide +kernel`) and proves antitonicity in `j` via
     `ob3AIv + ob3BIv > ob3CIv` (`decide +kernel`).
   - Combined with `outerCoreApex_distinct_on_pureShell` (`h ≤ |pureShellSites D|`),
     proves unconditionally (for ALL `B, d, e1, e2, a, c1, c2`, both `m = 29`
     and `m = 30`):
     - `shellCount D = 7 → False`
     - `shellCount D = 8 → (pureShellSites D).card = 0` (hence `c1 = c2 = 0`).

2. **Exact `singlePocketCount D ≤ CR.R` (`attachedLeafCount D = 0`)**:
   - `singlePocketCount_le_deepCoreRing_R` (no `CoreBlockCover` needed!) and
     `singlePocketCount_le_siteDegree_of_d1_a0`.
   - `singlePocketCount_add_doublePocketCount_le_deepCoreRing_R_of_noCut`
     (for `c2 = 1` given the 2-core-neighbor property of double pockets).

3. **Closed `TopoB` corner gaps (3/3)**:
   - `hB19Tip4_closed` (`m = 30, B = 19, d ∈ {3, 4}, c1 ≥ 1 → False`, even
     without `e1 ≤ 2`, `e2 = 0`, `a = 0`, `c2 = 0`, `gTip = 4`).
   - `hB17D2G3_closed` (`m = 30, B = 17, d = 2, a = 0, c2 = 0, c1 ≥ 6 → False`).
   - `hB18D2G3_closed` (`m = 30, B = 18, d = 2, a = 0, c2 = 0, c1 ≥ 6 → False`).
   - Gap-free exports: `topoB151719_k4Residual_a0_fully_closed`,
     `topoB18_k4Residual_a0_fully_closed`, `hK4_151719_fully_wired`,
     `hK4_18_fully_wired`.

4. **Closed `m = 29` routing gaps (3/3)**:
   - `m29_hNoK7_closed` (unconditional — NO `a = 0` or `c2 = 0` needed).
   - `m29_hC1ZeroK8_closed` (unconditional — yields `c1 = 0 ∧ c2 = 0`).
   - `m29_hB17D1DegGe6_closed` (needs only `doublePocketCount D = 0`).
   - Export `hM29OuterplanarRoute_of_noC2_noB16D1` (only `doublePocketCount D = 0`
     and `¬ (D.B = 16 ∧ deepCount D = 1)` remain).

5. **`m = 30, d = 1, a = 0` `k* = 5` closures**:
   - `m30_b17_d1_kStar_ge_six_of_a0_c2_0` (unconditional given `a = 0, c2 = 0`).
   - `m30_b18_d1_kStar_ge_six_of_a0_c2_0` (unconditional given `a = 0, c2 = 0`).
   - `m30_b17_d1_kStar_ge_six_of_a0_c2_le_one_of_noCut` (covers `c2 ≤ 1`).
-/

namespace DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic
  (dot cross length length_nonneg length_sq sqNorm vsub dot_le_length_mul)
open DiskCovering.Geometry.Basic.VectorAngle (angle angle_mem_Icc gram angle_symm)
open DiskCovering.Geometry.Basic.SignedAngle
  (value abs_value value_add_of_halfPlane dot_pos_of_common_disk)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent pair_mem_voronoiEdges_iff)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices directedEdges directed_edge_unique)
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount (boundary_center_far)
open DiskCovering.Geometry.CentralPatch.CentralBarrier (shell_far)
open DiskCovering.N30.Root (radius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 ResidualTarget rho_pos Q0_gt_four upperRadius_lt_quarter)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff adjacent_of_face
   deep_neighbor_mem_interior interior_degree_ge_four)
open DiskCovering.N30.Lower.Exact.FixedInterval (S piLo FixedIv)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification
  (ob3CoreWindingRHS residual_graph_conservation)
open DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks
  (ob3AIv ob3BIv ob3CIv ob3AIv_contains ob3BIv_contains ob3CIv_contains
   ob3WindingIv ob3WindingIv_contains ob3ExcludedTuples)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites siteDegree fanDegree singleEarCount quadCapCount
   attachedLeafSites attachedLeafCount pureShellSites deepShellSites
   singlePocketSites singlePocketCount doublePocketEdges doublePocketCount
   deepFaces deepCoreBoundary deepCoreBoundary_edges_are_SS
   deepCoreBoundary_winding_two_pi one_deep_site_degree_ge_five
   disjoint_shell_deep ShellSites_subset_interior DeepSites_subset_interior
   ShellSites_card DeepSites_card actualDirectedBoundary_eq_boundaryEdges site_trichotomy)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (DomainBox extractDomainPoint maxCoreFanDegree maxTipFanDegree dddFaceCount CellApplies)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (pureShell_pocket_conservation_of_no_P3)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (noP3_pureShell_of_cover pureShell_pocket_conservation_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds (deepGraphConnected_of_m30)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (dssFaces)
open DiskCovering.N30.Lower.Residual.OneDeep.Realization (deepShellSites_union_pureShellSites)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (DeepGraphConnected DeepCoreRing extractDeepCoreRing
   outerCoreApex_not_deepShell no_pureShell_path_between_nonconsecutive_core
   core_consecutive_clique_card_le_two pureShell_path_step_contains_outerCoreApex
   outerCoreApex_distinct_on_pureShell CoreConsecutive)
open DiskCovering.N30.Lower.Residual.FlowDuality.SliceHooks
  (m29_noP3_pureShell_of_cover m29_deepGraphConnected_of_cover)
open DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas
  (m29_attachedLeafCount_eq_zero m29_b17_d1_deg_ge_six_of_c1_le_deg m29_outerplanar_fLeOuter)
open DiskCovering.N30.Lower.Residual.FlowDuality.RouteAudits
  (residualA0RouteTable checkPartSliceRouteAll checkPartSliceRouteAll_of_sub
   topoB151719_k4Residual_a0_closed topoB18_k4Residual_a0_closed
   TopoB151719K4ResidualExact TopoB18K4ResidualExact)
open DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable
  (hK4_151719_wired hK4_18_wired hM29OuterplanarRoute_of_sublemmas)
open DiskCovering.N30.Lower.Residual.Frontend.ExcisedRouting
  (TopoB151719ZeroObligation TopoB18ZeroObligation)
open DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
  (TopoB151719K4Residual TopoB18K4Residual)
open DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
  (K4DispatchHooks k4BunPayloads k4PotPayloads k4BundleLoc m29OuterplanarFdIndices)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K4RawBundle K4PotSlice decodeK4RawBundle decodeK4Pot checkRawSliceMatchesBox)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction (checkRawSliceC2PriceBoxGuard)

open scoped BigOperators Classical

/-! ## Section 1: Elementary `SignedAngle` Bounds & Extended `OB3` on `DeepCoreRing` -/

private lemma S_pos_real : (0 : ℝ) < (S : ℝ) := by
  exact_mod_cast (show (0 : Int) < S by decide)

private lemma sqDist_eq_sq_length_vsub (p q : Point) :
    sqDist p q = (length (vsub p q)) ^ 2 := by
  rw [length_sq]; dsimp [sqDist, sqNorm, vsub]

private lemma length_vsub_symm (p q : Point) :
    length (vsub p q) = length (vsub q p) := by
  change Real.sqrt (sqNorm (vsub p q)) = Real.sqrt (sqNorm (vsub q p))
  congr 1; dsimp [sqNorm, vsub]; ring

private lemma length_sub_le_vsub (p q : Point) :
    length p - length q ≤ length (vsub p q) := by
  have hp := length_sq p; have hq := length_sq q; have hd := length_sq (vsub p q)
  have hcs : dot q (vsub p q) ≤ length q * length (vsub p q) :=
    dot_le_length_mul q (vsub p q)
  have hsq : sqNorm p = sqNorm q + sqNorm (vsub p q) + 2 * dot q (vsub p q) := by
    dsimp [sqNorm, vsub, dot]; ring
  have hnn : 0 ≤ length q + length (vsub p q) := add_nonneg (length_nonneg _) (length_nonneg _)
  have hle : (length p) ^ 2 ≤ (length q + length (vsub p q)) ^ 2 := by nlinarith
  nlinarith [length_nonneg p]

private lemma length_vsub_triangle (p q r : Point) :
    length (vsub p r) ≤ length (vsub p q) + length (vsub q r) := by
  have h1 := length_sq (vsub p q)
  have h2 := length_sq (vsub q r)
  have h3 := length_sq (vsub p r)
  have hcs := dot_le_length_mul (vsub p q) (vsub q r)
  have hid : sqNorm (vsub p r) = sqNorm (vsub p q) + sqNorm (vsub q r) +
      2 * dot (vsub p q) (vsub q r) := by dsimp [sqNorm, vsub, dot]; ring
  have hnn : 0 ≤ length (vsub p q) + length (vsub q r) :=
    add_nonneg (length_nonneg _) (length_nonneg _)
  nlinarith [length_nonneg (vsub p r)]

private lemma dot_pos_of_dist_lt {w p : Point} {r : ℝ}
    (hr : 0 ≤ r) (hw : r < length w) (hwp : length (vsub p w) ≤ r) :
    0 < dot w p := by
  have hcs : dot w (vsub w p) ≤ length w * length (vsub w p) :=
    dot_le_length_mul w (vsub w p)
  have hsym : length (vsub w p) = length (vsub p w) := length_vsub_symm w p
  have hid : dot w p = (length w) ^ 2 - dot w (vsub w p) := by
    rw [length_sq]; dsimp [dot, sqNorm, vsub]; ring
  have hprod : 0 < length w * (length w - r) :=
    mul_pos (lt_of_le_of_lt hr hw) (sub_pos.mpr hw)
  nlinarith

/-- If `|v - u| ≤ r < |u|` with `0 < r`, then `|SignedAngle.value u v| ≤ arcsin (r / |u|)`. -/
private theorem signedAngle_abs_le_arcsin_of_dist_le (u v : Point) {r : ℝ}
    (hr : 0 < r) (hu : r < length u) (hd : length (vsub v u) ≤ r) :
    |value u v| ≤ Real.arcsin (r / length u) := by
  have hu_pos : 0 < length u := lt_trans hr hu
  have hdot : 0 < dot u v := dot_pos_of_dist_lt hr.le hu hd
  have hv_pos : 0 < length v := by
    have := length_sub_le_vsub u v
    rw [length_vsub_symm] at this; linarith
  have hmem := angle_mem_Icc u v
  have hcos_pos : 0 < Real.cos (angle u v) := by
    have hg := gram u v
    nlinarith [mul_pos hu_pos hv_pos]
  have hang_le : angle u v ≤ Real.pi / 2 := by
    by_contra hgt; push Not at hgt
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hgt.le (by linarith [hmem.2])
    linarith
  have hcross_sq : (cross u v) ^ 2 ≤ (length v) ^ 2 * r ^ 2 := by
    have hid : cross u v = cross (vsub u v) v := by dsimp [cross, vsub]; ring
    have hlag : (cross (vsub u v) v) ^ 2 ≤ sqNorm (vsub u v) * sqNorm v := by
      dsimp [cross, sqNorm]; nlinarith [sq_nonneg ((vsub u v).1 * v.1 + (vsub u v).2 * v.2)]
    rw [← hid, ← length_sq, ← length_sq] at hlag
    rw [length_vsub_symm] at hlag
    have hd2 : (length (vsub v u)) ^ 2 ≤ r ^ 2 := by nlinarith [length_nonneg (vsub v u)]
    nlinarith [sq_nonneg (length v)]
  have hcross_eq : (cross u v) ^ 2 = (length u * length v * Real.sin (angle u v)) ^ 2 := by
    have hsc := DiskCovering.Geometry.Basic.SignedAngle.cross_value u v
    have habs : |Real.sin (value u v)| = Real.sin (angle u v) := by
      have hsn : 0 ≤ Real.sin (angle u v) := Real.sin_nonneg_of_nonneg_of_le_pi hmem.1 hmem.2
      unfold value at *
      split_ifs <;> simp [abs_of_nonneg hsn]
    rw [hsc, mul_pow, mul_pow, ← sq_abs (Real.sin (value u v)), habs]; ring
  have hsin_nn : 0 ≤ Real.sin (angle u v) := Real.sin_nonneg_of_nonneg_of_le_pi hmem.1 hmem.2
  have hsin_le : Real.sin (angle u v) ≤ r / length u := by
    rw [le_div_iff₀ hu_pos]
    have h1 : (length u * Real.sin (angle u v)) ^ 2 ≤ r ^ 2 := by
      have hvp : 0 < (length v) ^ 2 := sq_pos_of_pos hv_pos
      nlinarith
    nlinarith [mul_nonneg hu_pos.le hsin_nn]
  rw [abs_value, ← Real.arcsin_sin (by linarith [hmem.1] : -(Real.pi / 2) ≤ angle u v) hang_le]
  exact Real.arcsin_le_arcsin hsin_le

/-- Extended `OB3` excluded `(k, h, j)` list adding `(7, 0, 0)` and `(7, 1, 1)`. -/
def ob3ExtExcludedTuples : List (Nat × Nat × Nat) :=
  (7, 0, 0) :: (7, 1, 1) :: ob3ExcludedTuples

private def checkOB3ExtWindingU30 : Bool :=
  ob3ExtExcludedTuples.all (fun (k, h, j) => (ob3WindingIv k h j).hi < piLo) &&
  (0 < (FixedIv.sub (FixedIv.add ob3AIv ob3BIv) ob3CIv).lo)

private theorem checkOB3ExtWindingU30_ok : checkOB3ExtWindingU30 = true := by
  decide +kernel

theorem ob3_ext_winding_lt_pi {k h j : Nat} (hmem : (k, h, j) ∈ ob3ExtExcludedTuples) :
    ob3CoreWindingRHS Q0 k h j < Real.pi := by
  have hw := checkOB3ExtWindingU30_ok
  unfold checkOB3ExtWindingU30 at hw
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
  have hlt := hw.1 (k, h, j) hmem
  have h1 := (ob3WindingIv_contains k h j).2
  have h2 : ((ob3WindingIv k h j).hi : ℝ) / (S : ℝ) < (piLo : ℝ) / (S : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
  exact lt_of_le_of_lt h1 (h2.trans_le FixedIv.pi_contains.1)

private theorem ob3_ab_gt_c :
    Real.arcsin (2 / (Q0 - 2)) ≤ Real.arcsin (1 / (Q0 - 2)) + Real.arcsin (1 / (Q0 - 3)) := by
  have hw := checkOB3ExtWindingU30_ok
  unfold checkOB3ExtWindingU30 at hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  have hc := FixedIv.sub_contains (FixedIv.add_contains ob3AIv_contains ob3BIv_contains) ob3CIv_contains
  have hlo : 0 < ((FixedIv.sub (FixedIv.add ob3AIv ob3BIv) ob3CIv).lo : ℝ) / (S : ℝ) :=
    div_pos (by exact_mod_cast hw.2) S_pos_real
  linarith [hc.1]

private theorem ob3CoreWindingRHS_le_j_one {k h j : ℕ}
    (hh0 : 0 < h) (hhk : h < k) (hj1 : 1 ≤ j) (hjh : j ≤ h) (hjkh : j ≤ k - h) :
    ob3CoreWindingRHS Q0 k h j ≤ ob3CoreWindingRHS Q0 k h 1 := by
  have hne0 : h ≠ 0 := by omega
  have hnek : h ≠ k := by omega
  simp only [ob3CoreWindingRHS, hne0, hnek, ↓reduceIte]
  have hsub1 : ((k - h - j : ℕ) : ℝ) = ((k - h - 1 : ℕ) : ℝ) - ((j - 1 : ℕ) : ℝ) := by
    have : k - h - j + (j - 1) = k - h - 1 := by omega
    linarith [show ((k - h - j : ℕ) : ℝ) + ((j - 1 : ℕ) : ℝ) = ((k - h - 1 : ℕ) : ℝ) by exact_mod_cast this]
  have hsub2 : ((h - j : ℕ) : ℝ) = ((h - 1 : ℕ) : ℝ) - ((j - 1 : ℕ) : ℝ) := by
    have : h - j + (j - 1) = h - 1 := by omega
    linarith [show ((h - j : ℕ) : ℝ) + ((j - 1 : ℕ) : ℝ) = ((h - 1 : ℕ) : ℝ) by exact_mod_cast this]
  have hsub3 : (j : ℝ) = 1 + ((j - 1 : ℕ) : ℝ) := by
    have : 1 + (j - 1) = j := by omega
    linarith [show (1 : ℝ) + ((j - 1 : ℕ) : ℝ) = (j : ℝ) by exact_mod_cast this]
  rw [hsub1, hsub2, hsub3]
  have habc := ob3_ab_gt_c
  have hnn : (0 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Cyclic transition counting on `Fin R` (`1 ≤ R`). -/
private theorem cyclic_transitions_balance {R : ℕ} (hR : 1 ≤ R) (p : Fin R → Bool) :
    let h := (Finset.univ.filter fun j : Fin R => p j = true).card
    let nRR := (Finset.univ.filter fun j : Fin R => p j = false ∧ p (finRotate R j) = false).card
    let nCC := (Finset.univ.filter fun j : Fin R => p j = true ∧ p (finRotate R j) = true).card
    let nRC := (Finset.univ.filter fun j : Fin R => p j = false ∧ p (finRotate R j) = true).card
    let nCR := (Finset.univ.filter fun j : Fin R => p j = true ∧ p (finRotate R j) = false).card
    nRC = nCR ∧ nRR + nRC = R - h ∧ nCC + nCR = h ∧
    (h = 0 ∨ h = R → nRC = 0) ∧
    (0 < h ∧ h < R → 1 ≤ nRC ∧ nRC ≤ h ∧ nRC ≤ R - h) := by
  intro h nRR nCC nRC nCR
  have hR_sum : (Finset.univ.filter fun j : Fin R => p j = false).card = R - h := by
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin R => p j = false)
        (Finset.univ.filter fun j : Fin R => p j = true) :=
      Finset.disjoint_left.mpr fun j h1 h2 => by
        have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
        rw [a] at b; cases b
    have hunion : (Finset.univ.filter fun j : Fin R => p j = false) ∪
        (Finset.univ.filter fun j : Fin R => p j = true) = Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases p j <;> simp
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_fin] at hc; omega
  have hRR_RC : nRR + nRC = R - h := by
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin R => p j = false ∧ p (finRotate R j) = false)
        (Finset.univ.filter fun j : Fin R => p j = false ∧ p (finRotate R j) = true) :=
      Finset.disjoint_left.mpr fun j h1 h2 => by
        have a := (Finset.mem_filter.mp h1).2.2; have b := (Finset.mem_filter.mp h2).2.2
        rw [a] at b; cases b
    have hunion : (Finset.univ.filter fun j : Fin R => p j = false ∧ p (finRotate R j) = false) ∪
        (Finset.univ.filter fun j : Fin R => p j = false ∧ p (finRotate R j) = true) =
        Finset.univ.filter fun j : Fin R => p j = false := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases p (finRotate R j) <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hR_sum]
  have hCC_CR : nCC + nCR = h := by
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin R => p j = true ∧ p (finRotate R j) = true)
        (Finset.univ.filter fun j : Fin R => p j = true ∧ p (finRotate R j) = false) :=
      Finset.disjoint_left.mpr fun j h1 h2 => by
        have a := (Finset.mem_filter.mp h1).2.2; have b := (Finset.mem_filter.mp h2).2.2
        rw [a] at b; cases b
    have hunion : (Finset.univ.filter fun j : Fin R => p j = true ∧ p (finRotate R j) = true) ∪
        (Finset.univ.filter fun j : Fin R => p j = true ∧ p (finRotate R j) = false) =
        Finset.univ.filter fun j : Fin R => p j = true := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases p (finRotate R j) <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hrot_false : (Finset.univ.filter fun j : Fin R => p (finRotate R j) = false).card = R - h := by
    rw [← hR_sum]
    refine Finset.card_bij (fun j _ => finRotate R j)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ heq => (finRotate R).injective heq)
      (fun j hj => ⟨(finRotate R).symm j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [(finRotate R).apply_symm_apply]; exact (Finset.mem_filter.mp hj).2⟩,
        (finRotate R).apply_symm_apply j⟩)
  have hRR_CR : nRR + nCR = R - h := by
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin R => p j = false ∧ p (finRotate R j) = false)
        (Finset.univ.filter fun j : Fin R => p j = true ∧ p (finRotate R j) = false) :=
      Finset.disjoint_left.mpr fun j h1 h2 => by
        have a := (Finset.mem_filter.mp h1).2.1; have b := (Finset.mem_filter.mp h2).2.1
        rw [a] at b; cases b
    have hunion : (Finset.univ.filter fun j : Fin R => p j = false ∧ p (finRotate R j) = false) ∪
        (Finset.univ.filter fun j : Fin R => p j = true ∧ p (finRotate R j) = false) =
        Finset.univ.filter fun j : Fin R => p (finRotate R j) = false := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases p j <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hrot_false]
  have hbal : nRC = nCR := by omega
  refine ⟨hbal, hRR_RC, hCC_CR, fun hz => by rcases hz with hz | hz <;> omega, fun ⟨hpos, hlt⟩ => ?_⟩
  refine ⟨?_, by omega, by omega⟩
  by_contra h0; push Not at h0
  have hRC0 : (Finset.univ.filter fun j : Fin R => p j = false ∧ p (finRotate R j) = true) = ∅ :=
    Finset.card_eq_zero.mp (by omega)
  have hstep : ∀ j : Fin R, p j = false → p (finRotate R j) = false := by
    intro j hj
    cases hnext : p (finRotate R j)
    · rfl
    · have hm : j ∈ Finset.univ.filter fun j : Fin R => p j = false ∧ p (finRotate R j) = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hnext⟩
      rw [hRC0] at hm; exact (Finset.notMem_empty j hm).elim
  obtain ⟨j0, hj0⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter fun j : Fin R => p j = false).card by omega)
  obtain ⟨j1, hj1⟩ := Finset.card_pos.mp hpos
  have hj0f : p j0 = false := (Finset.mem_filter.mp hj0).2
  have hj1t : p j1 = true := (Finset.mem_filter.mp hj1).2
  have hiter : ∀ t : ℕ, p ((finRotate R)^[t] j0) = false := by
    intro t; induction t with
    | zero => exact hj0f
    | succ k ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
  have hval_iter : ∀ t : ℕ, ((finRotate R)^[t] j0).val = (j0.val + t) % R := by
    intro t; induction t with
    | zero => simp [Nat.mod_eq_of_lt j0.isLt]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hrot_val : ∀ x : Fin R, (finRotate R x).val = (x.val + 1) % R := by
        intro x
        rw [finRotate_apply]
        by_cases hR1 : R = 1
        · subst hR1; omega
        · cases R with
          | zero => omega
          | succ n =>
            change (x + 1).val = (x.val + 1) % (n + 1)
            rw [Fin.val_add]; simp
      rw [hrot_val, ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  let t := (j1.val + R - j0.val) % R
  have hreach : (finRotate R)^[t] j0 = j1 := by
    apply Fin.ext; rw [hval_iter]
    rw [show (j0.val + t) % R = (j0.val + (j1.val + R - j0.val)) % R by
      simp [t, Nat.add_mod]]
    rw [show j0.val + (j1.val + R - j0.val) = j1.val + R by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j1.isLt]
  have := hiter t; rw [hreach, hj1t] at this; cases this

/-- `deepCoreBoundary D` equals the exact `CR.R`-edge cycle of `CR: DeepCoreRing D`. -/
theorem deepCoreBoundary_eq_ring_edges (D : RadialStrictVoronoiCover 30 radius)
    (hConn : DeepGraphConnected D) (CR : DeepCoreRing D) :
    deepCoreBoundary D =
      Finset.univ.image (fun j : Fin CR.R => (CR.core j, CR.core (finRotate CR.R j))) := by
  ext e
  constructor
  · intro he
    have hss := deepCoreBoundary_edges_are_SS D he
    rw [deepCoreBoundary, actualDirectedBoundary_eq_boundaryEdges D] at he
    obtain ⟨heIn, _⟩ := Finset.mem_filter.mp he
    obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp heIn
    have hnotdisj : ¬ Disjoint f.val (DeepSites D) := (Finset.mem_filter.mp hf).2
    rw [Finset.not_disjoint_iff] at hnotdisj
    obtain ⟨z, hzf, hzd⟩ := hnotdisj
    have h12 : e.1 ≠ e.2 := hss.2.2.1.1
    have ⟨_, _, he1f, he2f, _, _, _, _⟩ :=
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners
        D.normalizedCover f hef
    have hze1 : z ≠ e.1 := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) hss.1 (h ▸ hzd)
    have hze2 : z ≠ e.2 := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) hss.2.1 (h ▸ hzd)
    have hfval : f.val = {z, e.1, e.2} := by
      have hsub : ({z, e.1, e.2} : Finset (Fin D.m)) ⊆ f.val := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard3 : ({z, e.1, e.2} : Finset (Fin D.m)).card = 3 := by
        simp [hze1, hze2, h12]
      have hfcard : f.val.card ≤ 3 := by rw [← positiveTriangle_vertices f]; exact Finset.card_le_three
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hfdss : f ∈ dssFaces D := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_⟩
      have hEq : f.val ∩ DeepSites D = {z} := by
        rw [hfval]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hxD⟩
          · rfl
          · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) hss.1 hxD).elim
          · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) hss.2.1 hxD).elim
        · rintro rfl; exact ⟨Or.inl rfl, hzd⟩
      rw [hEq, Finset.card_singleton]
    have hmemList : f ∈ (List.finRange CR.R).map CR.dssFace :=
      CR.dss_perm.symm.subset (Finset.mem_toList.mpr hfdss)
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hmemList
    have hdirJ := CR.dssFace_dir j
    simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton] at hef hdirJ
    have hneD1 : CR.deepRight j ∉ ShellSites D := fun h =>
      Finset.disjoint_left.mp (disjoint_shell_deep D) h (CR.deepRight_mem j)
    have hsame : ∀ a b : Fin D.m, (a, b) ∈ directedEdges (positiveTriangle (CR.dssFace j)) →
        a ∈ ShellSites D → b ∈ ShellSites D → (a, b) = (CR.core j, CR.core (finRotate CR.R j)) := by
      intro a b hab ha hb
      obtain ⟨_, _, ham', hbm', hne_ab, _, _, _⟩ :=
        DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners
          D.normalizedCover (CR.dssFace j) hab
      have ham : a ∈ ({CR.deepRight j, CR.core j, CR.core (finRotate CR.R j)} : Finset _) := by
        rw [← CR.dssFace_verts j]; exact ham'
      have hbm : b ∈ ({CR.deepRight j, CR.core j, CR.core (finRotate CR.R j)} : Finset _) := by
        rw [← CR.dssFace_verts j]; exact hbm'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ham hbm
      have ha' := ham.resolve_left (fun h => hneD1 (h ▸ ha))
      have hb' := hbm.resolve_left (fun h => hneD1 (h ▸ hb))
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact (hne_ab rfl).elim
      · rfl
      · exfalso
        have ht := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_valid
          D.normalizedCover (CR.dssFace j)
        have hfor := CR.dssFace_dir j
        have hrev : (CR.core (finRotate CR.R j), CR.core j) ∈
            directedEdges (positiveTriangle (CR.dssFace j)) := hab
        simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hfor hrev
        have hne_c : CR.core j ≠ CR.core (finRotate CR.R j) := (CR.core_adj_next j).1
        rcases hfor with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hrev with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact hne_c (h1.trans h3.symm)
        · exact ht.2.2.1 (h4.symm.trans h1)
        · exact ht.2.1.1 (h2.symm.trans h3)
        · exact ht.2.2.1 (h2.symm.trans h3)
        · exact hne_c (h1.trans h3.symm)
        · exact ht.1.1 (h4.symm.trans h1)
        · exact ht.2.1.1 (h4.symm.trans h1)
        · exact ht.1.1 (h2.symm.trans h3)
        · exact hne_c (h1.trans h3.symm)
      · exact (hne_ab rfl).elim
    refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
    exact (hsame e.1 e.2 (by simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton]; exact hef)
      hss.1 hss.2.1).symm
  · intro he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    rw [deepCoreBoundary, actualDirectedBoundary_eq_boundaryEdges D]
    have hdssDeep : CR.dssFace j ∈ deepFaces D := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.not_disjoint_iff]
      exact ⟨CR.deepRight j, by rw [CR.dssFace_verts j]; simp, CR.deepRight_mem j⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨CR.dssFace j, hdssDeep, CR.dssFace_dir j⟩, ?_⟩
    intro hrev
    obtain ⟨g, hgDeep, hgr⟩ := Finset.mem_biUnion.mp hrev
    have hgEq : g = CR.outerCoreFace j :=
      directed_edge_unique D.normalizedCover g (CR.outerCoreFace j)
        (CR.core (finRotate CR.R j), CR.core j) hgr (CR.outerCoreFace_spec j).2.2.2
    subst hgEq
    have hnd := (Finset.mem_filter.mp hgDeep).2
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨z, hzF, hzD⟩ := hnd
    rw [(CR.outerCoreApex_spec j).2.2.2] at hzF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzF
    rcases hzF with rfl | rfl | rfl
    · exact CR.outerCoreApex_not_deep hConn j hzD
    · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (CR.core_mem_shell _) hzD
    · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (CR.core_mem_shell _) hzD

set_option maxHeartbeats 600000 in
/-- **Exact `OB3 (k*, h, j)` Winding Theorem Directly on `DeepCoreRing D`**:
for every `ResidualTarget D` with `DeepGraphConnected D` and `CR:= extractDeepCoreRing D hT hConn`,
letting `h = #{j: CR.outerCoreApex j ∈ pureShellSites D}`, `OB3` unconditionally excludes
`CR.R ≤ 4`, `(CR.R = 5 ∧ h ≤ 4)`, `(CR.R = 6 ∧ h ≤ 3)`, and `(CR.R = 7 ∧ h ≤ 1)`. -/
theorem ob3_deepCoreRing_winding_bound (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hConn : DeepGraphConnected D) (CR : DeepCoreRing D) :
    let h := (Finset.univ.filter fun j : Fin CR.R => CR.outerCoreApex j ∈ pureShellSites D).card
    5 ≤ CR.R ∧ (CR.R = 5 → 5 ≤ h) ∧ (CR.R = 6 → 4 ≤ h) ∧ (CR.R = 7 → 2 ≤ h) := by
  intro h
  have hρpos : 0 < D.rho := rho_pos D
  have hρ_lt_u : D.rho < upperRadius := hT.1
  have hρ_lt_q : D.rho < 1 / 4 := hρ_lt_u.trans upperRadius_lt_quarter
  have hQ0_gt : 4 < Q0 := Q0_gt_four
  have hQ_le : Q0 ≤ 1 / D.rho := by
    unfold Q0; exact one_div_le_one_div_of_le hρpos hρ_lt_u.le
  have h1m2 : D.rho < 1 - 2 * D.rho := by linarith
  have h1m3 : 0 < 1 - 3 * D.rho := by linarith
  have hρ_le_219 : D.rho ≤ 219 / 1000 := by
    have : upperRadius ≤ 219 / 1000 := by norm_num [upperRadius, upperRadiusQ]
    linarith
  have hdot_ss_pos : 0 < (1 - 3 * D.rho) ^ 2 - 2 * D.rho ^ 2 := by nlinarith
  -- Classify each core-ring edge: `true` = pure-shell apex (`C`), `false` = boundary apex (`R`).
  let isC : Fin CR.R → Bool := fun j => decide (CR.outerCoreApex j ∈ pureShellSites D)
  have hapex_B_of_false : ∀ j : Fin CR.R, isC j = false → CR.outerCoreApex j ∈ BoundarySites D := by
    intro j hj
    have hnotP : CR.outerCoreApex j ∉ pureShellSites D := by simpa [isC] using hj
    have hnotD : CR.outerCoreApex j ∉ DeepSites D := CR.outerCoreApex_not_deep hConn j
    have hnotDS : CR.outerCoreApex j ∉ deepShellSites D := outerCoreApex_not_deepShell hConn CR j
    rcases site_trichotomy D (CR.outerCoreApex j) with hB | hS | hD
    · exact hB
    · by_cases hDS : ∃ z ∈ DeepSites D, VoronoiAdjacent D.center (CR.outerCoreApex j) z
      · exact (hnotDS (Finset.mem_filter.mpr ⟨hS, hDS⟩)).elim
      · push Not at hDS; exact (hnotP (Finset.mem_filter.mpr ⟨hS, hDS⟩)).elim
    · exact (hnotD hD).elim
  let mPt : Fin CR.R → Point := fun j =>
    if isC j = false then D.witness (CR.outerCoreFace j)
    else (((D.center (CR.core j)).1 + (D.center (CR.core (finRotate CR.R j))).1) / 2,
          ((D.center (CR.core j)).2 + (D.center (CR.core (finRotate CR.R j))).2) / 2)
  have hW_far : ∀ j : Fin CR.R, isC j = false → 1 - 2 * D.rho ≤ length (mPt j) := by
    intro j hj
    have hO : 1 - D.rho ≤ length (D.center (CR.outerCoreApex j)) :=
      boundary_center_far D.covering (hapex_B_of_false j hj)
    have hrod : length (vsub (D.center (CR.outerCoreApex j)) (D.witness (CR.outerCoreFace j))) ≤ D.rho := by
      have hsq := D.witness_rods (CR.outerCoreFace j) (CR.outerCoreApex_spec j).1
      rw [sqDist_eq_sq_length_vsub, length_vsub_symm] at hsq
      nlinarith [length_nonneg (vsub (D.center (CR.outerCoreApex j)) (D.witness (CR.outerCoreFace j)))]
    have hsub := length_sub_le_vsub (D.center (CR.outerCoreApex j)) (D.witness (CR.outerCoreFace j))
    dsimp only [mPt]; rw [hj]; simp only [↓reduceIte]; linarith
  have hW_dist : ∀ j : Fin CR.R, isC j = false →
      length (vsub (D.center (CR.core j)) (mPt j)) ≤ D.rho ∧
      length (vsub (D.center (CR.core (finRotate CR.R j))) (mPt j)) ≤ D.rho := by
    intro j hj
    have hsp := CR.outerCoreFace_spec j
    have h1 := D.witness_rods (CR.outerCoreFace j) hsp.2.1
    have h2 := D.witness_rods (CR.outerCoreFace j) hsp.2.2.1
    rw [sqDist_eq_sq_length_vsub, length_vsub_symm] at h1 h2
    dsimp only [mPt]; rw [hj]; simp only [↓reduceIte]
    exact ⟨by nlinarith [length_nonneg (vsub (D.center (CR.core j)) (D.witness (CR.outerCoreFace j)))],
           by nlinarith [length_nonneg (vsub (D.center (CR.core (finRotate CR.R j))) (D.witness (CR.outerCoreFace j)))]⟩
  have hM_dist : ∀ j : Fin CR.R, isC j = true →
      length (vsub (mPt j) (D.center (CR.core j))) ≤ D.rho ∧
      length (vsub (mPt j) (D.center (CR.core (finRotate CR.R j)))) ≤ D.rho := by
    intro j hj
    have h1 := D.witness_rods (CR.dssFace j) (show CR.core j ∈ (CR.dssFace j).val by rw [CR.dssFace_verts j]; simp)
    have h2 := D.witness_rods (CR.dssFace j) (show CR.core (finRotate CR.R j) ∈ (CR.dssFace j).val by rw [CR.dssFace_verts j]; simp)
    rw [sqDist_eq_sq_length_vsub] at h1 h2
    have hlen1 : length (vsub (D.witness (CR.dssFace j)) (D.center (CR.core j))) ≤ D.rho := by
      nlinarith [length_nonneg (vsub (D.witness (CR.dssFace j)) (D.center (CR.core j)))]
    have hlen2 : length (vsub (D.witness (CR.dssFace j)) (D.center (CR.core (finRotate CR.R j)))) ≤ D.rho := by
      nlinarith [length_nonneg (vsub (D.witness (CR.dssFace j)) (D.center (CR.core (finRotate CR.R j))))]
    have hss : length (vsub (D.center (CR.core j)) (D.center (CR.core (finRotate CR.R j)))) ≤ 2 * D.rho := by
      have ht := length_vsub_triangle (D.center (CR.core j)) (D.witness (CR.dssFace j))
        (D.center (CR.core (finRotate CR.R j)))
      rw [length_vsub_symm (D.center (CR.core j)) (D.witness (CR.dssFace j))] at ht; linarith
    dsimp only [mPt]; rw [hj]; simp only [Bool.true_eq_false, ↓reduceIte]
    have heq1 : sqNorm (vsub (((D.center (CR.core j)).1 + (D.center (CR.core (finRotate CR.R j))).1) / 2,
          ((D.center (CR.core j)).2 + (D.center (CR.core (finRotate CR.R j))).2) / 2)
        (D.center (CR.core j))) =
        sqNorm (vsub (D.center (CR.core j)) (D.center (CR.core (finRotate CR.R j)))) / 4 := by
      dsimp [sqNorm, vsub]; ring
    have heq2 : sqNorm (vsub (((D.center (CR.core j)).1 + (D.center (CR.core (finRotate CR.R j))).1) / 2,
          ((D.center (CR.core j)).2 + (D.center (CR.core (finRotate CR.R j))).2) / 2)
        (D.center (CR.core (finRotate CR.R j)))) =
        sqNorm (vsub (D.center (CR.core j)) (D.center (CR.core (finRotate CR.R j)))) / 4 := by
      dsimp [sqNorm, vsub]; ring
    constructor
    · change Real.sqrt (sqNorm _) ≤ D.rho; rw [heq1, ← length_sq]
      exact (Real.sqrt_le_iff).mpr ⟨hρpos.le, by nlinarith [length_nonneg (vsub (D.center (CR.core j)) (D.center (CR.core (finRotate CR.R j))))]⟩
    · change Real.sqrt (sqNorm _) ≤ D.rho; rw [heq2, ← length_sq]
      exact (Real.sqrt_le_iff).mpr ⟨hρpos.le, by nlinarith [length_nonneg (vsub (D.center (CR.core j)) (D.center (CR.core (finRotate CR.R j))))]⟩
  have hS_far : ∀ j : Fin CR.R, 1 - 3 * D.rho ≤ length (D.center (CR.core j)) := fun j =>
    shell_far D.covering (CR.core_mem_shell j)
  set a0 := Real.arcsin (1 / (Q0 - 2))
  set b0 := Real.arcsin (1 / (Q0 - 3))
  set c0 := Real.arcsin (2 / (Q0 - 2))
  have hρ_a : D.rho / (1 - 2 * D.rho) ≤ 1 / (Q0 - 2) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hmul : Q0 * D.rho ≤ 1 := by
      have := (le_div_iff₀ hρpos).mp hQ_le; linarith
    nlinarith
  have hρ_b : D.rho / (1 - 3 * D.rho) ≤ 1 / (Q0 - 3) := by
    rw [div_le_div_iff₀ h1m3 (by linarith)]
    have hmul : Q0 * D.rho ≤ 1 := by
      have := (le_div_iff₀ hρpos).mp hQ_le; linarith
    nlinarith
  have hρ_c : 2 * D.rho / (1 - 2 * D.rho) ≤ 2 / (Q0 - 2) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hmul : Q0 * D.rho ≤ 1 := by
      have := (le_div_iff₀ hρpos).mp hQ_le; linarith
    nlinarith
  have hR_val_le : ∀ j : Fin CR.R, isC j = false →
      |value (mPt j) (D.center (CR.core j))| ≤ a0 ∧
      |value (mPt j) (D.center (CR.core (finRotate CR.R j)))| ≤ a0 := by
    intro j hj
    have hw := hW_far j hj
    have hd := hW_dist j hj
    have hdiv : D.rho / length (mPt j) ≤ 1 / (Q0 - 2) :=
      (div_le_div_of_nonneg_left hρpos.le (by linarith) hw).trans hρ_a
    exact ⟨(signedAngle_abs_le_arcsin_of_dist_le (mPt j) _ hρpos (by linarith) hd.1).trans
              (Real.arcsin_le_arcsin hdiv),
           (signedAngle_abs_le_arcsin_of_dist_le (mPt j) _ hρpos (by linarith) hd.2).trans
              (Real.arcsin_le_arcsin hdiv)⟩
  have hC_val_le : ∀ j : Fin CR.R, isC j = true →
      |value (D.center (CR.core j)) (mPt j)| ≤ b0 ∧
      |value (D.center (CR.core (finRotate CR.R j))) (mPt j)| ≤ b0 := by
    intro j hj
    have hd := hM_dist j hj
    have hs1 := hS_far j
    have hs2 := hS_far (finRotate CR.R j)
    have hd1 : D.rho < length (D.center (CR.core j)) := by linarith
    have hd2 : D.rho < length (D.center (CR.core (finRotate CR.R j))) := by linarith
    have hdiv1 : D.rho / length (D.center (CR.core j)) ≤ 1 / (Q0 - 3) :=
      (div_le_div_of_nonneg_left hρpos.le h1m3 hs1).trans hρ_b
    have hdiv2 : D.rho / length (D.center (CR.core (finRotate CR.R j))) ≤ 1 / (Q0 - 3) :=
      (div_le_div_of_nonneg_left hρpos.le h1m3 hs2).trans hρ_b
    exact ⟨(signedAngle_abs_le_arcsin_of_dist_le _ (mPt j) hρpos hd1 hd.1).trans
              (Real.arcsin_le_arcsin hdiv1),
           (signedAngle_abs_le_arcsin_of_dist_le _ (mPt j) hρpos hd2 hd.2).trans
              (Real.arcsin_le_arcsin hdiv2)⟩
  have hsplit : ∀ j : Fin CR.R,
      value (D.center (CR.core j)) (D.center (CR.core (finRotate CR.R j))) =
        value (D.center (CR.core j)) (mPt j) +
        value (mPt j) (D.center (CR.core (finRotate CR.R j))) := by
    intro j
    cases hj : isC j
    · have hw := hW_far j hj
      have hd := hW_dist j hj
      exact (value_add_of_halfPlane
        (dot_pos_of_dist_lt hρpos.le (by linarith) hd.1)
        (by rw [show dot (mPt j) (mPt j) = (length (mPt j)) ^ 2 by rw [length_sq]; dsimp [dot, sqNorm]; ring]; nlinarith)
        (dot_pos_of_dist_lt hρpos.le (by linarith) hd.2)).symm
    · have hs1 := hS_far j
      have hs2 := hS_far (finRotate CR.R j)
      have h1 := D.witness_rods (CR.dssFace j) (show CR.core j ∈ (CR.dssFace j).val by rw [CR.dssFace_verts j]; simp)
      have h2 := D.witness_rods (CR.dssFace j) (show CR.core (finRotate CR.R j) ∈ (CR.dssFace j).val by rw [CR.dssFace_verts j]; simp)
      rw [sqDist_eq_sq_length_vsub] at h1 h2
      have hss : sqNorm (vsub (D.center (CR.core j)) (D.center (CR.core (finRotate CR.R j)))) ≤
          4 * D.rho ^ 2 := by
        have ht := length_vsub_triangle (D.center (CR.core j)) (D.witness (CR.dssFace j))
          (D.center (CR.core (finRotate CR.R j)))
        rw [length_vsub_symm (D.center (CR.core j)) (D.witness (CR.dssFace j))] at ht
        have hl1 : length (vsub (D.witness (CR.dssFace j)) (D.center (CR.core j))) ≤ D.rho := by
          nlinarith [length_nonneg (vsub (D.witness (CR.dssFace j)) (D.center (CR.core j)))]
        have hl2 : length (vsub (D.witness (CR.dssFace j)) (D.center (CR.core (finRotate CR.R j)))) ≤ D.rho := by
          nlinarith [length_nonneg (vsub (D.witness (CR.dssFace j)) (D.center (CR.core (finRotate CR.R j))))]
        rw [← length_sq]; nlinarith [length_nonneg (vsub (D.center (CR.core j)) (D.center (CR.core (finRotate CR.R j))))]
      have hdot12 : 0 < dot (D.center (CR.core j)) (D.center (CR.core (finRotate CR.R j))) := by
        have hid : 2 * dot (D.center (CR.core j)) (D.center (CR.core (finRotate CR.R j))) =
            (length (D.center (CR.core j))) ^ 2 +
            (length (D.center (CR.core (finRotate CR.R j)))) ^ 2 -
            sqNorm (vsub (D.center (CR.core j)) (D.center (CR.core (finRotate CR.R j)))) := by
          rw [length_sq, length_sq]; dsimp [dot, sqNorm, vsub]; ring
        nlinarith
      have hdot11 : 0 < dot (D.center (CR.core j)) (D.center (CR.core j)) := by
        rw [show dot (D.center (CR.core j)) (D.center (CR.core j)) =
          (length (D.center (CR.core j))) ^ 2 by rw [length_sq]; dsimp [dot, sqNorm]; ring]; nlinarith
      have hdotM : 0 < dot (D.center (CR.core j)) (mPt j) := by
        dsimp only [mPt]; rw [hj]; simp only [Bool.true_eq_false, ↓reduceIte]
        have : dot (D.center (CR.core j))
            (((D.center (CR.core j)).1 + (D.center (CR.core (finRotate CR.R j))).1) / 2,
             ((D.center (CR.core j)).2 + (D.center (CR.core (finRotate CR.R j))).2) / 2) =
            (dot (D.center (CR.core j)) (D.center (CR.core j)) +
             dot (D.center (CR.core j)) (D.center (CR.core (finRotate CR.R j)))) / 2 := by
          dsimp [dot]; ring
        linarith
      exact (value_add_of_halfPlane hdot11 hdotM hdot12).symm
  -- Rewrite the `2π` winding sum into the corner sum around each `CR.core (finRotate CR.R j)`.
  have h2pi := (deepCoreBoundary_winding_two_pi D hT).2
  have hinj_edge : Function.Injective (fun j : Fin CR.R => (CR.core j, CR.core (finRotate CR.R j))) :=
    fun _ _ heq => CR.core_inj (congrArg Prod.fst heq)
  rw [deepCoreBoundary_eq_ring_edges D hConn CR, Finset.sum_image (fun _ _ _ _ heq => hinj_edge heq)] at h2pi
  have hreidx : (∑ j : Fin CR.R,
        (value (mPt j) (D.center (CR.core (finRotate CR.R j))) +
         value (D.center (CR.core (finRotate CR.R j))) (mPt (finRotate CR.R j)))) = 2 * Real.pi := by
    have h1 : (∑ j : Fin CR.R, value (D.center (CR.core j)) (mPt j)) =
        ∑ j : Fin CR.R, value (D.center (CR.core (finRotate CR.R j))) (mPt (finRotate CR.R j)) :=
      (Equiv.sum_comp (finRotate CR.R) (fun j : Fin CR.R => value (D.center (CR.core j)) (mPt j))).symm
    calc _ = (∑ j : Fin CR.R, value (mPt j) (D.center (CR.core (finRotate CR.R j)))) +
             (∑ j : Fin CR.R, value (D.center (CR.core (finRotate CR.R j))) (mPt (finRotate CR.R j))) :=
            Finset.sum_add_distrib
      _ = (∑ j : Fin CR.R, value (D.center (CR.core j)) (mPt j)) +
          (∑ j : Fin CR.R, value (mPt j) (D.center (CR.core (finRotate CR.R j)))) := by rw [← h1, add_comm]
      _ = ∑ j : Fin CR.R, (value (D.center (CR.core j)) (mPt j) +
            value (mPt j) (D.center (CR.core (finRotate CR.R j)))) := Finset.sum_add_distrib.symm
      _ = ∑ j : Fin CR.R, value (D.center (CR.core j)) (D.center (CR.core (finRotate CR.R j))) :=
            Finset.sum_congr rfl fun j _ => (hsplit j).symm
      _ = 2 * Real.pi := h2pi
  -- Bound each corner term by `2a`, `2b`, or `c`.
  have hcorner : ∀ j : Fin CR.R,
      value (mPt j) (D.center (CR.core (finRotate CR.R j))) +
        value (D.center (CR.core (finRotate CR.R j))) (mPt (finRotate CR.R j)) ≤
      (if isC j = false ∧ isC (finRotate CR.R j) = false then 2 * a0
       else if isC j = true ∧ isC (finRotate CR.R j) = true then 2 * b0
       else c0) := by
    intro j
    let j' := finRotate CR.R j
    cases h1 : isC j <;> cases h2 : isC j'
    · simp only [true_and, ↓reduceIte]
      have ha1 := (hR_val_le j h1).2
      have ha2 := (hR_val_le j' h2).1
      change |value (mPt j) (D.center (CR.core j'))| ≤ a0 at ha1
      change |value (mPt j') (D.center (CR.core j'))| ≤ a0 at ha2
      have h2_le : value (D.center (CR.core j')) (mPt j') ≤ a0 := by
        have := (le_abs_self (value (D.center (CR.core j')) (mPt j'))).trans_eq
          (by rw [abs_value, abs_value, angle_symm] :
            |value (D.center (CR.core j')) (mPt j')| = |value (mPt j') (D.center (CR.core j'))|)
        linarith
      linarith [(le_abs_self _).trans ha1]
    · simp only [Bool.true_eq_false]
      have hw := hW_far j h1
      have hdW := (hW_dist j h1).2
      have hdM := (hM_dist j' h2).1
      have hWM : length (vsub (mPt j') (mPt j)) ≤ 2 * D.rho := by
        have ht := length_vsub_triangle (mPt j') (D.center (CR.core j')) (mPt j)
        linarith
      have hadd := value_add_of_halfPlane
        (by rw [show dot (mPt j) (mPt j) = (length (mPt j)) ^ 2 by rw [length_sq]; dsimp [dot, sqNorm]; ring]; nlinarith)
        (dot_pos_of_dist_lt (by linarith) (by linarith) hdW)
        (dot_pos_of_dist_lt (by linarith) (by linarith) hWM)
      have hle : |value (mPt j) (mPt j')| ≤ c0 :=
        (signedAngle_abs_le_arcsin_of_dist_le (mPt j) (mPt j') (by linarith) (by linarith) hWM).trans
          (Real.arcsin_le_arcsin ((div_le_div_of_nonneg_left (by linarith) (by linarith) hw).trans hρ_c))
      change value (mPt j) (D.center (CR.core j')) + value (D.center (CR.core j')) (mPt j') ≤ c0
      rw [hadd]; exact (le_abs_self _).trans hle
    · simp only [Bool.true_eq_false, false_and, ↓reduceIte]
      have hw := hW_far j' h2
      have hdW := (hW_dist j' h2).1
      have hdM := (hM_dist j h1).2
      have hWM : length (vsub (mPt j) (mPt j')) ≤ 2 * D.rho := by
        have ht := length_vsub_triangle (mPt j) (D.center (CR.core j')) (mPt j')
        linarith
      have hadd := value_add_of_halfPlane
        (dot_pos_of_dist_lt (by linarith) (by linarith) hWM)
        (dot_pos_of_dist_lt (by linarith) (by linarith) hdW)
        (by rw [show dot (mPt j') (mPt j') = (length (mPt j')) ^ 2 by rw [length_sq]; dsimp [dot, sqNorm]; ring]; nlinarith)
      have hle : |value (mPt j) (mPt j')| ≤ c0 := by
        rw [abs_value, angle_symm, ← abs_value]
        exact (signedAngle_abs_le_arcsin_of_dist_le (mPt j') (mPt j) (by linarith) (by linarith) hWM).trans
          (Real.arcsin_le_arcsin ((div_le_div_of_nonneg_left (by linarith) (by linarith) hw).trans hρ_c))
      rw [hadd]; exact (le_abs_self _).trans hle
    · simp only [Bool.true_eq_false, and_self, ↓reduceIte]
      have hb1 := (hC_val_le j h1).2
      have hb2 := (hC_val_le j' h2).1
      change |value (D.center (CR.core j')) (mPt j)| ≤ b0 at hb1
      change |value (D.center (CR.core j')) (mPt j')| ≤ b0 at hb2
      have h1_le : value (mPt j) (D.center (CR.core j')) ≤ b0 := by
        have := (le_abs_self (value (mPt j) (D.center (CR.core j')))).trans_eq
          (by rw [abs_value, abs_value, angle_symm] :
            |value (mPt j) (D.center (CR.core j'))| = |value (D.center (CR.core j')) (mPt j)|)
        linarith
      linarith [(le_abs_self _).trans hb2]
  have h4 : 4 ≤ CR.R := CR.hR4
  have hcb := cyclic_transitions_balance (show 1 ≤ CR.R by omega) isC
  have hh_eq : (Finset.univ.filter fun j : Fin CR.R => isC j = true).card = h := by
    congr 1
  set nRR := (Finset.univ.filter fun j : Fin CR.R => isC j = false ∧ isC (finRotate CR.R j) = false).card
  set nCC := (Finset.univ.filter fun j : Fin CR.R => isC j = true ∧ isC (finRotate CR.R j) = true).card
  set nRC := (Finset.univ.filter fun j : Fin CR.R => isC j = false ∧ isC (finRotate CR.R j) = true).card
  set nCR := (Finset.univ.filter fun j : Fin CR.R => isC j = true ∧ isC (finRotate CR.R j) = false).card
  have hsum_ub : 2 * Real.pi ≤ (nRR : ℝ) * (2 * a0) + (nCC : ℝ) * (2 * b0) +
      ((nRC + nCR : ℕ) : ℝ) * c0 := by
    have hle := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin CR.R))) => hcorner j
    rw [hreidx] at hle
    have hsplit_sum : (∑ j : Fin CR.R,
        (if isC j = false ∧ isC (finRotate CR.R j) = false then 2 * a0
         else if isC j = true ∧ isC (finRotate CR.R j) = true then 2 * b0
         else c0)) =
        (nRR : ℝ) * (2 * a0) + (nCC : ℝ) * (2 * b0) + ((nRC + nCR : ℕ) : ℝ) * c0 := by
      have h1 : ∀ j : Fin CR.R,
          (if isC j = false ∧ isC (finRotate CR.R j) = false then 2 * a0
           else if isC j = true ∧ isC (finRotate CR.R j) = true then 2 * b0
           else c0) =
          (if isC j = false ∧ isC (finRotate CR.R j) = false then 2 * a0 else 0) +
          (if isC j = true ∧ isC (finRotate CR.R j) = true then 2 * b0 else 0) +
          (if isC j = false ∧ isC (finRotate CR.R j) = true then c0 else 0) +
          (if isC j = true ∧ isC (finRotate CR.R j) = false then c0 else 0) := by
        intro j; cases isC j <;> cases isC (finRotate CR.R j) <;> norm_num
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
      push_cast; ring
    linarith
  have hpi_le_rhs : Real.pi ≤ ob3CoreWindingRHS Q0 CR.R h nRC := by
    have hbal : nRC = nCR := hcb.1
    have hRR_eq : nRR = CR.R - h - nRC := by have := hcb.2.1; rw [hh_eq] at this; omega
    have hCC_eq : nCC = h - nRC := by have := hcb.2.2.1; rw [hh_eq] at this; omega
    have hRHS_ge : (nRR : ℝ) * a0 + (nCC : ℝ) * b0 + (nRC : ℝ) * c0 =
        ob3CoreWindingRHS Q0 CR.R h nRC := by
      unfold ob3CoreWindingRHS
      by_cases h0 : h = 0
      · have hRC0 : nRC = 0 := hcb.2.2.2.1 (Or.inl (by rw [hh_eq, h0]))
        have hCC0 : nCC = 0 := by omega
        have hRRk : nRR = CR.R := by omega
        simp [h0, hRC0, hCC0, hRRk, a0]
      · by_cases hk : h = CR.R
        · have hRC0 : nRC = 0 := hcb.2.2.2.1 (Or.inr (by rw [hh_eq, hk]))
          have hRR0 : nRR = 0 := by omega
          have hCCk : nCC = CR.R := by omega
          have hRne0 : CR.R ≠ 0 := by omega
          rw [ite_eq_right (by rw [hk]; exact hRne0), ite_eq_left hk, hRR0, hCCk, hRC0]
          simp [b0]
        · rw [ite_eq_right h0, ite_eq_right hk, hRR_eq, hCC_eq]
    have hsum' : ((nRC + nCR : ℕ) : ℝ) = 2 * (nRC : ℝ) := by rw [← hbal]; push_cast; ring
    have hRHS_eq : (nRR : ℝ) * (2 * a0) + (nCC : ℝ) * (2 * b0) +
        ((nRC + nCR : ℕ) : ℝ) * c0 = 2 * ob3CoreWindingRHS Q0 CR.R h nRC := by
      rw [← hRHS_ge, hsum']; ring
    linarith
  have hcb_z : h = 0 ∨ h = CR.R → nRC = 0 := fun hz =>
    hcb.2.2.2.1 (by rwa [hh_eq])
  have hcb_p : 0 < h → h < CR.R → 1 ≤ nRC ∧ nRC ≤ h ∧ nRC ≤ CR.R - h := fun hp hl => by
    have := hcb.2.2.2.2 ⟨by rwa [hh_eq], by rwa [hh_eq]⟩
    rwa [hh_eq] at this
  have hno_tuple : ∀ {k' h' : ℕ}, k' = CR.R → h' = h →
      (k', h', if h' = 0 ∨ h' = k' then 0 else 1) ∈ ob3ExtExcludedTuples → False := by
    intro k' h' hk' hh' hmem
    have hlt := ob3_ext_winding_lt_pi hmem
    by_cases he : h' = 0 ∨ h' = k'
    · have hRC0 : nRC = 0 := hcb_z (by rcases he with h1 | h2; exact Or.inl (hh'.symm.trans h1); exact Or.inr (hh'.symm.trans (h2.trans hk')))
      rw [ite_eq_left he] at hlt
      rw [hRC0, ← hk', ← hh'] at hpi_le_rhs; linarith
    · push Not at he
      have hpos : 0 < h' := Nat.pos_of_ne_zero he.1
      have hh_le_R : h' ≤ k' := by
        rw [hh', hk', ← hh_eq]
        exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin CR.R)
      have hlt_R : h' < k' := lt_of_le_of_ne hh_le_R he.2
      have hbd : 1 ≤ nRC ∧ nRC ≤ h' ∧ nRC ≤ k' - h' := by
        have := hcb_p (hh' ▸ hpos) (by rwa [← hh', ← hk'])
        rwa [← hh', ← hk'] at this
      have hne_or : ¬ (h' = 0 ∨ h' = k') := fun ho => ho.elim he.1 he.2
      rw [ite_eq_right hne_or] at hlt
      have hle1 := ob3CoreWindingRHS_le_j_one hpos hlt_R hbd.1 hbd.2.1 hbd.2.2
      rw [← hk', ← hh'] at hpi_le_rhs; linarith
  have hge5 : 5 ≤ CR.R := by
    by_contra hlt5
    have hR4 : CR.R = 4 := by omega
    have hh4 : h ≤ 4 := by rw [← hR4]; exact (Finset.card_filter_le _ _).trans (by simp)
    rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 by omega) with hh | hh | hh | hh | hh <;>
    exact hno_tuple hR4.symm hh.symm (by decide)
  refine ⟨hge5, ?_, ?_, ?_⟩
  · intro hR5; by_contra hlt; push Not at hlt
    rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 by omega) with hh | hh | hh | hh | hh <;>
    exact hno_tuple hR5.symm hh.symm (by decide)
  · intro hR6; by_contra hlt; push Not at hlt
    rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 by omega) with hh | hh | hh | hh <;>
    exact hno_tuple hR6.symm hh.symm (by decide)
  · intro hR7; by_contra hlt; push Not at hlt
    rcases (show h = 0 ∨ h = 1 by omega) with hh | hh <;>
    exact hno_tuple hR7.symm hh.symm (by decide)

theorem deepCoreRing_R_add_pureShell_card (D : RadialStrictVoronoiCover 30 radius)
    (CR : DeepCoreRing D) :
    CR.R + (pureShellSites D).card = shellCount D := by
  have hR_eq : CR.R = (deepShellSites D).card := by
    rw [← CR.core_surj, Finset.card_image_of_injective _ CR.core_inj, Finset.card_fin]
  have hdisj : Disjoint (deepShellSites D) (pureShellSites D) :=
    Finset.disjoint_left.mpr fun s hd hp => by
      obtain ⟨_, z, hz, hadj⟩ := Finset.mem_filter.mp hd
      exact (Finset.mem_filter.mp hp).2 z hz hadj
  have hunion : deepShellSites D ∪ pureShellSites D = ShellSites D := by
    ext s; simp only [Finset.mem_union, deepShellSites, pureShellSites, Finset.mem_filter]
    constructor
    · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
    · intro hs
      by_cases h : ∃ z ∈ DeepSites D, VoronoiAdjacent D.center s z
      · exact Or.inl ⟨hs, h⟩
      · push Not at h; exact Or.inr ⟨hs, h⟩
  rw [hR_eq, ← Finset.card_union_of_disjoint hdisj, hunion, ShellSites_card]

theorem ob3_pureShell_card_ge_of_conn (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hConn : DeepGraphConnected D) (CR : DeepCoreRing D) :
    5 ≤ CR.R ∧ (CR.R = 5 → 5 ≤ (pureShellSites D).card) ∧
    (CR.R = 6 → 4 ≤ (pureShellSites D).card) ∧ (CR.R = 7 → 2 ≤ (pureShellSites D).card) := by
  have hOB := ob3_deepCoreRing_winding_bound D hT hConn CR
  set J := Finset.univ.filter fun j : Fin CR.R => CR.outerCoreApex j ∈ pureShellSites D
  have hJ_le : J.card ≤ (pureShellSites D).card := by
    have hinj : Set.InjOn CR.outerCoreApex (J : Set (Fin CR.R)) :=
      fun j1 hj1 j2 _ heq => outerCoreApex_distinct_on_pureShell hConn CR
        (Finset.mem_filter.mp hj1).2 heq
    have hsub : J.image CR.outerCoreApex ⊆ pureShellSites D := by
      intro w hw; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
      exact (Finset.mem_filter.mp hj).2
    rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
  exact ⟨hOB.1, fun h5 => (hOB.2.1 h5).trans hJ_le,
    fun h6 => (hOB.2.2.1 h6).trans hJ_le, fun h7 => (hOB.2.2.2 h7).trans hJ_le⟩

/-- **Universal `OB3` Exclusion of `shellCount D = 7`** (both `m = 29` and `m = 30`,
NO `a = 0`, `c2 = 0`, `e1 = 0`, or `e2 = 0` hypotheses!). -/
theorem shellCount_eq_seven_impossible_of_conn (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hConn : DeepGraphConnected D) (hK7 : shellCount D = 7) : False := by
  let CR := extractDeepCoreRing D hT hConn
  have hsum := deepCoreRing_R_add_pureShell_card D CR
  have hOB := ob3_pureShell_card_ge_of_conn D hT hConn CR
  have hcases : CR.R = 5 ∨ CR.R = 6 ∨ CR.R = 7 := by omega
  rcases hcases with h5 | h6 | h7
  · have := hOB.2.1 h5; omega
  · have := hOB.2.2.1 h6; omega
  · have := hOB.2.2.2 h7; omega

/-- **Universal `OB3` Vanishing of `pureShellSites D` when `shellCount D = 8`**
(both `m = 29` and `m = 30`, NO `a = 0`, `c2 = 0`, `e1 = 0`, or `e2 = 0` hypotheses!). -/
theorem pureShell_eq_empty_of_shellCount_eq_eight_of_conn
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hConn : DeepGraphConnected D) (hK8 : shellCount D = 8) :
    (pureShellSites D).card = 0 ∧ singlePocketCount D = 0 ∧ doublePocketCount D = 0 := by
  let CR := extractDeepCoreRing D hT hConn
  have hsum := deepCoreRing_R_add_pureShell_card D CR
  have hOB := ob3_pureShell_card_ge_of_conn D hT hConn CR
  have hP0 : (pureShellSites D).card = 0 := by
    by_contra hne
    have hcases : CR.R = 5 ∨ CR.R = 6 ∨ CR.R = 7 := by omega
    rcases hcases with h5 | h6 | h7
    · have := hOB.2.1 h5; omega
    · have := hOB.2.2.1 h6; omega
    · have := hOB.2.2.2 h7; omega
  have hc10 : singlePocketCount D = 0 :=
    Nat.eq_zero_of_le_zero ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hP0)
  have hc20 : doublePocketCount D = 0 := by
    unfold doublePocketCount; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨_, s₁, _, hs₁, _⟩ := Finset.mem_filter.mp he
    rw [Finset.card_eq_zero.mp hP0] at hs₁; exact Finset.notMem_empty s₁ hs₁
  exact ⟨hP0, hc10, hc20⟩

/-! ## Section 2: `singlePocketCount D ≤ CR.R` (`attachedLeafCount D = 0`) -/

theorem deepCoreRing_R_eq_siteDegree_of_d1 (D : RadialStrictVoronoiCover 30 radius)
    (CR : DeepCoreRing D) (hd1 : deepCount D = 1)
    {v₀ : Fin D.m} (hv₀ : v₀ ∈ DeepSites D) :
    CR.R = siteDegree D v₀ := by
  have hdeep_eq : DeepSites D = {v₀} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hd1
    have hvw : v₀ = w := Finset.mem_singleton.mp (by rw [← hw]; exact hv₀)
    unfold DeepSites; rw [hw, hvw]
  have hR_eq : CR.R = (deepShellSites D).card := by
    rw [← CR.core_surj, Finset.card_image_of_injective _ CR.core_inj, Finset.card_fin]
  have hEq : deepShellSites D = neighbors D.center v₀ := by
    ext s
    simp only [deepShellSites, Finset.mem_filter, hdeep_eq, Finset.mem_singleton, exists_eq_left,
      mem_neighbors]
    constructor
    · exact fun h => h.2.symm
    · intro hadj
      have hsInt := deep_neighbor_mem_interior D hv₀ hadj
      have hsSh : s ∈ ShellSites D := by
        rcases site_trichotomy D s with hb | hsh | hd
        · exact ((mem_interiorSites_iff D s).mp hsInt hb).elim
        · exact hsh
        · rw [hdeep_eq] at hd; exact (hadj.1 (Finset.mem_singleton.mp hd).symm).elim
      exact ⟨hsSh, hadj.symm⟩
  rw [hR_eq, hEq]; rfl

theorem pureShell_neighbors_interior_ge_two_of_a0_clean (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hClean : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.oooBoundaryEdges D = ∅)
    (ha0 : attachedLeafCount D = 0) {w : Fin D.m} (hw : w ∈ pureShellSites D) :
    2 ≤ (neighbors D.center w ∩ D.interiorSites).card := by
  have hwSh : w ∈ ShellSites D := (Finset.mem_filter.mp hw).1
  have hwInt : w ∈ D.interiorSites := ShellSites_subset_interior D hwSh
  by_cases hf0 : fanDegree D w = 0
  · by_cases hB : ∃ u ∈ neighbors D.center w, u ∈ BoundarySites D
    · obtain ⟨o, hoN, hoB⟩ := hB
      have hwNb := (mem_interiorSites_iff D w).mp hwInt
      let k := (neighbors D.center w).card
      have hk4 : 4 ≤ k := interior_degree_ge_four D hwInt
      obtain ⟨nbr, F, hcyc⟩ :=
        DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar.exists_cycle D.normalizedCover hwNb (k := k) rfl
      have hverts (i : Fin k) :
          (F i).val.val = {w, (nbr i).val, (nbr (finRotate k i)).val} := by
        rw [(hcyc i).2,
          (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
            D.normalizedCover hwNb (nbr i)).complete_faces, (hcyc i).1]
      have hnbr_inj : Function.Injective nbr := fun i j hij =>
        F.injective (by rw [(hcyc i).2, (hcyc j).2, hij])
      have hnbr_surj : Function.Surjective nbr := by
        have hcard : Fintype.card (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor D.center w) = k := by
          rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => mem_neighbors.symm)),
            Fintype.card_coe]
        exact ((Fintype.bijective_iff_injective_and_card nbr).mpr
          ⟨hnbr_inj, by rw [Fintype.card_fin, hcard]⟩).2
      obtain ⟨i, hi⟩ := hnbr_surj ⟨o, mem_neighbors.mp hoN⟩
      have hi_val : (nbr i).val = o := congrArg Subtype.val hi
      let iR := finRotate k i
      let iL := (finRotate k).symm i
      have hrot_step : ∀ x : Fin k, (finRotate k x).val = (x.val + 1) % k := by
        intro x
        match k, x with
        | 0, x => exact x.elim0
        | n + 1, x =>
          rw [finRotate_apply]
          change (x + 1).val = (x.val + 1) % (n + 1)
          rw [Fin.val_add]; simp
      have hRL_ne : iR ≠ iL := by
        intro hEq
        have h2 : finRotate k iR = i := by rw [hEq, (finRotate k).apply_symm_apply]
        have hv1 := hrot_step iR
        have hv2 := hrot_step i
        rw [h2] at hv1
        have hv1' : i.val = (iR.val + 1) % k := hv1
        have hv2' : iR.val = (i.val + 1) % k := hv2
        rw [hv2', Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hv1'
        have hiLt := i.isLt
        by_cases hlt2 : i.val + 2 < k
        · rw [Nat.mod_eq_of_lt hlt2] at hv1'; omega
        · have : i.val + 2 - k < k := by omega
          have hmod : (i.val + 1 + 1) % k = i.val + 2 - k := by
            rw [show i.val + 1 + 1 = (i.val + 2 - k) + k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt this]
            exact (Nat.add_sub_cancel _ _).symm
          omega
      have hnotB_pair : ∀ (a : Fin k) (v : Fin D.m),
          (F a).val.val = {w, o, v} ∨ (F a).val.val = {w, v, o} →
          w ≠ v → o ≠ v → v ∈ BoundarySites D → False := by
        intro a v hfv hwv hov hvB
        obtain ⟨k1, hk1⟩ := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_BoundarySites_iff D o).mp hoB
        obtain ⟨k2, hk2⟩ := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_BoundarySites_iff D v).mp hvB
        have hof : o ∈ (F a).val.val := by rcases hfv with h | h <;> (rw [h]; simp)
        have hvf : v ∈ (F a).val.val := by rcases hfv with h | h <;> (rw [h]; simp)
        have hwf : w ∈ (F a).val.val := by rcases hfv with h | h <;> (rw [h]; simp)
        have hadjO : VoronoiAdjacent D.center (D.boundary.owner k1) (D.boundary.owner k2) := by
          rw [hk1, hk2]; exact adjacent_of_face D (F a).val hov hof hvf
        have hnoOOO : ∀ (m : Fin D.B),
            D.boundary.owner m ∈ (F a).val.val →
            D.boundary.owner (D.boundary.next m) ∈ (F a).val.val → False := by
          intro m hm1 hm2
          have hfEq : (F a).val = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace D m :=
            DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D m hm1 hm2
          have hwAp : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D m = w := by
            have hsp := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D m
            have hm : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D m ∈ (F a).val.val := by
              rw [hfEq]; exact hsp.1
            have hno1 : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D m ≠ D.boundary.owner m := hsp.2.1
            have hno2 : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D m ≠ D.boundary.owner (D.boundary.next m) := hsp.2.2
            have hmEq : ({D.boundary.owner m, D.boundary.owner (D.boundary.next m)} : Finset _) = {o, v} := by
              apply Finset.eq_of_subset_of_card_le
              · intro x hx
                have hxF : x ∈ (F a).val.val := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl <;> assumption
                have hxW : x ≠ w := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl <;>
                    exact fun h => (mem_interiorSites_iff D w).mp hwInt (h ▸ D.boundary.owner_boundary _)
                rcases hfv with h | h <;> (rw [h] at hxF; simp only [Finset.mem_insert, Finset.mem_singleton] at hxF)
                · rcases hxF with rfl | rfl | rfl
                  · exact (hxW rfl).elim
                  · simp
                  · simp
                · rcases hxF with rfl | rfl | rfl
                  · exact (hxW rfl).elim
                  · simp
                  · simp
              · rw [Finset.card_pair hov, Finset.card_pair
                  (D.boundary.neighbor_labels_ne (show 2 ≤ D.B by have := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D; omega) m)]
            rcases hfv with h | h <;> (rw [h] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm)
            · rcases hm with h' | h' | h'
              · exact h'
              · have : o ∈ ({D.boundary.owner m, D.boundary.owner (D.boundary.next m)} : Finset _) := by rw [hmEq]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with hs | hs
                · exact (hno1 (h'.trans hs)).elim
                · exact (hno2 (h'.trans hs)).elim
              · have : v ∈ ({D.boundary.owner m, D.boundary.owner (D.boundary.next m)} : Finset _) := by rw [hmEq]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with hs | hs
                · exact (hno1 (h'.trans hs)).elim
                · exact (hno2 (h'.trans hs)).elim
            · rcases hm with h' | h' | h'
              · exact h'
              · have : v ∈ ({D.boundary.owner m, D.boundary.owner (D.boundary.next m)} : Finset _) := by rw [hmEq]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with hs | hs
                · exact (hno1 (h'.trans hs)).elim
                · exact (hno2 (h'.trans hs)).elim
              · have : o ∈ ({D.boundary.owner m, D.boundary.owner (D.boundary.next m)} : Finset _) := by rw [hmEq]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with hs | hs
                · exact (hno1 (h'.trans hs)).elim
                · exact (hno2 (h'.trans hs)).elim
          have hmem : m ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.shellBoundaryEdges D w :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ m, hwAp⟩
          have hpos : 0 < fanDegree D w := Finset.card_pos.mpr ⟨m, hmem⟩
          omega
        rcases DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.no_oo_chord_of_clean
            D hT hClean hadjO with hnext | hprev
        · exact hnoOOO k1 (hk1 ▸ hof) (hnext ▸ hk2 ▸ hvf)
        · exact hnoOOO k2 (hk2 ▸ hvf) (hprev ▸ hk1 ▸ hof)
      have hvR_int : (nbr iR).val ∈ D.interiorSites := by
        by_contra hnotI
        have hvRB : (nbr iR).val ∈ BoundarySites D := by
          rcases site_trichotomy D (nbr iR).val with h1 | h2 | h3
          · exact h1
          · exact (hnotI (ShellSites_subset_interior D h2)).elim
          · exact (hnotI (DeepSites_subset_interior D h3)).elim
        have hfv : (F i).val.val = {w, o, (nbr iR).val} := by rw [hverts i, hi_val]
        have hne_oR : o ≠ (nbr iR).val := fun h => by
          have hiEq : i = iR := hnbr_inj (Subtype.ext (hi_val.trans h))
          have hv := hrot_step i
          change iR.val = (i.val + 1) % k at hv
          rw [← hiEq] at hv
          have := i.isLt
          by_cases h1 : i.val + 1 < k
          · rw [Nat.mod_eq_of_lt h1] at hv; omega
          · rw [show i.val + 1 = k by omega, Nat.mod_self] at hv; omega
        exact hnotB_pair i (nbr iR).val (Or.inl hfv) (nbr iR).property.1 hne_oR hvRB
      have hvL_int : (nbr iL).val ∈ D.interiorSites := by
        by_contra hnotI
        have hvLB : (nbr iL).val ∈ BoundarySites D := by
          rcases site_trichotomy D (nbr iL).val with h1 | h2 | h3
          · exact h1
          · exact (hnotI (ShellSites_subset_interior D h2)).elim
          · exact (hnotI (DeepSites_subset_interior D h3)).elim
        have hfv : (F iL).val.val = {w, (nbr iL).val, o} := by
          rw [hverts iL]
          rw [show finRotate k iL = i from (finRotate k).apply_symm_apply i, hi_val]
        have hne_oL : o ≠ (nbr iL).val := fun h => by
          have hiEq : i = iL := hnbr_inj (Subtype.ext (hi_val.trans h))
          have hv := hrot_step iL; rw [show finRotate k iL = i from (finRotate k).apply_symm_apply i, hiEq] at hv
          have := iL.isLt
          by_cases h1 : iL.val + 1 < k
          · rw [Nat.mod_eq_of_lt h1] at hv; omega
          · rw [show iL.val + 1 = k by omega, Nat.mod_self] at hv; omega
        exact hnotB_pair iL (nbr iL).val (Or.inr hfv) (nbr iL).property.1 hne_oL hvLB
      have hpair_sub : ({(nbr iR).val, (nbr iL).val} : Finset _) ⊆ neighbors D.center w ∩ D.interiorSites := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (nbr iR).property, hvR_int⟩
        · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (nbr iL).property, hvL_int⟩
      have hne_v : (nbr iR).val ≠ (nbr iL).val := fun h => hRL_ne (hnbr_inj (Subtype.ext h))
      calc 2 = ({(nbr iR).val, (nbr iL).val} : Finset _).card := (Finset.card_pair hne_v).symm
        _ ≤ _ := Finset.card_le_card hpair_sub
    · have hsub : neighbors D.center w ⊆ D.interiorSites := fun u hu => by
        by_contra hnotI
        rcases site_trichotomy D u with h1 | h2 | h3
        · exact hB ⟨u, hu, h1⟩
        · exact hnotI (ShellSites_subset_interior D h2)
        · exact hnotI (DeepSites_subset_interior D h3)
      rw [Finset.inter_eq_left.mpr hsub]
      exact (show 2 ≤ 4 by decide).trans (interior_degree_ge_four D hwInt)
  · by_contra hlt2
    have hmem : w ∈ attachedLeafSites D := Finset.mem_filter.mpr ⟨hwSh, by omega, by omega⟩
    have hpos : 0 < attachedLeafCount D := Finset.card_pos.mpr ⟨w, hmem⟩
    omega

theorem singlePocket_neighbors_deepShell_ge_two_of_a0_clean (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hClean : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.oooBoundaryEdges D = ∅)
    (ha0 : attachedLeafCount D = 0) {w : Fin D.m} (hw : w ∈ singlePocketSites D) :
    2 ≤ (neighbors D.center w ∩ deepShellSites D).card := by
  have hwP : w ∈ pureShellSites D := (Finset.mem_filter.mp hw).1
  have hnoP : ∀ t ∈ pureShellSites D, ¬ VoronoiAdjacent D.center w t := (Finset.mem_filter.mp hw).2
  have hEq : neighbors D.center w ∩ D.interiorSites = neighbors D.center w ∩ deepShellSites D := by
    ext u; simp only [Finset.mem_inter, mem_neighbors]
    constructor
    · rintro ⟨hadj, huI⟩
      rcases site_trichotomy D u with hB | hS | hD
      · exact ((mem_interiorSites_iff D u).mp huI hB).elim
      · by_cases hDS : ∃ z ∈ DeepSites D, VoronoiAdjacent D.center u z
        · exact ⟨hadj, Finset.mem_filter.mpr ⟨hS, hDS⟩⟩
        · push Not at hDS; exact (hnoP u (Finset.mem_filter.mpr ⟨hS, hDS⟩) hadj).elim
      · exact ((Finset.mem_filter.mp hwP).2 u hD hadj).elim
    · rintro ⟨hadj, huDS⟩
      exact ⟨hadj, ShellSites_subset_interior D (Finset.mem_filter.mp huDS).1⟩
  rw [← hEq]
  exact pureShell_neighbors_interior_ge_two_of_a0_clean D hT hClean ha0 hwP

/-- **Unconditional `singlePocketCount D ≤ CR.R` when `oooBoundaryEdges D = ∅ ∧ a = 0`**
(no `CoreBlockCover D` or `K4ExcisedComplex` required!). -/
theorem singlePocketCount_le_deepCoreRing_R (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hClean : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.oooBoundaryEdges D = ∅)
    (hConn : DeepGraphConnected D) (CR : DeepCoreRing D)
    (ha0 : attachedLeafCount D = 0) :
    singlePocketCount D ≤ CR.R := by
  have hhit : ∀ w ∈ singlePocketSites D, ∃ j : Fin CR.R, CR.outerCoreApex j = w := by
    intro w hw
    have hwP : w ∈ pureShellSites D := (Finset.mem_filter.mp hw).1
    let NSet := neighbors D.center w ∩ deepShellSites D
    have hge2 : 2 ≤ NSet.card := singlePocket_neighbors_deepShell_ge_two_of_a0_clean D hT hClean ha0 hw
    have hClique : ∀ x ∈ NSet, ∀ y ∈ NSet, x ≠ y → CoreConsecutive CR x y := by
      intro x hx y hy hxy
      have hxw : VoronoiAdjacent D.center x w := (mem_neighbors.mp (Finset.mem_inter.mp hx).1).symm
      have hwy : VoronoiAdjacent D.center w y := mem_neighbors.mp (Finset.mem_inter.mp hy).1
      have hnd : ([x, w, y] : List (Fin D.m)).Nodup := by simp [hxy, hxw.1, hwy.1]
      exact no_pureShell_path_between_nonconsecutive_core hConn CR [x, w, y] (by simp) hnd
        (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
        (fun i hi h0 hl => by
          have hi1 : i = 1 := by simp at hi hl; omega
          subst hi1; exact hwP)
        (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption)
    have hle2 : NSet.card ≤ 2 := core_consecutive_clique_card_le_two CR Finset.inter_subset_right hClique
    obtain ⟨x, y, hxy, hEqXY⟩ := Finset.card_eq_two.mp (le_antisymm hle2 hge2)
    have hxE : x ∈ NSet := by rw [hEqXY]; simp
    have hyE : y ∈ NSet := by rw [hEqXY]; simp
    obtain ⟨j, hj⟩ := hClique x hxE y hyE hxy
    have hxw : VoronoiAdjacent D.center x w := (mem_neighbors.mp (Finset.mem_inter.mp hxE).1).symm
    have hwy : VoronoiAdjacent D.center w y := mem_neighbors.mp (Finset.mem_inter.mp hyE).1
    have hnd : ([x, w, y] : List (Fin D.m)).Nodup := by simp [hxy, hxw.1, hwy.1]
    have hpa := pureShell_path_step_contains_outerCoreApex hConn CR j [x, w, y] le_rfl hnd
      (by simpa using hj)
      (fun i hi h0 hl => by
        have hi1 : i = 1 := by simp at hi hl; omega
        subst hi1; exact hwP)
      (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption)
    refine ⟨j, ?_⟩
    have hm := hpa.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h
    · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
        (Finset.mem_inter.mp hxE).2 (h ▸ hpa.2)).elim
    · exact h
    · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
        (Finset.mem_inter.mp hyE).2 (h ▸ hpa.2)).elim
  have hsub : singlePocketSites D ⊆ Finset.univ.image CR.outerCoreApex := fun w hw => by
    obtain ⟨j, hj⟩ := hhit w hw
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Specialization to `d = 1`: `singlePocketCount D ≤ siteDegree D v₀` when `clean ∧ a = 0`. -/
theorem singlePocketCount_le_siteDegree_of_d1_a0 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hClean : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.oooBoundaryEdges D = ∅)
    (hConn : DeepGraphConnected D)
    (hd1 : deepCount D = 1) (ha0 : attachedLeafCount D = 0) :
    ∀ v₀ ∈ DeepSites D, singlePocketCount D ≤ siteDegree D v₀ := by
  intro v₀ hv₀
  let CR := extractDeepCoreRing D hT hConn
  rw [← deepCoreRing_R_eq_siteDegree_of_d1 D CR hd1 hv₀]
  exact singlePocketCount_le_deepCoreRing_R D hT hClean hConn CR ha0

/-- When `oooBoundaryEdges D = ∅`, `attachedLeafCount D = 0`, and every double-pocket
edge has at least `2` distinct `deepShellSites` neighbors, `c1 + c2 ≤ CR.R`. -/
theorem singlePocket_add_doublePocket_le_deepCoreRing_R_of_noCut
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hClean : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.oooBoundaryEdges D = ∅)
    (hConn : DeepGraphConnected D) (CR : DeepCoreRing D)
    (ha0 : attachedLeafCount D = 0)
    (hNoCut : ∀ w1 w2 : Fin D.m, ({w1, w2} : Finset (Fin D.m)) ∈ doublePocketEdges D →
      2 ≤ ((neighbors D.center w1 ∪ neighbors D.center w2) ∩ deepShellSites D).card) :
    singlePocketCount D + doublePocketCount D ≤ CR.R := by
  let S1J := Finset.univ.filter fun j : Fin CR.R => CR.outerCoreApex j ∈ singlePocketSites D
  let S2J := Finset.univ.filter fun j : Fin CR.R =>
    ∃ e ∈ doublePocketEdges D, CR.outerCoreApex j ∈ e
  have hdisj : Disjoint S1J S2J := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    have hw1 := (Finset.mem_filter.mp h1).2
    obtain ⟨e, he, hw2⟩ := (Finset.mem_filter.mp h2).2
    obtain ⟨heE, s1, s2, hs1, hs2, _, rfl, _, _⟩ := Finset.mem_filter.mp he
    have hadj := (pair_mem_voronoiEdges_iff D.center s1 s2).mp heE
    have hno := (Finset.mem_filter.mp hw1).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
    rcases hw2 with h | h
    · exact hno s2 hs2 (h ▸ hadj)
    · exact hno s1 hs1 (h ▸ hadj.symm)
  have h1_le : singlePocketCount D ≤ S1J.card := by
    have hsub : singlePocketSites D ⊆ S1J.image CR.outerCoreApex := fun w hw => by
      have hwP : w ∈ pureShellSites D := (Finset.mem_filter.mp hw).1
      let NSet := neighbors D.center w ∩ deepShellSites D
      have hge2 : 2 ≤ NSet.card := singlePocket_neighbors_deepShell_ge_two_of_a0_clean D hT hClean ha0 hw
      have hClique : ∀ x ∈ NSet, ∀ y ∈ NSet, x ≠ y → CoreConsecutive CR x y := by
        intro x hx y hy hxy
        have hxw := (mem_neighbors.mp (Finset.mem_inter.mp hx).1).symm
        have hwy := mem_neighbors.mp (Finset.mem_inter.mp hy).1
        exact no_pureShell_path_between_nonconsecutive_core hConn CR [x, w, y] (by simp)
          (by simp [hxy, hxw.1, hwy.1]) (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
          (fun i hi h0 hl => by
            have : i = 1 := by simp at hi hl; omega
            subst this; exact hwP)
          (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption)
      have hle2 := core_consecutive_clique_card_le_two CR Finset.inter_subset_right hClique
      obtain ⟨x, y, hxy, hEqXY⟩ := Finset.card_eq_two.mp (le_antisymm hle2 hge2)
      have hxE : x ∈ NSet := by dsimp only [NSet]; rw [hEqXY]; simp
      have hyE : y ∈ NSet := by dsimp only [NSet]; rw [hEqXY]; simp
      obtain ⟨j, hj⟩ := hClique x hxE y hyE hxy
      have hxw := (mem_neighbors.mp (Finset.mem_inter.mp hxE).1).symm
      have hwy := mem_neighbors.mp (Finset.mem_inter.mp hyE).1
      have hpa := pureShell_path_step_contains_outerCoreApex hConn CR j [x, w, y] le_rfl
        (by simp [hxy, hxw.1, hwy.1]) (by simpa using hj)
        (fun i hi h0 hl => by
          have : i = 1 := by simp at hi hl; omega
          subst this; exact hwP)
        (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption)
      have hap : CR.outerCoreApex j = w := by
        have hm := hpa.1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h
        · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
            (Finset.mem_inter.mp hxE).2 (h ▸ hpa.2)).elim
        · exact h
        · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
            (Finset.mem_inter.mp hyE).2 (h ▸ hpa.2)).elim
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hap ▸ hw⟩, hap⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2_le : doublePocketCount D ≤ S2J.card := by
    have hhit2 : ∀ e ∈ doublePocketEdges D, ∃ j : Fin CR.R, CR.outerCoreApex j ∈ e := by
      intro e he
      obtain ⟨heE, w1, w2, hw1P, hw2P, hw12, rfl, _, _⟩ := Finset.mem_filter.mp he
      have hadj12 := (pair_mem_voronoiEdges_iff D.center w1 w2).mp heE
      let E1 := neighbors D.center w1 ∩ deepShellSites D
      let E2 := neighbors D.center w2 ∩ deepShellSites D
      let NSet := (neighbors D.center w1 ∪ neighbors D.center w2) ∩ deepShellSites D
      have hE_eq : NSet = E1 ∪ E2 := by ext x; simp [NSet, E1, E2]; tauto
      have hge2 : 2 ≤ NSet.card := hNoCut w1 w2 he
      have hClique : ∀ x ∈ NSet, ∀ y ∈ NSet, x ≠ y → CoreConsecutive CR x y := by
        intro x hx y hy hxy
        rw [hE_eq] at hx hy
        have h3p (w : Fin D.m) (hwP : w ∈ pureShellSites D)
            (hxw : VoronoiAdjacent D.center x w) (hwy : VoronoiAdjacent D.center w y)
            (hxD : x ∈ deepShellSites D) (hyD : y ∈ deepShellSites D) : CoreConsecutive CR x y :=
          no_pureShell_path_between_nonconsecutive_core hConn CR [x, w, y] (by simp)
            (by simp [hxy, hxw.1, hwy.1]) hxD hyD
            (fun i hi h0 hl => by
              have : i = 1 := by simp at hi hl; omega
              subst this; exact hwP)
            (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption)
        have h4p (u v : Fin D.m) (huP : u ∈ pureShellSites D) (hvP : v ∈ pureShellSites D)
            (huv : VoronoiAdjacent D.center u v)
            (hxu : VoronoiAdjacent D.center x u) (hvy : VoronoiAdjacent D.center v y)
            (hxD : x ∈ deepShellSites D) (hyD : y ∈ deepShellSites D) : CoreConsecutive CR x y := by
          have hxv : x ≠ v := fun h => Finset.disjoint_left.mp
            (deepShellSites_union_pureShellSites D).2 hxD (h ▸ hvP)
          have huy : u ≠ y := fun h => Finset.disjoint_left.mp
            (deepShellSites_union_pureShellSites D).2 hyD (h ▸ huP)
          exact no_pureShell_path_between_nonconsecutive_core hConn CR [x, u, v, y] (by simp)
            (by simp [hxy, hxu.1, hxv, huv.1, huy, hvy.1]) hxD hyD
            (fun i hi h0 hl => by simp at hi hl; rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;> assumption)
            (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> assumption)
        rcases Finset.mem_union.mp hx with hx1 | hx2 <;> rcases Finset.mem_union.mp hy with hy1 | hy2
        · exact h3p w1 hw1P (mem_neighbors.mp (Finset.mem_inter.mp hx1).1).symm
            (mem_neighbors.mp (Finset.mem_inter.mp hy1).1) (Finset.mem_inter.mp hx1).2 (Finset.mem_inter.mp hy1).2
        · exact h4p w1 w2 hw1P hw2P hadj12 (mem_neighbors.mp (Finset.mem_inter.mp hx1).1).symm
            (mem_neighbors.mp (Finset.mem_inter.mp hy2).1) (Finset.mem_inter.mp hx1).2 (Finset.mem_inter.mp hy2).2
        · exact h4p w2 w1 hw2P hw1P hadj12.symm (mem_neighbors.mp (Finset.mem_inter.mp hx2).1).symm
            (mem_neighbors.mp (Finset.mem_inter.mp hy1).1) (Finset.mem_inter.mp hx2).2 (Finset.mem_inter.mp hy1).2
        · exact h3p w2 hw2P (mem_neighbors.mp (Finset.mem_inter.mp hx2).1).symm
            (mem_neighbors.mp (Finset.mem_inter.mp hy2).1) (Finset.mem_inter.mp hx2).2 (Finset.mem_inter.mp hy2).2
      have hle2 := core_consecutive_clique_card_le_two CR Finset.inter_subset_right hClique
      obtain ⟨x, y, hxy, hEqXY⟩ := Finset.card_eq_two.mp (le_antisymm hle2 hge2)
      have hxE : x ∈ NSet := by dsimp only [NSet]; rw [hEqXY]; simp
      have hyE : y ∈ NSet := by dsimp only [NSet]; rw [hEqXY]; simp
      obtain ⟨j, hj⟩ := hClique x hxE y hyE hxy
      rw [hE_eq] at hxE hyE
      have hpath : ∃ (p : List (Fin D.m)) (hpl : 3 ≤ p.length), p.Nodup ∧
          p[0]'(by omega) = x ∧ p[p.length - 1]'(by omega) = y ∧
          (∀ z ∈ p, z = x ∨ z = y ∨ z = w1 ∨ z = w2) ∧
          (∀ i (hi : i < p.length), 0 < i → i < p.length - 1 → p[i]'hi ∈ pureShellSites D) ∧
          (∀ i (hi : i + 1 < p.length), VoronoiAdjacent D.center (p[i]'(by omega)) (p[i + 1]'hi)) := by
        rcases Finset.mem_union.mp hxE with hx1 | hx2 <;> rcases Finset.mem_union.mp hyE with hy1 | hy2
        · have hxw := (mem_neighbors.mp (Finset.mem_inter.mp hx1).1).symm
          have hwy := mem_neighbors.mp (Finset.mem_inter.mp hy1).1
          exact ⟨[x, w1, y], by simp, by simp [hxy, hxw.1, hwy.1], rfl, rfl,
            fun _ hz => by simp at hz; tauto,
            fun i hi h0 hl => by
              have : i = 1 := by simp at hi hl; omega
              subst this; exact hw1P,
            fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption⟩
        · have hxw := (mem_neighbors.mp (Finset.mem_inter.mp hx1).1).symm
          have hwy := mem_neighbors.mp (Finset.mem_inter.mp hy2).1
          have hx2' : x ≠ w2 := fun h => Finset.disjoint_left.mp
            (deepShellSites_union_pureShellSites D).2 (Finset.mem_inter.mp hx1).2 (h ▸ hw2P)
          have h1y : w1 ≠ y := fun h => Finset.disjoint_left.mp
            (deepShellSites_union_pureShellSites D).2 (Finset.mem_inter.mp hy2).2 (h ▸ hw1P)
          exact ⟨[x, w1, w2, y], by simp, by simp [hxy, hxw.1, hx2', hadj12.1, h1y, hwy.1], rfl, rfl,
            fun _ hz => by simp at hz; tauto,
            fun i hi h0 hl => by simp at hi hl; rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;> assumption,
            fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> assumption⟩
        · have hxw := (mem_neighbors.mp (Finset.mem_inter.mp hx2).1).symm
          have hwy := mem_neighbors.mp (Finset.mem_inter.mp hy1).1
          have hx1' : x ≠ w1 := fun h => Finset.disjoint_left.mp
            (deepShellSites_union_pureShellSites D).2 (Finset.mem_inter.mp hx2).2 (h ▸ hw1P)
          have h2y : w2 ≠ y := fun h => Finset.disjoint_left.mp
            (deepShellSites_union_pureShellSites D).2 (Finset.mem_inter.mp hy1).2 (h ▸ hw2P)
          exact ⟨[x, w2, w1, y], by simp, by simp [hxy, hxw.1, hx1', hadj12.1.symm, h2y, hwy.1], rfl, rfl,
            fun _ hz => by simp at hz; tauto,
            fun i hi h0 hl => by simp at hi hl; rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;> assumption,
            fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
                           · exact hxw
                           · exact hadj12.symm
                           · exact hwy⟩
        · have hxw := (mem_neighbors.mp (Finset.mem_inter.mp hx2).1).symm
          have hwy := mem_neighbors.mp (Finset.mem_inter.mp hy2).1
          exact ⟨[x, w2, y], by simp, by simp [hxy, hxw.1, hwy.1], rfl, rfl,
            fun _ hz => by simp at hz; tauto,
            fun i hi h0 hl => by
              have : i = 1 := by simp at hi hl; omega
              subst this; exact hw2P,
            fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption⟩
      obtain ⟨p, hpl, hpnd, hp0, hpEnd, hpV, hpI, hpA⟩ := hpath
      have hpa := pureShell_path_step_contains_outerCoreApex hConn CR j p hpl hpnd
        (by rw [hp0, hpEnd]; exact hj) hpI hpA
      have hxDS : x ∈ deepShellSites D := by
        rcases Finset.mem_union.mp hxE with hx1 | hx2 <;> exact (Finset.mem_inter.mp ‹_›).2
      have hyDS : y ∈ deepShellSites D := by
        rcases Finset.mem_union.mp hyE with hy1 | hy2 <;> exact (Finset.mem_inter.mp ‹_›).2
      refine ⟨j, ?_⟩
      rcases hpV _ hpa.1 with h | h | h | h
      · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2 hxDS (h ▸ hpa.2)).elim
      · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2 hyDS (h ▸ hpa.2)).elim
      · simp [h]
      · simp [h]
    -- Every `e ∈ doublePocketEdges D` receives a chosen `j ∈ S2J`; distinct `e` are disjoint.
    let f : Finset (Fin D.m) → Fin CR.R := fun e =>
      if he : e ∈ doublePocketEdges D then (hhit2 e he).choose else ⟨0, by have := CR.hR4; omega⟩
    have hf_inj : Set.InjOn f (doublePocketEdges D : Set (Finset (Fin D.m))) := by
      intro e1 he1 e2 he2 heq
      have he1' : e1 ∈ doublePocketEdges D := Finset.mem_coe.mp he1
      have he2' : e2 ∈ doublePocketEdges D := Finset.mem_coe.mp he2
      have hm1 : CR.outerCoreApex (f e1) ∈ e1 := by
        dsimp only [f]; rw [dite_eq_left he1']; exact (hhit2 e1 he1').choose_spec
      have hm2 : CR.outerCoreApex (f e1) ∈ e2 := by
        rw [heq]; dsimp only [f]; rw [dite_eq_left he2']; exact (hhit2 e2 he2').choose_spec
      obtain ⟨_, a1, b1, _, _, _, he1Eq, hna1, hnb1⟩ := Finset.mem_filter.mp he1'
      obtain ⟨_, a2, b2, _, _, _, he2Eq, hna2, hnb2⟩ := Finset.mem_filter.mp he2'
      subst he1Eq; subst he2Eq
      have hpair : ∀ (x y : Fin D.m) (w : Fin D.m),
          neighbors D.center x ∩ pureShellSites D = {y} →
          neighbors D.center y ∩ pureShellSites D = {x} →
          w ∈ ({x, y} : Finset _) →
          ({x, y} : Finset _) = insert w (neighbors D.center w ∩ pureShellSites D) := by
        intro x y w hx hy hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · rw [hx]
        · rw [hy, Finset.pair_comm]
      rw [hpair a1 b1 _ hna1 hnb1 hm1, hpair a2 b2 _ hna2 hnb2 hm2]
    have hf_maps : (doublePocketEdges D).image f ⊆ S2J := fun j hj => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, ?_⟩
      dsimp only [f]; rw [dite_eq_left he]; exact (hhit2 e he).choose_spec
    calc doublePocketCount D = (doublePocketEdges D).card := rfl
      _ = ((doublePocketEdges D).image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ S2J.card := Finset.card_le_card hf_maps
  calc singlePocketCount D + doublePocketCount D
      ≤ S1J.card + S2J.card := Nat.add_le_add h1_le h2_le
    _ = (S1J ∪ S2J).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (Finset.univ : Finset (Fin CR.R)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = CR.R := Finset.card_fin CR.R

/-! ## Section 3: Closure of ALL 3 `TopoB` `a = 0` Corner Gaps & Gap-Free Exports -/

/-- **obligation/3 CLOSED (`hB19Tip4`)**:
`m = 30, B = 19, d ∈ {3, 4}, 1 ≤ singlePocketCount D → False`
(holds unconditionally — without even needing `e1 ≤ 2`, `e2 = 0`, `a = 0`, `c2 = 0`, or `gTip = 4`!). -/
theorem hB19Tip4_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB19 : D.B = 19)
    (hd : deepCount D = 3 ∨ deepCount D = 4) (hc1 : 1 ≤ singlePocketCount D) : False := by
  have hConn := deepGraphConnected_of_m30 D hT hm30
  have hsum := (residual_graph_conservation D hT).1
  rcases hd with hd3 | hd4
  · have hP0 := (pureShell_eq_empty_of_shellCount_eq_eight_of_conn D hT hConn (by omega)).2.1
    omega
  · exact shellCount_eq_seven_impossible_of_conn D hT hConn (by omega)

/-- **obligation/3 CLOSED (`hB17D2G3`)**:
`m = 30, B = 17, d = 2, e1 = 0, e2 = 0, a = 0, c2 = 0, 6 ≤ singlePocketCount D → False`
(via `c1 ≤ CR.R = 11 - c1 ⇒ 2 * c1 ≤ 11`). -/
theorem hB17D2G3_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : D.B = 17) (hd2 : deepCount D = 2)
    (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (ha0 : attachedLeafCount D = 0) (hc2 : doublePocketCount D = 0)
    (hc1 : 6 ≤ singlePocketCount D) : False := by
  have hClean : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.oooBoundaryEdges D = ∅ := by
    have hcl := DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.cleanSingleEarLayout_of_cover D hT he2
    rw [hcl.1, Finset.card_eq_zero.mp he1, Finset.biUnion_empty]
  have hConn := deepGraphConnected_of_m30 D hT hm30
  let CR := extractDeepCoreRing D hT hConn
  have hsum := (residual_graph_conservation D hT).1
  have hcons := pureShell_pocket_conservation_of_cover D hT hm30
  have hring := deepCoreRing_R_add_pureShell_card D CR
  have hle := singlePocketCount_le_deepCoreRing_R D hT hClean hConn CR ha0
  omega

/-- **obligation/3 CLOSED (`hB18D2G3`)**:
`m = 30, B = 18, d = 2, e1 = 0, e2 = 0, a = 0, c2 = 0, 6 ≤ singlePocketCount D → False`
(via `c1 ≤ CR.R = 10 - c1 ⇒ 2 * c1 ≤ 10`). -/
theorem hB18D2G3_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB18 : D.B = 18) (hd2 : deepCount D = 2)
    (he1 : singleEarCount D = 0) (he2 : quadCapCount D = 0)
    (ha0 : attachedLeafCount D = 0) (hc2 : doublePocketCount D = 0)
    (hc1 : 6 ≤ singlePocketCount D) : False := by
  have hClean : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.oooBoundaryEdges D = ∅ := by
    have hcl := DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.cleanSingleEarLayout_of_cover D hT he2
    rw [hcl.1, Finset.card_eq_zero.mp he1, Finset.biUnion_empty]
  have hConn := deepGraphConnected_of_m30 D hT hm30
  let CR := extractDeepCoreRing D hT hConn
  have hsum := (residual_graph_conservation D hT).1
  have hcons := pureShell_pocket_conservation_of_cover D hT hm30
  have hring := deepCoreRing_R_add_pureShell_card D CR
  have hle := singlePocketCount_le_deepCoreRing_R D hT hClean hConn CR ha0
  omega

/-- **Gap-Free `TopoB151719K4Residual` (`a = 0`)**: all `30/30` keys routed to `residualA0RouteTable`. -/
theorem topoB151719_k4Residual_a0_fully_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hC1Ub : singlePocketCount D + 2 * doublePocketCount D ≤ 26 - D.B - deepCount D)
    (ha0 : attachedLeafCount D = 0)
    (hRes : TopoB151719K4ResidualExact D.B (deepCount D) (singleEarCount D) (quadCapCount D)
      0 (doublePocketCount D) (singlePocketCount D))
    (hNotFam : DiskCovering.N30.Lower.Residual.Frontend.Realization.inMultiDeepFamilyTable
      D.B (deepCount D) (singleEarCount D) (quadCapCount D)
      0 (doublePocketCount D) (singlePocketCount D) = false) :
    ∃ e ∈ residualA0RouteTable,
      checkPartSliceRouteAll e = true ∧ extractDomainPoint D ∈ e.box :=
  topoB151719_k4Residual_a0_closed D hT hm30 hC1Ub ha0 hRes hNotFam
    (fun ⟨hB19, hd, _, _, hc1, _⟩ => hB19Tip4_closed D hT hm30 hB19 hd hc1)
    (fun ⟨hB17, hd2, he1, hc2, hc1, _, _, _⟩ => hB17D2G3_closed D hT hm30 hB17 hd2 he1 hRes.1 ha0 hc2 hc1)

/-- **Gap-Free `TopoB18K4Residual \ B18D5C2OneCase` (`a = 0`)**: all `8/8` keys routed. -/
theorem topoB18_k4Residual_a0_fully_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB18 : D.B = 18)
    (hC1Ub : singlePocketCount D + 2 * doublePocketCount D ≤ 26 - D.B - deepCount D)
    (ha0 : attachedLeafCount D = 0)
    (hRes : TopoB18K4ResidualExact (deepCount D) (singleEarCount D) (quadCapCount D)
      0 (doublePocketCount D) (singlePocketCount D))
    (hNotD5C2 : ¬ (deepCount D = 5 ∧ doublePocketCount D = 1))
    (hNotFam : DiskCovering.N30.Lower.Residual.Frontend.Realization.inMultiDeepFamilyTable
      18 (deepCount D) (singleEarCount D) (quadCapCount D)
      0 (doublePocketCount D) (singlePocketCount D) = false) :
    ∃ e ∈ residualA0RouteTable,
      checkPartSliceRouteAll e = true ∧ extractDomainPoint D ∈ e.box :=
  topoB18_k4Residual_a0_closed D hT hm30 hB18 hC1Ub ha0 hRes hNotD5C2 hNotFam
    (fun ⟨hd2, he1, he2, hc2, hc1, _, _⟩ => hB18D2G3_closed D hT hm30 hB18 hd2 he1 he2 ha0 hc2 (by omega))

/-- **Gap-Free `TopoB151719K4Residual` (`a = 0`) Closed to `False`**:
routes all `30/30` `a = 0` residual keys through `residualA0RouteTable` and
`FlowDuality.RouteTable.close_m30_of_partSliceRouteAll` (note: `FlowDuality.RouteTable.hK4_151719_wired`
quantifies its `hB19Tip4`/`hB17D2G3` callbacks over `D'` without `ResidualTarget D'`,
so this direct theorem avoids that unused quantifier). -/
theorem topoB151719_k4Residual_a0_close_via_hooks
    (hooks : K4DispatchHooks)
    (hMultiDeepM29 : ∀ (D : RadialStrictVoronoiCover 30 radius),
      ResidualTarget D → D.m = 29 → 3 ≤ deepCount D → DeepGraphConnected D)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hC1Ub : singlePocketCount D + 2 * doublePocketCount D ≤ 26 - D.B - deepCount D)
    (ha0 : attachedLeafCount D = 0)
    (hRes : TopoB151719K4Residual D.B (deepCount D) (singleEarCount D) (quadCapCount D)
      0 (doublePocketCount D) (singlePocketCount D))
    (hNotFam : DiskCovering.N30.Lower.Residual.Frontend.Realization.inMultiDeepFamilyTable
      D.B (deepCount D) (singleEarCount D) (quadCapCount D)
      0 (doublePocketCount D) (singlePocketCount D) = false) :
    False := by
  obtain ⟨_, _, hOk, hMem⟩ :=
    topoB151719_k4Residual_a0_fully_closed D hT hm30 hC1Ub ha0 hRes hNotFam
  exact DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable.close_m30_of_partSliceRouteAll
    hooks hMultiDeepM29 D hT hm30 hOk hMem

/-- **Gap-Free `TopoB18K4Residual \ B18D5C2OneCase` (`a = 0`) Closed to `False`**:
routes all `8/8` `a = 0` residual keys through `residualA0RouteTable` and
`FlowDuality.RouteTable.close_m30_of_partSliceRouteAll`. -/
theorem topoB18_k4Residual_a0_close_via_hooks
    (hooks : K4DispatchHooks)
    (hMultiDeepM29 : ∀ (D : RadialStrictVoronoiCover 30 radius),
      ResidualTarget D → D.m = 29 → 3 ≤ deepCount D → DeepGraphConnected D)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hB18 : D.B = 18)
    (hC1Ub : singlePocketCount D + 2 * doublePocketCount D ≤ 26 - D.B - deepCount D)
    (ha0 : attachedLeafCount D = 0)
    (hRes : TopoB18K4Residual (deepCount D) (singleEarCount D) (quadCapCount D)
      0 (doublePocketCount D) (singlePocketCount D))
    (hNotD5C2 : ¬ (deepCount D = 5 ∧ doublePocketCount D = 1))
    (hNotFam : DiskCovering.N30.Lower.Residual.Frontend.Realization.inMultiDeepFamilyTable
      18 (deepCount D) (singleEarCount D) (quadCapCount D)
      0 (doublePocketCount D) (singlePocketCount D) = false) :
    False := by
  obtain ⟨_, _, hOk, hMem⟩ :=
    topoB18_k4Residual_a0_fully_closed D hT hm30 hB18 hC1Ub ha0 hRes hNotD5C2 hNotFam
  exact DiskCovering.N30.Lower.Residual.FlowDuality.RouteTable.close_m30_of_partSliceRouteAll
    hooks hMultiDeepM29 D hT hm30 hOk hMem

/-! ## Section 4: Closure of ALL 3 `m = 29` Routing Gaps (`hNoK7`, `hC1ZeroK8`, `hB17D1DegGe6`) -/

/-- **`m = 29` `hNoK7` CLOSED (unconditional — NO `a = 0` or `c2 = 0` needed!)**. -/
theorem m29_hNoK7_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm29 : D.m = 29) :
    ¬ ((D.B = 16 ∧ deepCount D = 6) ∨ (D.B = 17 ∧ deepCount D = 5) ∨
       (D.B = 18 ∧ deepCount D = 4)) := by
  intro h
  have hConn := m29_deepGraphConnected_of_cover D hT hm29
  have hsum := (residual_graph_conservation D hT).1
  exact shellCount_eq_seven_impossible_of_conn D hT hConn (by rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega)

/-- **`m = 29` `hC1ZeroK8` CLOSED (unconditional — yields `c1 = 0 ∧ c2 = 0`!)**. -/
theorem m29_hC1ZeroK8_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm29 : D.m = 29)
    (hK8 : (D.B = 16 ∧ deepCount D = 5) ∨ (D.B = 17 ∧ deepCount D = 4) ∨
           (D.B = 18 ∧ deepCount D = 3)) :
    singlePocketCount D = 0 ∧ doublePocketCount D = 0 := by
  have hConn := m29_deepGraphConnected_of_cover D hT hm29
  have hsum := (residual_graph_conservation D hT).1
  have h := pureShell_eq_empty_of_shellCount_eq_eight_of_conn D hT hConn
    (by rcases hK8 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
  exact ⟨h.2.1, h.2.2⟩

/-- **`m = 29` `hB17D1DegGe6` CLOSED** (needs only `doublePocketCount D = 0`). -/
theorem m29_hB17D1DegGe6_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm29 : D.m = 29) (hB17 : D.B = 17) (hd1 : deepCount D = 1)
    (hNoC2 : doublePocketCount D = 0) :
    ∀ v₀ ∈ DeepSites D, 6 ≤ siteDegree D v₀ := by
  have hClean := (DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.m29_polish_unconditional_of_cover D hT hm29).1
  have ha0 := m29_attachedLeafCount_eq_zero D hT hm29
  have hConn := m29_deepGraphConnected_of_cover D hT hm29
  exact m29_b17_d1_deg_ge_six_of_c1_le_deg D hT hm29 hB17 hd1
    (m29_noP3_pureShell_of_cover D hT hm29) ha0 hNoC2
    (singlePocketCount_le_siteDegree_of_d1_a0 D hT hClean hConn hd1 ha0)

/-- **Clean `hM29OuterplanarRoute` Reduction**: automatically discharges
`hNoLeaf`, `hC1ZeroK8`, `hNoK7`, `hB17D1DegGe6`, and `hFLeOuter`, leaving ONLY
`hNoC2: doublePocketCount D = 0` and `hNoB16D1: ¬ (D.B = 16 ∧ deepCount D = 1)`. -/
theorem hM29OuterplanarRoute_of_noC2_noB16D1
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hApp : CellApplies D (.summary .m29Outerplanar))
    (hNoC2 : doublePocketCount D = 0)
    (hNoB16D1 : ¬ (D.B = 16 ∧ deepCount D = 1)) :
    ∃ fd ∈ m29OuterplanarFdIndices,
      ∃ (pi : Fin 20) (bi si : Nat) (rawBun rawPot : Array Int) (bun : K4RawBundle) (pots : Array K4PotSlice)
        (box : DomainBox),
        ∃ (_hbi : bi < (k4BunPayloads pi).size) (_hpi : bi < (k4PotPayloads pi).size),
        k4BundleLoc fd = some (pi, bi) ∧
        (k4BunPayloads pi)[bi].decode = some rawBun ∧
        (k4PotPayloads pi)[bi].decode = some rawPot ∧
        decodeK4RawBundle rawBun = some bun ∧ decodeK4Pot rawPot = some pots ∧
        si < bun.slices.size ∧
        checkRawSliceMatchesBox bun (bun.slices.getD si default) box none = true ∧
        checkRawSliceC2PriceBoxGuard (bun.slices.getD si default) box = true ∧
        extractDomainPoint D ∈ box := by
  have hm29 : D.m = 29 := hApp.1.1
  have hNoK7 := m29_hNoK7_closed D hT hm29
  exact hM29OuterplanarRoute_of_sublemmas D hT hApp
    (m29_attachedLeafCount_eq_zero D hT hm29) hNoC2
    (fun hK8 => (m29_hC1ZeroK8_closed D hT hm29 hK8).1)
    hNoB16D1 hNoK7
    (fun hB17 hd1 => m29_hB17D1DegGe6_closed D hT hm29 hB17 hd1 hNoC2)
    (m29_outerplanar_fLeOuter D hApp hNoK7)

/-! ## Section 5: `m = 30, d = 1, clean, a = 0` `k* = 5` Closures -/

/-- **`m = 30, B = 17, d = 1, clean, a = 0, c2 = 0 → ∀ v₀ ∈ DeepSites D, 6 ≤ deg(v₀)`**
(via `c1 = 12 - k* ≤ k* ⇒ 6 ≤ k*`). -/
theorem m30_b17_d1_kStar_ge_six_of_a0_c2_0_clean (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : D.B = 17) (hd1 : deepCount D = 1)
    (hClean : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.oooBoundaryEdges D = ∅)
    (ha0 : attachedLeafCount D = 0) (hc2 : doublePocketCount D = 0) :
    ∀ v₀ ∈ DeepSites D, 6 ≤ siteDegree D v₀ := by
  intro v₀ hv₀
  have hConn := deepGraphConnected_of_m30 D hT hm30
  let CR := extractDeepCoreRing D hT hConn
  have hR := deepCoreRing_R_eq_siteDegree_of_d1 D CR hd1 hv₀
  have hring := deepCoreRing_R_add_pureShell_card D CR
  have hcons := pureShell_pocket_conservation_of_cover D hT hm30
  have hsum := (residual_graph_conservation D hT).1
  have hle := singlePocketCount_le_deepCoreRing_R D hT hClean hConn CR ha0
  omega

/-- **`m = 30, B = 18, d = 1, clean, a = 0, c2 = 0 → ∀ v₀ ∈ DeepSites D, 6 ≤ deg(v₀)`**. -/
theorem m30_b18_d1_kStar_ge_six_of_a0_c2_0_clean (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB18 : D.B = 18) (hd1 : deepCount D = 1)
    (hClean : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.oooBoundaryEdges D = ∅)
    (ha0 : attachedLeafCount D = 0) (hc2 : doublePocketCount D = 0) :
    ∀ v₀ ∈ DeepSites D, 6 ≤ siteDegree D v₀ := by
  intro v₀ hv₀
  have hConn := deepGraphConnected_of_m30 D hT hm30
  let CR := extractDeepCoreRing D hT hConn
  have hR := deepCoreRing_R_eq_siteDegree_of_d1 D CR hd1 hv₀
  have hring := deepCoreRing_R_add_pureShell_card D CR
  have hcons := pureShell_pocket_conservation_of_cover D hT hm30
  have hsum := (residual_graph_conservation D hT).1
  have hle := singlePocketCount_le_deepCoreRing_R D hT hClean hConn CR ha0
  omega

/-- **`m = 30, B = 17, d = 1, clean, a = 0, c2 ≤ 1 → ∀ v₀ ∈ DeepSites D, 6 ≤ deg(v₀)`**
(given 2-core-neighbor property for double pockets; `c1 + c2 = 12 - k* - c2 ≤ k*`
gives `2 * k* ≥ 12 - c2 ≥ 11 ⇒ k* ≥ 6`). -/
theorem m30_b17_d1_kStar_ge_six_of_a0_c2_le_one_clean_of_noCut
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : D.B = 17) (hd1 : deepCount D = 1)
    (hClean : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.oooBoundaryEdges D = ∅)
    (ha0 : attachedLeafCount D = 0) (hc2 : doublePocketCount D ≤ 1)
    (hNoCut : ∀ w1 w2 : Fin D.m, ({w1, w2} : Finset (Fin D.m)) ∈ doublePocketEdges D →
      2 ≤ ((neighbors D.center w1 ∪ neighbors D.center w2) ∩ deepShellSites D).card) :
    ∀ v₀ ∈ DeepSites D, 6 ≤ siteDegree D v₀ := by
  intro v₀ hv₀
  have hConn := deepGraphConnected_of_m30 D hT hm30
  let CR := extractDeepCoreRing D hT hConn
  have hR := deepCoreRing_R_eq_siteDegree_of_d1 D CR hd1 hv₀
  have hring := deepCoreRing_R_add_pureShell_card D CR
  have hcons := pureShell_pocket_conservation_of_cover D hT hm30
  have hsum := (residual_graph_conservation D hT).1
  have hle := singlePocket_add_doublePocket_le_deepCoreRing_R_of_noCut D hT hClean hConn CR ha0 hNoCut
  omega

end DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting
