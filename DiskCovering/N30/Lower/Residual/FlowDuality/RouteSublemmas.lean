module

public import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
public import DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds
public import DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
public import DiskCovering.N30.Lower.Residual.Frontend.Realization
public import DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
public import DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part04
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part05
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part06
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part07
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part09
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part10
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part11
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part13
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part14
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part15
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part16
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part17
meta import DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
meta import DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part04
meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part05
meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part06
meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part07
meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part09
meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part10
meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part11
meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part13
meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part14
meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part15
meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part16
meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part17
meta import DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds

@[expose] public section

/-!
Self-contained verified sub-lemmas closing and auditing the remaining routing
obligations isolated by `FlowDuality.RouteTable` (importing only cached
upstream modules):

1. **`m = 29` `m29Outerplanar` sub-lemmas**:
   - `m29_attachedLeafCount_eq_zero`: **UNCONDITIONALLY PROVED** (`0` extra
     hypotheses) across all `m = 29, B ∈ {16, 17, 18}` via
     `Frontend.OverflowBounds.m29_polish_unconditional_of_cover`,
     `OuterShellDecomposition.attachedLeaf_classify_nonempty`,
     `Frontend.GeometricBounds.ocOrdLineIv_sound` (`gid = 3`), and
     `Frontend.GeometricBounds.ocEvalBinK_sound` (`capKind = 2, m = 2, 3`).
   - `m29_doublePocket_excluded_of_cap`: **PROVED** across all `18/18`
     `(B, m) ∈ {16, 17, 18} × {1..6}` via `ocGroupLineIv 1` (`B = 16`,
     margins `≥ +0.615`) and `ocGroupLineIv 3` (`B = 17, 18`, margins
     `≥ +0.766`), isolating only extraction of the `m = 29` double-pocket cap
     (note `Frontend.RemainingCases.ftc_all_dp_caps_extract` is `private`).
   - `m29_outerplanar_fLeOuter`: **UNCONDITIONALLY PROVED** (given `hNoK7`)
     from `Frontend.Realization.dddFaceCount_le_fMaxPlanarNonOuterplanar`.
   - `m29_b17_d1_deg_ge_six_of_c1_le_deg`: reduces `B = 17, d = 1 → deg ≥ 6`
     directly to `singlePocketCount D ≤ siteDegree D v₀` (using
     `Frontend.Realization.pureShell_pocket_conservation_of_no_P3` with
     `FlowDuality.SliceHooks.m29_noP3_pureShell_of_cover` and
     `VoronoiGraphExtraction.one_deep_site_degree_ge_five`).
   - Notes the exact upstream 2-line fix for `hNoB16D1`
     (`Frontend.OverflowBounds.ob2_one_deep_b15_b16_excluded_of_cover` only uses
     `shellCount D ≤ 29 - D.B`, so relaxing `hm30: D.m = 30` to `D.m ≤ 30`
     immediately proves `m = 29, B = 16, d = 1 → False`) and the two missing
     `m = 29` bounds (`hNoK7` and `hC1ZeroK8`).

2. **`fd[172]` (`Part07[20]`, `w3_w4_m29_b16_k8_d5_f4`) audit**:
   - `fd172_nTarget_audit_ok`: proves directly against `Part07` that
     `bun.kind = 101`, `bun.nTarget = 30`, `u = 218039432/10^9 = U_30`,
     `B + K + d + a = 16 + 8 + 5 + 0 = 29`, `fLo = fHi = 4`, `no00 = 1`,
     `M2 = 0`.
   - `fd172_nTarget29_matches_box_ok`: proves `{ bun with nTarget:= 29 }`
     passes both `checkRawSliceMatchesBox` and `checkRawSliceC2PriceBoxGuard`
     for `m = 29, B = 16, K = 8, d = 5, f = 4, c2 = 0`.

3. **`5 + 3` multi-slice `c2 = 0` route table (`37` `native_decide`-verified entries)**:
   - Verifies every slice directly against `FlowDuality/Part{04..07,09..11,13..17}`,
     strictly checking `checkRawSliceMatchesBox`, `checkRawSliceC2PriceBoxGuard`,
     `box.gCore.hi ≤ sl.gMax`, and `(1 ≤ box.c1.lo → box.gTip.hi ≤ sl.s1gMax)`.
   - Proves `topoB18_multiSlice_c2_0_closed` (**all `3/3` `B = 18` keys CLOSED**
     under `inMultiDeepFamilyTable = false` and `g ≤ gReqByB 18`!) and
     `topoB151719_multiSlice_c2_0_closed` (**`4/5` `B ∈ {16, 17}` keys CLOSED**,
     isolating solely `B = 17, d = 4, e1 = e2 = a = c2 = 0, 2 ≤ c1 ≤ 5, f ≤ 1,
     gCore ≤ 3, gTip ≤ 3`).

4. **`d1NoncleanB1719All54` `hInAll54` exact reduction**:
   - `d1Nonclean_mem_all54_of_bounds`: characterizes membership in
     `ActivePartitionTable.d1NoncleanAll54` cleanly, isolating the exact
     missing families (`B = 18, d = 1, e2 = 1, a = 0`,
     `B = 18, d = 1, e1 = 3, e2 = 0, a = 0`,
     `B = 17, d = 1, a = 0, e1 ∈ {1, 2}, k* = 5`, `B = 19, d = 1, k* ≥ 8`,
     and `d1NoncleanOpenChain17`).
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic
  (cross dot length length_nonneg length_sq sqDist_eq sqNorm vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Residual.Interface (M0 Q0 ResidualTarget rho_pos upperRadius_pos)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount deepCount)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaledCenter scaledNormRadius scaledFootprintHalfAngle scaledPolarGap
   scaledFaceArea scaledSectorArea lemma_B3_scaled lemma_B4_ccw_order lemma_B5_area_telescoping)
open DiskCovering.N30.Lower.Geometry.StarAreaReduction (A0 A0_pos)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle (open_chain_radial_product_ge)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification (a0Iv a0Iv_contains residual_graph_conservation)
open DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks
  (alpha30Iv beta30Iv alpha30Iv_contains beta30Iv_contains)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (alphaMax_Q0_eq scaledFootprintHalfAngle_mem scaled_voronoiAdjacent_length_lt
   ownerStep chainPolarSpan chain_polar_span_eq)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites siteDegree fanDegree singleEarCount quadCapCount
   attachedLeafSites attachedLeafCount pureShellSites deepShellSites
   singlePocketSites doublePocketEdges singlePocketCount doublePocketCount
   boundaryEdgeFace oooBoundaryEdges one_deep_site_degree_ge_five RegimeD1Nonclean)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (IntInterval RegimeSet DomainPoint DomainBox extractDomainPoint
   gReqByB fMaxPlanarNonOuterplanar maxCoreFanDegree maxTipFanDegree dddFaceCount
   CellApplies dddFaceCount_eq_zero_of_deepCount_le_two
   dddFaceCount_le_one_of_deepCount_eq_three)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
  (D1NoncleanRowKey d1NoncleanAll54)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (scaledFaceArea_div_U_sq_lt_A0 scaledNormRadius_eq_radialRho
   dddFaceCount_le_fMaxPlanarNonOuterplanar leaf_cap_sector_face_telescope
   inMultiDeepFamilyTable)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (AttachedLeafKind attachedLeaf_classify_nonempty PhysicalLeaf3Step)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (m29_polish_unconditional_of_cover edgeFaceTax threeEdgePsi)
open DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds
  (twoEdgeFbar2 twoEdgePsi ocK ocAlphaHiK ocBetaHiK checkPartK_sound ocEvalBinK_sound
   ocCapUpperK ocGroupLineIv ocGroupLHiK ocGroupRows ocLookupTgt ocCapFn
   checkOcKConsts checkOcKConsts_ok checkOcGroupPart
   checkOcPartG1_ok checkOcPartG3_ok ocOrdLineIv_sound)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization (PhysicalLeaf4)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K4RawBundle K4RawSlice K4PotSlice decodeK4RawBundle decodeK4Pot checkRawSliceMatchesBox)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction (checkRawSliceC2PriceBoxGuard)
open DiskCovering.N30.Lower.Certificates.FlowDuality
open scoped BigOperators Classical

/-! ## Section 1: Shared Open-Chain & Elementary Triangle Area Helpers -/

private lemma sub_ocK_pos : (0 : ℝ) < (ocK : ℝ) := by norm_num [ocK]

private lemma sub_S_pos : (0 : ℝ) < (S : ℝ) := by norm_num [S]

private lemma sub_ocKConsts_sound :
    (ocAlphaHiK : ℝ) / ocK ≥ Real.arcsin upperRadius ∧
    (ocBetaHiK : ℝ) / ocK ≥ 2 * Real.arcsin (1 / M0) ∧
    (3141592 : ℝ) / ocK ≤ Real.pi := by
  have hchk := checkOcKConsts_ok
  unfold checkOcKConsts at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h5⟩, h6⟩, _⟩, _⟩, h9⟩
  have hK : (0 : ℝ) < (ocK : ℝ) := sub_ocK_pos
  have hS : (0 : ℝ) < (S : ℝ) := sub_S_pos
  have h_le_S : ∀ {a b : Int}, a * S ≤ b * ocK → (a : ℝ) / ocK ≤ (b : ℝ) / S := fun hab => by
    rw [div_le_div_iff₀ hK hS]; exact_mod_cast hab
  have h_S_le : ∀ {a b : Int}, a * ocK ≤ b * S → (a : ℝ) / S ≤ (b : ℝ) / ocK := fun hab => by
    rw [div_le_div_iff₀ hS hK]; exact_mod_cast hab
  exact ⟨alpha30Iv_contains.2.trans (h_S_le h5),
    beta30Iv_contains.2.trans (h_S_le h6),
    (h_le_S h9).trans DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.pi_contains.1⟩

private theorem sub_twoEdgeFbar2_anti : AntitoneOn twoEdgeFbar2 (Set.Icc (0 : ℝ) 4) := by
  intro x hx y hy hxy
  unfold twoEdgeFbar2
  split_ifs with hy8 hx8 hx8
  · exact le_rfl
  · push Not at hx8
    nlinarith [hx.1, hy.1, hx.2, hy.2]
  · push Not at hy8
    have h16y : 0 ≤ 16 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hprod_le : y ^ 2 * (16 - y ^ 2) ≤ 64 := by nlinarith [sq_nonneg (y ^ 2 - 8)]
    have hsq : (y * Real.sqrt (16 - y ^ 2)) ^ 2 ≤ 8 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h16y]; linarith
    have hnn : 0 ≤ y * Real.sqrt (16 - y ^ 2) := mul_nonneg hy.1 (Real.sqrt_nonneg _)
    linarith [show y * Real.sqrt (16 - y ^ 2) ≤ 8 by nlinarith]
  · push Not at hy8 hx8
    have h16y : 0 ≤ 16 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have h16x : 0 ≤ 16 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hx2_le_y2 : x ^ 2 ≤ y ^ 2 := by nlinarith [hx.1, hy.1]
    have hprod : y ^ 2 * (16 - y ^ 2) ≤ x ^ 2 * (16 - x ^ 2) := by
      nlinarith [hx.1, hy.1, hx.2, hy.2, hx2_le_y2, hx8, hy8]
    have hsq : (y * Real.sqrt (16 - y ^ 2)) ^ 2 ≤ (x * Real.sqrt (16 - x ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt h16y, Real.sq_sqrt h16x]
      exact hprod
    have hnx : 0 ≤ x * Real.sqrt (16 - x ^ 2) := mul_nonneg hx.1 (Real.sqrt_nonneg _)
    have hny : 0 ≤ y * Real.sqrt (16 - y ^ 2) := mul_nonneg hy.1 (Real.sqrt_nonneg _)
    linarith [show y * Real.sqrt (16 - y ^ 2) ≤ x * Real.sqrt (16 - x ^ 2) by nlinarith]

/-- Elementary 2-edge cap triangle area upper bound:
for `|A - p| ≤ 2` and `|B - p| ≤ 2`, `orient p A B / 2 ≤ twoEdgeFbar2 |A - B|`. -/
private theorem sub_two_edge_orient_le_fbar2 (p A B : Point)
    (hA : length (vsub A p) ≤ 2) (hB : length (vsub B p) ≤ 2) :
    orient p A B / 2 ≤ twoEdgeFbar2 (length (vsub B A)) := by
  set u := vsub A p
  set v := vsub B p
  have hAB : vsub B A = vsub v u := by ext <;> dsimp [u, v, vsub] <;> ring
  set x := length (vsub B A)
  have hu2 : u.1 ^ 2 + u.2 ^ 2 ≤ 4 := by
    have := length_sq u; dsimp [sqNorm] at this; nlinarith [length_nonneg u]
  have hv2 : v.1 ^ 2 + v.2 ^ 2 ≤ 4 := by
    have := length_sq v; dsimp [sqNorm] at this; nlinarith [length_nonneg v]
  have hx2 : x ^ 2 = (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 := by
    rw [show x = length (vsub v u) from congrArg length hAB, length_sq]; dsimp [sqNorm, vsub]
  have hor : orient p A B = u.1 * v.2 - u.2 * v.1 := by dsimp [orient, cross, vsub, u, v]
  unfold twoEdgeFbar2
  split_ifs with hx8
  · have hlag : (u.1 * v.2 - u.2 * v.1) ^ 2 ≤ (u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by
      nlinarith [sq_nonneg (u.1 * v.1 + u.2 * v.2)]
    rw [hor]; nlinarith [sq_nonneg (u.1 ^ 2 + u.2 ^ 2), sq_nonneg (v.1 ^ 2 + v.2 ^ 2)]
  · push Not at hx8
    have hx_le16 : x ^ 2 ≤ 16 := by
      nlinarith [sq_nonneg (v.1 + u.1), sq_nonneg (v.2 + u.2)]
    -- Height identity: `4 * orient^2 = x^2 * (4*(|u|^2+|v|^2)/2 - x^2) - (|u|^2-|v|^2)^2`.
    have hid : 4 * (u.1 * v.2 - u.2 * v.1) ^ 2 =
        x ^ 2 * (2 * (u.1 ^ 2 + u.2 ^ 2 + v.1 ^ 2 + v.2 ^ 2) - x ^ 2) -
          (u.1 ^ 2 + u.2 ^ 2 - (v.1 ^ 2 + v.2 ^ 2)) ^ 2 := by
      rw [hx2]; ring
    have hsq : (2 * orient p A B) ^ 2 ≤ (x * Real.sqrt (16 - x ^ 2)) ^ 2 := by
      have h16x : 0 ≤ 16 - x ^ 2 := by linarith
      rw [hor, mul_pow, mul_pow, Real.sq_sqrt h16x]
      have hnonneg : 0 ≤ (u.1 ^ 2 + u.2 ^ 2 - (v.1 ^ 2 + v.2 ^ 2)) ^ 2 := sq_nonneg _
      nlinarith [hid, hx8, hu2, hv2]
    have hrhs_nn : 0 ≤ x * Real.sqrt (16 - x ^ 2) :=
      mul_nonneg (length_nonneg _) (Real.sqrt_nonneg _)
    nlinarith

private lemma sub_ocCapLower_of_group {gid capKind m : Nat} {tgtMilli : Int}
    (hpart_ok : checkOcGroupPart gid = true)
    (hck : capKind = 0 ∨ capKind = 1 ∨ capKind = 2 ∨ capKind = 3)
    (hm1 : capKind = 2 ∨ capKind = 3 → 1 ≤ m)
    (hLook : ocLookupTgt gid capKind m = some tgtMilli)
    {d : ℝ} (hd0 : 0 ≤ d)
    (hdom : (capKind = 0 ∨ capKind = 1 → d ≤ 2 * Real.arcsin (1 / M0)) ∧
            (capKind = 2 → d ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧
              DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.threeEdgeZ m d ≤ 4) ∧
            (capKind = 3 → d ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧
              DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.threeEdgeZ m d ≤ 9)) :
    (tgtMilli : ℝ) / 1000 < ocCapFn capKind m d - ((ocGroupLHiK gid : ℝ) / ocK) * d := by
  unfold ocLookupTgt at hLook
  cases hfind : (ocGroupRows gid).find? (fun r => r.1 == capKind && r.2.1 == m) with
  | none => simp [hfind] at hLook
  | some row =>
    rw [hfind] at hLook; simp only [Option.some.injEq] at hLook
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    rcases row with ⟨ck', m', tM', steps⟩
    dsimp only at hpred hLook
    rcases hpred with ⟨rfl, rfl⟩; subst hLook
    unfold checkOcGroupPart at hpart_ok
    have hrow_ok := (List.all_eq_true.mp hpart_ok) (ck', m', tM', steps) hmem
    dsimp only at hrow_ok
    have hC := sub_ocKConsts_sound
    have hK : (0 : ℝ) < (ocK : ℝ) := sub_ocK_pos
    have hd_hi : d ≤ (ocCapUpperK ck' m' : ℝ) / ocK := by
      unfold ocCapUpperK
      rcases hck with rfl | rfl | rfl | rfl
      · simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
        exact (hdom.1 (Or.inl rfl)).trans hC.2.1
      · simp only [show (1 == 0 || 1 == 1) = true by rfl, ↓reduceIte]
        exact (hdom.1 (Or.inr rfl)).trans hC.2.1
      · simp only [show (2 == 0 || 2 == 1) = false by rfl, Bool.false_eq_true, ↓reduceIte]
        rw [Int.cast_min, ← min_div_div_right hK.le]
        have h1 : 2 * (m' : ℝ) * Real.arcsin upperRadius ≤
            ((2 * (m' : Int) * ocAlphaHiK : Int) : ℝ) / ocK := by
          have := mul_le_mul_of_nonneg_left hC.1 (show (0 : ℝ) ≤ 2 * (m' : ℝ) by positivity)
          push_cast; linarith [show 2 * (m' : ℝ) * ((ocAlphaHiK : ℝ) / ocK) =
            2 * (m' : ℝ) * (ocAlphaHiK : ℝ) / ocK by ring]
        have h2 : (2 : ℝ) ≤ ((2 * ocK : Int) : ℝ) / ocK := by push_cast; field_simp [hK.ne']; rfl
        exact (hdom.2.1 rfl).1.trans (min_le_min h1 h2)
      · simp only [show (3 == 0 || 3 == 1) = false by rfl, Bool.false_eq_true, ↓reduceIte]
        rw [Int.cast_min, ← min_div_div_right hK.le]
        have h1 : 2 * (m' : ℝ) * Real.arcsin upperRadius ≤
            ((2 * (m' : Int) * ocAlphaHiK : Int) : ℝ) / ocK := by
          have := mul_le_mul_of_nonneg_left hC.1 (show (0 : ℝ) ≤ 2 * (m' : ℝ) by positivity)
          push_cast; linarith [show 2 * (m' : ℝ) * ((ocAlphaHiK : ℝ) / ocK) =
            2 * (m' : ℝ) * (ocAlphaHiK : ℝ) / ocK by ring]
        have h2 : (2 : ℝ) ≤ ((2 * ocK : Int) : ℝ) / ocK := by push_cast; field_simp [hK.ne']; rfl
        exact (hdom.2.2 rfl).1.trans (min_le_min h1 h2)
    have hres := checkPartK_sound
      (P := fun x => x = d →
        ((tM' * 1000 : Int) : ℝ) / ocK < ocCapFn ck' m' x - ((ocGroupLHiK gid : ℝ) / ocK) * x)
      (fun a b wR wX wF hev x hax hxb hxd => by
        subst hxd
        exact ocEvalBinK_sound hck hm1 hev hax hxb
          ⟨fun h2 => ⟨(hdom.2.1 h2).1.trans (min_le_left _ _), (hdom.2.1 h2).2⟩,
           fun h3 => ⟨(hdom.2.2 h3).1.trans (min_le_left _ _), (hdom.2.2 h3).2⟩⟩)
      steps 0 (ocCapUpperK ck' m') hrow_ok d (by simpa using hd0) hd_hi rfl
    have hEq : ((tM' * 1000 : Int) : ℝ) / (ocK : ℝ) = (tM' : ℝ) / 1000 := by
      push_cast; unfold ocK; norm_num; ring
    rwa [hEq] at hres

private lemma sub_check_line_g1 :
    (match ocGroupLineIv 1 with
     | none => false
     | some (lIv, cOrdIv) =>
       132551 * S ≤ lIv.lo * 10000 &&
       lIv.hi * ocK ≤ ocGroupLHiK 1 * S &&
       (-20435) * S ≤ cOrdIv.lo * 10000 &&
       cOrdIv.hi ≤ a0Iv.lo &&
       a0Iv.hi * 100000 ≤ 129904 * S) = true := by
  decide +kernel

private lemma sub_check_line_g3 :
    (match ocGroupLineIv 3 with
     | none => false
     | some (lIv, cOrdIv) =>
       91106 * S ≤ lIv.lo * 10000 &&
       lIv.hi * ocK ≤ ocGroupLHiK 3 * S &&
       (-4523) * S ≤ cOrdIv.lo * 10000 &&
       cOrdIv.hi ≤ a0Iv.lo &&
       a0Iv.hi * 100000 ≤ 129904 * S) = true := by
  decide +kernel

private lemma sub_line_g1_sound (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) :
    ∃ (L cOrd : ℝ),
      (132551 : ℝ) / 10000 ≤ L ∧ L ≤ (ocGroupLHiK 1 : ℝ) / ocK ∧
      (-20435 : ℝ) / 10000 ≤ cOrd ∧ cOrd ≤ A0 ∧ A0 ≤ (129904 : ℝ) / 100000 ∧
      ∀ j : Fin D.B, L * scaledPolarGap D j + cOrd ≤
        (scaledSectorArea D j - scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 + A0 := by
  have hok := sub_check_line_g1
  cases hopt : ocGroupLineIv 1 with
  | none => rw [hopt] at hok; cases hok
  | some pL =>
    rcases pL with ⟨lIv, cOrdIv⟩; rw [hopt] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨hLlo, hLhi⟩, hclo⟩, hchi⟩, hAhi⟩
    have hK : (0 : ℝ) < (ocK : ℝ) := sub_ocK_pos
    have hS : (0 : ℝ) < (S : ℝ) := sub_S_pos
    have hopt' : DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocOrdLineIv 2 255 40 = some (lIv, cOrdIv) := hopt
    obtain ⟨L, cOrd, hLC, hcC, _, hOrd⟩ :=
      ocOrdLineIv_sound D hT (tauMode := 2) (zrN := 255) (d0N := 40) (Or.inr (Or.inr rfl)) hopt'
    refine ⟨L, cOrd, ?_, ?_, ?_, ?_, ?_, fun j => by simpa using hOrd j⟩
    · exact (by rw [div_le_div_iff₀ (by norm_num) hS]; exact_mod_cast hLlo : (132551 : ℝ) / 10000 ≤ (lIv.lo : ℝ) / S).trans hLC.1
    · exact hLC.2.trans (by rw [div_le_div_iff₀ hS hK]; exact_mod_cast hLhi)
    · exact (by rw [div_le_div_iff₀ (by norm_num) hS]; exact_mod_cast hclo : (-20435 : ℝ) / 10000 ≤ (cOrdIv.lo : ℝ) / S).trans hcC.1
    · exact hcC.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hchi) hS.le).trans a0Iv_contains.1)
    · exact a0Iv_contains.2.trans (by rw [div_le_div_iff₀ hS (by norm_num)]; exact_mod_cast hAhi)

private lemma sub_line_g3_sound (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) :
    ∃ (L cOrd : ℝ),
      (91106 : ℝ) / 10000 ≤ L ∧ L ≤ (ocGroupLHiK 3 : ℝ) / ocK ∧
      (-4523 : ℝ) / 10000 ≤ cOrd ∧ cOrd ≤ A0 ∧ A0 ≤ (129904 : ℝ) / 100000 ∧
      ∀ j : Fin D.B, L * scaledPolarGap D j + cOrd ≤
        (scaledSectorArea D j - scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 + A0 := by
  have hok := sub_check_line_g3
  cases hopt : ocGroupLineIv 3 with
  | none => rw [hopt] at hok; cases hok
  | some pL =>
    rcases pL with ⟨lIv, cOrdIv⟩; rw [hopt] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨hLlo, hLhi⟩, hclo⟩, hchi⟩, hAhi⟩
    have hK : (0 : ℝ) < (ocK : ℝ) := sub_ocK_pos
    have hS : (0 : ℝ) < (S : ℝ) := sub_S_pos
    have hopt' : DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.ocOrdLineIv 2 215 36 = some (lIv, cOrdIv) := hopt
    obtain ⟨L, cOrd, hLC, hcC, _, hOrd⟩ :=
      ocOrdLineIv_sound D hT (tauMode := 2) (zrN := 215) (d0N := 36) (Or.inr (Or.inr rfl)) hopt'
    refine ⟨L, cOrd, ?_, ?_, ?_, ?_, ?_, fun j => by simpa using hOrd j⟩
    · exact (by rw [div_le_div_iff₀ (by norm_num) hS]; exact_mod_cast hLlo : (91106 : ℝ) / 10000 ≤ (lIv.lo : ℝ) / S).trans hLC.1
    · exact hLC.2.trans (by rw [div_le_div_iff₀ hS hK]; exact_mod_cast hLhi)
    · exact (by rw [div_le_div_iff₀ (by norm_num) hS]; exact_mod_cast hclo : (-4523 : ℝ) / 10000 ≤ (cOrdIv.lo : ℝ) / S).trans hcC.1
    · exact hcC.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hchi) hS.le).trans a0Iv_contains.1)
    · exact a0Iv_contains.2.trans (by rw [div_le_div_iff₀ hS (by norm_num)]; exact_mod_cast hAhi)

/-! ## Section 2: `m = 29` Unconditional `hNoLeaf`, `hNoC2`-from-Cap, `hB17D1DegGe6`, & `hFLeOuter` -/

/-- Exact `m = 29` face count `D.faces.card = 56 - D.B`. -/
private lemma m29_face_card (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm29 : D.m = 29) :
    D.faces.card = 56 - D.B := by
  have hf := DiskCovering.N30.Lower.Geometry.GraphTopology.face_count_euler D
  have hB := hT.2.2.2.1 hm29
  simp only [Finset.mem_insert, Finset.mem_singleton] at hB
  omega

/-- Generic single-cap contradiction on `m = 29` (`oooBoundaryEdges D = ∅`):
uses `lemma_B5_area_telescoping`, `scaledFaceArea_div_U_sq_lt_A0`, and any
`tauMode = 2` tangent line `(L, cOrd)` covering `remE = univ \ arc`. -/
private theorem m29_single_cap_contradiction (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm29 : D.m = 29)
    {L cOrd lHi lLo cLo aHi : ℝ}
    (hlLo_nn : 0 ≤ lLo)
    (hLlo : lLo ≤ L) (hLhi : L ≤ lHi) (hclo : cLo ≤ cOrd) (hAhi : A0 ≤ aHi)
    (hOrd : ∀ j : Fin D.B, L * scaledPolarGap D j + cOrd ≤
      (scaledSectorArea D j - scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 + A0)
    (arc : Finset (Fin D.B)) (faces : Finset D.Face)
    (hOut : ∀ j ∉ arc, boundaryEdgeFace D j ∉ faces)
    (hInj : ∀ j₁ j₂ : Fin D.B, j₁ ∉ arc → j₂ ∉ arc →
      boundaryEdgeFace D j₁ = boundaryEdgeFace D j₂ → j₁ = j₂)
    {m fCap : ℕ} {d vCap vLo bonus : ℝ}
    (hmEq : arc.card = m) (hfGe : fCap ≤ faces.card)
    (hd0 : 0 ≤ d) (hSumA : ∑ j ∈ arc, scaledPolarGap D j = d)
    (hAreaEq : ((∑ j ∈ arc, scaledSectorArea D j) - ∑ f ∈ faces, scaledFaceArea D f) / upperRadius ^ 2 = vCap)
    (hvLo : vLo ≤ vCap + bonus - lHi * d)
    (hTaxBonus : bonus ≤ ∑ f ∈ Finset.univ \ (faces ∪ (Finset.univ \ arc).image (boundaryEdgeFace D)),
      (A0 - scaledFaceArea D f / upperRadius ^ 2))
    (hMargin : 0 < 2 * ((3141592 : ℝ) / 1000000) * lLo +
      cLo * ((D.B - m : ℕ) : ℝ) + vLo - aHi * ((56 - D.B - fCap : ℕ) : ℝ)) :
    False := by
  let remE : Finset (Fin D.B) := Finset.univ \ arc
  let Fout : Finset D.Face := Finset.univ \ faces
  let bImg : Finset D.Face := remE.image (boundaryEdgeFace D)
  let Fextra : Finset D.Face := Fout \ bImg
  have hF := m29_face_card D hT hm29
  have hrem_card : remE.card = D.B - m := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ arc)
    rw [Finset.card_univ, Fintype.card_fin, hmEq] at hs; change remE.card + m = D.B at hs; omega
  have hFout_card : Fout.card ≤ 56 - D.B - fCap := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ faces)
    rw [Finset.card_univ, Fintype.card_coe] at hs
    change Fout.card + faces.card = D.faces.card at hs; omega
  have hbImg_sub : bImg ⊆ Fout := fun f hf => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hf
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hOut j (Finset.mem_sdiff.mp hj).2⟩
  have hInjOn : Set.InjOn (boundaryEdgeFace D) remE := fun j₁ h1 j₂ h2 heq =>
    hInj j₁ j₂ (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).2 heq
  have hFextra_eq : Fextra = Finset.univ \ (faces ∪ bImg) := by
    ext f; simp [Fextra, Fout, Finset.mem_sdiff, not_or]
  have hdef_sum :
      (∑ j ∈ remE, (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2)) + bonus ≤
      ∑ f ∈ Fout, (A0 - scaledFaceArea D f / upperRadius ^ 2) := by
    have hsplit : ∑ f ∈ Fout, (A0 - scaledFaceArea D f / upperRadius ^ 2) =
        (∑ f ∈ bImg, (A0 - scaledFaceArea D f / upperRadius ^ 2)) +
        ∑ f ∈ Fextra, (A0 - scaledFaceArea D f / upperRadius ^ 2) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hbImg_sub]
    rw [hsplit, Finset.sum_image hInjOn, hFextra_eq]
    linarith only [hTaxBonus]
  have hFout_rhs : ∑ f ∈ Fout, (A0 - scaledFaceArea D f / upperRadius ^ 2) =
      (Fout.card : ℝ) * A0 - ∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have htel :
      (∑ j ∈ remE, scaledSectorArea D j / upperRadius ^ 2) +
      (∑ j ∈ arc, scaledSectorArea D j / upperRadius ^ 2) =
      (∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2) +
      (∑ f ∈ faces, scaledFaceArea D f / upperRadius ^ 2) := by
    rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset (Finset.subset_univ _),
        ← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset (Finset.subset_univ _),
        ← Finset.sum_div, ← Finset.sum_div, lemma_B5_area_telescoping D]
  have hcap_rew :
      (∑ j ∈ arc, scaledSectorArea D j / upperRadius ^ 2) -
      (∑ f ∈ faces, scaledFaceArea D f / upperRadius ^ 2) = vCap := by
    rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div, hAreaEq]
  have hord_sum : L * (∑ j ∈ remE, scaledPolarGap D j) + (remE.card : ℝ) * cOrd ≤
      (∑ j ∈ remE, scaledSectorArea D j / upperRadius ^ 2) +
      (∑ j ∈ remE, (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2)) := by
    have h := Finset.sum_le_sum fun j (_ : j ∈ remE) => hOrd j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
    have hrew : (∑ j ∈ remE, ((scaledSectorArea D j - scaledFaceArea D (boundaryEdgeFace D j)) /
        upperRadius ^ 2 + A0)) =
        (∑ j ∈ remE, scaledSectorArea D j / upperRadius ^ 2) +
        (∑ j ∈ remE, (A0 - scaledFaceArea D (boundaryEdgeFace D j) / upperRadius ^ 2)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rwa [hrew] at h
  have hsum_ang : (∑ j ∈ remE, scaledPolarGap D j) + d = 2 * Real.pi := by
    rw [← hSumA, ← Finset.sum_union disjoint_sdiff_self_left,
      Finset.sdiff_union_of_subset (Finset.subset_univ _)]
    exact (lemma_B4_ccw_order D hT.1).2.2.2
  have hL_pi : 2 * ((3141592 : ℝ) / 1000000) * lLo ≤ L * (2 * Real.pi) := by
    have hpi : (3141592 : ℝ) / 1000000 ≤ Real.pi := by
      simpa [ocK] using sub_ocKConsts_sound.2.2
    have hLpos : 0 ≤ L := hlLo_nn.trans hLlo
    nlinarith only [hLlo, hpi, hLpos]
  have hL_d : L * d ≤ lHi * d := mul_le_mul_of_nonneg_right hLhi hd0
  have h2pi_split : L * (2 * Real.pi) = L * (∑ j ∈ remE, scaledPolarGap D j) + L * d := by
    rw [← mul_add, hsum_ang]
  have hc_lo : ((D.B - m : ℕ) : ℝ) * cLo ≤ (remE.card : ℝ) * cOrd := by
    rw [hrem_card]; exact mul_le_mul_of_nonneg_left hclo (Nat.cast_nonneg _)
  have hf_hi : (Fout.card : ℝ) * A0 ≤ ((56 - D.B - fCap : ℕ) : ℝ) * aHi :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hFout_card) A0_pos.le).trans
      (mul_le_mul_of_nonneg_left hAhi (Nat.cast_nonneg _))
  linarith only [hMargin, hL_pi, h2pi_split, hL_d, hvLo, hord_sum, htel, hcap_rew,
    hdef_sum, hFout_rhs, hc_lo, hf_hi]

/-- Under `oooBoundaryEdges D = ∅`, distinct boundary edges yield distinct `boundaryEdgeFace`s. -/
private lemma sub_boundaryEdgeFace_inj_of_ooo_empty (D : RadialStrictVoronoiCover 30 radius)
    (hemp : oooBoundaryEdges D = ∅) (j₁ j₂ : Fin D.B)
    (heq : boundaryEdgeFace D j₁ = boundaryEdgeFace D j₂) : j₁ = j₂ := by
  by_contra hne
  have hnot1 : j₁ ∉ oooBoundaryEdges D := by rw [hemp]; simp
  have hap := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D j₁).2
  have hval1 := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_val D j₁
  have hm1 : D.boundary.owner j₁ ∈ (boundaryEdgeFace D j₂).val := by rw [← heq, hval1]; simp
  have hm2 : D.boundary.owner (D.boundary.next j₁) ∈ (boundaryEdgeFace D j₂).val := by rw [← heq, hval1]; simp
  rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_val D j₂] at hm1 hm2
  have hno_apex : ∀ k : Fin D.B, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j₁ ≠ D.boundary.owner k :=
    fun k hk => hnot1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isOOOBoundaryEdge; rw [hk]; exact D.boundary.owner_boundary k⟩)
  have hcard := (boundaryEdgeFace D j₂).card
  have hB7 := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D
  have hmem : D.boundary.owner j₁ ∈ ({D.boundary.owner j₂, D.boundary.owner (D.boundary.next j₂)} : Finset (Fin D.m)) ∧
      D.boundary.owner (D.boundary.next j₁) ∈ ({D.boundary.owner j₂, D.boundary.owner (D.boundary.next j₂)} : Finset (Fin D.m)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 ⊢
    constructor
    · rcases hm1 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        have hnot2 : j₂ ∉ oooBoundaryEdges D := by rw [hemp]; simp
        exact hnot2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isOOOBoundaryEdge; rw [← h]; exact D.boundary.owner_boundary j₁⟩)
    · rcases hm2 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        have hnot2 : j₂ ∉ oooBoundaryEdges D := by rw [hemp]; simp
        exact hnot2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isOOOBoundaryEdge; rw [← h]; exact D.boundary.owner_boundary _⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem.1 with h1 | h1 <;> rcases hmem.2 with h2 | h2
  · have ha := D.boundary.owner_injective h1
    have hb := D.boundary.owner_injective h2
    have hnx : D.boundary.next j₁ = j₁ := hb.trans ha.symm
    have hstep := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D j₁ (by omega : 1 < D.B) (by omega : 0 < D.B)
    exact absurd (hstep.mp (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one,
      DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero] using hnx)) (by decide)
  · exact hne (D.boundary.owner_injective h1)
  · have ha := D.boundary.owner_injective h1
    have hb := D.boundary.owner_injective h2
    have h2eq : D.boundary.next (D.boundary.next j₂) = j₂ := by rw [← ha, hb]
    have hstep := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D j₂ (by omega : 2 < D.B) (by omega : 0 < D.B)
    have hsh : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D j₂ 2 = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D j₂ 0 := by
      rw [← DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ownerStep_eq_boundaryShift,
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero]
      exact h2eq
    exact absurd (hstep.mp hsh) (by decide)
  · have ha := D.boundary.owner_injective h1
    have hb := D.boundary.owner_injective h2
    have hnx : D.boundary.next j₁ = j₁ := hb.trans ha.symm
    have hstep := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D j₁ (by omega : 1 < D.B) (by omega : 0 < D.B)
    exact absurd (hstep.mp (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one,
      DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero] using hnx)) (by decide)

/-- Helper: `twoEdgePsi m d ≤ (cross O_a O_{a+m} - orient p O_a O_{a+m}) / 2` for any
2-edge leaf cap `(p, O_a, O_{a+m})` of span `m ∈ {2, 3}`. -/
private theorem sub_twoEdgePsi_le_leaf_cap (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (a : Fin D.B) {m : ℕ} (hm : m = 2 ∨ m = 3)
    {p : Fin D.m}
    (hpL : VoronoiAdjacent D.center p (D.boundary.owner a))
    (hpR : VoronoiAdjacent D.center p (D.boundary.owner (ownerStep D m a))) :
    let d := chainPolarSpan D m a
    d ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧
    DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.threeEdgeZ m d ≤ 4 ∧
    twoEdgePsi m d ≤
      (cross (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D m a))) -
       orient (scaledCenter D p)
        (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D m a)))) / (2 * upperRadius ^ 2) := by
  have hB7 := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D
  have hB15 : 15 ≤ D.B := by
    rcases hT.2.2.1 with hm29 | hm30
    · have hB := hT.2.2.2.1 hm29; simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with h | h | h <;> omega
    · have hB := hT.2.2.2.2 hm30; simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with h | h | h | h | h <;> omega
  have hmB : m < D.B := by omega
  have hu : 0 < upperRadius := upperRadius_pos
  have hu27 : upperRadius ≤ 2 / 7 :=
    ((DiskCovering.N30.Lower.Residual.Interface.upperRadius_lt_quarter).trans (by norm_num)).le
  set sA := scaledNormRadius D (D.boundary.owner a)
  set sB := scaledNormRadius D (D.boundary.owner (ownerStep D m a))
  set βA := scaledFootprintHalfAngle D (D.boundary.owner a)
  set βB := scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D m a))
  set d := chainPolarSpan D m a
  have hβA := scaledFootprintHalfAngle_mem D hT.1 a
  have hβB := scaledFootprintHalfAngle_mem D hT.1 (ownerStep D m a)
  rw [alphaMax_Q0_eq] at hβA hβB
  have hd_hi_m : d ≤ βA + 2 * ((m - 1 : ℕ) : ℝ) * Real.arcsin upperRadius + βB := by
    have h_step : ∀ j : Fin D.B, scaledPolarGap D j ≤
        scaledFootprintHalfAngle D (D.boundary.owner j) +
        scaledFootprintHalfAngle D (D.boundary.owner (D.boundary.next j)) := fun j =>
      (lemma_B3_scaled D hT.1 j).2
    have h_mid : ∀ j : Fin D.B, scaledFootprintHalfAngle D (D.boundary.owner j) ≤ Real.arcsin upperRadius :=
      fun j => by have := (scaledFootprintHalfAngle_mem D hT.1 j).2; rwa [alphaMax_Q0_eq] at this
    rcases hm with rfl | rfl
    · have h0 := h_step a
      have h1 := h_step (D.boundary.next a)
      have hm1 := h_mid (D.boundary.next a)
      have h2eq : D.boundary.next (D.boundary.next a) = ownerStep D 2 a := rfl
      rw [h2eq] at h1
      have hdEq : d = scaledPolarGap D a + scaledPolarGap D (D.boundary.next a) := by
        dsimp [d, chainPolarSpan]; rw [Fin.sum_univ_two]; rfl
      rw [hdEq]; norm_num; linarith only [h0, h1, hm1]
    · have h0 := h_step a
      have h1 := h_step (D.boundary.next a)
      have h2 := h_step (ownerStep D 2 a)
      have hm1 := h_mid (D.boundary.next a)
      have hm2 := h_mid (ownerStep D 2 a)
      have h2eq : D.boundary.next (D.boundary.next a) = ownerStep D 2 a := rfl
      have h3eq : D.boundary.next (ownerStep D 2 a) = ownerStep D 3 a := rfl
      rw [h2eq] at h1; rw [h3eq] at h2
      have hdEq : d = scaledPolarGap D a + scaledPolarGap D (D.boundary.next a) +
          scaledPolarGap D (ownerStep D 2 a) := by
        dsimp [d, chainPolarSpan]; rw [Fin.sum_univ_three]; rfl
      rw [hdEq]; norm_num; linarith only [h0, h1, h2, hm1, hm2]
  have hd_2m : d ≤ 2 * (m : ℝ) * Real.arcsin upperRadius := by
    have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rcases hm with rfl | rfl <;> norm_num
    rw [this] at hd_hi_m; linarith only [hd_hi_m, hβA.2, hβB.2]
  have h2m_lt_2 : 2 * (m : ℝ) * Real.arcsin upperRadius ≤ 2 := by
    have hα := sub_ocKConsts_sound.1
    rcases hm with rfl | rfl <;> norm_num [ocAlphaHiK, ocK] at hα ⊢ <;> linarith only [hα]
  have hch := chain_polar_span_eq D hT.1 a (r := m) (by rcases hm with rfl | rfl <;> omega)
    (by rcases hm with rfl | rfl <;> omega)
  have hP_le : DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.threeEdgeP m d ≤ sA * sB := by
    have hsA_eq := scaledNormRadius_eq_radialRho D hT.1 a
    have hsB_eq := scaledNormRadius_eq_radialRho D hT.1 (ownerStep D m a)
    have ht0 : 0 ≤ max 0 (d - 2 * ((m - 1 : ℕ) : ℝ) * Real.arcsin upperRadius) := le_max_left _ _
    have ht_le : max 0 (d - 2 * ((m - 1 : ℕ) : ℝ) * Real.arcsin upperRadius) ≤ βA + βB :=
      max_le (add_nonneg hβA.1 hβB.1) (by linarith only [hd_hi_m])
    have hrad := open_chain_radial_product_ge hu hu27 hβA.1 hβA.2 hβB.1 hβB.2 ht0 ht_le
    rw [← hsA_eq, ← hsB_eq] at hrad
    have hPeq : DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.threeEdgeP m d =
        DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle.radialRho upperRadius
          (max 0 (d - 2 * ((m - 1 : ℕ) : ℝ) * Real.arcsin upperRadius) / 2) ^ 2 := by
      unfold DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.threeEdgeP
        DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.threeEdgeT
      by_cases hpos : 0 ≤ d - 2 * ((m - 1 : ℕ) : ℝ) * Real.arcsin upperRadius
      · rw [max_eq_right hpos]
        by_cases hle0 : d / 2 - ((m - 1 : ℕ) : ℝ) * Real.arcsin upperRadius ≤ 0
        · simp only [hle0, ↓reduceIte]
          rw [show (d - 2 * ((m - 1 : ℕ) : ℝ) * Real.arcsin upperRadius) / 2 = 0 by linarith]
          unfold DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle.radialRho
            DiskCovering.Energy.SupportCapacity.radialT
            DiskCovering.Energy.SupportCapacity.outerRadius
            DiskCovering.Energy.SupportCapacity.radialRoot M0 Q0
          simp only [zero_div, mul_zero, Real.cos_zero, Real.sin_zero, zero_pow two_ne_zero, sub_zero,
            Real.sqrt_sq hu.le]
          field_simp [hu.ne']
        · simp only [hle0, ↓reduceIte]; congr 2; ring
      · push Not at hpos
        rw [max_eq_left hpos.le, zero_div]
        simp only [show d / 2 - ((m - 1 : ℕ) : ℝ) * Real.arcsin upperRadius ≤ 0 by linarith, ↓reduceIte]
        unfold DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle.radialRho
          DiskCovering.Energy.SupportCapacity.radialT
          DiskCovering.Energy.SupportCapacity.outerRadius
          DiskCovering.Energy.SupportCapacity.radialRoot M0 Q0
        simp only [zero_div, mul_zero, Real.cos_zero, Real.sin_zero, zero_pow two_ne_zero, sub_zero,
          Real.sqrt_sq hu.le]
        field_simp [hu.ne']
    rw [hPeq]; exact hrad
  set P := DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.threeEdgeP m d
  set z := DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.threeEdgeZ m d
  set pA := (1 / upperRadius) • scaledCenter D (D.boundary.owner a)
  set pB := (1 / upperRadius) • scaledCenter D (D.boundary.owner (ownerStep D m a))
  set pP := (1 / upperRadius) • scaledCenter D p
  have hsqN_nn : ∀ q : Point, 0 ≤ sqNorm q := fun q => by dsimp [sqNorm]; positivity
  have hlenA : length (vsub pA pP) ≤ 2 := by
    have h1 := scaled_voronoiAdjacent_length_lt D hT.1 hpL
    have hsym : length (vsub (scaledCenter D p) (scaledCenter D (D.boundary.owner a))) =
        length (vsub (scaledCenter D (D.boundary.owner a)) (scaledCenter D p)) := by
      change Real.sqrt (sqNorm _) = Real.sqrt (sqNorm _); congr 1; dsimp [sqNorm, vsub]; ring
    have hsq : sqNorm (vsub pA pP) =
        sqNorm (vsub (scaledCenter D p) (scaledCenter D (D.boundary.owner a))) / upperRadius ^ 2 := by
      dsimp [pA, pP, sqNorm, vsub, Prod.smul_mk]; field_simp [hu.ne']; ring
    have : length (vsub pA pP) =
        length (vsub (scaledCenter D p) (scaledCenter D (D.boundary.owner a))) / upperRadius := by
      change Real.sqrt (sqNorm (vsub pA pP)) = Real.sqrt (sqNorm _) / upperRadius
      rw [hsq, Real.sqrt_div (hsqN_nn _), Real.sqrt_sq hu.le]
    rw [this, div_le_iff₀ hu]; linarith only [h1, hsym]
  have hlenB : length (vsub pB pP) ≤ 2 := by
    have h1 := scaled_voronoiAdjacent_length_lt D hT.1 hpR
    have hsym : length (vsub (scaledCenter D p) (scaledCenter D (D.boundary.owner (ownerStep D m a)))) =
        length (vsub (scaledCenter D (D.boundary.owner (ownerStep D m a))) (scaledCenter D p)) := by
      change Real.sqrt (sqNorm _) = Real.sqrt (sqNorm _); congr 1; dsimp [sqNorm, vsub]; ring
    have hsq : sqNorm (vsub pB pP) =
        sqNorm (vsub (scaledCenter D p) (scaledCenter D (D.boundary.owner (ownerStep D m a)))) / upperRadius ^ 2 := by
      dsimp [pB, pP, sqNorm, vsub, Prod.smul_mk]; field_simp [hu.ne']; ring
    have : length (vsub pB pP) =
        length (vsub (scaledCenter D p) (scaledCenter D (D.boundary.owner (ownerStep D m a)))) / upperRadius := by
      change Real.sqrt (sqNorm (vsub pB pP)) = Real.sqrt (sqNorm _) / upperRadius
      rw [hsq, Real.sqrt_div (hsqN_nn _), Real.sqrt_sq hu.le]
    rw [this, div_le_iff₀ hu]; linarith only [h1, hsym]
  have hdist_le4 : length (vsub pB pA) ≤ 4 := by
    have h1 : sqNorm (vsub pB pA) ≤ (length (vsub pB pP) + length (vsub pA pP)) ^ 2 := by
      have hexp : sqNorm (vsub pB pA) = sqNorm (vsub pB pP) + sqNorm (vsub pA pP) -
          2 * dot (vsub pB pP) (vsub pA pP) := by
        dsimp [sqNorm, dot, vsub]; ring
      have hl1 := length_sq (vsub pB pP)
      have hl2 := length_sq (vsub pA pP)
      have hcs : dot (vsub pB pP) (vsub pA pP) ^ 2 ≤
          (length (vsub pB pP) * length (vsub pA pP)) ^ 2 := by
        rw [mul_pow, hl1, hl2]; dsimp [dot, sqNorm]
        nlinarith [sq_nonneg ((vsub pB pP).1 * (vsub pA pP).2 - (vsub pB pP).2 * (vsub pA pP).1)]
      have hneg : -dot (vsub pB pP) (vsub pA pP) ≤ length (vsub pB pP) * length (vsub pA pP) := by
        nlinarith [hcs, mul_nonneg (length_nonneg (vsub pB pP)) (length_nonneg (vsub pA pP))]
      rw [hexp, ← hl1, ← hl2]; linarith only [hneg]
    have hsq := length_sq (vsub pB pA)
    have hsum4 : length (vsub pB pP) + length (vsub pA pP) ≤ 4 := by linarith only [hlenA, hlenB]
    have hsum_nn : 0 ≤ length (vsub pB pP) + length (vsub pA pP) :=
      add_nonneg (length_nonneg _) (length_nonneg _)
    nlinarith only [h1, hsq, hsum4, hsum_nn, length_nonneg (vsub pB pA)]
  have hdist_sq : length (vsub pB pA) ^ 2 = (sA - sB) ^ 2 + 2 * sA * sB * (1 - Real.cos d) := by
    rw [length_sq]
    have hnormA : length pA = sA := by
      dsimp [pA, sA, scaledNormRadius]
      change Real.sqrt (sqNorm _) = Real.sqrt (sqNorm _) / upperRadius
      rw [show sqNorm ((1 / upperRadius) • scaledCenter D (D.boundary.owner a)) =
          sqNorm (scaledCenter D (D.boundary.owner a)) / upperRadius ^ 2 by
            dsimp [sqNorm, Prod.smul_mk]; field_simp [hu.ne'],
        Real.sqrt_div (hsqN_nn _), Real.sqrt_sq hu.le]
    have hnormB : length pB = sB := by
      dsimp [pB, sB, scaledNormRadius]
      change Real.sqrt (sqNorm _) = Real.sqrt (sqNorm _) / upperRadius
      rw [show sqNorm ((1 / upperRadius) • scaledCenter D (D.boundary.owner (ownerStep D m a))) =
          sqNorm (scaledCenter D (D.boundary.owner (ownerStep D m a))) / upperRadius ^ 2 by
            dsimp [sqNorm, Prod.smul_mk]; field_simp [hu.ne'],
        Real.sqrt_div (hsqN_nn _), Real.sqrt_sq hu.le]
    have hdot0 := Geometry.Basic.VectorAngle.gram
      (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner (ownerStep D m a)))
    rw [hch.2.2.1] at hdot0
    have hdot : dot pA pB = sA * sB * Real.cos d := by
      have hscl : dot pA pB =
          dot (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner (ownerStep D m a))) /
            upperRadius ^ 2 := by
        dsimp [pA, pB, dot, Prod.smul_mk]; field_simp [hu.ne']
      rw [hscl, hdot0]; dsimp [sA, sB, scaledNormRadius]; ring
    have hexp : sqNorm (vsub pB pA) = length pB ^ 2 + length pA ^ 2 - 2 * dot pA pB := by
      rw [length_sq, length_sq]; dsimp [sqNorm, dot, vsub]; ring
    rw [hexp, hnormA, hnormB, hdot]; ring
  have hP_nn : 0 ≤ P := by
    unfold P DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.threeEdgeP
    split_ifs <;> positivity
  have hz_nn : 0 ≤ z := by
    unfold z DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.threeEdgeZ
    exact div_nonneg (mul_nonneg hP_nn (sub_nonneg.mpr (Real.cos_le_one d))) (by norm_num)
  have h4z_le : 4 * z ≤ length (vsub pB pA) ^ 2 := by
    have : 4 * z = 2 * P * (1 - Real.cos d) := by
      unfold z DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.threeEdgeZ; ring
    rw [this, hdist_sq]
    nlinarith [sq_nonneg (sA - sB), hP_le, sub_nonneg.mpr (Real.cos_le_one d)]
  have hz_le4 : z ≤ 4 := by nlinarith [h4z_le, hdist_le4, length_nonneg (vsub pB pA)]
  have h2sqz_le : 2 * Real.sqrt z ≤ length (vsub pB pA) := by
    nlinarith [Real.sq_sqrt hz_nn, h4z_le, length_nonneg (vsub pB pA)]
  have hfbar_le : twoEdgeFbar2 (length (vsub pB pA)) ≤ twoEdgeFbar2 (2 * Real.sqrt z) :=
    sub_twoEdgeFbar2_anti ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg z), h2sqz_le.trans hdist_le4⟩
      ⟨length_nonneg _, hdist_le4⟩ h2sqz_le
  have hor_le : orient pP pA pB / 2 ≤ twoEdgeFbar2 (2 * Real.sqrt z) :=
    (sub_two_edge_orient_le_fbar2 pP pA pB hlenA hlenB).trans hfbar_le
  have hor_scale : orient pP pA pB / 2 =
      orient (scaledCenter D p) (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D m a))) / (2 * upperRadius ^ 2) := by
    dsimp [pP, pA, pB, orient, cross, vsub, Prod.smul_mk]; field_simp [hu.ne']
  have hsin_nn : 0 ≤ Real.sin d :=
    Real.sin_nonneg_of_nonneg_of_le_pi hch.2.2.2.1.le (by linarith only [hd_2m, h2m_lt_2, Real.pi_gt_three])
  have hcr_ge : P * Real.sin d / 2 ≤
      cross (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D m a))) / (2 * upperRadius ^ 2) := by
    have hcr_eq : cross (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D m a))) / (2 * upperRadius ^ 2) =
        sA * sB * Real.sin d / 2 := by
      rw [show sA * sB = length (scaledCenter D (D.boundary.owner a)) *
          length (scaledCenter D (D.boundary.owner (ownerStep D m a))) / upperRadius ^ 2 by
            dsimp [sA, sB, scaledNormRadius]; ring]
      have hlag : cross (scaledCenter D (D.boundary.owner a))
          (scaledCenter D (D.boundary.owner (ownerStep D m a))) ^ 2 +
          dot (scaledCenter D (D.boundary.owner a))
            (scaledCenter D (D.boundary.owner (ownerStep D m a))) ^ 2 =
          length (scaledCenter D (D.boundary.owner a)) ^ 2 *
          length (scaledCenter D (D.boundary.owner (ownerStep D m a))) ^ 2 := by
        rw [length_sq, length_sq]; dsimp [cross, dot, sqNorm]; ring
      have hdot := Geometry.Basic.VectorAngle.gram (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D m a)))
      rw [hch.2.2.1] at hdot
      have hsq : cross (scaledCenter D (D.boundary.owner a))
          (scaledCenter D (D.boundary.owner (ownerStep D m a))) ^ 2 =
          (length (scaledCenter D (D.boundary.owner a)) *
           length (scaledCenter D (D.boundary.owner (ownerStep D m a))) * Real.sin d) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sin_sq]
        rw [hdot] at hlag
        nlinarith [hlag]
      have hpos : cross (scaledCenter D (D.boundary.owner a))
          (scaledCenter D (D.boundary.owner (ownerStep D m a))) =
          length (scaledCenter D (D.boundary.owner a)) *
          length (scaledCenter D (D.boundary.owner (ownerStep D m a))) * Real.sin d := by
        have hrhs_nn : 0 ≤ length (scaledCenter D (D.boundary.owner a)) *
            length (scaledCenter D (D.boundary.owner (ownerStep D m a))) * Real.sin d :=
          mul_nonneg (mul_nonneg (length_nonneg _) (length_nonneg _)) hsin_nn
        nlinarith only [hsq, hch.1, hrhs_nn]
      rw [hpos]; ring
    rw [hcr_eq]
    nlinarith [hP_le, hsin_nn]
  refine ⟨le_min hd_2m (hd_2m.trans h2m_lt_2), hz_le4, ?_⟩
  unfold twoEdgePsi
  rw [hor_scale] at hor_le
  have hsub_eq :
      (cross (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D m a))) -
       orient (scaledCenter D p)
        (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D m a)))) / (2 * upperRadius ^ 2) =
      cross (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D m a))) / (2 * upperRadius ^ 2) -
      orient (scaledCenter D p)
        (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D m a))) / (2 * upperRadius ^ 2) := by ring
  rw [hsub_eq]; linarith only [hcr_ge, hor_le]

set_option maxHeartbeats 800000 in
/-- **100% UNCONDITIONAL `m = 29 → attachedLeafCount D = 0`** (`hNoLeaf` for `m29Outerplanar`!):
uses `m29_polish_unconditional_of_cover` (`e1 = 0, e2 = 0, ooo = ∅`),
`OuterShellDecomposition.attachedLeaf_classify_nonempty` (`leaf4` or `cm4Deg5`, no ears),
`Frontend.GeometricBounds.ocOrdLineIv_sound` (`gid = 3`), and
`Frontend.GeometricBounds.ocEvalBinK_sound` (`capKind = 2, m = 2, 3`).
Margins: `B=16: +0.266/+0.355`, `B=17: +1.113/+1.202`, `B=18: +1.959/+2.049`. -/
theorem m29_attachedLeafCount_eq_zero (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm29 : D.m = 29) :
    attachedLeafCount D = 0 := by
  by_contra hne
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  obtain ⟨hemp, he1, _, _, _, _⟩ := m29_polish_unconditional_of_cover D hT hm29
  have hBmem := hT.2.2.2.1 hm29
  simp only [Finset.mem_insert, Finset.mem_singleton] at hBmem
  have hB7 := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D
  have hInj := sub_boundaryEdgeFace_inj_of_ooo_empty D hemp
  obtain ⟨L, cOrd, hLlo, hLhi, hclo, _, hAhi, hOrd⟩ := sub_line_g3_sound D hT
  have hstep : ∀ (a : Fin D.B) (m : ℕ) (p : Fin D.m) (faces : Finset D.Face),
      (m = 2 ∨ m = 3) →
      VoronoiAdjacent D.center p (D.boundary.owner a) →
      VoronoiAdjacent D.center p (D.boundary.owner (ownerStep D m a)) →
      let arc := (Finset.univ : Finset (Fin m)).image (fun t => ownerStep D t.val a)
      m + 2 ≤ faces.card →
      (∀ j ∉ arc, boundaryEdgeFace D j ∉ faces) →
      ((∑ j ∈ arc, scaledSectorArea D j) - ∑ f ∈ faces, scaledFaceArea D f) / upperRadius ^ 2 =
        (cross (scaledCenter D (D.boundary.owner a))
          (scaledCenter D (D.boundary.owner (ownerStep D m a))) -
         orient (scaledCenter D p) (scaledCenter D (D.boundary.owner a))
          (scaledCenter D (D.boundary.owner (ownerStep D m a)))) / (2 * upperRadius ^ 2) →
      False := by
    intro a m p faces hm hpL hpR arc hfGe hOut hAreaEq
    have hArcCard : arc.card = m := by
      rw [Finset.card_image_of_injective _ (fun t1 t2 h => Fin.ext (by
        have h1 : t1.val < D.B := by rcases hm with rfl | rfl <;> omega
        have h2 : t2.val < D.B := by rcases hm with rfl | rfl <;> omega
        have hsh : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D a t1.val =
            DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D a t2.val := by
          simpa [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ownerStep_eq_boundaryShift] using h
        exact (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D a h1 h2).mp hsh)), Finset.card_fin]
    have hpsi := sub_twoEdgePsi_le_leaf_cap D hT a hm hpL hpR
    have hhd0 : 0 ≤ chainPolarSpan D m a :=
      Finset.sum_nonneg fun _ _ => ((lemma_B4_ccw_order D hT.1).2.2.1 _).le
    have hSumA : ∑ j ∈ arc, scaledPolarGap D j = chainPolarSpan D m a := by
      rw [Finset.sum_image (fun t1 _ t2 _ h => Fin.ext (by
        have h1 : t1.val < D.B := by rcases hm with rfl | rfl <;> omega
        have h2 : t2.val < D.B := by rcases hm with rfl | rfl <;> omega
        have hsh : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D a t1.val =
            DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D a t2.val := by
          simpa [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ownerStep_eq_boundaryShift] using h
        exact (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D a h1 h2).mp hsh))]
      rfl
    have hcapLo : ∀ tgtMilli : Int, ocLookupTgt 3 2 m = some tgtMilli →
        (tgtMilli : ℝ) / 1000 ≤ twoEdgePsi m (chainPolarSpan D m a) -
          ((ocGroupLHiK 3 : ℝ) / ocK) * chainPolarSpan D m a := fun tM hL => by
      have h := sub_ocCapLower_of_group (gid := 3) (capKind := 2) (m := m) (tgtMilli := tM)
        checkOcPartG3_ok (Or.inr (Or.inr (Or.inl rfl)))
        (fun _ => by rcases hm with rfl | rfl <;> omega) hL hhd0
        ⟨(fun hc => by omega), (fun _ => ⟨hpsi.1, hpsi.2.1⟩), (fun hc => by omega)⟩
      have hfn : ocCapFn 2 m (chainPolarSpan D m a) = twoEdgePsi m (chainPolarSpan D m a) := by
        unfold ocCapFn; simp
      rw [hfn] at h; exact h.le
    have hbonus : (0 : ℝ) ≤ ∑ f ∈ Finset.univ \ (faces ∪ (Finset.univ \ arc).image (boundaryEdgeFace D)),
        (A0 - scaledFaceArea D f / upperRadius ^ 2) :=
      Finset.sum_nonneg fun f _ => sub_nonneg.mpr (scaledFaceArea_div_U_sq_lt_A0 D hT.1 f).le
    rcases hm with rfl | rfl
    · have hv : (-3880 : ℝ) / 1000 ≤
          (cross (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner (ownerStep D 2 a))) -
           orient (scaledCenter D p) (scaledCenter D (D.boundary.owner a))
            (scaledCenter D (D.boundary.owner (ownerStep D 2 a)))) / (2 * upperRadius ^ 2) -
          ((ocGroupLHiK 3 : ℝ) / ocK) * chainPolarSpan D 2 a := by
        have h1 := hcapLo (-3880) (by decide)
        have h2 : twoEdgePsi 2 (chainPolarSpan D 2 a) ≤
            (cross (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner (ownerStep D 2 a))) -
             orient (scaledCenter D p) (scaledCenter D (D.boundary.owner a))
              (scaledCenter D (D.boundary.owner (ownerStep D 2 a)))) / (2 * upperRadius ^ 2) := hpsi.2.2
        have h3 := h1.trans (sub_le_sub_right h2 _)
        norm_num at h3 ⊢; exact h3
      have hM : 0 < 2 * ((3141592 : ℝ) / 1000000) * ((91106 : ℝ) / 10000) +
          ((-4523 : ℝ) / 10000) * ((D.B - 2 : ℕ) : ℝ) + ((-3880 : ℝ) / 1000) -
          ((129904 : ℝ) / 100000) * ((56 - D.B - 4 : ℕ) : ℝ) := by
        rcases hBmem with hB | hB | hB <;> (rw [hB]; norm_num)
      exact m29_single_cap_contradiction D hT hm29 (by norm_num) hLlo hLhi hclo hAhi hOrd arc faces hOut
        (fun j₁ j₂ _ _ => hInj j₁ j₂) hArcCard hfGe hhd0 hSumA hAreaEq (bonus := 0) (vLo := (-3880 : ℝ) / 1000)
        (by linarith only [hv]) hbonus hM
    · have hv : (-5542 : ℝ) / 1000 ≤
          (cross (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner (ownerStep D 3 a))) -
           orient (scaledCenter D p) (scaledCenter D (D.boundary.owner a))
            (scaledCenter D (D.boundary.owner (ownerStep D 3 a)))) / (2 * upperRadius ^ 2) -
          ((ocGroupLHiK 3 : ℝ) / ocK) * chainPolarSpan D 3 a := by
        have h1 := hcapLo (-5542) (by decide)
        have h2 : twoEdgePsi 3 (chainPolarSpan D 3 a) ≤
            (cross (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner (ownerStep D 3 a))) -
             orient (scaledCenter D p) (scaledCenter D (D.boundary.owner a))
              (scaledCenter D (D.boundary.owner (ownerStep D 3 a)))) / (2 * upperRadius ^ 2) := hpsi.2.2
        have h3 := h1.trans (sub_le_sub_right h2 _)
        norm_num at h3 ⊢; exact h3
      have hM : 0 < 2 * ((3141592 : ℝ) / 1000000) * ((91106 : ℝ) / 10000) +
          ((-4523 : ℝ) / 10000) * ((D.B - 3 : ℕ) : ℝ) + ((-5542 : ℝ) / 1000) -
          ((129904 : ℝ) / 100000) * ((56 - D.B - 5 : ℕ) : ℝ) := by
        rcases hBmem with hB | hB | hB <;> (rw [hB]; norm_num)
      exact m29_single_cap_contradiction D hT hm29 (by norm_num) hLlo hLhi hclo hAhi hOrd arc faces hOut
        (fun j₁ j₂ _ _ => hInj j₁ j₂) hArcCard hfGe hhd0 hSumA hAreaEq (bonus := 0) (vLo := (-5542 : ℝ) / 1000)
        (by linarith only [hv]) hbonus hM
  obtain ⟨ak⟩ := attachedLeaf_classify_nonempty D hT x hx
  cases ak with
  | leaf4 lf _ _ =>
    have hf12 : lf.f1 ≠ lf.f2 := fun h => by
      have : lf.p ∈ lf.f2.val := h ▸ (by rw [lf.hf1_val]; simp)
      rw [lf.hf2_val] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with hp | hp | hp
      · exact lf.p_ne_x hp
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (hp ▸ D.boundary.owner_boundary _)
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (hp ▸ D.boundary.owner_boundary _)
    have hf13 : lf.f1 ≠ lf.f3 := fun h => by
      have : lf.p ∈ lf.f3.val := h ▸ (by rw [lf.hf1_val]; simp)
      rw [lf.hf3_val] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with hp | hp | hp
      · exact lf.p_ne_x hp
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (hp ▸ D.boundary.owner_boundary _)
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (hp ▸ D.boundary.owner_boundary _)
    have hf14 : lf.f1 ≠ lf.f4 := fun h => by
      have : D.boundary.owner lf.k0 ∈ lf.f4.val := h ▸ (by rw [lf.hf1_val]; simp)
      rw [lf.hf4_val] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with hx' | h2 | hp
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D lf.x_shell)
          (hx'.symm ▸ D.boundary.owner_boundary _)
      · exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega : 0 < D.B) (by omega : 2 < D.B)).mp
          (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero,
            DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ownerStep_eq_boundaryShift] using
              D.boundary.owner_injective h2)) (by decide)
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (hp.symm ▸ D.boundary.owner_boundary _)
    have hf23 : lf.f2 ≠ lf.f3 := fun h => by
      have : D.boundary.owner lf.k0 ∈ lf.f3.val := h ▸ (by rw [lf.hf2_val]; simp)
      rw [lf.hf3_val] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with hx' | h1 | h2
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D lf.x_shell)
          (hx'.symm ▸ D.boundary.owner_boundary _)
      · exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega : 0 < D.B) (by omega : 1 < D.B)).mp
          (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_one] using
              D.boundary.owner_injective h1)) (by decide)
      · exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega : 0 < D.B) (by omega : 2 < D.B)).mp
          (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero,
            DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ownerStep_eq_boundaryShift] using
              D.boundary.owner_injective h2)) (by decide)
    have hf24 : lf.f2 ≠ lf.f4 := fun h => by
      have : lf.p ∈ lf.f2.val := h.symm ▸ (by rw [lf.hf4_val]; simp)
      rw [lf.hf2_val] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with hp | hp | hp
      · exact lf.p_ne_x hp
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (hp ▸ D.boundary.owner_boundary _)
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (hp ▸ D.boundary.owner_boundary _)
    have hf34 : lf.f3 ≠ lf.f4 := fun h => by
      have : lf.p ∈ lf.f3.val := h.symm ▸ (by rw [lf.hf4_val]; simp)
      rw [lf.hf3_val] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with hp | hp | hp
      · exact lf.p_ne_x hp
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (hp ▸ D.boundary.owner_boundary _)
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (hp ▸ D.boundary.owner_boundary _)
    have hbf0 : boundaryEdgeFace D lf.k0 = lf.f2 :=
      (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D lf.k0 (by rw [lf.hf2_val]; simp) (by rw [lf.hf2_val]; simp)).symm
    have hbf1 : boundaryEdgeFace D (D.boundary.next lf.k0) = lf.f3 :=
      (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D (D.boundary.next lf.k0)
        (by rw [lf.hf3_val]; simp)
        (by rw [lf.hf3_val]; simp; exact Or.inr (Or.inr rfl))).symm
    have hape0 : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D lf.k0 = lf.x := by
      have h1 := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_val D lf.k0
      rw [hbf0, lf.hf2_val] at h1
      have hm : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D lf.k0 ∈ ({lf.x, D.boundary.owner lf.k0,
          D.boundary.owner (D.boundary.next lf.k0)} : Finset (Fin D.m)) := by rw [h1]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have hne := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D lf.k0).2
      exact hm.resolve_right (by rintro (h | h) <;> [exact hne.1 h; exact hne.2 h])
    have hape1 : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D (D.boundary.next lf.k0) = lf.x := by
      have h1 := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_val D (D.boundary.next lf.k0)
      rw [hbf1, lf.hf3_val] at h1
      have hm : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D (D.boundary.next lf.k0) ∈
          ({lf.x, D.boundary.owner (D.boundary.next lf.k0), D.boundary.owner (ownerStep D 2 lf.k0)} : Finset (Fin D.m)) := by
        rw [h1]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have hne := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D (D.boundary.next lf.k0)).2
      exact hm.resolve_right (by rintro (h | h) <;> [exact hne.1 h; exact hne.2 h])
    have hdir_area (f : D.Face) (u v w : Fin D.m)
        (hd : (u, v) ∈ DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
          (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f))
        (hval : f.val = {u, v, w}) :
        scaledFaceArea D f = orient (scaledCenter D u) (scaledCenter D v) (scaledCenter D w) / 2 := by
      have ht := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_valid D.normalizedCover f
      let t := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f
      have htv := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices f
      simp only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hd
      change (∑ e ∈ DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges t,
        cross (scaledCenter D e.1) (scaledCenter D e.2)) / 2 = _
      have hAB : (t.a, t.b) ≠ (t.b, t.c) := fun h => ht.1.1 (congrArg Prod.fst h)
      have hAC : (t.a, t.b) ≠ (t.c, t.a) := fun h => ht.2.2.1 (congrArg Prod.fst h).symm
      have hBC : (t.b, t.c) ≠ (t.c, t.a) := fun h => ht.2.1.1 (congrArg Prod.fst h)
      simp only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges,
        Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        hAB, hAC, hBC, or_self, not_false_eq_true, Finset.sum_singleton]
      rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hw : w = t.c := by
          have hc : t.c ∈ ({t.a, t.b, w} : Finset _) := by
            rw [← hval, ← htv]; change t.c ∈ ({t.a, t.b, t.c} : Finset _); simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          exact ((hc.resolve_left ht.2.2.1).resolve_left ht.2.1.1.symm).symm
        rw [hw]; dsimp [orient, cross, vsub]; ring
      · have hw : w = t.a := by
          have hc : t.a ∈ ({t.b, t.c, w} : Finset _) := by
            rw [← hval, ← htv]; change t.a ∈ ({t.a, t.b, t.c} : Finset _); simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          exact ((hc.resolve_left ht.1.1).resolve_left ht.2.2.1.symm).symm
        rw [hw]; dsimp [orient, cross, vsub]; ring
      · have hw : w = t.b := by
          have hc : t.b ∈ ({t.c, t.a, w} : Finset _) := by
            rw [← hval, ← htv]; change t.b ∈ ({t.a, t.b, t.c} : Finset _); simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          exact ((hc.resolve_left ht.2.1.1).resolve_left ht.1.1.symm).symm
        rw [hw]; dsimp [orient, cross, vsub]; ring
    let fs : Finset D.Face := {lf.f1, lf.f2, lf.f3, lf.f4}
    have hOut : ∀ j ∉ (Finset.univ : Finset (Fin 2)).image (fun t => ownerStep D t.val lf.k0),
        boundaryEdgeFace D j ∉ fs := by
      intro j hj hmem
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two, not_or] at hj
      simp only [fs, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2 | h3 | h4
      · have hval := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_val D j
        rw [h1, lf.hf1_val] at hval
        have hm' : D.boundary.owner (D.boundary.next j) ∈ ({lf.p, D.boundary.owner lf.k0, lf.x} : Finset _) := by
          rw [hval]; simp
        have hm0 : D.boundary.owner j ∈ ({lf.p, D.boundary.owner lf.k0, lf.x} : Finset _) := by
          rw [hval]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm'
        have h0eq : D.boundary.owner j = D.boundary.owner lf.k0 := by
          rcases hm0 with h | h | h
          · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h.symm ▸ D.boundary.owner_boundary j)).elim
          · exact h
          · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D lf.x_shell)
              (h.symm ▸ D.boundary.owner_boundary j)).elim
        have h1eq : D.boundary.owner (D.boundary.next j) = D.boundary.owner lf.k0 := by
          rcases hm' with h | h | h
          · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h.symm ▸ D.boundary.owner_boundary _)).elim
          · exact h
          · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D lf.x_shell)
              (h.symm ▸ D.boundary.owner_boundary _)).elim
        exact D.boundary.next_ne_self (show 2 ≤ D.boundary.count from by change 2 ≤ D.B; omega) j (D.boundary.owner_injective (h1eq.trans h0eq.symm))
      · exact hj.1 (hInj j lf.k0 (h2.trans hbf0.symm)).symm
      · exact hj.2 (hInj j (D.boundary.next lf.k0) (h3.trans hbf1.symm)).symm
      · have hval := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_val D j
        rw [h4, lf.hf4_val] at hval
        have hm' : D.boundary.owner (D.boundary.next j) ∈ ({lf.x, D.boundary.owner (ownerStep D 2 lf.k0), lf.p} : Finset _) := by
          rw [hval]; simp
        have hm0 : D.boundary.owner j ∈ ({lf.x, D.boundary.owner (ownerStep D 2 lf.k0), lf.p} : Finset _) := by
          rw [hval]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm'
        have h0eq : D.boundary.owner j = D.boundary.owner (ownerStep D 2 lf.k0) := by
          rcases hm0 with h | h | h
          · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D lf.x_shell)
              (h.symm ▸ D.boundary.owner_boundary j)).elim
          · exact h
          · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h.symm ▸ D.boundary.owner_boundary j)).elim
        have h1eq : D.boundary.owner (D.boundary.next j) = D.boundary.owner (ownerStep D 2 lf.k0) := by
          rcases hm' with h | h | h
          · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D lf.x_shell)
              (h.symm ▸ D.boundary.owner_boundary _)).elim
          · exact h
          · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h.symm ▸ D.boundary.owner_boundary _)).elim
        exact D.boundary.next_ne_self (show 2 ≤ D.boundary.count from by change 2 ≤ D.B; omega) j (D.boundary.owner_injective (h1eq.trans h0eq.symm))
    have htel := leaf_cap_sector_face_telescope D hT.1 (s := lf.x) (p := lf.p) (a := lf.k0) (g := 2)
      (by decide) (by omega)
      (fun j => by fin_cases j; exact hape0; exact hape1)
      (fL := lf.f1) (fR := lf.f4)
      (by
        have h := hdir_area lf.f1 lf.p (D.boundary.owner lf.k0) lf.x lf.hf1_dir lf.hf1_val
        rw [h]; dsimp [orient, cross, vsub]; ring)
      (by
        have h := hdir_area lf.f4 (D.boundary.owner (ownerStep D 2 lf.k0)) lf.p lf.x lf.hf4_dir
          (by rw [lf.hf4_val, Finset.insert_comm, Finset.pair_comm, Finset.insert_comm])
        rw [h]; dsimp [orient, cross, vsub]; ring)
    have hArc_eq : (Finset.univ : Finset (Fin 2)).image (fun t => ownerStep D t.val lf.k0) =
        {lf.k0, D.boundary.next lf.k0} := by
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two,
        Finset.mem_insert, Finset.mem_singleton, Fin.val_zero, Fin.val_one,
        ownerStep, Function.iterate_zero, Function.iterate_one, id_eq]
      exact or_congr eq_comm eq_comm
    have hAreaEq : ((∑ j ∈ (Finset.univ : Finset (Fin 2)).image (fun t => ownerStep D t.val lf.k0),
        scaledSectorArea D j) - ∑ f ∈ fs, scaledFaceArea D f) / upperRadius ^ 2 =
        (cross (scaledCenter D (D.boundary.owner lf.k0))
          (scaledCenter D (D.boundary.owner (ownerStep D 2 lf.k0))) -
         orient (scaledCenter D lf.p) (scaledCenter D (D.boundary.owner lf.k0))
          (scaledCenter D (D.boundary.owner (ownerStep D 2 lf.k0)))) / (2 * upperRadius ^ 2) := by
      rw [hArc_eq, Finset.sum_pair (D.boundary.next_ne_self (show 2 ≤ D.boundary.count from by change 2 ≤ D.B; omega) lf.k0).symm]
      have hsum_fs : ∑ f ∈ fs, scaledFaceArea D f =
          scaledFaceArea D lf.f2 + scaledFaceArea D lf.f3 + scaledFaceArea D lf.f1 + scaledFaceArea D lf.f4 := by
        simp only [fs, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          hf12, hf13, hf14, hf23, hf24, hf34, or_self, not_false_eq_true, Finset.sum_singleton]; ring
      rw [hsum_fs, ← hbf0, ← hbf1]
      rw [Fin.sum_univ_two, Fin.sum_univ_two] at htel
      change scaledSectorArea D lf.k0 + scaledSectorArea D (D.boundary.next lf.k0) -
        (scaledFaceArea D (boundaryEdgeFace D lf.k0) + scaledFaceArea D (boundaryEdgeFace D (D.boundary.next lf.k0)) +
          scaledFaceArea D lf.f1 + scaledFaceArea D lf.f4) = _ at htel
      rw [htel]; ring
    exact hstep lf.k0 2 lf.p fs (Or.inl rfl)
      (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1
        (fun h => (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h ▸ D.boundary.owner_boundary _))
        (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp))
      (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f4
        (fun h => (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h ▸ D.boundary.owner_boundary _))
        (by rw [lf.hf4_val]; simp) (by rw [lf.hf4_val]; simp))
      (by simp [fs, hf12, hf13, hf14, hf23, hf24, hf34]) hOut hAreaEq
  | cm4LeftEar _ _ hEar _ _ _ =>
    have : 1 ≤ singleEarCount D := Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEar⟩⟩
    omega
  | cm4RightEar _ _ hEar _ _ _ =>
    have : 1 ≤ singleEarCount D := Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEar⟩⟩
    omega
  | cm4Deg5 lf _ _ _ =>
    have hdir_area (f : D.Face) (u v w : Fin D.m)
        (hd : (u, v) ∈ DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
          (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f))
        (hval : f.val = {u, v, w}) :
        scaledFaceArea D f = orient (scaledCenter D u) (scaledCenter D v) (scaledCenter D w) / 2 := by
      have ht := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_valid D.normalizedCover f
      let t := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f
      have htv := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices f
      simp only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hd
      change (∑ e ∈ DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges t,
        cross (scaledCenter D e.1) (scaledCenter D e.2)) / 2 = _
      have hAB : (t.a, t.b) ≠ (t.b, t.c) := fun h => ht.1.1 (congrArg Prod.fst h)
      have hAC : (t.a, t.b) ≠ (t.c, t.a) := fun h => ht.2.2.1 (congrArg Prod.fst h).symm
      have hBC : (t.b, t.c) ≠ (t.c, t.a) := fun h => ht.2.1.1 (congrArg Prod.fst h)
      simp only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges,
        Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        hAB, hAC, hBC, or_self, not_false_eq_true, Finset.sum_singleton]
      rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hw : w = t.c := by
          have hc : t.c ∈ ({t.a, t.b, w} : Finset _) := by
            rw [← hval, ← htv]; change t.c ∈ ({t.a, t.b, t.c} : Finset _); simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          exact ((hc.resolve_left ht.2.2.1).resolve_left ht.2.1.1.symm).symm
        rw [hw]; dsimp [orient, cross, vsub]; ring
      · have hw : w = t.a := by
          have hc : t.a ∈ ({t.b, t.c, w} : Finset _) := by
            rw [← hval, ← htv]; change t.a ∈ ({t.a, t.b, t.c} : Finset _); simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          exact ((hc.resolve_left ht.1.1).resolve_left ht.2.2.1.symm).symm
        rw [hw]; dsimp [orient, cross, vsub]; ring
      · have hw : w = t.b := by
          have hc : t.b ∈ ({t.c, t.a, w} : Finset _) := by
            rw [← hval, ← htv]; change t.b ∈ ({t.a, t.b, t.c} : Finset _); simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          exact ((hc.resolve_left ht.2.1.1).resolve_left ht.1.1.symm).symm
        rw [hw]; dsimp [orient, cross, vsub]; ring
    let arc := (Finset.univ : Finset (Fin 3)).image (fun t => ownerStep D t.val lf.k0)
    have hbf_in : ∀ t : Fin 3, boundaryEdgeFace D (ownerStep D t.val lf.k0) ∈ lf.faces := fun t => by
      have he := lf.hDir
      have hmem : (D.boundary.owner (ownerStep D t.val lf.k0),
          D.boundary.owner (D.boundary.next (ownerStep D t.val lf.k0))) ∈
          DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.directedBoundaryOf D lf.faces := by
        rw [he]; fin_cases t <;> simp [ownerStep, Function.iterate_succ_apply']
      obtain ⟨f, hfF, hfd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hmem).1
      obtain ⟨_, _, hm1, hm2, _, _, _, _⟩ :=
        DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners D.normalizedCover f hfd
      rwa [← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D (ownerStep D t.val lf.k0) hm1 hm2]
    have hape : ∀ t : Fin 3, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D (ownerStep D t.val lf.k0) = lf.x := fun t => by
      have hf := hbf_in t
      have hsub := lf.hSub _ hf
      have hval := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_val D (ownerStep D t.val lf.k0)
      have hm : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D (ownerStep D t.val lf.k0) ∈
          ({lf.p, lf.x, D.boundary.owner lf.k0, D.boundary.owner (ownerStep D 1 lf.k0),
            D.boundary.owner (ownerStep D 2 lf.k0), D.boundary.owner (ownerStep D 3 lf.k0)} : Finset _) :=
        hsub (by rw [hval]; simp)
      have hnotO : ∀ k : Fin D.B, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D (ownerStep D t.val lf.k0) ≠
          D.boundary.owner k := fun k hk => by
        have : ownerStep D t.val lf.k0 ∈ oooBoundaryEdges D :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isOOOBoundaryEdge; rw [hk]; exact D.boundary.owner_boundary k⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      have hneP : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D (ownerStep D t.val lf.k0) ≠ lf.p := fun hp => by
        have hmemP : boundaryEdgeFace D (ownerStep D t.val lf.k0) ∈ lf.faces.filter (fun f => lf.p ∈ f.val) :=
          Finset.mem_filter.mpr ⟨hf, by rw [hval, hp]; simp⟩
        rw [lf.hIncP] at hmemP
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmemP
        rcases hmemP with h1 | h4
        · have hm0 : D.boundary.owner (ownerStep D t.val lf.k0) ∈ lf.f1.val := h1 ▸ by rw [hval]; simp
          have hm1 : D.boundary.owner (D.boundary.next (ownerStep D t.val lf.k0)) ∈ lf.f1.val := h1 ▸ by rw [hval]; simp
          rw [lf.hf1_val] at hm0 hm1
          have h0 : D.boundary.owner (ownerStep D t.val lf.k0) = D.boundary.owner lf.k0 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm0
            rcases hm0 with h | h | h
            · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h.symm ▸ D.boundary.owner_boundary _)).elim
            · exact h
            · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D lf.x_shell)
                (h.symm ▸ D.boundary.owner_boundary _)).elim
          have h1' : D.boundary.owner (D.boundary.next (ownerStep D t.val lf.k0)) = D.boundary.owner lf.k0 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
            rcases hm1 with h | h | h
            · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h.symm ▸ D.boundary.owner_boundary _)).elim
            · exact h
            · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D lf.x_shell)
                (h.symm ▸ D.boundary.owner_boundary _)).elim
          exact D.boundary.next_ne_self (show 2 ≤ D.boundary.count from by change 2 ≤ D.B; omega) _ (D.boundary.owner_injective (h1'.trans h0.symm))
        · have hm0 : D.boundary.owner (ownerStep D t.val lf.k0) ∈ lf.f4.val := h4 ▸ by rw [hval]; simp
          have hm1 : D.boundary.owner (D.boundary.next (ownerStep D t.val lf.k0)) ∈ lf.f4.val := h4 ▸ by rw [hval]; simp
          rw [lf.hf4_val] at hm0 hm1
          have h0 : D.boundary.owner (ownerStep D t.val lf.k0) = D.boundary.owner (ownerStep D 3 lf.k0) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm0
            rcases hm0 with h | h | h
            · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D lf.x_shell)
                (h.symm ▸ D.boundary.owner_boundary _)).elim
            · exact h
            · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h.symm ▸ D.boundary.owner_boundary _)).elim
          have h1' : D.boundary.owner (D.boundary.next (ownerStep D t.val lf.k0)) = D.boundary.owner (ownerStep D 3 lf.k0) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
            rcases hm1 with h | h | h
            · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D lf.x_shell)
                (h.symm ▸ D.boundary.owner_boundary _)).elim
            · exact h
            · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h.symm ▸ D.boundary.owner_boundary _)).elim
          exact D.boundary.next_ne_self (show 2 ≤ D.boundary.count from by change 2 ≤ D.B; omega) _ (D.boundary.owner_injective (h1'.trans h0.symm))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h | h | h
      · exact (hneP h).elim
      · exact h
      · exact (hnotO _ h).elim
      · exact (hnotO _ h).elim
      · exact (hnotO _ h).elim
      · exact (hnotO _ h).elim
    have hOut : ∀ j ∉ arc, boundaryEdgeFace D j ∉ lf.faces := by
      intro j hj hmem
      have hsub := lf.hSub _ hmem
      have hval := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_val D j
      have hmemO : ∀ k : Fin D.B, D.boundary.owner k ∈ ({lf.p, lf.x, D.boundary.owner lf.k0,
          D.boundary.owner (ownerStep D 1 lf.k0), D.boundary.owner (ownerStep D 2 lf.k0),
          D.boundary.owner (ownerStep D 3 lf.k0)} : Finset _) →
          k ∈ ({lf.k0, ownerStep D 1 lf.k0, ownerStep D 2 lf.k0, ownerStep D 3 lf.k0} : Finset _) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
        rcases hk with h | h | h | h | h | h
        · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h.symm ▸ D.boundary.owner_boundary k)).elim
        · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D lf.x_shell)
            (h.symm ▸ D.boundary.owner_boundary k)).elim
        · exact Or.inl (D.boundary.owner_injective h)
        · exact Or.inr (Or.inl (D.boundary.owner_injective h))
        · exact Or.inr (Or.inr (Or.inl (D.boundary.owner_injective h)))
        · exact Or.inr (Or.inr (Or.inr (D.boundary.owner_injective h)))
      have hk0 := hmemO j (hsub (by rw [hval]; simp))
      have hk1 := hmemO (D.boundary.next j) (hsub (by rw [hval]; simp))
      have hsh_eq : ∀ r : ℕ, r < D.B → ownerStep D r lf.k0 =
          DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift D lf.k0 r := fun r _ =>
        DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ownerStep_eq_boundaryShift D r lf.k0
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk0 hk1
      have hne_arc : ∀ t : Fin 3, j ≠ ownerStep D t.val lf.k0 := fun t heq =>
        hj (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, heq.symm⟩)
      rcases hk0 with rfl | rfl | rfl | rfl
      · exact hne_arc ⟨0, by decide⟩ rfl
      · exact hne_arc ⟨1, by decide⟩ rfl
      · exact hne_arc ⟨2, by decide⟩ rfl
      · -- `j = ownerStep D 3 lf.k0`, so `next j = ownerStep D 4 lf.k0 ∉ {0,1,2,3}`.
        have hn : D.boundary.next (ownerStep D 3 lf.k0) = ownerStep D 4 lf.k0 := by
          simp [ownerStep, Function.iterate_succ_apply']
        rw [hn] at hk1
        rcases hk1 with h | h | h | h
        · exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega : 4 < D.B) (by omega : 0 < D.B)).mp
            (by simpa [hsh_eq 4 (by omega), DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero] using h)) (by decide)
        · exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega : 4 < D.B) (by omega : 1 < D.B)).mp
            (by simpa [hsh_eq 4 (by omega), hsh_eq 1 (by omega)] using h)) (by decide)
        · exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega : 4 < D.B) (by omega : 2 < D.B)).mp
            (by simpa [hsh_eq 4 (by omega), hsh_eq 2 (by omega)] using h)) (by decide)
        · exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega : 4 < D.B) (by omega : 3 < D.B)).mp
            (by simpa [hsh_eq 4 (by omega), hsh_eq 3 (by omega)] using h)) (by decide)
    have htel := leaf_cap_sector_face_telescope D hT.1 (s := lf.x) (p := lf.p) (a := lf.k0) (g := 3)
      (by decide) (by omega) hape (fL := lf.f1) (fR := lf.f4)
      (by
        have h := hdir_area lf.f1 lf.p (D.boundary.owner lf.k0) lf.x lf.hf1_dir lf.hf1_val
        rw [h]; dsimp [orient, cross, vsub]; ring)
      (by
        have h := hdir_area lf.f4 (D.boundary.owner (ownerStep D 3 lf.k0)) lf.p lf.x lf.hf4_dir
          (by rw [lf.hf4_val, Finset.insert_comm, Finset.pair_comm, Finset.insert_comm])
        rw [h]; dsimp [orient, cross, vsub]; ring)
    have hsum_faces : ∑ f ∈ lf.faces, scaledFaceArea D f =
        (∑ t : Fin 3, scaledFaceArea D (boundaryEdgeFace D (ownerStep D t.val lf.k0))) +
        scaledFaceArea D lf.f1 + scaledFaceArea D lf.f4 := by
      have hbne : ∀ t₁ t₂ : Fin 3, t₁ ≠ t₂ →
          boundaryEdgeFace D (ownerStep D t₁.val lf.k0) ≠ boundaryEdgeFace D (ownerStep D t₂.val lf.k0) :=
        fun t₁ t₂ hne heq => hne (Fin.ext (by
          have := hInj _ _ heq
          exact (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp
            (by simpa [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ownerStep_eq_boundaryShift] using this)))
      have hbf_ne : ∀ t : Fin 3, boundaryEdgeFace D (ownerStep D t.val lf.k0) ≠ lf.f1 ∧
          boundaryEdgeFace D (ownerStep D t.val lf.k0) ≠ lf.f4 := fun t => by
        have hval := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_val D (ownerStep D t.val lf.k0)
        constructor <;> intro heq
        · have hm0 : D.boundary.owner (ownerStep D t.val lf.k0) ∈ lf.f1.val := heq ▸ by rw [hval]; simp
          have hm1 : D.boundary.owner (D.boundary.next (ownerStep D t.val lf.k0)) ∈ lf.f1.val := heq ▸ by rw [hval]; simp
          rw [lf.hf1_val] at hm0 hm1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
          have h0 : D.boundary.owner (ownerStep D t.val lf.k0) = D.boundary.owner lf.k0 := by
            rcases hm0 with h | h | h
            · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h.symm ▸ D.boundary.owner_boundary _)).elim
            · exact h
            · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D lf.x_shell)
                (h.symm ▸ D.boundary.owner_boundary _)).elim
          have h1 : D.boundary.owner (D.boundary.next (ownerStep D t.val lf.k0)) = D.boundary.owner lf.k0 := by
            rcases hm1 with h | h | h
            · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h.symm ▸ D.boundary.owner_boundary _)).elim
            · exact h
            · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D lf.x_shell)
                (h.symm ▸ D.boundary.owner_boundary _)).elim
          exact D.boundary.next_ne_self (show 2 ≤ D.boundary.count from by change 2 ≤ D.B; omega) _ (D.boundary.owner_injective (h1.trans h0.symm))
        · have hm0 : D.boundary.owner (ownerStep D t.val lf.k0) ∈ lf.f4.val := heq ▸ by rw [hval]; simp
          have hm1 : D.boundary.owner (D.boundary.next (ownerStep D t.val lf.k0)) ∈ lf.f4.val := heq ▸ by rw [hval]; simp
          rw [lf.hf4_val] at hm0 hm1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
          have h0 : D.boundary.owner (ownerStep D t.val lf.k0) = D.boundary.owner (ownerStep D 3 lf.k0) := by
            rcases hm0 with h | h | h
            · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D lf.x_shell)
                (h.symm ▸ D.boundary.owner_boundary _)).elim
            · exact h
            · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h.symm ▸ D.boundary.owner_boundary _)).elim
          have h1 : D.boundary.owner (D.boundary.next (ownerStep D t.val lf.k0)) = D.boundary.owner (ownerStep D 3 lf.k0) := by
            rcases hm1 with h | h | h
            · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D lf.x_shell)
                (h.symm ▸ D.boundary.owner_boundary _)).elim
            · exact h
            · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h.symm ▸ D.boundary.owner_boundary _)).elim
          exact D.boundary.next_ne_self (show 2 ≤ D.boundary.count from by change 2 ≤ D.B; omega) _ (D.boundary.owner_injective (h1.trans h0.symm))
      have hf14 : lf.f1 ≠ lf.f4 := fun heq => by
        have hm : D.boundary.owner lf.k0 ∈ lf.f4.val := heq ▸ by rw [lf.hf1_val]; simp
        rw [lf.hf4_val] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D lf.x_shell)
            (h.symm ▸ D.boundary.owner_boundary _)).elim
        · exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega : 0 < D.B) (by omega : 3 < D.B)).mp
            (by simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_zero,
              DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ownerStep_eq_boundaryShift] using
                D.boundary.owner_injective h)) (by decide)
        · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h.symm ▸ D.boundary.owner_boundary _)).elim
      let S5 : Finset D.Face :=
        {boundaryEdgeFace D (ownerStep D 0 lf.k0),
         boundaryEdgeFace D (ownerStep D 1 lf.k0),
         boundaryEdgeFace D (ownerStep D 2 lf.k0), lf.f1, lf.f4}
      have hS5_sub : S5 ⊆ lf.faces := by
        intro f hf; simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl
        · exact hbf_in ⟨0, by decide⟩
        · exact hbf_in ⟨1, by decide⟩
        · exact hbf_in ⟨2, by decide⟩
        · exact lf.hf1_mem
        · exact lf.hf4_mem
      have hS5_card : S5.card = 5 := by
        simp [S5, hbne ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide),
          hbne ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide),
          hbne ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide),
          (hbf_ne ⟨0, by decide⟩).1, (hbf_ne ⟨0, by decide⟩).2,
          (hbf_ne ⟨1, by decide⟩).1, (hbf_ne ⟨1, by decide⟩).2,
          (hbf_ne ⟨2, by decide⟩).1, (hbf_ne ⟨2, by decide⟩).2, hf14]
      rw [← Finset.eq_of_subset_of_card_le hS5_sub (by rw [hS5_card, lf.hCard])]
      simp only [S5, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        hbne ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide),
        hbne ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide),
        hbne ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide),
        (hbf_ne ⟨0, by decide⟩).1, (hbf_ne ⟨0, by decide⟩).2,
        (hbf_ne ⟨1, by decide⟩).1, (hbf_ne ⟨1, by decide⟩).2,
        (hbf_ne ⟨2, by decide⟩).1, (hbf_ne ⟨2, by decide⟩).2,
        hf14, or_self, not_false_eq_true, Finset.sum_singleton, Fin.sum_univ_three,
        Fin.val_zero, Fin.val_one, Fin.val_two]
      ring
    have hAreaEq : ((∑ j ∈ arc, scaledSectorArea D j) - ∑ f ∈ lf.faces, scaledFaceArea D f) / upperRadius ^ 2 =
        (cross (scaledCenter D (D.boundary.owner lf.k0))
          (scaledCenter D (D.boundary.owner (ownerStep D 3 lf.k0))) -
         orient (scaledCenter D lf.p) (scaledCenter D (D.boundary.owner lf.k0))
          (scaledCenter D (D.boundary.owner (ownerStep D 3 lf.k0)))) / (2 * upperRadius ^ 2) := by
      have hsec : ∑ j ∈ arc, scaledSectorArea D j =
          ∑ t : Fin 3, scaledSectorArea D (ownerStep D t.val lf.k0) :=
        Finset.sum_image fun t1 _ t2 _ h => Fin.ext (by
          exact (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp
            (by simpa [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ownerStep_eq_boundaryShift] using h))
      rw [hsec, hsum_faces, htel]; ring
    exact hstep lf.k0 3 lf.p lf.faces (Or.inr rfl)
      (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1
        (fun h => (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h ▸ D.boundary.owner_boundary _))
        (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp))
      (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f4
        (fun h => (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D lf.p).mp lf.p_int (h ▸ D.boundary.owner_boundary _))
        (by rw [lf.hf4_val]; simp) (by rw [lf.hf4_val]; simp))
      (by rw [lf.hCard]) hOut hAreaEq

/-- **All `18/18` `(B, m) ∈ {16, 17, 18} × {1..6}` `m = 29` double-pocket cap exclusions**:
proved directly from `ocGroupLineIv 1` (`B = 16`, margins `≥ +0.615`) and
`ocGroupLineIv 3` (`B = 17, 18`, margins `≥ +0.766`). -/
theorem m29_doublePocket_excluded_of_cap (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm29 : D.m = 29)
    (arc : Finset (Fin D.B)) (faces : Finset D.Face) (g2 : D.Face)
    (hOut : ∀ j ∉ arc, boundaryEdgeFace D j ∉ faces)
    (hInj : ∀ j₁ j₂ : Fin D.B, j₁ ∉ arc → j₂ ∉ arc →
      boundaryEdgeFace D j₁ = boundaryEdgeFace D j₂ → j₁ = j₂)
    {m : ℕ} {d vCap taxVal : ℝ}
    (hm1 : 1 ≤ m) (hm6 : m ≤ 6)
    (hmEq : arc.card = m) (hfGe : m + 5 ≤ faces.card)
    (hg2_not_in : g2 ∉ faces)
    (hg2_not_bEF : ∀ j : Fin D.B, g2 ≠ boundaryEdgeFace D j)
    (hd0 : 0 ≤ d) (hSumA : ∑ j ∈ arc, scaledPolarGap D j = d)
    (hAreaEq : ((∑ j ∈ arc, scaledSectorArea D j) - ∑ f ∈ faces, scaledFaceArea D f) / upperRadius ^ 2 = vCap)
    (hDom : d ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧
      DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.threeEdgeZ m d ≤ 9)
    (hSS_tax : threeEdgePsi m d + 9 / 50 ≤ vCap + taxVal)
    (hg2_ub : scaledFaceArea D g2 / upperRadius ^ 2 + taxVal ≤ A0) :
    False := by
  have hBmem := hT.2.2.2.1 hm29
  simp only [Finset.mem_insert, Finset.mem_singleton] at hBmem
  have hg2_mem : g2 ∈ Finset.univ \ (faces ∪ (Finset.univ \ arc).image (boundaryEdgeFace D)) := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
    exact ⟨hg2_not_in, fun j _ heq => hg2_not_bEF j heq.symm⟩
  have hbonus : taxVal ≤ ∑ f ∈ Finset.univ \ (faces ∪ (Finset.univ \ arc).image (boundaryEdgeFace D)),
      (A0 - scaledFaceArea D f / upperRadius ^ 2) := by
    have h1 : A0 - scaledFaceArea D g2 / upperRadius ^ 2 ≤
        ∑ f ∈ Finset.univ \ (faces ∪ (Finset.univ \ arc).image (boundaryEdgeFace D)),
          (A0 - scaledFaceArea D f / upperRadius ^ 2) :=
      Finset.single_le_sum (fun f _ => sub_nonneg.mpr (scaledFaceArea_div_U_sq_lt_A0 D hT.1 f).le) hg2_mem
    linarith only [hg2_ub, h1]
  have hmCases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
  rcases hBmem with hB16 | hB17 | hB18
  · obtain ⟨L, cOrd, hLlo, hLhi, hclo, _, hAhi, hOrd⟩ := sub_line_g1_sound D hT
    have hrun := fun (tgt : Int) (hL : ocLookupTgt 1 3 m = some tgt)
        (hM : 0 < 2 * ((3141592 : ℝ) / 1000000) * ((132551 : ℝ) / 10000) +
          ((-20435 : ℝ) / 10000) * ((16 - m : ℕ) : ℝ) +
          ((tgt + 180 : Int) : ℝ) / 1000 - ((129904 : ℝ) / 100000) * ((40 - (m + 5) : ℕ) : ℝ)) => by
      have hcap := sub_ocCapLower_of_group (gid := 1) (capKind := 3) (m := m) (tgtMilli := tgt)
        checkOcPartG1_ok (Or.inr (Or.inr (Or.inr rfl))) (fun _ => hm1) hL hd0
        ⟨(fun hc => by omega), (fun hc => by omega), (fun _ => hDom)⟩
      have hfn : ocCapFn 3 m d = threeEdgePsi m d := by unfold ocCapFn; simp
      rw [hfn] at hcap
      exact m29_single_cap_contradiction D hT hm29 (by norm_num) hLlo hLhi hclo hAhi hOrd arc faces hOut hInj
        hmEq hfGe hd0 hSumA hAreaEq (bonus := taxVal) (vLo := ((tgt + 180 : Int) : ℝ) / 1000)
        (by push_cast; linarith only [hcap, hSS_tax]) hbonus
        (by rw [hB16, show 56 - 16 - (m + 5) = 40 - (m + 5) by omega]; exact hM)
    rcases hmCases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hrun (-7592) (by decide) (by norm_num)
    · exact hrun (-10697) (by decide) (by norm_num)
    · exact hrun (-14397) (by decide) (by norm_num)
    · exact hrun (-18059) (by decide) (by norm_num)
    · exact hrun (-21195) (by decide) (by norm_num)
    · exact hrun (-21587) (by decide) (by norm_num)
  · obtain ⟨L, cOrd, hLlo, hLhi, hclo, _, hAhi, hOrd⟩ := sub_line_g3_sound D hT
    have hrun := fun (tgt : Int) (hL : ocLookupTgt 3 3 m = some tgt)
        (hM : 0 < 2 * ((3141592 : ℝ) / 1000000) * ((91106 : ℝ) / 10000) +
          ((-4523 : ℝ) / 10000) * ((D.B - m : ℕ) : ℝ) +
          ((tgt + 180 : Int) : ℝ) / 1000 - ((129904 : ℝ) / 100000) * ((56 - D.B - (m + 5) : ℕ) : ℝ)) => by
      have hcap := sub_ocCapLower_of_group (gid := 3) (capKind := 3) (m := m) (tgtMilli := tgt)
        checkOcPartG3_ok (Or.inr (Or.inr (Or.inr rfl))) (fun _ => hm1) hL hd0
        ⟨(fun hc => by omega), (fun hc => by omega), (fun _ => hDom)⟩
      have hfn : ocCapFn 3 m d = threeEdgePsi m d := by unfold ocCapFn; simp
      rw [hfn] at hcap
      exact m29_single_cap_contradiction D hT hm29 (by norm_num) hLlo hLhi hclo hAhi hOrd arc faces hOut hInj
        hmEq hfGe hd0 hSumA hAreaEq (bonus := taxVal) (vLo := ((tgt + 180 : Int) : ℝ) / 1000)
        (by push_cast; linarith only [hcap, hSS_tax]) hbonus hM
    rcases hmCases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hrun (-6177) (by decide) (by rw [hB17]; norm_num)
    · exact hrun (-7629) (by decide) (by rw [hB17]; norm_num)
    · exact hrun (-9639) (by decide) (by rw [hB17]; norm_num)
    · exact hrun (-11808) (by decide) (by rw [hB17]; norm_num)
    · exact hrun (-13533) (by decide) (by rw [hB17]; norm_num)
    · exact hrun (-13732) (by decide) (by rw [hB17]; norm_num)
  · obtain ⟨L, cOrd, hLlo, hLhi, hclo, _, hAhi, hOrd⟩ := sub_line_g3_sound D hT
    have hrun := fun (tgt : Int) (hL : ocLookupTgt 3 3 m = some tgt)
        (hM : 0 < 2 * ((3141592 : ℝ) / 1000000) * ((91106 : ℝ) / 10000) +
          ((-4523 : ℝ) / 10000) * ((D.B - m : ℕ) : ℝ) +
          ((tgt + 180 : Int) : ℝ) / 1000 - ((129904 : ℝ) / 100000) * ((56 - D.B - (m + 5) : ℕ) : ℝ)) => by
      have hcap := sub_ocCapLower_of_group (gid := 3) (capKind := 3) (m := m) (tgtMilli := tgt)
        checkOcPartG3_ok (Or.inr (Or.inr (Or.inr rfl))) (fun _ => hm1) hL hd0
        ⟨(fun hc => by omega), (fun hc => by omega), (fun _ => hDom)⟩
      have hfn : ocCapFn 3 m d = threeEdgePsi m d := by unfold ocCapFn; simp
      rw [hfn] at hcap
      exact m29_single_cap_contradiction D hT hm29 (by norm_num) hLlo hLhi hclo hAhi hOrd arc faces hOut hInj
        hmEq hfGe hd0 hSumA hAreaEq (bonus := taxVal) (vLo := ((tgt + 180 : Int) : ℝ) / 1000)
        (by push_cast; linarith only [hcap, hSS_tax]) hbonus hM
    rcases hmCases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hrun (-6177) (by decide) (by rw [hB18]; norm_num)
    · exact hrun (-7629) (by decide) (by rw [hB18]; norm_num)
    · exact hrun (-9639) (by decide) (by rw [hB18]; norm_num)
    · exact hrun (-11808) (by decide) (by rw [hB18]; norm_num)
    · exact hrun (-13533) (by decide) (by rw [hB18]; norm_num)
    · exact hrun (-13732) (by decide) (by rw [hB18]; norm_num)

/-- **`m29Outerplanar` `hFLeOuter` sub-lemma (`d = 4 → f ≤ 2 ∧ d = 5 → f ≤ 3`)**:
discharged directly from `Frontend.Realization.dddFaceCount_le_fMaxPlanarNonOuterplanar`,
`hApp.2`, and `hNoK7`. -/
theorem m29_outerplanar_fLeOuter (D : RadialStrictVoronoiCover 30 radius)
    (hApp : CellApplies D (.summary .m29Outerplanar))
    (hNoK7 : ¬ ((D.B = 16 ∧ deepCount D = 6) ∨ (D.B = 17 ∧ deepCount D = 5) ∨
                (D.B = 18 ∧ deepCount D = 4))) :
    (deepCount D = 4 → dddFaceCount D ≤ 2) ∧ (deepCount D = 5 → dddFaceCount D ≤ 3) := by
  have hf := dddFaceCount_le_fMaxPlanarNonOuterplanar D
  refine ⟨fun hd4 => ?_, fun hd5 => ?_⟩
  · simpa [fMaxPlanarNonOuterplanar, hd4] using hf
  · have h4 : dddFaceCount D ≤ 4 := by simpa [fMaxPlanarNonOuterplanar, hd5] using hf
    have hBmem := hApp.1.2.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hBmem
    rcases hBmem with hB16 | hB17 | hB18
    · have hne4 : dddFaceCount D ≠ 4 := fun hf4 => hApp.2 ⟨hB16, hd5, hf4⟩
      omega
    · exact (hNoK7 (Or.inr (Or.inl ⟨hB17, hd5⟩))).elim
    · have hdUb := hApp.1.2.2.2; omega

/-- **`m29Outerplanar` `hB17D1DegGe6` sub-lemma**:
from `singlePocketCount D ≤ siteDegree D v₀` (plus `a = 0, c2 = 0`), `m = 29, B = 17, d = 1`
forces `6 ≤ siteDegree D v₀` (since `deg = 5` forces `c1 = 11 - 5 = 6 > 5`). -/
theorem m29_b17_d1_deg_ge_six_of_c1_le_deg (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm29 : D.m = 29) (hB17 : D.B = 17) (hd1 : deepCount D = 1)
    (hNoP3 : ∀ s ∈ pureShellSites D,
      (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center s ∩ pureShellSites D).card ≤ 1 ∧
      (∀ t ∈ DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center s ∩ pureShellSites D,
        DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center t ∩ pureShellSites D = {s}))
    (hNoLeaf : attachedLeafCount D = 0) (hNoC2 : doublePocketCount D = 0)
    (hC1LeDeg : ∀ v₀ ∈ DeepSites D, singlePocketCount D ≤ siteDegree D v₀) :
    ∀ v₀ ∈ DeepSites D, 6 ≤ siteDegree D v₀ := by
  intro v₀ hv₀
  have hge5 := one_deep_site_degree_ge_five D hT hd1 hv₀
  have hcons := DiskCovering.N30.Lower.Residual.Frontend.Realization.pureShell_pocket_conservation_of_no_P3 D hNoP3
  have hsum := (residual_graph_conservation D hT).1
  have hdeep_eq : DeepSites D = {v₀} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hd1
    have hvw : v₀ = w := Finset.mem_singleton.mp (by rw [← hw]; exact hv₀)
    unfold DeepSites; rw [hw, hvw]
  have hds_card : (deepShellSites D).card = siteDegree D v₀ := by
    have hEq : deepShellSites D = DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center v₀ := by
      ext s
      simp only [deepShellSites, Finset.mem_filter, hdeep_eq, Finset.mem_singleton, exists_eq_left,
        DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors]
      constructor
      · exact fun h => h.2.symm
      · intro hadj
        have hsInt := DiskCovering.N30.Lower.Geometry.GraphTopology.deep_neighbor_mem_interior D hv₀ hadj
        have hsSh : s ∈ ShellSites D := by
          rcases DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.site_trichotomy D s with hb | hsh | hd
          · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D s).mp hsInt hb).elim
          · exact hsh
          · rw [hdeep_eq] at hd; exact (hadj.1 (Finset.mem_singleton.mp hd).symm).elim
        exact ⟨hsSh, hadj.symm⟩
    rw [hEq]; rfl
  have hpart : (pureShellSites D).card + (deepShellSites D).card = shellCount D := by
    have hdisj : Disjoint (pureShellSites D) (deepShellSites D) :=
      Finset.disjoint_left.mpr fun s hp hd => by
        obtain ⟨_, z, hz, hadj⟩ := Finset.mem_filter.mp hd
        exact (Finset.mem_filter.mp hp).2 z hz hadj
    have hunion : pureShellSites D ∪ deepShellSites D = ShellSites D := by
      ext s; simp only [Finset.mem_union, pureShellSites, deepShellSites, Finset.mem_filter]
      constructor
      · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
      · intro hs
        by_cases h : ∃ z ∈ DeepSites D, VoronoiAdjacent D.center s z
        · exact Or.inr ⟨hs, h⟩
        · push Not at h; exact Or.inl ⟨hs, h⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_card]
  have hc1_le := hC1LeDeg v₀ hv₀
  have _ := hNoLeaf
  rw [hNoC2] at hcons
  omega

/-! ## Section 3: Exact `fd[172]` (`FlowDuality.Part07[20]`) Audit -/

/-- Exact audit of `Part07[20]` (`w3_w4_m29_b16_k8_d5_f4_bundle`):
`bun.kind = 101`, `bun.nTarget = 29`, `u = U_30 = 218039432/10^9`,
and `sl.B + sl.K + sl.d + sl.a = 16 + 8 + 5 + 0 = 29`. -/
theorem fd172_nTarget_audit_ok :
    (match Part07.bundlePayloads[20]?.bind Payload.decode |>.bind decodeK4RawBundle,
           Part07.potPayloads[20]?.bind Payload.decode |>.bind decodeK4Pot with
     | some bun, some pots =>
       let sl := bun.slices.getD 0 default
       decide (bun.kind = 101 ∧ bun.nTarget = 29 ∧
         bun.uNum = 218039432 ∧ bun.uDen = 1000000000 ∧
         bun.slices.size = 1 ∧ pots.size = 1 ∧
         sl.B = 16 ∧ sl.K = 8 ∧ sl.d = 5 ∧ sl.e1 = 0 ∧ sl.a = 0 ∧ sl.e2 = 0 ∧
         sl.fLo = 4 ∧ sl.fHi = 4 ∧ sl.no00 = 1 ∧ sl.M2 = 0 ∧
         sl.B + sl.K + sl.d + sl.a = 29)
     | _, _ => false) = true := by
  native_decide

/-- Proof that changing ONLY `bun.nTarget:= 29` in `Part07[20]` makes `fd[172]`
match `mkK4RouteBox 29 16 8 5 0 0 0 0 8 0 0 4 4` and pass `checkRawSliceC2PriceBoxGuard`. -/
theorem fd172_nTarget29_matches_box_ok :
    (match Part07.bundlePayloads[20]?.bind Payload.decode |>.bind decodeK4RawBundle with
     | some bun =>
       let bun' : K4RawBundle := { bun with nTarget := 29 }
       let sl := bun'.slices.getD 0 default
       let box : DomainBox :=
         { m := IntInterval.point 29, B := IntInterval.point 16, K := IntInterval.point 8,
           d := IntInterval.point 5, e1 := IntInterval.point 0, e2 := IntInterval.point 0,
           a := IntInterval.point 0, c1 := ⟨0, 0⟩, c2 := ⟨0, 0⟩,
           gCore := ⟨0, 3⟩, gTip := ⟨0, 3⟩, f := ⟨4, 4⟩, regime := RegimeSet.all }
       checkRawSliceMatchesBox bun' sl box none && checkRawSliceC2PriceBoxGuard sl box
     | none => false) = true := by
  native_decide

/-! ## Section 4: `5 + 3` Multi-Slice `c2 = 0` Verified Route Table (`FlowDuality/Part{04..17}`) -/

/-- Exact route box constructor with explicit `(gCoreLo, gCoreHi, gTipLo, gTipHi)` bounds. -/
def mkK4RouteBoxG (m B K d e1 e2 a c1Lo c1Hi c2Lo c2Hi fLo fHi
    gCoreLo gCoreHi gTipLo gTipHi : Nat) : DomainBox where
  m := IntInterval.point (m : Int)
  B := IntInterval.point (B : Int)
  K := IntInterval.point (K : Int)
  d := IntInterval.point (d : Int)
  e1 := IntInterval.point (e1 : Int)
  e2 := IntInterval.point (e2 : Int)
  a := IntInterval.point (a : Int)
  c1 := ⟨(c1Lo : Int), (c1Hi : Int)⟩
  c2 := ⟨(c2Lo : Int), (c2Hi : Int)⟩
  gCore := ⟨(gCoreLo : Int), (gCoreHi : Int)⟩
  gTip := ⟨(gTipLo : Int), (gTipHi : Int)⟩
  f := ⟨(fLo : Int), (fHi : Int)⟩
  regime := RegimeSet.all

def partBundles : Nat → Option (Array Payload)
  | 4 => some Part04.bundlePayloads
  | 5 => some Part05.bundlePayloads
  | 6 => some Part06.bundlePayloads
  | 7 => some Part07.bundlePayloads
  | 9 => some Part09.bundlePayloads
  | 10 => some Part10.bundlePayloads
  | 11 => some Part11.bundlePayloads
  | 13 => some Part13.bundlePayloads
  | 14 => some Part14.bundlePayloads
  | 15 => some Part15.bundlePayloads
  | 16 => some Part16.bundlePayloads
  | 17 => some Part17.bundlePayloads
  | _ => none

def partPots : Nat → Option (Array Payload)
  | 4 => some Part04.potPayloads
  | 5 => some Part05.potPayloads
  | 6 => some Part06.potPayloads
  | 7 => some Part07.potPayloads
  | 9 => some Part09.potPayloads
  | 10 => some Part10.potPayloads
  | 11 => some Part11.potPayloads
  | 13 => some Part13.potPayloads
  | 14 => some Part14.potPayloads
  | 15 => some Part15.potPayloads
  | 16 => some Part16.potPayloads
  | 17 => some Part17.potPayloads
  | _ => none

/-- Entry `(pi, bi, si, box)` directly targeting `FlowDuality/Part<pi>[bi]` slice `si`. -/
structure PartSliceRouteEntry where
  pi : Nat
  bi : Nat
  si : Nat
  box : DomainBox
  deriving DecidableEq, Repr

/-- Decidable check verifying bundle/pot decode, `checkRawSliceMatchesBox`,
`checkRawSliceC2PriceBoxGuard`, AND `gCore.hi ≤ sl.gMax` and `(1 ≤ c1.lo → gTip.hi ≤ sl.s1gMax)`. -/
def checkPartSliceRouteReal (e : PartSliceRouteEntry) : Bool :=
  match partBundles e.pi, partPots e.pi with
  | some bps, some pps =>
    match bps[e.bi]?.bind Payload.decode |>.bind decodeK4RawBundle,
          pps[e.bi]?.bind Payload.decode |>.bind decodeK4Pot with
    | some bun, some pots =>
      let sl := bun.slices.getD e.si default
      decide (e.si < bun.slices.size ∧ bun.slices.size = pots.size) &&
      checkRawSliceMatchesBox bun sl e.box none &&
      checkRawSliceC2PriceBoxGuard sl e.box &&
      decide (e.box.gCore.hi ≤ (sl.gMax : Int)) &&
      (if 1 ≤ e.box.c1.lo then decide (e.box.gTip.hi ≤ (sl.s1gMax : Int)) else true)
    | _, _ => false
  | _, _ => false

/-- Complete `37`-entry verified route table for ALL `5 + 3` multi-slice `c2 = 0` keys
(respecting `gMax`, `s1gMax`, `gThrPrice`, and `M2 ≥ 0` on `exactC2 = 1` fallback slices):
- **CLOSED (`3/3` `B = 18` keys)**: `(18,3,0)`, `(18,3,1)`, `(18,3,2)` (under `inMultiDeepFamilyTable = false`, `c1 ≥ 3`).
- **CLOSED (`4/5` `B ∈ {16, 17}` keys)**: `(16,4,0)` (ALL `c1 ≥ 0`), `(16,5,0)` (`c1 ≥ 1` + `c1=0,f=4`),
  `(17,3,0)` (`c1 ≥ 2` + `c1=1,f=0` + `c1=1,f=1,g≥4`), `(17,4,1)` (`c1 ≥ 1`).
- **PARTIAL (`1/5` `B = 17` key)**: `(17,4,0)` closes `c1 = 0`, `c1 = 1`, `c1 ≥ 2 ∧ f = 2`, and
  `c1 ≥ 1 ∧ (gCore = 4 ∨ gTip = 4)`; isolates ONLY `c1 ∈ {2..5}, f ≤ 1, gCore ≤ 3, gTip ≤ 3`. -/
def multiSliceC20RouteTable : List PartSliceRouteEntry := [
  -- (16, 4, 0, 0, 0, c2 = 0): ALL c1, f ∈ [0,2], gCore ≤ 3, gTip ≤ 3
  ⟨ 9,  0, 5, mkK4RouteBoxG 30 16 10 4 0 0 0 0  0 0 0 0 2 0 3 0 3⟩, -- fd[31][5] M2=120M
  ⟨15,  0, 0, mkK4RouteBoxG 30 16 10 4 0 0 0 1  1 0 0 0 0 0 3 0 3⟩, -- fd[32][0]
  ⟨13, 12, 0, mkK4RouteBoxG 30 16 10 4 0 0 0 1  1 0 0 1 1 0 3 0 3⟩, -- fd[129][0]
  ⟨17,  8, 0, mkK4RouteBoxG 30 16 10 4 0 0 0 1  1 0 0 2 2 0 3 0 3⟩, -- fd[133][0]
  ⟨ 7,  0, 0, mkK4RouteBoxG 30 16 10 4 0 0 0 2 10 0 0 0 0 0 3 0 3⟩, -- fd[5][0]
  ⟨ 5, 10, 0, mkK4RouteBoxG 30 16 10 4 0 0 0 2 10 0 0 1 1 0 3 0 3⟩, -- fd[130][0]
  ⟨17,  7, 0, mkK4RouteBoxG 30 16 10 4 0 0 0 2 10 0 0 2 2 0 3 0 3⟩, -- fd[131][0]
  -- (16, 5, 0, 0, 0, c2 = 0): ALL c1 ≥ 1, f ∈ [0,4] (plus c1 = 0, f = 4)
  ⟨ 4,  1, 0, mkK4RouteBoxG 30 16  9 5 0 0 0 1  9 0 0 0 4 0 3 0 3⟩, -- fd[92][0]
  ⟨15,  5, 0, mkK4RouteBoxG 30 16  9 5 0 0 0 0  0 0 0 4 4 0 3 0 3⟩, -- fd[173][0]
  -- (17, 3, 0, 0, 0, c2 = 0): ALL c1 ≥ 2, f ∈ [0,1], gCore,gTip ≤ 4 (plus c1 = 1, f = 0; c1 = 1, f = 1, g ≥ 4)
  ⟨17,  2, 0, mkK4RouteBoxG 30 17 10 3 0 0 0 1  1 0 0 0 0 0 3 0 3⟩, -- fd[7][0]
  ⟨14, 13, 0, mkK4RouteBoxG 30 17 10 3 0 0 0 2 10 0 0 0 0 0 2 0 2⟩, -- fd[146][0]
  ⟨ 6, 17, 0, mkK4RouteBoxG 30 17 10 3 0 0 0 2 10 0 0 0 0 3 3 0 3⟩, -- fd[153][0] gCore=3
  ⟨ 6, 17, 0, mkK4RouteBoxG 30 17 10 3 0 0 0 2 10 0 0 0 0 0 3 3 3⟩, -- fd[153][0] gTip=3
  ⟨14,  2, 0, mkK4RouteBoxG 30 17 10 3 0 0 0 2 10 0 0 1 1 0 2 0 2⟩, -- fd[10][0]
  ⟨ 5, 13, 0, mkK4RouteBoxG 30 17 10 3 0 0 0 2 10 0 0 1 1 3 3 0 3⟩, -- fd[154][0] gCore=3
  ⟨ 5, 13, 0, mkK4RouteBoxG 30 17 10 3 0 0 0 2 10 0 0 1 1 0 3 3 3⟩, -- fd[154][0] gTip=3
  ⟨13, 19, 0, mkK4RouteBoxG 30 17 10 3 0 0 0 1 10 0 0 0 1 4 4 0 4⟩, -- fd[195][0] gCore=4
  ⟨13, 19, 0, mkK4RouteBoxG 30 17 10 3 0 0 0 1 10 0 0 0 1 0 4 4 4⟩, -- fd[195][0] gTip=4
  -- (17, 4, 0, 0, 0, c2 = 0): c1 = 0, c1 = 1, c1 ≥ 2 ∧ f = 2, c1 ≥ 1 ∧ (gCore = 4 ∨ gTip = 4)
  ⟨14,  5, 0, mkK4RouteBoxG 30 17  9 4 0 0 0 0  0 0 0 0 2 0 4 0 3⟩, -- fd[50][0] M2=120M
  ⟨10,  1, 0, mkK4RouteBoxG 30 17  9 4 0 0 0 1  1 0 0 0 0 0 4 0 3⟩, -- fd[54][0]
  ⟨11,  2, 0, mkK4RouteBoxG 30 17  9 4 0 0 0 1  1 0 0 1 1 0 4 0 3⟩, -- fd[55][0]
  ⟨ 5, 11, 0, mkK4RouteBoxG 30 17  9 4 0 0 0 1  1 0 0 2 2 0 4 0 3⟩, -- fd[132][0]
  ⟨ 4,  3, 0, mkK4RouteBoxG 30 17  9 4 0 0 0 2  9 0 0 2 2 0 4 0 3⟩, -- fd[114][0]
  ⟨16,  8, 0, mkK4RouteBoxG 30 17  9 4 0 0 0 1  9 0 0 0 2 4 4 0 4⟩, -- fd[176][0] gCore=4
  ⟨16,  8, 0, mkK4RouteBoxG 30 17  9 4 0 0 0 1  9 0 0 0 2 0 4 4 4⟩, -- fd[176][0] gTip=4
  -- (17, 4, 1, 0, 0, c2 = 0): ALL c1 ≥ 1, f ∈ [0,2], gCore,gTip ≤ 4
  ⟨ 4,  1, 1, mkK4RouteBoxG 30 17  9 4 1 0 0 1  9 0 0 0 2 0 4 0 3⟩, -- fd[92][1]
  ⟨16,  9, 2, mkK4RouteBoxG 30 17  9 4 1 0 0 1  9 0 0 0 2 0 4 4 4⟩, -- fd[177][2] gTip=4
  -- (18, 3, 0, 0, 0, c2 = 0): ALL c1 ≥ 2, f ∈ [0,1], gCore,gTip ≤ 4 (plus c1 = 0, c1 = 1 ∧ f = 0)
  ⟨ 6,  5, 0, mkK4RouteBoxG 30 18  9 3 0 0 0 0  0 0 0 0 1 0 4 0 3⟩, -- fd[78][0] M2=55M
  ⟨17,  6, 0, mkK4RouteBoxG 30 18  9 3 0 0 0 1  1 0 0 0 0 0 4 0 3⟩, -- fd[115][0]
  ⟨16,  8, 1, mkK4RouteBoxG 30 18  9 3 0 0 0 1  9 0 0 0 1 4 4 0 4⟩, -- fd[176][1] gCore=4
  ⟨16,  8, 1, mkK4RouteBoxG 30 18  9 3 0 0 0 1  9 0 0 0 1 0 4 4 4⟩, -- fd[176][1] gTip=4
  ⟨ 5,  9, 0, mkK4RouteBoxG 30 18  9 3 0 0 0 2  9 0 0 0 1 0 4 0 3⟩, -- fd[116][0]
  -- (18, 3, 1, 0, 0, c2 = 0): ALL c1 ≥ 1, f ∈ [0,1], gCore,gTip ≤ 4
  ⟨16,  5, 0, mkK4RouteBoxG 30 18  9 3 1 0 0 1  1 0 0 0 1 0 4 0 3⟩, -- fd[84][0]
  ⟨16,  6, 0, mkK4RouteBoxG 30 18  9 3 1 0 0 2  9 0 0 0 1 0 4 0 3⟩, -- fd[91][0]
  ⟨13, 18, 0, mkK4RouteBoxG 30 18  9 3 1 0 0 1  9 0 0 0 1 0 4 4 4⟩, -- fd[182][0] gTip=4
  -- (18, 3, 2, 0, 0, c2 = 0): ALL c1 ≥ 1, f ∈ [0,1], gCore,gTip ≤ 4
  ⟨11,  4, 0, mkK4RouteBoxG 30 18  9 3 2 0 0 1  9 0 0 0 1 0 4 0 3⟩, -- fd[109][0]
  ⟨ 5, 16, 0, mkK4RouteBoxG 30 18  9 3 2 0 0 1  9 0 0 0 1 0 4 4 4⟩  -- fd[186][0] gTip=4
]

theorem multiSliceC20RouteTable_ok :
    multiSliceC20RouteTable.all checkPartSliceRouteReal = true := by
  native_decide

private theorem mem_mkK4RouteBoxG_of_extract (D : RadialStrictVoronoiCover 30 radius)
    {m B K d e1 e2 a c1Lo c1Hi c2Lo c2Hi fLo fHi gCLo gCHi gTLo gTHi : Nat}
    (hm : D.m = m) (hB : D.B = B) (hK : shellCount D = K)
    (hd : deepCount D = d) (he1 : singleEarCount D = e1) (he2 : quadCapCount D = e2)
    (ha : attachedLeafCount D = a)
    (hc1Lo : c1Lo ≤ singlePocketCount D) (hc1Hi : singlePocketCount D ≤ c1Hi)
    (hc2Lo : c2Lo ≤ doublePocketCount D) (hc2Hi : doublePocketCount D ≤ c2Hi)
    (hfLo : fLo ≤ dddFaceCount D) (hfHi : dddFaceCount D ≤ fHi)
    (hgCLo : gCLo ≤ maxCoreFanDegree D) (hgCHi : maxCoreFanDegree D ≤ gCHi)
    (hgTLo : gTLo ≤ maxTipFanDegree D) (hgTHi : maxTipFanDegree D ≤ gTHi) :
    extractDomainPoint D ∈ mkK4RouteBoxG m B K d e1 e2 a c1Lo c1Hi c2Lo c2Hi fLo fHi gCLo gCHi gTLo gTHi := by
  rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hm]
  · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hB]
  · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hK]
  · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, hd]
  · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, he1]
  · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, he2]
  · simp [mkK4RouteBoxG, IntInterval.point, IntInterval.mem_iff, extractDomainPoint, ha]
  · simp [mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
  · simp [mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
  · simp [mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
  · simp [mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
  · simp [mkK4RouteBoxG, IntInterval.mem_iff, extractDomainPoint]; omega
  · cases (extractDomainPoint D).regime <;> rfl

/-- **all `3/3` `B = 18` multi-slice `c2 = 0` keys (`(18,3,0..2,0)`) closed**:
under `inMultiDeepFamilyTable = false` (forcing `3 ≤ c1`), `extractDomainPoint D`
hits a verified entry of `multiSliceC20RouteTable`. -/
theorem topoB18_multiSlice_c2_0_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB18 : D.B = 18) (hd3 : deepCount D = 3)
    (he2 : quadCapCount D = 0) (ha0 : attachedLeafCount D = 0) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D ≤ 2)
    (hNotFam : inMultiDeepFamilyTable 18 3 (singleEarCount D) 0 0 0 (singlePocketCount D) = false) :
    ∃ e ∈ multiSliceC20RouteTable,
      checkPartSliceRouteReal e = true ∧ extractDomainPoint D ∈ e.box := by
  have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
  have hK9 : shellCount D = 9 := by omega
  have hc1Le : singlePocketCount D ≤ 9 := by
    have hsub : singlePocketSites D ⊆ ShellSites D :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hcard := Finset.card_le_card hsub
    rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_card] at hcard
    change singlePocketCount D ≤ shellCount D at hcard; omega
  have hf1 : dddFaceCount D ≤ 1 := dddFaceCount_le_one_of_deepCount_eq_three D hd3
  have hg := (DiskCovering.N30.Lower.Residual.Frontend.Realization.unconditional_maxFanDegree_le_gReqByB D hT hm30)
  have hgC4 : maxCoreFanDegree D ≤ 4 := by have := hg.2.1; simpa [hB18, gReqByB] using this
  have hgT4 : maxTipFanDegree D ≤ 4 := by have := hg.2.2; simpa [hB18, gReqByB] using this
  have hPick : ∀ e ∈ multiSliceC20RouteTable, extractDomainPoint D ∈ e.box →
      ∃ e' ∈ multiSliceC20RouteTable,
        checkPartSliceRouteReal e' = true ∧ extractDomainPoint D ∈ e'.box := fun e he hm =>
    ⟨e, he, List.all_eq_true.mp multiSliceC20RouteTable_ok e he, hm⟩
  have he1c : singleEarCount D = 0 ∨ singleEarCount D = 1 ∨ singleEarCount D = 2 := by omega
  rcases he1c with he1_0 | he1_1 | he1_2
  · have hc1_ge2 : 2 ≤ singlePocketCount D := by
      by_contra hlt; push Not at hlt
      have hT_ok : ∀ c1 ∈ ([0, 1] : List Nat), inMultiDeepFamilyTable 18 3 0 0 0 0 c1 = true := by decide
      rw [he1_0] at hNotFam
      have := hT_ok (singlePocketCount D) (by interval_cases (singlePocketCount D) <;> simp)
      rw [this] at hNotFam; cases hNotFam
    by_cases hgt4 : maxTipFanDegree D = 4
    · exact hPick ⟨16, 8, 1, mkK4RouteBoxG 30 18 9 3 0 0 0 1 9 0 0 0 1 0 4 4 4⟩
        (by simp [multiSliceC20RouteTable])
        (mem_mkK4RouteBoxG_of_extract D hm30 hB18 hK9 hd3 he1_0 he2 ha0 (by omega) hc1Le (by omega) (by omega)
          (Nat.zero_le _) hf1 (Nat.zero_le _) hgC4 (by omega) (by omega))
    · exact hPick ⟨5, 9, 0, mkK4RouteBoxG 30 18 9 3 0 0 0 2 9 0 0 0 1 0 4 0 3⟩
        (by simp [multiSliceC20RouteTable])
        (mem_mkK4RouteBoxG_of_extract D hm30 hB18 hK9 hd3 he1_0 he2 ha0 hc1_ge2 hc1Le (by omega) (by omega)
          (Nat.zero_le _) hf1 (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
  · have hc1_ge2 : 2 ≤ singlePocketCount D := by
      by_contra hlt; push Not at hlt
      have hT_ok : ∀ c1 ∈ ([0, 1] : List Nat), inMultiDeepFamilyTable 18 3 1 0 0 0 c1 = true := by decide
      rw [he1_1] at hNotFam
      have := hT_ok (singlePocketCount D) (by interval_cases (singlePocketCount D) <;> simp)
      rw [this] at hNotFam; cases hNotFam
    by_cases hgt4 : maxTipFanDegree D = 4
    · exact hPick ⟨13, 18, 0, mkK4RouteBoxG 30 18 9 3 1 0 0 1 9 0 0 0 1 0 4 4 4⟩
        (by simp [multiSliceC20RouteTable])
        (mem_mkK4RouteBoxG_of_extract D hm30 hB18 hK9 hd3 he1_1 he2 ha0 (by omega) hc1Le (by omega) (by omega)
          (Nat.zero_le _) hf1 (Nat.zero_le _) hgC4 (by omega) (by omega))
    · exact hPick ⟨16, 6, 0, mkK4RouteBoxG 30 18 9 3 1 0 0 2 9 0 0 0 1 0 4 0 3⟩
        (by simp [multiSliceC20RouteTable])
        (mem_mkK4RouteBoxG_of_extract D hm30 hB18 hK9 hd3 he1_1 he2 ha0 hc1_ge2 hc1Le (by omega) (by omega)
          (Nat.zero_le _) hf1 (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
  · have hc1_ge1 : 1 ≤ singlePocketCount D := by
      by_contra hlt; push Not at hlt
      have h0 : singlePocketCount D = 0 := by omega
      rw [he1_2, h0] at hNotFam
      have : inMultiDeepFamilyTable 18 3 2 0 0 0 0 = true := by decide
      rw [this] at hNotFam; cases hNotFam
    by_cases hgt4 : maxTipFanDegree D = 4
    · exact hPick ⟨5, 16, 0, mkK4RouteBoxG 30 18 9 3 2 0 0 1 9 0 0 0 1 0 4 4 4⟩
        (by simp [multiSliceC20RouteTable])
        (mem_mkK4RouteBoxG_of_extract D hm30 hB18 hK9 hd3 he1_2 he2 ha0 hc1_ge1 hc1Le (by omega) (by omega)
          (Nat.zero_le _) hf1 (Nat.zero_le _) hgC4 (by omega) (by omega))
    · exact hPick ⟨11, 4, 0, mkK4RouteBoxG 30 18 9 3 2 0 0 1 9 0 0 0 1 0 4 0 3⟩
        (by simp [multiSliceC20RouteTable])
        (mem_mkK4RouteBoxG_of_extract D hm30 hB18 hK9 hd3 he1_2 he2 ha0 hc1_ge1 hc1Le (by omega) (by omega)
          (Nat.zero_le _) hf1 (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))

/-- **all `4/5` + partial `1/5` `B ∈ {16, 17}` multi-slice `c2 = 0` keys**:
closes `(16,4,0),(16,5,0),(17,3,0),(17,4,1)` completely under `inMultiDeepFamilyTable = false`
and isolates solely `(17,4,0,0,0, c2 = 0, 2 ≤ c1 ≤ 5, f ≤ 1, gCore ≤ 3, gTip ≤ 3)`. -/
theorem topoB151719_multiSlice_c2_0_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30)
    (h4ds : 4 ≤ (deepShellSites D).card)
    (he2 : quadCapCount D = 0) (ha0 : attachedLeafCount D = 0) (hc2 : doublePocketCount D = 0)
    (hKey : (D.B = 16 ∧ deepCount D = 4 ∧ singleEarCount D = 0) ∨
            (D.B = 16 ∧ deepCount D = 5 ∧ singleEarCount D = 0) ∨
            (D.B = 17 ∧ deepCount D = 3 ∧ singleEarCount D = 0 ∧ 1 ≤ singlePocketCount D) ∨
            (D.B = 17 ∧ deepCount D = 4 ∧ singleEarCount D = 0) ∨
            (D.B = 17 ∧ deepCount D = 4 ∧ singleEarCount D = 1))
    (hNotFam : inMultiDeepFamilyTable D.B (deepCount D) (singleEarCount D) 0 0 0
      (singlePocketCount D) = false)
    (hNotGap17_4 : ¬ (D.B = 17 ∧ deepCount D = 4 ∧ singleEarCount D = 0 ∧
      2 ≤ singlePocketCount D ∧ singlePocketCount D ≤ 5 ∧ dddFaceCount D ≤ 1 ∧
      maxCoreFanDegree D ≤ 3 ∧ maxTipFanDegree D ≤ 3)) :
    ∃ e ∈ multiSliceC20RouteTable,
      checkPartSliceRouteReal e = true ∧ extractDomainPoint D ∈ e.box := by
  have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
  have hc1_le_K : singlePocketCount D ≤ shellCount D := by
    have := Finset.card_le_card (Finset.filter_subset _ _ |>.trans (Finset.filter_subset _ _) :
      singlePocketSites D ⊆ ShellSites D)
    rwa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_card] at this
  have hg := DiskCovering.N30.Lower.Residual.Frontend.Realization.unconditional_maxFanDegree_le_gReqByB D hT hm30
  have hfMax := dddFaceCount_le_fMaxPlanarNonOuterplanar D
  have hPick : ∀ e ∈ multiSliceC20RouteTable, extractDomainPoint D ∈ e.box →
      ∃ e' ∈ multiSliceC20RouteTable,
        checkPartSliceRouteReal e' = true ∧ extractDomainPoint D ∈ e'.box := fun e he hm =>
    ⟨e, he, List.all_eq_true.mp multiSliceC20RouteTable_ok e he, hm⟩
  rcases hKey with ⟨hB16, hd4, he1⟩ | ⟨hB16, hd5, he1⟩ | ⟨hB17, hd3, he1, _⟩ |
      ⟨hB17, hd4, he1⟩ | ⟨hB17, hd4, he1⟩
  · -- (16, 4, 0, 0, 0, c2 = 0)
    have hK10 : shellCount D = 10 := by omega
    have hf2 : dddFaceCount D ≤ 2 := by simpa [fMaxPlanarNonOuterplanar, hd4] using hfMax
    have hgC3 : maxCoreFanDegree D ≤ 3 := by have := hg.2.1; simpa [hB16, gReqByB] using this
    have hgT3 : maxTipFanDegree D ≤ 3 := by have := hg.2.2; simpa [hB16, gReqByB] using this
    by_cases hc0 : singlePocketCount D = 0
    · exact hPick ⟨9, 0, 5, mkK4RouteBoxG 30 16 10 4 0 0 0 0 0 0 0 0 2 0 3 0 3⟩
        (by simp [multiSliceC20RouteTable])
        (mem_mkK4RouteBoxG_of_extract D hm30 hB16 hK10 hd4 he1 he2 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) hf2 (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
    · by_cases hc1 : singlePocketCount D = 1
      · rcases (show dddFaceCount D = 0 ∨ dddFaceCount D = 1 ∨ dddFaceCount D = 2 by omega) with hf | hf | hf
        · exact hPick ⟨15, 0, 0, mkK4RouteBoxG 30 16 10 4 0 0 0 1 1 0 0 0 0 0 3 0 3⟩
            (by simp [multiSliceC20RouteTable])
            (mem_mkK4RouteBoxG_of_extract D hm30 hB16 hK10 hd4 he1 he2 ha0 (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
        · exact hPick ⟨13, 12, 0, mkK4RouteBoxG 30 16 10 4 0 0 0 1 1 0 0 1 1 0 3 0 3⟩
            (by simp [multiSliceC20RouteTable])
            (mem_mkK4RouteBoxG_of_extract D hm30 hB16 hK10 hd4 he1 he2 ha0 (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
        · exact hPick ⟨17, 8, 0, mkK4RouteBoxG 30 16 10 4 0 0 0 1 1 0 0 2 2 0 3 0 3⟩
            (by simp [multiSliceC20RouteTable])
            (mem_mkK4RouteBoxG_of_extract D hm30 hB16 hK10 hd4 he1 he2 ha0 (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
      · have hc2ge : 2 ≤ singlePocketCount D := by omega
        rcases (show dddFaceCount D = 0 ∨ dddFaceCount D = 1 ∨ dddFaceCount D = 2 by omega) with hf | hf | hf
        · exact hPick ⟨7, 0, 0, mkK4RouteBoxG 30 16 10 4 0 0 0 2 10 0 0 0 0 0 3 0 3⟩
            (by simp [multiSliceC20RouteTable])
            (mem_mkK4RouteBoxG_of_extract D hm30 hB16 hK10 hd4 he1 he2 ha0 hc2ge (by omega) (by omega) (by omega)
              (by omega) (by omega) (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
        · exact hPick ⟨5, 10, 0, mkK4RouteBoxG 30 16 10 4 0 0 0 2 10 0 0 1 1 0 3 0 3⟩
            (by simp [multiSliceC20RouteTable])
            (mem_mkK4RouteBoxG_of_extract D hm30 hB16 hK10 hd4 he1 he2 ha0 hc2ge (by omega) (by omega) (by omega)
              (by omega) (by omega) (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
        · exact hPick ⟨17, 7, 0, mkK4RouteBoxG 30 16 10 4 0 0 0 2 10 0 0 2 2 0 3 0 3⟩
            (by simp [multiSliceC20RouteTable])
            (mem_mkK4RouteBoxG_of_extract D hm30 hB16 hK10 hd4 he1 he2 ha0 hc2ge (by omega) (by omega) (by omega)
              (by omega) (by omega) (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
  · -- (16, 5, 0, 0, 0, c2 = 0)
    have hK9 : shellCount D = 9 := by omega
    have hf4 : dddFaceCount D ≤ 4 := by simpa [fMaxPlanarNonOuterplanar, hd5] using hfMax
    have hgC3 : maxCoreFanDegree D ≤ 3 := by have := hg.2.1; simpa [hB16, gReqByB] using this
    have hgT3 : maxTipFanDegree D ≤ 3 := by have := hg.2.2; simpa [hB16, gReqByB] using this
    have hc1_ge1 : 1 ≤ singlePocketCount D := by
      by_contra hlt; push Not at hlt
      have h0 : singlePocketCount D = 0 := by omega
      rw [hB16, hd5, he1, h0] at hNotFam
      have : inMultiDeepFamilyTable 16 5 0 0 0 0 0 = true := by decide
      rw [this] at hNotFam; cases hNotFam
    exact hPick ⟨4, 1, 0, mkK4RouteBoxG 30 16 9 5 0 0 0 1 9 0 0 0 4 0 3 0 3⟩
      (by simp [multiSliceC20RouteTable])
      (mem_mkK4RouteBoxG_of_extract D hm30 hB16 hK9 hd5 he1 he2 ha0 hc1_ge1 (by omega) (by omega) (by omega)
        (Nat.zero_le _) hf4 (Nat.zero_le _) hgC3 (Nat.zero_le _) hgT3)
  · -- (17, 3, 0, 0, 0, c2 = 0, c1 ≥ 1) -> `inMultiDeepFamilyTable = false` forces `c1 ≥ 6 ≥ 2`.
    have hK10 : shellCount D = 10 := by omega
    have hf1 : dddFaceCount D ≤ 1 := dddFaceCount_le_one_of_deepCount_eq_three D hd3
    have hgC4 : maxCoreFanDegree D ≤ 4 := by have := hg.2.1; simpa [hB17, gReqByB] using this
    have hgT4 : maxTipFanDegree D ≤ 4 := by have := hg.2.2; simpa [hB17, gReqByB] using this
    have hc1_ge2 : 2 ≤ singlePocketCount D := by
      by_contra hlt; push Not at hlt
      rw [hB17, hd3, he1] at hNotFam
      have hT_ok : ∀ c1 ∈ ([0, 1] : List Nat), inMultiDeepFamilyTable 17 3 0 0 0 0 c1 = true := by decide
      have := hT_ok (singlePocketCount D) (by interval_cases (singlePocketCount D); simp)
      rw [this] at hNotFam; cases hNotFam
    by_cases hgC_eq4 : maxCoreFanDegree D = 4
    · exact hPick ⟨13, 19, 0, mkK4RouteBoxG 30 17 10 3 0 0 0 1 10 0 0 0 1 4 4 0 4⟩
        (by simp [multiSliceC20RouteTable])
        (mem_mkK4RouteBoxG_of_extract D hm30 hB17 hK10 hd3 he1 he2 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) hf1 (by omega) (by omega) (Nat.zero_le _) hgT4)
    · by_cases hgT_eq4 : maxTipFanDegree D = 4
      · exact hPick ⟨13, 19, 0, mkK4RouteBoxG 30 17 10 3 0 0 0 1 10 0 0 0 1 0 4 4 4⟩
          (by simp [multiSliceC20RouteTable])
          (mem_mkK4RouteBoxG_of_extract D hm30 hB17 hK10 hd3 he1 he2 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) hf1 (Nat.zero_le _) hgC4 (by omega) (by omega))
      · rcases (show dddFaceCount D = 0 ∨ dddFaceCount D = 1 by omega) with hf | hf
        · by_cases hgC_eq3 : maxCoreFanDegree D = 3
          · exact hPick ⟨6, 17, 0, mkK4RouteBoxG 30 17 10 3 0 0 0 2 10 0 0 0 0 3 3 0 3⟩
              (by simp [multiSliceC20RouteTable])
              (mem_mkK4RouteBoxG_of_extract D hm30 hB17 hK10 hd3 he1 he2 ha0 hc1_ge2 (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega) (Nat.zero_le _) (by omega))
          · by_cases hgT_eq3 : maxTipFanDegree D = 3
            · exact hPick ⟨6, 17, 0, mkK4RouteBoxG 30 17 10 3 0 0 0 2 10 0 0 0 0 0 3 3 3⟩
                (by simp [multiSliceC20RouteTable])
                (mem_mkK4RouteBoxG_of_extract D hm30 hB17 hK10 hd3 he1 he2 ha0 hc1_ge2 (by omega) (by omega) (by omega)
                  (by omega) (by omega) (Nat.zero_le _) (by omega) (by omega) (by omega))
            · exact hPick ⟨14, 13, 0, mkK4RouteBoxG 30 17 10 3 0 0 0 2 10 0 0 0 0 0 2 0 2⟩
                (by simp [multiSliceC20RouteTable])
                (mem_mkK4RouteBoxG_of_extract D hm30 hB17 hK10 hd3 he1 he2 ha0 hc1_ge2 (by omega) (by omega) (by omega)
                  (by omega) (by omega) (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega))
        · by_cases hgC_eq3 : maxCoreFanDegree D = 3
          · exact hPick ⟨5, 13, 0, mkK4RouteBoxG 30 17 10 3 0 0 0 2 10 0 0 1 1 3 3 0 3⟩
              (by simp [multiSliceC20RouteTable])
              (mem_mkK4RouteBoxG_of_extract D hm30 hB17 hK10 hd3 he1 he2 ha0 hc1_ge2 (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega) (Nat.zero_le _) (by omega))
          · by_cases hgT_eq3 : maxTipFanDegree D = 3
            · exact hPick ⟨5, 13, 0, mkK4RouteBoxG 30 17 10 3 0 0 0 2 10 0 0 1 1 0 3 3 3⟩
                (by simp [multiSliceC20RouteTable])
                (mem_mkK4RouteBoxG_of_extract D hm30 hB17 hK10 hd3 he1 he2 ha0 hc1_ge2 (by omega) (by omega) (by omega)
                  (by omega) (by omega) (Nat.zero_le _) (by omega) (by omega) (by omega))
            · exact hPick ⟨14, 2, 0, mkK4RouteBoxG 30 17 10 3 0 0 0 2 10 0 0 1 1 0 2 0 2⟩
                (by simp [multiSliceC20RouteTable])
                (mem_mkK4RouteBoxG_of_extract D hm30 hB17 hK10 hd3 he1 he2 ha0 hc1_ge2 (by omega) (by omega) (by omega)
                  (by omega) (by omega) (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega))
  · -- (17, 4, 0, 0, 0, c2 = 0): `inMultiDeepFamilyTable = false` forces `c1 ≥ 2`.
    have hK9 : shellCount D = 9 := by omega
    have hf2 : dddFaceCount D ≤ 2 := by simpa [fMaxPlanarNonOuterplanar, hd4] using hfMax
    have hgC4 : maxCoreFanDegree D ≤ 4 := by have := hg.2.1; simpa [hB17, gReqByB] using this
    have hgT4 : maxTipFanDegree D ≤ 4 := by have := hg.2.2; simpa [hB17, gReqByB] using this
    have hc1_ge2 : 2 ≤ singlePocketCount D := by
      by_contra hlt; push Not at hlt
      rw [hB17, hd4, he1] at hNotFam
      have hT_ok : ∀ c1 ∈ ([0, 1] : List Nat), inMultiDeepFamilyTable 17 4 0 0 0 0 c1 = true := by decide
      have := hT_ok (singlePocketCount D) (by interval_cases (singlePocketCount D) <;> simp)
      rw [this] at hNotFam; cases hNotFam
    by_cases hgC_eq4 : maxCoreFanDegree D = 4
    · exact hPick ⟨16, 8, 0, mkK4RouteBoxG 30 17 9 4 0 0 0 1 9 0 0 0 2 4 4 0 4⟩
        (by simp [multiSliceC20RouteTable])
        (mem_mkK4RouteBoxG_of_extract D hm30 hB17 hK9 hd4 he1 he2 ha0 (by omega) (by omega) (by omega) (by omega)
          (Nat.zero_le _) hf2 (by omega) (by omega) (Nat.zero_le _) hgT4)
    · by_cases hgT_eq4 : maxTipFanDegree D = 4
      · exact hPick ⟨16, 8, 0, mkK4RouteBoxG 30 17 9 4 0 0 0 1 9 0 0 0 2 0 4 4 4⟩
          (by simp [multiSliceC20RouteTable])
          (mem_mkK4RouteBoxG_of_extract D hm30 hB17 hK9 hd4 he1 he2 ha0 (by omega) (by omega) (by omega) (by omega)
            (Nat.zero_le _) hf2 (Nat.zero_le _) hgC4 (by omega) (by omega))
      · by_cases hf_eq2 : dddFaceCount D = 2
        · exact hPick ⟨4, 3, 0, mkK4RouteBoxG 30 17 9 4 0 0 0 2 9 0 0 2 2 0 4 0 3⟩
            (by simp [multiSliceC20RouteTable])
            (mem_mkK4RouteBoxG_of_extract D hm30 hB17 hK9 hd4 he1 he2 ha0 hc1_ge2 (by omega) (by omega) (by omega)
              (by omega) (by omega) (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))
        · have hc1_le5 : singlePocketCount D ≤ 5 := by
            have hdisj : Disjoint (pureShellSites D) (deepShellSites D) :=
              Finset.disjoint_left.mpr fun s hp hd => by
                obtain ⟨_, z, hz, hadj⟩ := Finset.mem_filter.mp hd
                exact (Finset.mem_filter.mp hp).2 z hz hadj
            have hsub : singlePocketSites D ∪ deepShellSites D ⊆ ShellSites D :=
              Finset.union_subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
                (Finset.filter_subset _ _)
            have hdisj1 : Disjoint (singlePocketSites D) (deepShellSites D) :=
              hdisj.mono_left (Finset.filter_subset _ _)
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_union_of_disjoint hdisj1,
              DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_card] at hcard
            change singlePocketCount D + (deepShellSites D).card ≤ shellCount D at hcard
            omega
          exact (hNotGap17_4 ⟨hB17, hd4, he1, hc1_ge2, hc1_le5, by omega, by omega, by omega⟩).elim
  · -- (17, 4, 1, 0, 0, c2 = 0)
    have hK9 : shellCount D = 9 := by omega
    have hf2 : dddFaceCount D ≤ 2 := by simpa [fMaxPlanarNonOuterplanar, hd4] using hfMax
    have hgC4 : maxCoreFanDegree D ≤ 4 := by have := hg.2.1; simpa [hB17, gReqByB] using this
    have hgT4 : maxTipFanDegree D ≤ 4 := by have := hg.2.2; simpa [hB17, gReqByB] using this
    have hc1_ge1 : 1 ≤ singlePocketCount D := by
      by_contra hlt; push Not at hlt
      have h0 : singlePocketCount D = 0 := by omega
      rw [hB17, hd4, he1, h0] at hNotFam
      have : inMultiDeepFamilyTable 17 4 1 0 0 0 0 = true := by decide
      rw [this] at hNotFam; cases hNotFam
    by_cases hgT_eq4 : maxTipFanDegree D = 4
    · exact hPick ⟨16, 9, 2, mkK4RouteBoxG 30 17 9 4 1 0 0 1 9 0 0 0 2 0 4 4 4⟩
        (by simp [multiSliceC20RouteTable])
        (mem_mkK4RouteBoxG_of_extract D hm30 hB17 hK9 hd4 he1 he2 ha0 hc1_ge1 (by omega) (by omega) (by omega)
          (Nat.zero_le _) hf2 (Nat.zero_le _) hgC4 (by omega) (by omega))
    · exact hPick ⟨4, 1, 1, mkK4RouteBoxG 30 17 9 4 1 0 0 1 9 0 0 0 2 0 4 0 3⟩
        (by simp [multiSliceC20RouteTable])
        (mem_mkK4RouteBoxG_of_extract D hm30 hB17 hK9 hd4 he1 he2 ha0 hc1_ge1 (by omega) (by omega) (by omega)
          (Nat.zero_le _) hf2 (Nat.zero_le _) hgC4 (Nat.zero_le _) (by omega))

/-! ## Section 5: `d1NoncleanB1719All54` `hInAll54` Exact Characterization -/

def checkD1NoncleanTupleInAll54 (B e1 e2 a kStar h c1 c2 : Nat) : Bool :=
  (⟨B, e1, e2, a, kStar, h, c1, c2⟩ : D1NoncleanRowKey) ∈ d1NoncleanAll54

/-- Finite kernel verification of the exact `(B, e1, e2, a, kStar, h, c1, c2)` domain
covered by `ActivePartitionTable.d1NoncleanAll54`. -/
theorem d1NoncleanAll54_domain_ok :
    (List.range 6).all (fun dk => let k := dk + 6
      checkD1NoncleanTupleInAll54 17 0 0 1 k (11 - k) (11 - k) 0) &&
    (List.range 6).all (fun dk => let k := dk + 6
      checkD1NoncleanTupleInAll54 17 1 0 1 k (11 - k) (11 - k) 0 &&
      checkD1NoncleanTupleInAll54 17 2 0 1 k (11 - k) (11 - k) 0) &&
    ([6, 7, 8].all fun k =>
      checkD1NoncleanTupleInAll54 17 1 0 0 k (12 - k) (12 - k) 0 &&
      checkD1NoncleanTupleInAll54 17 1 0 0 k (12 - k) (10 - k) 1) &&
    ([6, 7].all fun k =>
      checkD1NoncleanTupleInAll54 17 2 0 0 k (12 - k) (12 - k) 0 &&
      checkD1NoncleanTupleInAll54 17 2 0 0 k (12 - k) (10 - k) 1) &&
    (List.range 6).all (fun dk => let k := dk + 5
      checkD1NoncleanTupleInAll54 18 0 0 1 k (10 - k) (10 - k) 0) &&
    ([5, 6, 7, 8].all fun k =>
      (if 6 ≤ k then
         checkD1NoncleanTupleInAll54 18 1 0 0 k (11 - k) (11 - k) 0 &&
         checkD1NoncleanTupleInAll54 18 2 0 0 k (11 - k) (11 - k) 0
       else true) &&
      (if k ≤ 7 then
         checkD1NoncleanTupleInAll54 18 1 0 0 k (11 - k) (9 - k) 1 &&
         checkD1NoncleanTupleInAll54 18 2 0 0 k (11 - k) (9 - k) 1
       else
         checkD1NoncleanTupleInAll54 18 1 0 0 k (11 - k) (9 - k) 1 &&
         checkD1NoncleanTupleInAll54 18 2 0 0 8 (11 - k) (9 - k) 1)) &&
    ([5, 6, 7].all fun k =>
      checkD1NoncleanTupleInAll54 19 1 0 0 k (10 - k) (10 - k) 0 &&
      checkD1NoncleanTupleInAll54 19 2 0 0 k (10 - k) (10 - k) 0) = true := by
  decide +kernel

set_option maxHeartbeats 800000 in
/-- **Exact `hInAll54` Membership Theorem for `FlowDuality.RouteTable.hD1NoncleanRoute_of_sublemmas`**:
covers every `RegimeD1Nonclean` cover satisfying the exact `d1NoncleanAll54`
parameter bounds (isolating ONLY `B = 18, e2 = 1, a = 0`, `B = 18, e1 = 3, e2 = 0, a = 0`,
`B = 17, a = 0, e1 ∈ {1, 2}, k* = 5`, `B = 17, a = 1, k* = 5`, `B = 19, k* ≥ 8`,
`(18, 1..2, 0, 0, k* = 5, c2 = 0)` where `c1 = 6 > 5`, the `ActivePartitionTable:439,455`
typo `⟨18,2,0,0,8,2,1,1⟩` with `h = 2 ≠ 11 - 8 = 3`, and `d1NoncleanOpenChain17`). -/
theorem d1Nonclean_mem_all54_of_bounds (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hNc : RegimeD1Nonclean D)
    {v₀ : Fin D.m} (hv₀ : v₀ ∈ DeepSites D)
    (he2 : quadCapCount D = 0)
    (he1Le : singleEarCount D ≤ 2)
    (hc2Le1 : doublePocketCount D ≤ 1)
    (haLe1 : attachedLeafCount D ≤ 1)
    (hNoAC2 : 1 ≤ attachedLeafCount D → 1 ≤ doublePocketCount D → False)
    (hLeafPure : attachedLeafSites D ⊆ pureShellSites D)
    (hCons : singlePocketCount D + 2 * doublePocketCount D =
      (pureShellSites D).card - attachedLeafCount D)
    (hB17kStar : D.B = 17 → 6 ≤ siteDegree D v₀ ∧
      (attachedLeafCount D = 0 → siteDegree D v₀ ≤ 9 - singleEarCount D))
    (hB18kStar : D.B = 18 → attachedLeafCount D = 0 →
      siteDegree D v₀ ≤ 8 ∧ (doublePocketCount D = 0 → 6 ≤ siteDegree D v₀))
    (hB18NoAE1 : D.B = 18 → 1 ≤ singleEarCount D → attachedLeafCount D = 0)
    (hB19Bounds : D.B = 19 → attachedLeafCount D = 0 ∧ doublePocketCount D = 0 ∧
      siteDegree D v₀ ≤ 7)
    (hNotTypo18 : ¬ (D.B = 18 ∧ singleEarCount D = 2 ∧ attachedLeafCount D = 0 ∧
      siteDegree D v₀ = 8 ∧ doublePocketCount D = 1)) :
    (⟨D.B, singleEarCount D, quadCapCount D, attachedLeafCount D,
      siteDegree D v₀, shellCount D - siteDegree D v₀ - attachedLeafCount D,
      singlePocketCount D, doublePocketCount D⟩ : D1NoncleanRowKey) ∈ d1NoncleanAll54 := by
  have hm30 : D.m = 30 := hNc.1
  have hd1 : deepCount D = 1 := hNc.2.1
  have hsum : D.m = D.B + shellCount D + deepCount D := (residual_graph_conservation D hT).1
  have hge5 := one_deep_site_degree_ge_five D hT hd1 hv₀
  have hdeep_eq : DeepSites D = {v₀} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hd1
    have hvw : v₀ = w := Finset.mem_singleton.mp (by rw [← hw]; exact hv₀)
    unfold DeepSites; rw [hw, hvw]
  have hds_card : (deepShellSites D).card = siteDegree D v₀ := by
    have hEq : deepShellSites D =
        DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center v₀ := by
      ext s
      simp only [deepShellSites, Finset.mem_filter, hdeep_eq, Finset.mem_singleton, exists_eq_left,
        DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors]
      constructor
      · exact fun h => h.2.symm
      · intro hadj
        have hsInt := DiskCovering.N30.Lower.Geometry.GraphTopology.deep_neighbor_mem_interior D hv₀ hadj
        have hsSh : s ∈ ShellSites D := by
          rcases DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.site_trichotomy D s with hb | hsh | hd
          · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D s).mp hsInt hb).elim
          · exact hsh
          · rw [hdeep_eq] at hd; exact (hadj.1 (Finset.mem_singleton.mp hd).symm).elim
        exact ⟨hsSh, hadj.symm⟩
    rw [hEq]; rfl
  have hpure_eq : (pureShellSites D).card = shellCount D - siteDegree D v₀ := by
    have hdisj : Disjoint (pureShellSites D) (deepShellSites D) :=
      Finset.disjoint_left.mpr fun s hp hd => by
        obtain ⟨_, z, hz, hadj⟩ := Finset.mem_filter.mp hd
        exact (Finset.mem_filter.mp hp).2 z hz hadj
    have hunion : pureShellSites D ∪ deepShellSites D = ShellSites D := by
      ext s; simp only [Finset.mem_union, pureShellSites, deepShellSites, Finset.mem_filter]
      constructor
      · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
      · intro hs
        by_cases h : ∃ z ∈ DeepSites D, VoronoiAdjacent D.center s z
        · exact Or.inr ⟨hs, h⟩
        · push Not at h; exact Or.inl ⟨hs, h⟩
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_card, hds_card] at this
    omega
  have hCheck := d1NoncleanAll54_domain_ok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, decide_eq_true_eq] at hCheck
  rcases hCheck with ⟨⟨⟨⟨⟨⟨h17a1e0, h17a1e12⟩, h17a0e1⟩, h17a0e2⟩, h18a1⟩, h18a0⟩, h19a0⟩
  have hBmem := hT.2.2.2.2 hm30
  simp only [Finset.mem_insert, Finset.mem_singleton] at hBmem
  have hnotClean : singleEarCount D ≠ 0 ∨ attachedLeafCount D ≠ 0 := by
    rcases hNc.2.2.1 with h1 | h2 | h3
    · exact Or.inl (by omega)
    · omega
    · exact Or.inr (by omega)
  have hK17 : D.B = 17 → shellCount D = 12 := fun h => by omega
  have hK18 : D.B = 18 → shellCount D = 11 := fun h => by omega
  have hK19 : D.B = 19 → shellCount D = 10 := fun h => by omega
  have hmem_of_check : ∀ {B e1 e2 a k h c1 c2 : Nat},
      checkD1NoncleanTupleInAll54 B e1 e2 a k h c1 c2 = true →
      (⟨B, e1, e2, a, k, h, c1, c2⟩ : D1NoncleanRowKey) ∈ d1NoncleanAll54 := fun h => by
    simpa [checkD1NoncleanTupleInAll54] using h
  -- Note: `B = 15, 16` are excluded by `ob2_one_deep_b15_b16_excluded_of_cover`.
  rcases hBmem with hB15 | hB16 | hB17 | hB18 | hB19
  · exact (DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.ob2_one_deep_b15_b16_excluded_of_cover D hT hm30 hd1 (Or.inl hB15)).elim
  · exact (DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.ob2_one_deep_b15_b16_excluded_of_cover D hT hm30 hd1 (Or.inr hB16)).elim
  · have hK := hK17 hB17
    obtain ⟨hk6, hkUb⟩ := hB17kStar hB17
    rw [hB17, he2]
    rcases (show attachedLeafCount D = 0 ∨ attachedLeafCount D = 1 by omega) with ha0 | ha1
    · have he1_pos : singleEarCount D = 1 ∨ singleEarCount D = 2 := by
        rcases hnotClean with h | h <;> omega
      have hku := hkUb ha0
      have hc2c : doublePocketCount D = 0 ∨ doublePocketCount D = 1 := by omega
      rw [ha0, hK]
      rcases he1_pos with he1 | he1 <;> rw [he1]
      · have hkc : siteDegree D v₀ = 6 ∨ siteDegree D v₀ = 7 ∨ siteDegree D v₀ = 8 := by omega
        have hkrow := h17a0e1 (siteDegree D v₀) hkc
        rcases hc2c with hc2 | hc2 <;> rw [hc2]
        · have hsng : singlePocketCount D = 12 - siteDegree D v₀ := by omega
          rw [hsng, show 12 - siteDegree D v₀ - 0 = 12 - siteDegree D v₀ by omega]
          exact hmem_of_check hkrow.1
        · have hsng : singlePocketCount D = 10 - siteDegree D v₀ := by omega
          rw [hsng, show 12 - siteDegree D v₀ - 0 = 12 - siteDegree D v₀ by omega]
          exact hmem_of_check hkrow.2
      · have hkc : siteDegree D v₀ = 6 ∨ siteDegree D v₀ = 7 := by omega
        have hkrow := h17a0e2 (siteDegree D v₀) hkc
        rcases hc2c with hc2 | hc2 <;> rw [hc2]
        · have hsng : singlePocketCount D = 12 - siteDegree D v₀ := by omega
          rw [hsng, show 12 - siteDegree D v₀ - 0 = 12 - siteDegree D v₀ by omega]
          exact hmem_of_check hkrow.1
        · have hsng : singlePocketCount D = 10 - siteDegree D v₀ := by omega
          rw [hsng, show 12 - siteDegree D v₀ - 0 = 12 - siteDegree D v₀ by omega]
          exact hmem_of_check hkrow.2
    · have hc20 : doublePocketCount D = 0 := by by_contra h; exact hNoAC2 (by omega) (by omega)
      have hkc : siteDegree D v₀ ≤ 11 := by
        have hlp : attachedLeafCount D ≤ (pureShellSites D).card := Finset.card_le_card hLeafPure
        rw [ha1, hpure_eq, hK] at hlp
        omega
      have he1c : singleEarCount D = 0 ∨ singleEarCount D = 1 ∨ singleEarCount D = 2 := by omega
      have hsng : singlePocketCount D = 11 - siteDegree D v₀ := by
        have hc := hCons; rw [hpure_eq, hK, ha1, hc20] at hc
        simpa only [mul_zero, add_zero, show 12 - siteDegree D v₀ - 1 = 11 - siteDegree D v₀ by omega] using hc
      have hsub : 12 - siteDegree D v₀ - 1 = 11 - siteDegree D v₀ := by omega
      have hlt : siteDegree D v₀ - 6 < 6 := by omega
      rw [ha1, hc20, hK, hsng, hsub]
      rcases he1c with he1 | he1 | he1 <;> rw [he1]
      · have hrow := h17a1e0 (siteDegree D v₀ - 6) hlt
        rw [show siteDegree D v₀ - 6 + 6 = siteDegree D v₀ by omega] at hrow
        exact hmem_of_check hrow
      · have hrow := (h17a1e12 (siteDegree D v₀ - 6) hlt).1
        rw [show siteDegree D v₀ - 6 + 6 = siteDegree D v₀ by omega] at hrow
        exact hmem_of_check hrow
      · have hrow := (h17a1e12 (siteDegree D v₀ - 6) hlt).2
        rw [show siteDegree D v₀ - 6 + 6 = siteDegree D v₀ by omega] at hrow
        exact hmem_of_check hrow
  · have hK := hK18 hB18
    rw [hB18, he2]
    rcases (show attachedLeafCount D = 0 ∨ attachedLeafCount D = 1 by omega) with ha0 | ha1
    · have he1_pos : singleEarCount D = 1 ∨ singleEarCount D = 2 := by
        rcases hnotClean with h | h <;> omega
      obtain ⟨hku, hk6_of_c20⟩ := hB18kStar hB18 ha0
      have hc2c : doublePocketCount D = 0 ∨ doublePocketCount D = 1 := by omega
      have hkc : siteDegree D v₀ = 5 ∨ siteDegree D v₀ = 6 ∨
          siteDegree D v₀ = 7 ∨ siteDegree D v₀ = 8 := by omega
      rw [ha0, hK, show 11 - siteDegree D v₀ - 0 = 11 - siteDegree D v₀ by omega]
      rcases hc2c with hc2 | hc2
      · have hk6 : 6 ≤ siteDegree D v₀ := hk6_of_c20 hc2
        have hsng : singlePocketCount D = 11 - siteDegree D v₀ := by omega
        have hkrow := (h18a0 (siteDegree D v₀) hkc).1
        simp only [hk6, ↓reduceIte, Bool.and_eq_true] at hkrow
        rw [hc2, hsng]
        rcases he1_pos with he1 | he1 <;> rw [he1]
        · exact hmem_of_check hkrow.1
        · exact hmem_of_check hkrow.2
      · have hsng : singlePocketCount D = 9 - siteDegree D v₀ := by omega
        rw [hc2, hsng]
        rcases hkc with hk | hk | hk | hk <;> rw [hk]
        · have h2 := (h18a0 5 (Or.inl rfl)).2
          simp only [show (5 : Nat) ≤ 7 by decide, ↓reduceIte, Bool.and_eq_true] at h2
          rcases he1_pos with he1 | he1 <;> rw [he1]
          · exact hmem_of_check h2.1
          · exact hmem_of_check h2.2
        · have h2 := (h18a0 6 (Or.inr (Or.inl rfl))).2
          simp only [show (6 : Nat) ≤ 7 by decide, ↓reduceIte, Bool.and_eq_true] at h2
          rcases he1_pos with he1 | he1 <;> rw [he1]
          · exact hmem_of_check h2.1
          · exact hmem_of_check h2.2
        · have h2 := (h18a0 7 (Or.inr (Or.inr (Or.inl rfl)))).2
          simp only [show (7 : Nat) ≤ 7 by decide, ↓reduceIte, Bool.and_eq_true] at h2
          rcases he1_pos with he1 | he1 <;> rw [he1]
          · exact hmem_of_check h2.1
          · exact hmem_of_check h2.2
        · have h2 := (h18a0 8 (Or.inr (Or.inr (Or.inr rfl)))).2
          simp only [show ¬ ((8 : Nat) ≤ 7) by decide, ↓reduceIte, Bool.and_eq_true] at h2
          rcases he1_pos with he1 | he1 <;> rw [he1]
          · exact hmem_of_check h2.1
          · exact (hNotTypo18 ⟨hB18, he1, ha0, hk, hc2⟩).elim
    · have hc20 : doublePocketCount D = 0 := by by_contra h; exact hNoAC2 (by omega) (by omega)
      have he10 : singleEarCount D = 0 := by
        by_contra h; have := hB18NoAE1 hB18 (by omega); omega
      have hkc : siteDegree D v₀ ≤ 10 := by
        have hlp : attachedLeafCount D ≤ (pureShellSites D).card := Finset.card_le_card hLeafPure
        rw [ha1, hpure_eq, hK] at hlp
        omega
      have hsng : singlePocketCount D = 10 - siteDegree D v₀ := by
        have hc := hCons; rw [hpure_eq, hK, ha1, hc20] at hc
        simpa only [mul_zero, add_zero, show 11 - siteDegree D v₀ - 1 = 10 - siteDegree D v₀ by omega] using hc
      have hsub : 11 - siteDegree D v₀ - 1 = 10 - siteDegree D v₀ := by omega
      have hlt : siteDegree D v₀ - 5 < 6 := by omega
      rw [ha1, he10, hc20, hK, hsng, hsub]
      have hrow := h18a1 (siteDegree D v₀ - 5) hlt
      rw [show siteDegree D v₀ - 5 + 5 = siteDegree D v₀ by omega] at hrow
      exact hmem_of_check hrow
  · have hK := hK19 hB19
    obtain ⟨ha0, hc20, hk7⟩ := hB19Bounds hB19
    have he1_pos : singleEarCount D = 1 ∨ singleEarCount D = 2 := by
      rcases hnotClean with h | h <;> omega
    have hkc : siteDegree D v₀ = 5 ∨ siteDegree D v₀ = 6 ∨ siteDegree D v₀ = 7 := by omega
    have hkrow := h19a0 (siteDegree D v₀) hkc
    have hsng : singlePocketCount D = 10 - siteDegree D v₀ := by omega
    rw [hB19, he2, ha0, hc20, hK, hsng, show 10 - siteDegree D v₀ - 0 = 10 - siteDegree D v₀ by omega]
    rcases he1_pos with he1 | he1 <;> rw [he1]
    · exact hmem_of_check hkrow.1
    · exact hmem_of_check hkrow.2

end DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas
