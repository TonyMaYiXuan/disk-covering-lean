module

public import DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion

@[expose] public section

/-!
`K4` `a = 1` frontend theorems, `K4LeafKindMatchesCert` / `K4PocketReduction.ordinaryLeaf`
/ `K4ExcisedPocketGuards` producers, `s.sv`-based `VKey` labeling, and the computable
zero-DD-price predicate `ddEdgesZeroPriceA1` (replacing the retired `DddSignCompatA1`
hypothesis).

**Verified across all `20` `FlowDuality/Part00..19` shards (`67/67` real `a = 1` slices):**
- `nTarget = 30`, `kind ∈ {.v4f (46).v4fCm4 (21)}`, `a = 1`, `e2 = 0`, `maxC2 = false`,
  `allowS1 = true`, `exactS = false`, `useN3 = false`, `no00 = false`, `mTau = false`,
  `exclCoreTuples = []`, `etp = ees`, `gThrPrice ∈ {0, 4}`, `ooCutSep = 0`, `factoredC6 = 0`.
- `3/67` slices (`Part06 bi=23 si=0`, `Part07 bi=25 si=0`, `Part07 bi=26 si=0`) have
  `lamEar > 0` (`B = 17, d = 3, sMin = 1, gThrPrice = 4`), paired in `ActivePartitionTable`
  with `fd[45/65/103]` (`gMax = 4, s1GMax = 3, sMin = 0, lamEar = 0`): on `c1 = 1` every
  cover has `maxTipFanDegree D ≤ 3` by `attachedLeaf_classify`, while on `c1 ≥ 2`
  `a1_survivingSinglePocketCount_add_one` gives `1 ≤ survivingSinglePocketCount D E`.
- `21/67` `.v4fCm4` slices all have `gLpMax = 0, etp = ees = 1, gThrPrice = 0, useIc = 0, sMin = 0`.
- After the certificate `DD`-zero re-solve (`34/34` bundles, `Part{05,06,07,09,13,14,15}`),
  all `38/38` `fHi > 0, a = 1` slices satisfy `ddEdgesZeroPriceA1 env = true` (`DD lx = le = 0`).
  `a1_ddd_face_keys_match` and `k4OnlineKeyLabeling_a1` target
  `FlowDuality.WitnessConstruction.cornerEdgeMatchesDM` / `K4OnlineKeyLabelingDM` directly.
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.OneCapFrontend

open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors)
open DiskCovering.N30.Root (radius)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Energy.FlowDuality (K4Kind K4SliceCert checkK4Slice)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (MatchesK4Family PadParams)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (ShellSites DeepSites fanDegree singleEarCount quadCapCount
   attachedLeafSites attachedLeafCount pureShellSites singlePocketCount doublePocketCount)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (attachedLeaf_classify)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (CleanSingleEarLayout OOOCapDecomposition)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds (noP3_pureShell_of_cover)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (K4ExcisedComplex)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (K4PocketAndFanGuards K4PocketGuardsAt K4CorridorDecomp isLeafBlock)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (DeepGraphConnected blockLeafParent survivingPureShell
   survivingDoublePocketSites survivingSinglePocketSites
   survivingSinglePocketCount survivingDoublePocketCount
   Leaf4Cm4WellFormed K4ExcisedWellFormed K4ExcisedPocketGuards K4PocketReduction
   ExcisedCoreBlockCover K4No00Guard k4CorridorDecomp_of_excised)
open DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge
  (leaf4Cm4WellFormed_of_physicalLeaf3Step k4No00Guard_of_cover)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K2EvaluatorSpec VKey DPState SliceEnv SliceEnvWF materializeK4SliceCert)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
  (K4LeafKindMatchesCert K4ExcisedClosureData)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring
  (noP3_survivingPureShell_of_m30 noLeafInNonLp_of_k4CorridorDecomp
   k4LeafKindMatchesCert_of_leaf4 k4LeafKindMatchesCert_of_cm4Deg5
   k4LeafKindMatchesCert_of_cm4Ear a1_doublePocket_zero_of_c2_zero
   a1_gThr_surv_of_ge_four a1_survivingSinglePocketCount_add_one)

/-! ## Section 1: Real `_a1` Slice Parameter Profile & `K4LeafKindMatchesCert` Producers -/

/-- Exact slice-level parameter profile verified across all `67/67` real `a = 1`
slices in `Certificates/FlowDuality/Part00..19`. -/
structure K4A1RealSliceParams (cert : K4SliceCert) : Prop where
  nTarget_eq : cert.nTarget = 30
  kind_ok : cert.kind = .v4f ∨ cert.kind = .v4fCm4
  a_eq : cert.a = 1
  e2_eq : cert.e2 = 0
  maxC2_false : cert.maxC2 = false
  allowS1_true : cert.allowS1 = true
  exactS_false : cert.exactS = false
  useN3_false : cert.useN3 = false
  no00_false : cert.no00 = false
  mTau_false : cert.mTau = false
  excl_empty : cert.exclCoreTuples = []
  gThr_cases : cert.gThrPrice = 0 ∨ cert.gThrPrice = 4

/-- Extract the unique attached leaf site when `MatchesK4Family D cert` and `cert.a = 1`. -/
theorem attachedLeaf_unique_of_a1 {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} (hMatch : MatchesK4Family D cert) (ha1 : cert.a = 1) :
    ∃ x : Fin D.m, attachedLeafSites D = {x} ∧ x ∈ attachedLeafSites D := by
  have hc : (attachedLeafSites D).card = 1 := hMatch.a_eq.trans ha1
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
  exact ⟨x, hx, by rw [hx]; simp⟩

/-- `K4LeafKindMatchesCert` producer for `.v4f` (`leaf4`, `fanDegree = 2`) `a = 1` slices. -/
theorem k4LeafKindMatchesCert_a1_leaf4 (D : RadialStrictVoronoiCover 30 radius)
    {cert : K4SliceCert} (hNe : cert.kind ≠ .v4fCm4)
    (hDeg2 : ∀ x ∈ attachedLeafSites D, fanDegree D x = 2) :
    K4LeafKindMatchesCert D cert :=
  k4LeafKindMatchesCert_of_leaf4 D hNe hDeg2

/-- `K4LeafKindMatchesCert` producer for `.v4fCm4` (`cm4Deg5`, `fanDegree = 3`) `a = 1` slices. -/
theorem k4LeafKindMatchesCert_a1_cm4Deg5 (D : RadialStrictVoronoiCover 30 radius)
    {cert : K4SliceCert} (hCm4 : cert.kind = .v4fCm4)
    (he1 : singleEarCount D = cert.e1)
    (hDeg3 : ∀ x ∈ attachedLeafSites D, fanDegree D x = 3) :
    K4LeafKindMatchesCert D cert :=
  k4LeafKindMatchesCert_of_cm4Deg5 D hCm4 he1 hDeg3

/-- `K4LeafKindMatchesCert` producer for `.v4fCm4` (`cm4LeftEar`/`cm4RightEar`, `fanDegree = 1`)
`a = 1` slices. -/
theorem k4LeafKindMatchesCert_a1_cm4Ear (D : RadialStrictVoronoiCover 30 radius)
    {cert : K4SliceCert} (hCm4 : cert.kind = .v4fCm4)
    (he1 : singleEarCount D = cert.e1 + 1)
    (hDeg1 : ∀ x ∈ attachedLeafSites D, fanDegree D x = 1) :
    K4LeafKindMatchesCert D cert :=
  k4LeafKindMatchesCert_of_cm4Ear D hCm4 he1 hDeg1

/-- Unified `K4LeafKindMatchesCert` constructor for any `a = 1` cover using
`attachedLeaf_classify` on the unique attached leaf `x`:
- If `cert.kind ≠ .v4fCm4`, only `fanDegree D x = 2` (`.leaf4`) needs to hold.
- If `cert.kind = .v4fCm4`, `fanDegree D x ∈ {1, 3}` matches `singleEarCount D` (`e1 + 1` or `e1`). -/
theorem k4LeafKindMatchesCert_of_a1_classify (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : K4SliceCert}
    (hMatch : MatchesK4Family D cert) (ha1 : cert.a = 1)
    (hMatchKind : ∀ x ∈ attachedLeafSites D,
      (cert.kind ≠ .v4fCm4 → fanDegree D x = 2) ∧
      (cert.kind = .v4fCm4 → fanDegree D x ≠ 2 ∧
        (fanDegree D x = 3 → singleEarCount D = cert.e1) ∧
        (fanDegree D x = 1 → singleEarCount D = cert.e1 + 1))) :
    K4LeafKindMatchesCert D cert := by
  obtain ⟨x, hxEq, hxMem⟩ := attachedLeaf_unique_of_a1 hMatch ha1
  have hcls := attachedLeaf_classify D hT x hxMem
  by_cases hcm : cert.kind = .v4fCm4
  · cases hcls with
    | leaf4 _ _ h2 =>
      exact (((hMatchKind x hxMem).2 hcm).1 h2).elim
    | cm4Deg5 _ _ h3 _ =>
      exact k4LeafKindMatchesCert_of_cm4Deg5 D hcm (((hMatchKind x hxMem).2 hcm).2.1 h3)
        (fun y hy => by rw [hxEq, Finset.mem_singleton] at hy; rw [hy]; exact h3)
    | cm4LeftEar _ _ _ h1 _ _ =>
      exact k4LeafKindMatchesCert_of_cm4Ear D hcm (((hMatchKind x hxMem).2 hcm).2.2 h1)
        (fun y hy => by rw [hxEq, Finset.mem_singleton] at hy; rw [hy]; exact h1)
    | cm4RightEar _ _ _ h1 _ _ =>
      exact k4LeafKindMatchesCert_of_cm4Ear D hcm (((hMatchKind x hxMem).2 hcm).2.2 h1)
        (fun y hy => by rw [hxEq, Finset.mem_singleton] at hy; rw [hy]; exact h1)
  · exact k4LeafKindMatchesCert_of_leaf4 D hcm
      (fun y hy => by
        rw [hxEq, Finset.mem_singleton] at hy; rw [hy]
        exact (hMatchKind x hxMem).1 hcm)

/-! ## Section 2: `Leaf4Cm4WellFormed`, `noP3`, `no00`, `noLeafInNonLp` for `a = 1` -/

/-- Every block of a `K4ExcisedClosureData` satisfies `Leaf4Cm4WellFormed`. -/
theorem leaf4Cm4WellFormed_of_excisedClosureData
    {D : RadialStrictVoronoiCover 30 radius} {hT : ResidualTarget D}
    {cert : K4SliceCert} {pp : PadParams}
    (ec : K4ExcisedClosureData D hT cert pp) :
    ∀ i : Fin cert.B0, Leaf4Cm4WellFormed ec.E i := by
  intro i
  have hc := ec.cm4 i
  cases hb : ec.E.blocks i with
  | leaf4Cm4 kStart uMid leafSite leafShell padV pp' hPA hPD hAu hUb excFaces =>
    rw [hb] at hc
    obtain ⟨lf, pp'', hEq, hLeafEq⟩ := hc
    exact leaf4Cm4WellFormed_of_physicalLeaf3Step D ec.E i lf pp'' (hb.trans hEq) hLeafEq
  | ordinary _ | singleEar _ _ | forwardQuad _ _ | backwardQuad _ _ | leaf4 _ _ =>
    simp [Leaf4Cm4WellFormed, hb]

/-- Unconditional `noP3` on `survivingPureShell D E` for all `m = 30` `a = 1` covers. -/
theorem noP3_a1_of_m30 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) {B0 : ℕ} (E : K4ExcisedComplex D B0) :
    ∀ v ∈ survivingPureShell D E,
      (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1 :=
  noP3_survivingPureShell_of_m30 D hT hm30 E

/-- Unconditional `K4No00Guard` for all `67/67` real `a = 1` slices (which all satisfy `no00 = false`). -/
theorem no00_a1_of_false (D : RadialStrictVoronoiCover 30 radius)
    {cert : K4SliceCert} (hno00 : cert.no00 = false) :
    K4No00Guard D cert :=
  k4No00Guard_of_cover D cert (Or.inl hno00)

/-- Unconditional `noLeafInNonLp` for any `a = 1` excised corridor decomposition
(matching the exact field type of `K4SliceOnlineFrontend.noLeafInNonLp`). -/
theorem noLeafInNonLp_a1
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert) (E : K4ExcisedComplex D cert.B0)
    (hGuards : K4PocketAndFanGuards D cert) (hConn : DeepGraphConnected D)
    (hCoreE : ExcisedCoreBlockCover D E) (hWF : K4ExcisedWellFormed D cert E)
    (hNoP3 : ∀ v ∈ survivingPureShell D E, (neighbors D.center v ∩ survivingPureShell D E).card ≤ 1)
    (hNo00 : K4No00Guard D cert) :
    let CD0 := k4CorridorDecomp_of_excised D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00
    (∀ j : Fin CD0.R, (CD0.core_sig j).isLp = false → ∀ i ∈ CD0.coreFanBnds j, isLeafBlock (E.blocks i) = false) ∧
    (∀ j : Fin CD0.R, match CD0.step j with
      | .singlePocket _ tipSig _ _ _ _ fanB _ =>
          tipSig.isLp = false → ∀ i ∈ fanB, isLeafBlock (E.blocks i) = false
      | _ => True) :=
  noLeafInNonLp_of_k4CorridorDecomp D hT hchk hMatch E hGuards hConn hCoreE hWF hNoP3 hNo00

/-! ## Section 3: `K4PocketReduction.ordinaryLeaf` & `K4ExcisedPocketGuards` for `a = 1` -/

/-- Unconditional `K4PocketReduction.ordinaryLeaf` witness for every `m = 30, a = 1,
maxC2 = false` cover (replaces the retired `K4LeafExcisionStableA1` / `a_pos_pocket_counts`
equality contract). -/
theorem k4PocketReduction_ordinaryLeaf_a1
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} {pp : PadParams}
    (hMatch : MatchesK4Family D cert)
    (ec : K4ExcisedClosureData D hT cert pp)
    (hm30 : D.m = 30) (ha1 : cert.a = 1) (hc2D : doublePocketCount D = 0) :
    K4PocketReduction D ec.E := by
  have ha1D : attachedLeafCount D = 1 := hMatch.a_eq.trans ha1
  have hNoP3Pure : ∀ s ∈ pureShellSites D, (neighbors D.center s ∩ pureShellSites D).card ≤ 1 :=
    fun s hs => (noP3_pureShell_of_cover D hT hm30 s hs).1
  have hNoDbl := a1_doublePocket_zero_of_c2_zero D ec.E hc2D hNoP3Pure
  have hS1Add := a1_survivingSinglePocketCount_add_one D ec.E
    (leaf4Cm4WellFormed_of_excisedClosureData ec) ec.leafEq ha1D hc2D hNoP3Pure
  exact K4PocketReduction.ordinaryLeaf hS1Add (hNoDbl.1.trans hc2D.symm) hc2D

/-- On any `m = 30, a = 1, maxC2 = false` cover with `singlePocketCount D = 1`
(the `s' = 0` regime), the unique single-pocket site is the attached leaf itself,
so every single-pocket tip has `fanDegree D s ≤ 3` (hence `fd[217..219]` with
`gThrPrice = 4` are never needed on `c1 = 1`). -/
theorem a1_maxTipFanDegree_le_three_of_c1_eq_one
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {B0 : ℕ} (E : K4ExcisedComplex D B0)
    (hCm4 : ∀ i : Fin B0, Leaf4Cm4WellFormed E i)
    (hLeafEq : E.excisedLeafSites = attachedLeafSites D)
    (ha1 : attachedLeafCount D = 1) (hc2 : doublePocketCount D = 0)
    (hNoP3 : ∀ s ∈ pureShellSites D, (neighbors D.center s ∩ pureShellSites D).card ≤ 1)
    (hc1 : singlePocketCount D = 1) :
    ∀ s ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.singlePocketSites D, fanDegree D s ≤ 3 := by
  classical
  have hS1Add := a1_survivingSinglePocketCount_add_one D E hCm4 hLeafEq ha1 hc2 hNoP3
  have hSurv0 : survivingSinglePocketCount D E = 0 := by omega
  have hSurvEmpty : survivingSinglePocketSites D E = ∅ := Finset.card_eq_zero.mp hSurv0
  intro s hs
  have hsLeaf : s ∈ attachedLeafSites D := by
    by_contra hNotL
    have hsSurv : s ∈ E.survivingShell :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp ((Finset.mem_filter.mp hs).1)).1,
        by rwa [hLeafEq]⟩
    have hsPure : s ∈ pureShellSites D := (Finset.mem_filter.mp hs).1
    have hsMem : s ∈ survivingSinglePocketSites D E :=
      Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hsPure, hsSurv⟩, fun t ht =>
        (Finset.mem_filter.mp hs).2 t (Finset.mem_inter.mp ht).1⟩
    rw [hSurvEmpty] at hsMem
    exact Finset.notMem_empty s hsMem
  rcases attachedLeaf_classify D hT s hsLeaf with ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

/-- Exact discharge of `K4ExcisedPocketGuards.sMin_le` for the `3/67` `a = 1` slices
with `sMin = 1, gThrPrice = 4` (`Part06[23][0]`, `Part07[25][0]`, `Part07[26][0]`):
holds both when `2 ≤ singlePocketCount D` and when a single-pocket tip has
`4 ≤ fanDegree D s` (which cannot be the excised leaf by `attachedLeaf_classify`). -/
theorem a1_sMin_one_le_surviving
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {B0 : ℕ} (E : K4ExcisedComplex D B0)
    (hLeafEq : E.excisedLeafSites = attachedLeafSites D)
    (hS1Add : survivingSinglePocketCount D E + 1 = singlePocketCount D)
    (hOk : 2 ≤ singlePocketCount D ∨
      ∃ s ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.singlePocketSites D, 4 ≤ fanDegree D s) :
    1 ≤ survivingSinglePocketCount D E := by
  classical
  rcases hOk with hge2 | ⟨s, hsS1, hfd4⟩
  · omega
  · have hsNotLeaf : s ∉ E.excisedLeafSites := by
      intro hsL
      rw [hLeafEq] at hsL
      have hfd3 : fanDegree D s ≤ 3 := by
        rcases attachedLeaf_classify D hT s hsL with ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      omega
    have hsPure : s ∈ pureShellSites D := (Finset.mem_filter.mp hsS1).1
    have hsSurv : s ∈ E.survivingShell :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hsPure).1, hsNotLeaf⟩
    have hsMem : s ∈ survivingSinglePocketSites D E :=
      Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hsPure, hsSurv⟩, fun t ht =>
        (Finset.mem_filter.mp hsS1).2 t (Finset.mem_inter.mp ht).1⟩
    exact Finset.card_pos.mpr ⟨s, hsMem⟩

/-- `DomainBox` wrapper for `a1_sMin_one_le_surviving`: discharges
`1 ≤ survivingSinglePocketCount D E` whenever `2 ≤ box.c1.lo` or
`1 ≤ box.c1.lo ∧ 4 ≤ box.gTip.lo`. -/
theorem a1_sMin_one_le_surviving_of_box
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {B0 : ℕ} (E : K4ExcisedComplex D B0)
    (hLeafEq : E.excisedLeafSites = attachedLeafSites D)
    (hS1Add : survivingSinglePocketCount D E + 1 = singlePocketCount D)
    {box : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox}
    (hMem : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.extractDomainPoint D ∈ box)
    (hBoxOk : 2 ≤ box.c1.lo ∨ (1 ≤ box.c1.lo ∧ 4 ≤ box.gTip.lo)) :
    1 ≤ survivingSinglePocketCount D E := by
  have hm := (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff box _).mp hMem
  have hc1Lo : box.c1.lo ≤ (singlePocketCount D : Int) := by
    have h := hm.2.2.2.2.2.2.2.1
    unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  have hgTipLo : box.gTip.lo ≤ (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.maxTipFanDegree D : Int) := by
    have h := hm.2.2.2.2.2.2.2.2.2.2.1
    unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  refine a1_sMin_one_le_surviving D hT E hLeafEq hS1Add ?_
  rcases hBoxOk with h2 | ⟨h1, hg4⟩
  · left; omega
  · right
    have hc1Ne : (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.singlePocketSites D).Nonempty :=
      Finset.card_pos.mp (by change 0 < singlePocketCount D; omega)
    obtain ⟨s, hs, hsup⟩ :=
      Finset.exists_mem_eq_sup _ hc1Ne (fanDegree D)
    refine ⟨s, hs, ?_⟩
    have hle : 4 ≤ DiskCovering.N30.Lower.Combinatorics.CoveragePartition.maxTipFanDegree D := by omega
    rw [← hsup]; exact hle

/-- Unconditional `K4ExcisedPocketGuards` producer for all `67/67` real `a = 1` slices
(`exactS = false, allowS1 = true, maxC2 = false, gThrPrice ∈ {0, 4}`):
- On the `64/67` slices with `sMin = 0`, `sMin_le` is `Nat.zero_le _`.
- On the `3/67` slices with `sMin = 1, gThrPrice = 4`, `sMin_le` closes via
  `a1_sMin_one_le_surviving` (from `2 ≤ singlePocketCount D` or a `4 ≤ fanDegree` tip,
  matching `a1_sMin_one_le_surviving_of_box`). -/
theorem k4ExcisedPocketGuards_a1_of_m30
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : K4SliceCert} {pp : PadParams}
    (hMatch : MatchesK4Family D cert) (hGuards : K4PocketAndFanGuards D cert)
    (ec : K4ExcisedClosureData D hT cert pp)
    (hm30 : D.m = 30) (ha1 : cert.a = 1) (hc2 : cert.maxC2 = false)
    (hc2D : doublePocketCount D = 0)
    (hExactS : cert.exactS = false) (hAllowS1 : cert.allowS1 = true)
    (hSMinOk : cert.sMin = 0 ∨
      (cert.sMin = 1 ∧ (2 ≤ singlePocketCount D ∨
        ∃ s ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.singlePocketSites D, 4 ≤ fanDegree D s))) :
    K4ExcisedPocketGuards D ec.E cert := by
  have ha1D : attachedLeafCount D = 1 := hMatch.a_eq.trans ha1
  have hNoP3Pure : ∀ s ∈ pureShellSites D, (neighbors D.center s ∩ pureShellSites D).card ≤ 1 :=
    fun s hs => (noP3_pureShell_of_cover D hT hm30 s hs).1
  have hNoDbl := a1_doublePocket_zero_of_c2_zero D ec.E hc2D hNoP3Pure
  have hS1Add := a1_survivingSinglePocketCount_add_one D ec.E
    (leaf4Cm4WellFormed_of_excisedClosureData ec) ec.leafEq ha1D hc2D hNoP3Pure
  exact {
    sMin_le := by
      rcases hSMinOk with h0 | ⟨h1, hOk⟩
      · rw [h0]; exact Nat.zero_le _
      · rw [h1]; exact a1_sMin_one_le_surviving D hT ec.E ec.leafEq hS1Add hOk
    exactS_eq := fun h => by rw [hExactS] at h; cases h
    allowS1_false := fun h => by rw [hAllowS1] at h; cases h
    c2_zero := fun _ => hNoDbl.1
    c2_le_one := fun h => by rw [hc2] at h; cases h
    gThr_witness := fun h => Or.inl (hGuards.gThr_witness h)
    c2_price_guard := fun h _ => by rw [hc2] at h; cases h
  }

/-! ## Section 4: `a = 1` Corridor Leaf-Uniqueness Helpers & `s.sv`-Based `VKey` Labeling -/

/-- Sum of `core` and `step` leaf-pad counts across any `a = 1` corridor decomposition equals `1`. -/
theorem a1_corridor_leafCount_sum_eq_one
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (ha1 : cert.a = 1) :
    ((List.finRange CD.R).map fun j =>
      (CD.core_sig j).leafCount + (CD.step j).fanPads.length).sum = 1 := by
  have hLen := CD.pads_perm.length_eq
  rw [Finset.length_toList, CD.leaf_blocks_count, ha1] at hLen
  rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.flatMap_length_eq_sum_map] at hLen
  refine Eq.trans (congrArg List.sum (List.map_congr_left fun j _ => ?_)) hLen
  rw [List.length_append, CD.coreFanPads_len j]

/-- Helper: in a list of `Nat`s whose sum is `≤ 1`, no two distinct indices both have entry `≥ 1`. -/
private theorem list_sum_le_one_not_both_pos {n : Nat} (f : Fin n → Nat)
    (hsum : ((List.finRange n).map f).sum ≤ 1)
    {j1 j2 : Fin n} (hne : j1 ≠ j2) (h1 : 1 ≤ f j1) (h2 : 1 ≤ f j2) :
    False := by
  have hpair : f j1 + f j2 ≤ ((List.finRange n).map f).sum := by
    have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
    have hsub : [j1, j2].Sublist ((List.finRange n).filter fun j => j == j1 || j == j2) ∨
        [j2, j1].Sublist ((List.finRange n).filter fun j => j == j1 || j == j2) := by
      have hm1 : j1 ∈ (List.finRange n).filter fun j => j == j1 || j == j2 :=
        List.mem_filter.mpr ⟨List.mem_finRange j1, by simp⟩
      have hm2 : j2 ∈ (List.finRange n).filter fun j => j == j1 || j == j2 :=
        List.mem_filter.mpr ⟨List.mem_finRange j2, by simp⟩
      have hfnd : ((List.finRange n).filter fun j => j == j1 || j == j2).Nodup :=
        hnodup.filter _
      have hall : ∀ x ∈ (List.finRange n).filter (fun j => j == j1 || j == j2), x = j1 ∨ x = j2 := by
        intro x hx; have := (List.mem_filter.mp hx).2; simpa using this
      cases hl : ((List.finRange n).filter fun j => j == j1 || j == j2) with
      | nil => rw [hl] at hm1; cases hm1
      | cons a rest =>
        rw [hl] at hm1 hm2 hfnd hall
        rcases hall a (List.mem_cons_self) with rfl | rfl
        · left
          cases rest with
          | nil =>
            simp only [List.mem_singleton] at hm2; exact (hne hm2.symm).elim
          | cons b rest' =>
            have hb2 : b = j2 := by
              rcases hall b (List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl
              · exact ((List.nodup_cons.mp hfnd).1 List.mem_cons_self).elim
              · rfl
            subst hb2; exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))
        · right
          cases rest with
          | nil =>
            simp only [List.mem_singleton] at hm1; exact (hne hm1).elim
          | cons b rest' =>
            have hb1 : b = j1 := by
              rcases hall b (List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl
              · rfl
              · exact ((List.nodup_cons.mp hfnd).1 List.mem_cons_self).elim
            subst hb1; exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))
    have hfilt_le : (((List.finRange n).filter fun j => j == j1 || j == j2).map f).sum ≤
        ((List.finRange n).map f).sum := by
      have hsubf := List.filter_sublist (l := List.finRange n) (p := fun j => j == j1 || j == j2)
      exact (hsubf.map f).sum_le_sum (fun _ _ => Nat.zero_le _)
    rcases hsub with hs | hs
    · have hle := (hs.map f).sum_le_sum (fun _ _ => Nat.zero_le _)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hle
      exact hle.trans hfilt_le
    · have hle := (hs.map f).sum_le_sum (fun _ _ => Nat.zero_le _)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hle
      omega
  omega

/-- Single-entry bound: each term in a `Nat` list summing to `≤ 1` is `≤ 1`. -/
private theorem list_sum_le_one_each_le_one {n : Nat} (f : Fin n → Nat)
    (hsum : ((List.finRange n).map f).sum ≤ 1) (j : Fin n) : f j ≤ 1 := by
  have hmem : f j ∈ (List.finRange n).map f := List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  exact (List.le_sum_of_mem hmem).trans hsum

/-- In any `a = 1` corridor decomposition, no two distinct core sites are both `isLp = true`. -/
theorem a1_not_both_core_isLp
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (ha1 : cert.a = 1)
    {j1 j2 : Fin CD.R} (hne : j1 ≠ j2) :
    ¬((CD.core_sig j1).isLp = true ∧ (CD.core_sig j2).isLp = true) := by
  rintro ⟨h1, h2⟩
  have hsum := a1_corridor_leafCount_sum_eq_one CD ha1
  have hl1 : 1 ≤ (CD.core_sig j1).leafCount + (CD.step j1).fanPads.length := by
    simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.leafCount, h1]
  have hl2 : 1 ≤ (CD.core_sig j2).leafCount + (CD.step j2).fanPads.length := by
    simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.leafCount, h2]
  exact list_sum_le_one_not_both_pos _ (le_of_eq hsum) hne hl1 hl2

/-- In any `a = 1` corridor decomposition, a `.singlePocket` step with `tipSig.isLp = true`
forces every core site (in particular both flanking cores `j` and `finRotate CD.R j`) to
have `isLp = false`. -/
theorem a1_tip_isLp_implies_all_cores_not_isLp
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (ha1 : cert.a = 1)
    (j : Fin CD.R) {tip tipSig fSss fL fR fanF fanB fanP}
    (hst : CD.step j = .singlePocket tip tipSig fSss fL fR fanF fanB fanP)
    (hlp : tipSig.isLp = true) :
    ∀ k : Fin CD.R, (CD.core_sig k).isLp = false := by
  intro k
  have hsum := a1_corridor_leafCount_sum_eq_one CD ha1
  have hlenP : fanP.length = 1 := by
    have h := CD.step_len_ok j; rw [hst] at h
    rw [h.2.1]; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.leafCount, hlp]
  have hstep1 : 1 ≤ (CD.step j).fanPads.length := by
    simp [hst, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.fanPads, hlenP]
  cases hk : (CD.core_sig k).isLp with
  | false => rfl
  | true =>
    have hcore1 : 1 ≤ (CD.core_sig k).leafCount := by
      simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.leafCount, hk]
    by_cases hkj : k = j
    · subst hkj
      have hle1 := list_sum_le_one_each_le_one _ (le_of_eq hsum) k
      omega
    · exact (list_sum_le_one_not_both_pos _ (le_of_eq hsum) hkj (by omega) (by omega)).elim

/-- In any `a = 1` corridor decomposition with `cert.maxC2 = false`, no step is `.doublePocket`. -/
theorem a1_no_doublePocket
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (hC2 : CD.c2Count = 0) (j : Fin CD.R) :
    (CD.step j).isDoublePocket = false := by
  cases hdp : (CD.step j).isDoublePocket with
  | false => rfl
  | true =>
    have hpos : 0 < ((List.finRange CD.R).filter fun k => (CD.step k).isDoublePocket).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange j, hdp⟩)
    rw [CD.doublePocket_count_eq, hC2] at hpos
    omega

/-- Helper: uniqueness of corridor shell-site ownership from `CD.shell_perm`. -/
private theorem flatMap_mem_unique_a1 {α β : Type} {l : List α} {f : α → List β}
    (hNd : (l.flatMap f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hlNd : l.Nodup)
    {x : β} (hxa : x ∈ f a) (hxb : x ∈ f b) : a = b := by
  induction l with
  | nil => cases ha
  | cons h t ih =>
    rw [List.flatMap_cons, List.nodup_append] at hNd
    rw [List.nodup_cons] at hlNd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact (hNd.2.2 x hxa x (List.mem_flatMap.mpr ⟨b, hb', hxb⟩) rfl).elim
    · exact (hNd.2.2 x hxb x (List.mem_flatMap.mpr ⟨a, ha', hxa⟩) rfl).elim
    · exact ih hNd.2.1 ha' hb' hlNd.2

/-- Canonical `a = 1` `VKey` labeling of `Fin D.m` using `s.sv` (and `t.sv` for single-pocket tips),
matching the exact `env.c.a == 1` branches of `FlowDuality.WitnessConstruction.K4OnlineKeyLabeling`
(`vkOf_deep`, `vkOf_core`, `vkOf_step`). Pass `bndVk` for boundary vertices (`OKey` labeling). -/
noncomputable def witnessVkA1
    (D : RadialStrictVoronoiCover 30 radius)
    {env : SliceEnv} {pi1 : Array Int} {entries : List DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (bndVk : Fin D.m → VKey)
    (v : Fin D.m) : VKey :=
  if v ∈ DeepSites D then
    DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepVKeyOf D env.p env.c.d v
  else if v ∈ ShellSites D then
    if hC : ∃ j : Fin CD.R, CD.core j = v then
      (DPState.ofShellSig (CD.core_sig hC.choose)).sv
    else if hSt : ∃ j : Fin CD.R, v ∈ (CD.step j).shellSites then
      match CD.step hSt.choose with
      | .directSSO _ => default
      | .singlePocket _ tipSig .. => (DPState.ofShellSig tipSig).sv
      | .doublePocket .. => default
    else default
  else bndVk v

theorem witnessVkA1_deep
    (D : RadialStrictVoronoiCover 30 radius)
    {env : SliceEnv} {pi1 : Array Int} {entries : List DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (bndVk : Fin D.m → VKey)
    {v : Fin D.m} (hv : v ∈ DeepSites D) :
    witnessVkA1 D E CD bndVk v =
      DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDeepVKeyOf D env.p env.c.d v := by
  simp [witnessVkA1, hv]

theorem witnessVkA1_core
    (D : RadialStrictVoronoiCover 30 radius)
    {env : SliceEnv} {pi1 : Array Int} {entries : List DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (bndVk : Fin D.m → VKey)
    (ha1 : env.c.a = 1) (j : Fin CD.R) :
    let s := DPState.ofShellSig (CD.core_sig j)
    witnessVkA1 D E CD bndVk (CD.core j) =
      (if env.c.a == 1 then s.sv else s.svStd) := by
  have hMemSurv : CD.core j ∈ E.survivingShell :=
    Finset.mem_toList.mp (CD.shell_perm.mem_iff.mp
      (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_cons_self⟩))
  have hSh : CD.core j ∈ ShellSites D := (Finset.mem_sdiff.mp hMemSurv).1
  have hND : CD.core j ∉ DeepSites D :=
    Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) hSh
  have hNd : ((List.finRange CD.R).flatMap fun k => CD.core k :: (CD.step k).shellSites).Nodup :=
    CD.shell_perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hEx : ∃ k : Fin CD.R, CD.core k = CD.core j := ⟨j, rfl⟩
  have hChEq : hEx.choose = j :=
    flatMap_mem_unique_a1 hNd (List.mem_finRange _) (List.mem_finRange j) (List.nodup_finRange _)
      (x := CD.core j) (List.mem_cons.mpr (Or.inl hEx.choose_spec.symm)) List.mem_cons_self
  simp only [witnessVkA1, hND, hSh, hEx, hChEq, ha1, ↓reduceIte, ↓reduceDIte, beq_self_eq_true]

theorem witnessVkA1_step
    (D : RadialStrictVoronoiCover 30 radius)
    {env : SliceEnv} {pi1 : Array Int} {entries : List DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (_hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (bndVk : Fin D.m → VKey)
    (ha1 : env.c.a = 1) (hC2 : CD.c2Count = 0)
    (j : Fin CD.R) :
    match CD.step j with
    | .directSSO _ => True
    | .singlePocket tip tipSig _ _ _ _ _ _ =>
        let t := DPState.ofShellSig tipSig
        witnessVkA1 D E CD bndVk tip =
          (if env.c.a == 1 then t.sv
           else if env.p.etp == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tS_EAR t.g else t.svStd)
    | .doublePocket _ sT sM gT gM _ _ _ _ _ _ _ _ =>
        witnessVkA1 D E CD bndVk sT =
          (if env.p.e2tp == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tS_EAR2_T gT
           else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tS 0 gT) ∧
        witnessVkA1 D E CD bndVk sM =
          (if env.p.e2tp == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tS_EAR2_M gM
           else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tS 0 gM) := by
  cases hst : CD.step j with
  | directSSO _ => trivial
  | singlePocket tip tipSig fSss fL fR fanF fanB fanP =>
    have hTipInStep : tip ∈ (CD.step j).shellSites := by
      simp [hst, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.shellSites]
    have hMemSurv : tip ∈ E.survivingShell :=
      Finset.mem_toList.mp (CD.shell_perm.mem_iff.mp
        (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_cons_of_mem _ hTipInStep⟩))
    have hSh : tip ∈ ShellSites D := (Finset.mem_sdiff.mp hMemSurv).1
    have hND : tip ∉ DeepSites D :=
      Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) hSh
    have hNd : ((List.finRange CD.R).flatMap fun k => CD.core k :: (CD.step k).shellSites).Nodup :=
      CD.shell_perm.nodup_iff.mpr (Finset.nodup_toList _)
    have hNotCore : ¬∃ k : Fin CD.R, CD.core k = tip := by
      rintro ⟨k, hk⟩
      have hkj : k = j :=
        flatMap_mem_unique_a1 hNd (List.mem_finRange k) (List.mem_finRange j) (List.nodup_finRange _)
          (x := tip) (by rw [← hk]; exact List.mem_cons_self) (List.mem_cons_of_mem _ hTipInStep)
      subst hkj
      have hLoc : (CD.core k :: (CD.step k).shellSites).Nodup := by
        have hperm := List.nodup_flatMap.mp hNd
        exact hperm.1 k (List.mem_finRange k)
      exact (List.nodup_cons.mp hLoc).1 (hk ▸ hTipInStep)
    have hExSt : ∃ k : Fin CD.R, tip ∈ (CD.step k).shellSites := ⟨j, hTipInStep⟩
    have hChEq : hExSt.choose = j :=
      flatMap_mem_unique_a1 hNd (List.mem_finRange _) (List.mem_finRange j) (List.nodup_finRange _)
        (x := tip) (List.mem_cons_of_mem _ hExSt.choose_spec) (List.mem_cons_of_mem _ hTipInStep)
    simp only [witnessVkA1, hND, hSh, hNotCore, hExSt, hChEq, hst, ha1,
      ↓reduceIte, ↓reduceDIte, beq_self_eq_true]
  | doublePocket orient sT sM gT gM hgT f1 f2 s1 s2 s3 fanF fanB =>
    have hno := a1_no_doublePocket CD hC2 j
    rw [hst] at hno
    simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.isDoublePocket] at hno

/-! ## Section 5: `K4SliceParamBoundsA1` & `k4AutoParamsDomain_a1` -/

open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle directedEdges)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (ownerStep)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter (excisedLeafPadBlocks)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction (siteDegree)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (AutoParams K2VerifiedCache K2CacheVerified K4RawBundle K4RawSlice K4PotSlice Fc6PortEntry
   initSliceEnv initSliceEnv_wf VKey EKey FKey BBase BSpec CutPat
   tD tDi tDD tO3 tO4 tO5 tO_LA tO_LD tS_LP tS
   tSD tSD_LP tSS tSS_LP tSO_ss tSO_L tSO_R tSO_in tSO_LP_A tSO_LP_D
   tSOO tSSO tSSS tSDD tDSS tDDD tPAD
   mkV0 mkV1 mkE0 mkE1 mkE2 cmpVKey canonFKey
   oSharedLp ssKeyLp sdKeyLp soKeyLp mkOO mkOOLad
   sooFanLp mkSDDFace mkSSOFace mkDSSFace mkDDDFace
   applyFanCutPat resolveFaceList cutPatFromKinds a1FanOf
   checkK4OnlineSliceEnv tauAllOf sliceAutoParams onlineAutomatonSchema
   buildFc6Entries pairIdxOf)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (K4ShellSig K4CorridorStep K4CutKind K4CutPair cutPairAt blockCutKind)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (K4DualPriceData deepDssCount deepBranchCount deepDddCount)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (K4CorridorFaceLengths excisedLeafSites_subset_shell deepShellSites_subset_survivingShell
   schemaFaceIdxOf schemaBndIdxOf schemaPadIdxOf)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
  (checkArrNodup initSliceEnv_extra_fields
   K4AutoParamsDomain K4OnlineKeyLabeling K4OnlineKeyLabelingDM
   cornerEdgeMatches cornerEdgeMatchesDM
   onlineDeepVKeyOf onlineDeepTauOf onlineDeepTauOf_spec onlineTauPriceData
   schemaFaceIdxOf_ddd_eq_onlineDddSlotOf
   k4OnlineCorridorDomain_of_autoParams k4SchemaSlotLengths_of_excised_online
   k4SlotAlignments_of_slotLengths padSlotOpt_spec faceSlotOpt_spec bndSlotOpt_spec
   coreFanBnds_getElem stepFanBnds_getElem stepStartPos_eq_iterate)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendWiring
  (deep_counts_bounds antisymmEkOf antisymmEkOf_symm face_keys_match_of_canonFKey_any)
open DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion
  (streamAllOpt_some_of_mem streamRelaxA1_some_of_mem
   faceKey_eq_of_faceSlotOpt bndKey_eq_of_bndSlotOpt
   splitFaceSlots_eq_map_of_noPad resolveFaceList_noPad_key_eq resolveBndList_key_eq
   canonFKey_tag_ne_tPAD
   onlineDddFKeyOf onlineDddFKeyOf_eq_sorted dddFace_slotOpt_of_condB
   bndOwner_inj finRotate_ne_self step_end_eq_next_core
   corridorFanBndsAt corridorFanBndsAt_startPos exists_unique_fan_of_pos
   shell_step_unique)

private theorem oSharedLp_zero_left (gb : Nat) : oSharedLp 0 gb = mkV0 tO5 := by
  unfold oSharedLp; simp

private theorem oSharedLp_zero_right (gb : Nat) : oSharedLp gb 0 = mkV0 tO5 := by
  unfold oSharedLp; simp

private theorem deepBranchCount_pos_of_shell_adj_a1 (D : RadialStrictVoronoiCover 30 radius)
    {v s : Fin D.m} (hv : v ∈ DeepSites D) (hs : s ∈ ShellSites D)
    (hadj : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent D.center v s)
    (hDeepDegPos : 1 ≤ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree D v) :
    1 ≤ deepBranchCount D v := by
  have hvInt : v ∈ D.interiorSites := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hv
  have hvNb : v ∉ DiskCovering.Geometry.UnitDiskVoronoi.unitBoundaryCells D.center :=
    (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D v).mp hvInt
  obtain ⟨u, F, hcyc⟩ :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar.exists_cycle
      (k := siteDegree D v) D.normalizedCover hvNb rfl
  have hF_verts (i : Fin (siteDegree D v)) :
      (F i).val.val = {v, (u i).val, (u (finRotate _ i)).val} := by
    rw [(hcyc i).2,
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
        D.normalizedCover hvNb (u i)).complete_faces, (hcyc i).1]
  have hu_inj : Function.Injective (fun i => (u i).val) := fun i1 i2 h => by
    have hF : F i1 = F i2 := by rw [(hcyc i1).2, (hcyc i2).2, Subtype.ext h]
    exact F.injective hF
  have hu_img : Finset.univ.image (fun i => (u i).val) = neighbors D.center v := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr (u i).property
    · rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]; rfl
  obtain ⟨iS, _, hiS⟩ := Finset.mem_image.mp (hu_img.symm ▸
    DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj)
  obtain ⟨d', hd'Mem⟩ := Finset.card_pos.mp hDeepDegPos
  obtain ⟨hd'Nbr, hd'Deep⟩ := Finset.mem_inter.mp hd'Mem
  obtain ⟨iD, _, hiD⟩ := Finset.mem_image.mp (hu_img.symm ▸ hd'Nbr)
  have hEx : ∃ i : Fin (siteDegree D v), (u i).val ∈ DeepSites D ∧ (u (finRotate _ i)).val ∉ DeepSites D := by
    by_contra hAll; push Not at hAll
    have hInd : ∀ t : ℕ, (u ((finRotate (siteDegree D v))^[t] iD)).val ∈ DeepSites D := fun t => by
      induction t with
      | zero => simpa [hiD] using hd'Deep
      | succ m ih => rw [Function.iterate_succ_apply']; exact hAll _ ih
    let dist := (iS.val + siteDegree D v - iD.val) % siteDegree D v
    have hreach : (finRotate (siteDegree D v))^[dist] iD = iS := by
      apply Fin.ext; rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val]
      have h1 := iD.isLt; have h2 := iS.isLt
      dsimp only [dist]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show iD.val + (iS.val + siteDegree D v - iD.val) = iS.val + siteDegree D v by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    have hSdeep : s ∈ DeepSites D := by rw [← hiS, ← hreach]; exact hInd dist
    exact Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) hs hSdeep
  obtain ⟨i, hi1, hi2⟩ := hEx
  have hfDds : (F i).val ∈ DiskCovering.N30.Lower.Residual.FlowDuality.Realization.ddsFaces D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hEq : (F i).val.val ∩ DeepSites D = {v, (u i).val} := by
      rw [hF_verts i]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hxD⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hi2 hxD).elim
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hv⟩
        · exact ⟨Or.inr (Or.inl rfl), hi1⟩
    rw [hEq, Finset.card_pair (u i).property.1]
  have hPos : 0 < DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDdsCount D v := Finset.card_pos.mpr ⟨(F i).val, by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hF_verts i]; simp⟩, hfDds⟩⟩
  have h2 := (DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deep_dss_run_n2_n3_on_cover D hv).1
  omega

/-! ### 5A. Small Shared Private Helpers -/

private theorem mem_foldl_push_a1 {α β : Type} (l : List β) (init : Array α)
    (f : Array α → β → Array α)
    (hmono : ∀ (a : Array α) (b : β) (x : α), x ∈ a.toList → x ∈ (f a b).toList) :
    ∀ (x : α), x ∈ init.toList → x ∈ (l.foldl f init).toList := by
  induction l generalizing init with
  | nil => intro x hx; exact hx
  | cons b rest ih =>
    intro x hx; exact ih (f init b) x (hmono init b x hx)

private theorem mem_foldl_step_a1 {α β : Type} (l : List β) (init : Array α)
    (f : Array α → β → Array α)
    (hmono : ∀ (a : Array α) (b : β) (x : α), x ∈ a.toList → x ∈ (f a b).toList)
    {b0 : β} (hb0 : b0 ∈ l) {x : α}
    (hstep : ∀ a : Array α, x ∈ (f a b0).toList) :
    x ∈ (l.foldl f init).toList := by
  induction l generalizing init with
  | nil => cases hb0
  | cons b rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hb0 with rfl | hrest
    · exact mem_foldl_push_a1 rest (f init b0) f hmono x (hstep init)
    · exact ih (f init b) hrest

private theorem option_bind_inv_a1 {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : x.bind f = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem owner_mem_bnd_a1 {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (pos : Fin B0) :
    D.boundary.owner (E.blocks pos).startIdx ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D :=
  D.boundary.owner_boundary (E.blocks pos).startIdx

private theorem cd_core_mem_shell_a1 {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) :
    CD.core j ∈ ShellSites D :=
  (Finset.mem_sdiff.mp (CD.core_surv j)).1

private theorem cd_step_shell_mem_a1 {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) {v : Fin D.m}
    (hv : v ∈ (CD.step j).shellSites) : v ∈ ShellSites D := by
  have hm : v ∈ E.survivingShell :=
    Finset.mem_toList.mp (CD.shell_perm.mem_iff.mp
      (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_cons_of_mem _ hv⟩))
  exact (Finset.mem_sdiff.mp hm).1

private theorem a1_core_gb_ne_three
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (_hMatch : MatchesK4Family D cert)
    (ha1 : cert.a = 1) (hC2 : CD.c2Count = 0) (hR4 : 4 ≤ CD.R)
    (j : Fin CD.R) (hLp : (CD.core_sig j).isLp = true) :
    CD.gbPrev j ≠ 3 ∧ CD.gbNext j ≠ 3 := by
  have hNePrev : (finRotate CD.R).symm j ≠ j := fun h => by
    have := congrArg (finRotate CD.R) h
    rw [Equiv.apply_symm_apply] at this
    exact finRotate_ne_self (by omega) j this.symm
  have hPrevNLp : (CD.core_sig ((finRotate CD.R).symm j)).isLp = false := by
    cases hb : (CD.core_sig ((finRotate CD.R).symm j)).isLp with
    | false => rfl
    | true => exact (a1_not_both_core_isLp CD ha1 hNePrev ⟨hb, hLp⟩).elim
  have hNeNext : finRotate CD.R j ≠ j := finRotate_ne_self (by omega) j
  have hNextNLp : (CD.core_sig (finRotate CD.R j)).isLp = false := by
    cases hb : (CD.core_sig (finRotate CD.R j)).isLp with
    | false => rfl
    | true => exact (a1_not_both_core_isLp CD ha1 hNeNext ⟨hb, hLp⟩).elim
  constructor
  · unfold K4CorridorDecomp.gbPrev
    cases hst : CD.step ((finRotate CD.R).symm j) with
    | directSSO _ =>
      simp only [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbToNext, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.gbR,
        ha1, hPrevNLp, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
      split_ifs <;> decide
    | singlePocket _ tipSig _ _ _ _ _ _ =>
      have hTipNLp : tipSig.isLp = false := by
        cases ht : tipSig.isLp with
        | false => rfl
        | true =>
          have := a1_tip_isLp_implies_all_cores_not_isLp CD ha1 _ hst ht j
          rw [hLp] at this; cases this
      simp only [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbToNext, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.gbR,
        ha1, hTipNLp, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
      split_ifs <;> decide
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have hno := a1_no_doublePocket CD hC2 ((finRotate CD.R).symm j)
      rw [hst] at hno; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.isDoublePocket] at hno
  · unfold K4CorridorDecomp.gbNext
    cases hst : CD.step j with
    | directSSO _ =>
      simp only [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbFromPrev, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.gbL,
        ha1, hNextNLp, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
      split_ifs <;> decide
    | singlePocket _ tipSig _ _ _ _ _ _ =>
      have hTipNLp : tipSig.isLp = false := by
        cases ht : tipSig.isLp with
        | false => rfl
        | true =>
          have := a1_tip_isLp_implies_all_cores_not_isLp CD ha1 j hst ht j
          rw [hLp] at this; cases this
      simp only [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbFromPrev, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.gbL,
        ha1, hTipNLp, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
      split_ifs <;> decide
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have hno := a1_no_doublePocket CD hC2 j
      rw [hst] at hno; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.isDoublePocket] at hno

private theorem a1_gb_in_gbs
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (_hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (ha1 : (materializeK4SliceCert env pi1 entries).a = 1)
    (hC2 : CD.c2Count = 0) :
    ∀ j : Fin CD.R, CD.gbPrev j ∈ env.gbs.toList ∧ CD.gbNext j ∈ env.gbs.toList := by
  have hwf := (initSliceEnv_wf hcache hinit).1
  have hpa1 : env.p.a = 1 := by rw [hwf.p_a_eq]; exact ha1
  have hGbsEq : env.gbs = #[0, 1, 3] := by
    rw [(initSliceEnv_extra_fields hinit).2.2.2.2.2.2.2.2.1]
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildGbs; simp [hpa1]
  have hGbLMem (sig : K4ShellSig) : sig.gbL 1 ∈ [0, 1, 3] := by
    unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.gbL; simp only [beq_self_eq_true, ↓reduceIte]
    split_ifs <;> simp
  have hGbRMem (sig : K4ShellSig) : sig.gbR 1 ∈ [0, 1, 3] := by
    unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.gbR; simp only [beq_self_eq_true, ↓reduceIte]
    split_ifs <;> simp
  intro j; rw [hGbsEq]
  constructor
  · unfold K4CorridorDecomp.gbPrev
    cases hst : CD.step ((finRotate CD.R).symm j) with
    | directSSO _ =>
      simp only [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbToNext, ha1]; exact hGbRMem _
    | singlePocket _ tipSig _ _ _ _ _ _ =>
      simp only [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbToNext, ha1]; exact hGbRMem _
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have hno := a1_no_doublePocket CD hC2 ((finRotate CD.R).symm j)
      rw [hst] at hno; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.isDoublePocket] at hno
  · unfold K4CorridorDecomp.gbNext
    cases hst : CD.step j with
    | directSSO _ =>
      simp only [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbFromPrev, ha1]; exact hGbLMem _
    | singlePocket _ tipSig _ _ _ _ _ _ =>
      simp only [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbFromPrev, ha1]; exact hGbLMem _
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have hno := a1_no_doublePocket CD hC2 j
      rw [hst] at hno; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.isDoublePocket] at hno

private theorem a1_core_xb_le_one_of_d2
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (hMatch : MatchesK4Family D cert)
    (hDdsNodup : ∀ j : Fin CD.R, (CD.ddsVerts j).Nodup)
    (hd2 : cert.d = 2) (j : Fin CD.R) :
    (CD.core_sig j).xb ≤ 1 := by
  have hCard : (CD.ddsVerts j).toFinset.card ≤ (DeepSites D).card :=
    Finset.card_le_card fun v hv => CD.ddsVerts_mem j v (List.mem_toFinset.mp hv)
  rw [List.toFinset_card_of_nodup (hDdsNodup j), CD.ddsVerts_len j,
    DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_card, hMatch.d_eq, hd2] at hCard
  rw [CD.core_xb_eq j]; omega

/-- **Minimal Genuine Slice-Parameter Bounds (`a = 1`)**:
captures ONLY the genuine per-slice finite-cutoff parameters on real `a = 1` slices
(`gMax`, `gLpMax`, `s1gMax`, `gLpMax + 2 ≤ B0` — verified `67/67` on `FlowDuality/Part00..19` —
`reg`, `degDMin`/`degDMax`/`degCap`, `singleMode` when `e1 + e2 = 1`, and `intCore` when `useIc = 1`).
Structural/combinatorial clauses (`xb ≤ 1` when `d = 2`, `gbPrev/gbNext ≠ 3`, `gb_in_gbs`,
`no_doublePocket`, `tipSig.isLp → ¬core.isLp`, `corridor_tau_bnd`, `condC_domain`) are all
discharged unconditionally in `k4AutoParamsDomain_a1`. -/
structure K4SliceParamBoundsA1
    (D : RadialStrictVoronoiCover 30 radius) (cert : K4SliceCert)
    (E : K4ExcisedComplex D cert.B0) (env : SliceEnv) (entries : List Fc6PortEntry)
    (CD : K4CorridorDecomp D cert E) : Prop where
  gLp_span : env.p.gLpMax + 2 ≤ cert.B0
  core_g_le : ∀ j : Fin CD.R, (CD.core_sig j).isLp = false → (CD.core_sig j).g ≤ env.p.gMax
  core_gLp_le : ∀ j : Fin CD.R, (CD.core_sig j).isLp = true →
    (CD.core_sig j).gL + (CD.core_sig j).gR ≤ env.p.gLpMax
  reg_ok : env.p.reg = 0 → ∀ j : Fin CD.R, 1 ≤ (CD.core_sig j).xb
  singlePocket_bounds : ∀ j : Fin CD.R, match CD.step j with
    | .singlePocket _ tipSig _ _ _ _ _ _ =>
        (tipSig.isLp = false → tipSig.g ≤ min env.p.gMax env.p.s1gMax) ∧
        (tipSig.isLp = true →
          tipSig.gL + tipSig.gR ≤ env.p.gLpMax ∧
          (env.c.e1 = 0 → env.c.e2 = 0 → 1 + tipSig.gL + tipSig.gR ≤ env.p.s1gMax + 1))
    | _ => True
  deep_deg_bounds : ∀ v ∈ DeepSites D,
    env.p.degDMin ≤ siteDegree D v ∧
    4 ≤ env.p.degCap ∧
    (cert.d ≥ 2 → env.p.degDMin ≤ env.p.degCap) ∧
    (env.p.degDMax > 0 → min (siteDegree D v) env.p.degCap ≤ env.p.degDMax) ∧
    (cert.d = 1 → siteDegree D v ≤ (if env.p.degDMax > 0 then env.p.degDMax else min env.c.K env.p.degCap)) ∧
    (cert.d = 1 → env.p.pruneD1 = true →
      onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList) ∧
    (cert.d ≥ 2 → deepBranchCount D v = 0 →
      onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList ∧
      (env.tauAllIdx.getOpt (onlineDeepVKeyOf D env.p env.c.d v)).isSome)
  intCore_domain : cert.useIntCore = true →
    ∃ (r : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ICRow) (e : Fin cert.d ≃ DeepSites D),
      r ∈ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.intCoreItems env ∧
      r.fv = (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card ∧
      r.toIntCoreTuple ∉ cert.exclCoreTuples ∧
      (∀ i : Fin cert.d,
        r.taus.getD i.val default = onlineDeepVKeyOf D env.p env.c.d (e i).val ∧
        r.tVec.getD i.val 0 = deepDssCount D (e i).val ∧
        r.bVec.getD i.val 0 = deepBranchCount D (e i).val) ∧
      List.Perm (r.dddFs.toList.map env.faceSlotOf)
        ((DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).toList.map (DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.onlineDddSlotOf D env)) ∧
      (cert.mTau = true → ∀ v ∈ DeepSites D, ∀ isXb0 : Bool,
        (if isXb0 then 2 else 1) ≤ deepDssCount D v →
        (onlineAutomatonSchema env entries).mAlphaIdxOf (onlineDeepTauOf D env v) isXb0 <
          cert.mAlphaList.size ∧
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mAlphaAdmissible env.p.degCap
          ((onlineAutomatonSchema env entries).mAlphaIdxOf (onlineDeepTauOf D env v) isXb0) r = true)

/-- **Full `K4AutoParamsDomain` Constructor (`a = 1`)**:
discharges ALL structural/combinatorial clauses (`xb ≤ 1` when `d = 2`, `gbPrev/gbNext ≠ 3`,
`gb_in_gbs`, `no_doublePocket`, `tipSig.isLp → ¬core.isLp`, `deep_tau_mem` including
`d = 1 ∧ degDMin > degCap`, `corridor_tau_bnd`, and `condC_domain` with
`deepShellSites ⊆ E.survivingShell` of card `cert.K`) from `K4SliceParamBoundsA1`.
Covers all `67/67` real `a = 1` slices in `FlowDuality/Part00..19`. -/
theorem k4AutoParamsDomain_a1
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (ha1 : (materializeK4SliceCert env pi1 entries).a = 1)
    (hC2 : CD.c2Count = 0)
    (hR4 : 4 ≤ CD.R)
    (hDdsNodup : ∀ j : Fin CD.R, (CD.ddsVerts j).Nodup)
    (hCm4 : ∀ i : Fin (materializeK4SliceCert env pi1 entries).B0, Leaf4Cm4WellFormed E i)
    (hLeafEq : E.excisedLeafSites.card = (materializeK4SliceCert env pi1 entries).a)
    (hSigInv :
      (∀ j : Fin CD.R,
        ((CD.core_sig j).isLp = false → (CD.core_sig j).gL = 0 ∧ (CD.core_sig j).gR = 0) ∧
        ((CD.core_sig j).isLp = true → (CD.core_sig j).g = 0 ∧
          (CD.coreFanBnds j).getD (CD.core_sig j).gL (CD.coreStartPos j) ∈
            Finset.univ.filter (fun i => isLeafBlock (E.blocks i) = true))) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ fanB _ =>
            tipSig.xb = 0 ∧
            (tipSig.isLp = false → tipSig.gL = 0 ∧ tipSig.gR = 0) ∧
            (tipSig.isLp = true → tipSig.g = 0 ∧
              fanB.getD tipSig.gL (CD.stepStartPos j) ∈
                Finset.univ.filter (fun i => isLeafBlock (E.blocks i) = true))
        | _ => True))
    (hPB : K4SliceParamBoundsA1 D (materializeK4SliceCert env pi1 entries) E env entries CD) :
    K4AutoParamsDomain D (materializeK4SliceCert env pi1 entries) E env entries CD := by
  let cert := materializeK4SliceCert env pi1 entries
  obtain ⟨hwf, _, _, _, hpEq, _, _, _, hdEq, _, _, _, _, hfHiEq, _, _, _, _, _, _⟩ :=
    initSliceEnv_wf hcache hinit
  obtain ⟨_, _, _, _, hTauBndEq, _, _, hTauAllEq, _, _⟩ := initSliceEnv_extra_fields hinit
  have hca1 : env.c.a = 1 := ha1
  have hpa1 : env.p.a = 1 := by rw [hwf.p_a_eq]; exact ha1
  have hpd_eq : env.p.d = cert.d := by rw [hpEq]; exact hdEq.symm
  have hpfHi_eq : env.p.fHi = env.c.fHi := by rw [hpEq]; exact hfHiEq.symm
  have hKSurv : E.survivingShell.card = env.c.K := by
    have hs : E.survivingShell.card + E.excisedLeafSites.card = (ShellSites D).card := by
      have h := Finset.card_sdiff_add_card_inter (ShellSites D) E.excisedLeafSites
      rw [Finset.inter_eq_right.mpr (excisedLeafSites_subset_shell E)] at h
      exact h
    rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_card, hMatch.K_eq, hLeafEq] at hs
    exact Nat.add_right_cancel hs
  have hTauBnd_mem : ∀ deg : ℕ, env.p.degDMin ≤ deg → 4 ≤ env.p.degCap →
      (env.c.d ≥ 2 → env.p.degDMin ≤ env.p.degCap) →
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 tD (min deg env.p.degCap) ∈ env.tauBnd.toList := by
    intro deg hdeg hcap4 hd2cap
    rw [hTauBndEq]
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildTauBnd
    have hpd_c : env.p.d = env.c.d := hpd_eq
    have hlo_le : (if env.p.a == 1 then (if env.p.d == 1 then min env.p.degDMin env.p.degCap
        else env.p.degDMin) else 4) ≤ min deg env.p.degCap := by
      simp only [hpa1, beq_self_eq_true, ↓reduceIte]
      by_cases hd1 : env.p.d = 1
      · simp only [hd1, beq_self_eq_true, ↓reduceIte]; omega
      · have hd1F : (env.p.d == 1) = false := beq_false_of_ne hd1
        have hd0 : env.c.d ≠ 0 := by
          intro h0
          have hne : (DeepSites D).Nonempty := by
            have := CD.deepLeft_mem ⟨0, CD.hR_pos⟩; exact ⟨_, this⟩
          have hpos : 0 < (DeepSites D).card := Finset.card_pos.mpr hne
          rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_card, hMatch.d_eq] at hpos
          change 0 < env.c.d at hpos; omega
        simp only [hd1F, Bool.false_eq_true, ↓reduceIte]
        have := hd2cap (by omega)
        omega
    have hnotLt : ¬ env.p.degCap < (if env.p.a == 1 then
        (if env.p.d == 1 then min env.p.degDMin env.p.degCap else env.p.degDMin) else 4) := by
      have : min deg env.p.degCap ≤ env.p.degCap := Nat.min_le_right _ _; omega
    simp only [hnotLt, ↓reduceIte, Array.toList_map, List.mem_map, List.mem_range]
    refine ⟨min deg env.p.degCap - (if env.p.a == 1 then
        (if env.p.d == 1 then min env.p.degDMin env.p.degCap else env.p.degDMin) else 4),
      by have := Nat.min_le_right deg env.p.degCap; omega, by congr 1; omega⟩
  have hTauAll_of_tauBnd : ∀ (v : Fin D.m) (hv : v ∈ DeepSites D),
      (env.c.d = 1 ∨ 0 < deepBranchCount D v) →
      onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList := by
    intro v hv hbd
    have hpart := DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deep_dss_run_n2_n3_on_cover D hv
    have hDB := hPB.deep_deg_bounds v hv
    by_cases hpr : (env.p.d == 1 && env.p.pruneD1) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hpr
      exact hDB.2.2.2.2.2.1 (hpd_eq ▸ hpr.1) hpr.2
    · rw [hTauAllEq]
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tauAllOf
      simp only [hpr, Bool.false_eq_true, ↓reduceIte, Array.toList_append, List.mem_append]
      left
      have hvkEq : onlineDeepVKeyOf D env.p env.c.d v =
          mkV1 tD (min (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.siteDegree D v) env.p.degCap) := by
        unfold onlineDeepVKeyOf; simp only [hbd, ↓reduceIte, hpart.2.2.1]
      rw [hvkEq, ← hTauBndEq]
      exact hTauBnd_mem _ hDB.1 hDB.2.1 hDB.2.2.1
  refine {
    core_sig_bounds := fun j => by
      refine ⟨fun _ hpd2 => a1_core_xb_le_one_of_d2 CD hMatch hDdsNodup (hpd_eq ▸ hpd2) j,
        fun hNLp => ⟨hPB.core_g_le j hNLp, ((hSigInv.1 j).1 hNLp).1, ((hSigInv.1 j).1 hNLp).2⟩,
        fun hLp => ?_,
        fun hreg => by simp only [hpa1, ↓reduceIte]; exact hPB.reg_ok hreg j⟩
      have hGb := a1_core_gb_ne_three CD hMatch ha1 hC2 hR4 j hLp
      have hgLR := hPB.core_gLp_le j hLp
      have hspan := hPB.gLp_span
      exact ⟨((hSigInv.1 j).2 hLp).1, hgLR, by omega, ((hSigInv.1 j).2 hLp).2, hGb.1, hGb.2⟩
    gb_in_gbs := a1_gb_in_gbs hcache hinit D E CD hMatch ha1 hC2
    a1_singleMode_ok := fun ha0 => by omega
    step_bounds := fun j => by
      have hS1B := hPB.singlePocket_bounds j
      have hS1I := hSigInv.2 j
      cases hst : CD.step j with
      | directSSO _ =>
        exact fun _ => a1_not_both_core_isLp CD ha1 (finRotate_ne_self (by omega) j).symm
      | singlePocket tip tipSig fSss fL fR fanF fanB fanP =>
        rw [hst] at hS1B hS1I
        refine ⟨fun _ => a1_not_both_core_isLp CD ha1 (finRotate_ne_self (by omega) j).symm,
          hS1I.1,
          fun hNLp => ⟨hS1B.1 hNLp, (hS1I.2.1 hNLp).1, (hS1I.2.1 hNLp).2,
            fun h0 => by omega,
            fun ha0 => by omega⟩,
          fun hLp => ?_⟩
        have hAllNot := a1_tip_isLp_implies_all_cores_not_isLp CD ha1 j hst hLp
        have hgLR := (hS1B.2 hLp).1
        have hspan := hPB.gLp_span
        exact ⟨hca1, (hS1I.2.2 hLp).1, hgLR, by omega,
          by rw [hAllNot j]; decide, by rw [hAllNot (finRotate CD.R j)]; decide,
          (hS1B.2 hLp).2, (hS1I.2.2 hLp).2⟩
      | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        have hno := a1_no_doublePocket CD hC2 j
        rw [hst] at hno; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.isDoublePocket] at hno
    deep_tau_mem := fun v hv => by
      by_cases hbd : env.c.d = 1 ∨ 0 < deepBranchCount D v
      · exact hTauAll_of_tauBnd v hv hbd
      · push Not at hbd
        have hdPos : 1 ≤ env.c.d := by
          change 1 ≤ cert.d
          rw [← hMatch.d_eq, ← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_card]
          exact Finset.card_pos.mpr ⟨v, hv⟩
        exact ((hPB.deep_deg_bounds v hv).2.2.2.2.2.2 (show cert.d ≥ 2 by change env.c.d ≥ 2; omega)
          (by omega)).1
    corridor_tau_bnd := fun j v hvMem => by
      have hvD : v ∈ DeepSites D := CD.ddsVerts_mem j v hvMem
      have hpart := DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deep_dss_run_n2_n3_on_cover D hvD
      have hDB := hPB.deep_deg_bounds v hvD
      have hbd : env.c.d = 1 ∨ 0 < deepBranchCount D v := by
        rcases CD.deep_euler with hd1 | ⟨_, hDeepDegPos⟩
        · exact Or.inl hd1
        · right
          obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hvMem
          have hlen := CD.ddsVerts_len j
          by_cases h0 : (CD.ddsChain j).length = 0
          · have hr0 : r = 0 := by omega
            subst hr0
            have hlast := CD.ddsVerts_last j
            have hget0 : (CD.ddsVerts j)[0]'hr = CD.deepRight j := by
              rw [List.getLast?_eq_getElem?, show (CD.ddsVerts j).length - 1 = 0 by omega,
                List.getElem?_eq_getElem hr] at hlast
              exact Option.some.inj hlast
            have hadj : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent D.center
                (CD.deepRight j) (CD.core j) := by
              have hne : CD.deepRight j ≠ CD.core j := fun h =>
                Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D)
                  (cd_core_mem_shell_a1 CD j) (h ▸ CD.deepRight_mem j)
              exact DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (CD.dssFace j) hne
                (by rw [CD.dssFace_verts j]; simp) (by rw [CD.dssFace_verts j]; simp)
            rw [hget0]
            exact deepBranchCount_pos_of_shell_adj_a1 D (CD.deepRight_mem j)
              (cd_core_mem_shell_a1 CD j) hadj (hDeepDegPos _ (CD.deepRight_mem j))
          · have hfc : ∃ f ∈ DiskCovering.N30.Lower.Residual.FlowDuality.Realization.ddsFaces D, (CD.ddsVerts j)[r]'hr ∈ f.val := by
              by_cases hrl : r < (CD.ddsChain j).length
              · refine ⟨(CD.ddsChain j)[r]'hrl, ?_, by rw [CD.ddsChain_face_verts j r hrl]; simp⟩
                exact Finset.mem_toList.mp (CD.dds_perm.mem_iff.mp
                  (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.getElem_mem hrl⟩))
              · have hrl' : r - 1 < (CD.ddsChain j).length := by omega
                have hEqIdx : r - 1 + 1 = r := by omega
                refine ⟨(CD.ddsChain j)[r - 1]'hrl', ?_, ?_⟩
                · exact Finset.mem_toList.mp (CD.dds_perm.mem_iff.mp
                    (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.getElem_mem hrl'⟩))
                · rw [CD.ddsChain_face_verts j (r - 1) hrl']; simp [hEqIdx]
            obtain ⟨f, hfDds, hvf⟩ := hfc
            have hpos : 0 < DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDdsCount D ((CD.ddsVerts j)[r]'hr) :=
              Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvf⟩, hfDds⟩⟩
            omega
      have hvkEq : onlineDeepVKeyOf D env.p env.c.d v =
          mkV1 tD (min (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.siteDegree D v) env.p.degCap) := by
        unfold onlineDeepVKeyOf; simp only [hbd, ↓reduceIte, hpart.2.2.1]
      rw [hvkEq]
      exact hTauBnd_mem _ hDB.1 hDB.2.1 hDB.2.2.1
    condC_domain := fun hIcF v hv => by
      have hdeg4 : 4 ≤ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.siteDegree D v :=
        DiskCovering.N30.Lower.Geometry.GraphTopology.interior_degree_ge_four D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hv)
      have hpart := DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deep_dss_run_n2_n3_on_cover D hv
      have hDB := hPB.deep_deg_bounds v hv
      have hCB := deep_counts_bounds D hv
      have hUseIcF : env.c.useIc = false := hIcF
      -- Key `a = 1` bound: deep neighbors in `ShellSites` lie in `deepShellSites ⊆ E.survivingShell` of card `K`.
      have hK_bound : deepDssCount D v + deepBranchCount D v ≤ env.c.K := by
        have hSub : neighbors D.center v \ DeepSites D ⊆ E.survivingShell := by
          classical
          intro w hw
          obtain ⟨hwN, hwND⟩ := Finset.mem_sdiff.mp hw
          have hadj := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hwN
          have hwNotB : w ∉ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D := fun hwB =>
            ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_DeepSites_iff D v).mp hv).2 w hwB hadj
          have hwInt := (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mpr hwNotB
          have hwSh : w ∈ ShellSites D := by
            by_contra hwNS
            exact hwND ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_DeepSites_iff D w).mpr
              ⟨hwInt, fun u huB hwu => hwNS ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_ShellSites_iff D w).mpr
                ⟨hwInt, u, huB, hwu⟩)⟩)
          exact deepShellSites_subset_survivingShell E hCm4
            (Finset.mem_filter.mpr ⟨hwSh, v, hv, hadj.symm⟩)
        have hc := Finset.card_le_card hSub
        rw [hKSurv] at hc
        have hDiffCard : (neighbors D.center v \ DeepSites D).card +
            (neighbors D.center v ∩ DeepSites D).card = (neighbors D.center v).card :=
          Finset.card_sdiff_add_card_inter _ _
        change (neighbors D.center v \ DeepSites D).card + DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree D v =
          DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.siteDegree D v at hDiffCard
        omega
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.condCItems
      rw [hUseIcF]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hd1 : env.c.d = 1
      · simp only [hd1, beq_self_eq_true, ↓reduceIte, List.mem_map, List.mem_range]
        have hdd0 : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree D v = 0 := by
          have := hCB.2; rw [hMatch.d_eq] at this; change DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree D v + 1 ≤ env.c.d at this; omega
        have hb0 : deepBranchCount D v = 0 := by omega
        have hr0 : deepDddCount D v = 0 := by omega
        have htEq : deepDssCount D v = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.siteDegree D v := by omega
        have hhi := hDB.2.2.2.2.1 hd1
        have hlo := hDB.1
        refine ⟨DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.siteDegree D v - env.p.degDMin, by omega, ?_⟩
        have hsum : env.p.degDMin + (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.siteDegree D v - env.p.degDMin) =
            DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.siteDegree D v := by omega
        rw [hsum, htEq, hb0, hr0]
        congr 1
        unfold onlineDeepVKeyOf; simp [htEq, hb0, hr0]
      · have hd1F : (env.c.d == 1) = false := beq_false_of_ne hd1
        simp only [hd1F, Bool.false_eq_true, ↓reduceIte, Array.toList_filterMap, List.mem_filterMap]
        have hd_eq : DiskCovering.N30.Lower.Geometry.GraphTopology.deepCount D = env.c.d := hMatch.d_eq
        have hd2 : 2 ≤ env.c.d := by
          have : 1 ≤ DiskCovering.N30.Lower.Geometry.GraphTopology.deepCount D := by
            rw [← DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_card]; exact Finset.card_pos.mpr ⟨v, hv⟩
          omega
        have hr_le_fHi : deepDddCount D v ≤ env.c.fHi :=
          le_trans (Finset.card_le_card fun f hf => (Finset.mem_filter.mp hf).2) hMatch.f_le
        have hPushMem : ∀ {α : Type} (a : Array α) (y z : α), z ∈ a.toList → z ∈ (a.push y).toList :=
          fun a y z hz => Array.mem_toList_iff.mpr (Array.mem_push.mpr (Or.inl (Array.mem_toList_iff.mp hz)))
        by_cases hb0 : deepBranchCount D v = 0
        · have hddPos : 1 ≤ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree D v := by
            rcases CD.deep_euler with h | ⟨_, hPos⟩
            · exact (hd1 h).elim
            · exact hPos v hv
          have ht0 : deepDssCount D v = 0 := by
            by_contra hne
            obtain ⟨f, hf⟩ := Finset.card_pos.mp (by omega : 0 < deepDssCount D v)
            have hfDss : f ∈ DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dssFaces D := (Finset.mem_filter.mp hf).2
            have hvf : v ∈ f.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
            have hcard1 : (f.val ∩ DeepSites D).card = 1 := (Finset.mem_filter.mp hfDss).2
            have hfSdiff : (f.val \ DeepSites D).card = 2 := by
              have h1 := Finset.card_sdiff_add_card_inter f.val (DeepSites D)
              have h3 : f.val.card = 3 := D.face_card f; omega
            obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (f.val \ DeepSites D).card)
            obtain ⟨hsf, hsND⟩ := Finset.mem_sdiff.mp hs
            have hadj := DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D f
              (show v ≠ s from fun h => hsND (h ▸ hv)) hvf hsf
            have hsNotB : s ∉ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D := fun hsB =>
              ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_DeepSites_iff D v).mp hv).2 s hsB hadj
            have hsInt := (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D s).mpr hsNotB
            have hsSh : s ∈ ShellSites D := by
              by_contra hsNS
              exact hsND ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_DeepSites_iff D s).mpr
                ⟨hsInt, fun u huB hsu => hsNS ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_ShellSites_iff D s).mpr
                  ⟨hsInt, u, huB, hsu⟩)⟩)
            have := deepBranchCount_pos_of_shell_adj_a1 D hv hsSh hadj hddPos
            omega
          have hrEq : deepDddCount D v = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.siteDegree D v := by omega
          have hrLtD : deepDddCount D v < env.c.d := by have := hCB.2; omega
          have hfHi4 : 4 ≤ env.c.fHi := by omega
          have hInTup : (mkV1 tDi (deepDddCount D v), 0, 0, deepDddCount D v) ∈
              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.legalTbrTuples env.c.d env.c.K env.p.degCap env.c.fHi).toList := by
            unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.legalTbrTuples
            have hmono3 : ∀ (a : Array _) (b : ℕ) (x : _), x ∈ a.toList →
                x ∈ ((List.range (min (env.c.d - (1 + b)) (env.c.fHi + 1))).foldl (init := a) fun acc2 r =>
                  (List.range (env.c.K + 1)).foldl (init := acc2) fun acc3 t =>
                    let deg := t + 2 * (1 + b) + r
                    if deg < 4 then acc3 else acc3.push (mkV1 tD (min deg env.p.degCap), t, 1 + b, r)).toList := by
              intro a b x hx
              apply mem_foldl_push_a1 _ a _ (fun a2 r2 y hy => ?_) x hx
              exact mem_foldl_push_a1 _ a2 _ (fun a3 t3 z hz => by
                dsimp only; split_ifs
                · exact hz
                · exact hPushMem a3 _ z hz) y hy
            apply mem_foldl_push_a1 _ _ _ hmono3
            simp only [hfHi4, ↓reduceIte, show 4 < min env.c.d (env.c.fHi + 1) by omega]
            refine mem_foldl_step_a1 _ #[] _ (fun a dr z hz => hPushMem a _ z hz)
              (b0 := deepDddCount D v - 4) (List.mem_range.mpr (by omega)) (fun a => ?_)
            rw [show 4 + (deepDddCount D v - 4) = deepDddCount D v by omega]
            exact Array.mem_toList_iff.mpr (Array.mem_push.mpr (Or.inr rfl))
          refine ⟨(mkV1 tDi (deepDddCount D v), 0, 0, deepDddCount D v), hInTup, ?_⟩
          have hvkEq : onlineDeepVKeyOf D env.p env.c.d v =
              DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.capTau env.p.degCap (mkV1 tDi (deepDddCount D v)) := by
            unfold onlineDeepVKeyOf; simp [hd1, hb0]
          have hSome := (hDB.2.2.2.2.2.2 hd2 hb0).2
          rw [hvkEq] at hSome
          have hMaxOk : (env.p.degDMax == 0 ||
              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.capTau env.p.degCap (mkV1 tDi (deepDddCount D v))).a0 ≤ env.p.degDMax) = true := by
            by_cases h0 : env.p.degDMax = 0
            · simp [h0]
            · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
              right
              have hle := hDB.2.2.2.1 (by omega)
              unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.capTau
              by_cases hgt : deepDddCount D v > env.p.degCap
              · simp [mkV1, hgt]; omega
              · simp [mkV1, hgt]; omega
          have hltF : ¬ (mkV1 tDi (deepDddCount D v)).a0 < env.p.degDMin := by
            show ¬ deepDddCount D v < env.p.degDMin; omega
          change (if (mkV1 tDi (deepDddCount D v)).tag == tD then _ else
            if (mkV1 tDi (deepDddCount D v)).a0 < env.p.degDMin then none else
              let tc := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.capTau env.p.degCap (mkV1 tDi (deepDddCount D v))
              if (env.tauAllIdx.getOpt tc).isSome && (env.p.degDMax == 0 || tc.a0 ≤ env.p.degDMax) then
                some (tc, 0, 0, deepDddCount D v) else none) = _
          rw [show ((mkV1 tDi (deepDddCount D v)).tag == tD) = false from rfl]
          simp only [Bool.false_eq_true, ↓reduceIte, hltF, hSome, hMaxOk, Bool.and_self,
            Option.some.injEq, Prod.mk.injEq]
          exact ⟨hvkEq.symm, ht0.symm, hb0.symm, trivial⟩
        · have hbPos : 1 ≤ deepBranchCount D v := by omega
          have hInTup : (mkV1 tD (min (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.siteDegree D v) env.p.degCap),
              deepDssCount D v, deepBranchCount D v, deepDddCount D v) ∈
              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.legalTbrTuples env.c.d env.c.K env.p.degCap env.c.fHi).toList := by
            unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.legalTbrTuples
            simp only [show 1 < env.c.d by omega, ↓reduceIte]
            have hmonoB : ∀ (a : Array _) (b : ℕ) (x : _), x ∈ a.toList →
                x ∈ ((List.range (min (env.c.d - (1 + b)) (env.c.fHi + 1))).foldl (init := a) fun acc2 r =>
                  (List.range (env.c.K + 1)).foldl (init := acc2) fun acc3 t =>
                    let deg := t + 2 * (1 + b) + r
                    if deg < 4 then acc3 else acc3.push (mkV1 tD (min deg env.p.degCap), t, 1 + b, r)).toList := by
              intro a b x hx
              apply mem_foldl_push_a1 _ a _ (fun a2 r2 y hy => ?_) x hx
              exact mem_foldl_push_a1 _ a2 _ (fun a3 t3 z hz => by
                dsimp only; split_ifs
                · exact hz
                · exact hPushMem a3 _ z hz) y hy
            refine mem_foldl_step_a1 _ _ _ hmonoB (b0 := deepBranchCount D v - 1)
              (List.mem_range.mpr (by omega)) (fun a1 => ?_)
            have hb1 : 1 + (deepBranchCount D v - 1) = deepBranchCount D v := by omega
            simp only [hb1]
            have hmonoR : ∀ (a2 : Array _) (r2 : ℕ) (y : _), y ∈ a2.toList →
                y ∈ ((List.range (env.c.K + 1)).foldl (init := a2) fun acc3 t =>
                  let deg := t + 2 * deepBranchCount D v + r2
                  if deg < 4 then acc3 else acc3.push (mkV1 tD (min deg env.p.degCap), t, deepBranchCount D v, r2)).toList := by
              intro a2 r2 y hy
              exact mem_foldl_push_a1 _ a2 _ (fun a3 t3 z hz => by
                dsimp only; split_ifs
                · exact hz
                · exact hPushMem a3 _ z hz) y hy
            refine mem_foldl_step_a1 _ a1 _ hmonoR (b0 := deepDddCount D v)
              (List.mem_range.mpr (by omega)) (fun a2 => ?_)
            refine mem_foldl_step_a1 _ a2 _ (fun a3 t3 z hz => by
              dsimp only; split_ifs
              · exact hz
              · exact hPushMem a3 _ z hz) (b0 := deepDssCount D v)
              (List.mem_range.mpr (by omega)) (fun a3 => ?_)
            dsimp only
            rw [hpart.2.2.1.symm, ite_eq_right (show ¬ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.siteDegree D v < 4 by omega)]
            exact Array.mem_toList_iff.mpr (Array.mem_push.mpr (Or.inr rfl))
          refine ⟨(mkV1 tD (min (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.siteDegree D v) env.p.degCap),
              deepDssCount D v, deepBranchCount D v, deepDddCount D v), hInTup, ?_⟩
          have hd2cap := hDB.2.2.1 hd2
          have hnotLow : ¬ min (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.siteDegree D v) env.p.degCap < env.p.degDMin := by omega
          have hCondF : (decide (min (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.siteDegree D v) env.p.degCap < env.p.degDMin) ||
              (decide (env.p.degDMax > 0) &&
                decide (min (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.siteDegree D v) env.p.degCap > env.p.degDMax))) = false := by
            simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt]
            refine ⟨hnotLow, ?_⟩
            by_cases hp : 0 < env.p.degDMax
            · exact Or.inr (by have := hDB.2.2.2.1 hp; omega)
            · exact Or.inl hp
          have hvkEq : onlineDeepVKeyOf D env.p env.c.d v =
              mkV1 tD (min (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.siteDegree D v) env.p.degCap) := by
            unfold onlineDeepVKeyOf
            simp only [show env.c.d = 1 ∨ 0 < deepBranchCount D v from Or.inr (by omega),
              ↓reduceIte, hpart.2.2.1]
          change (if (mkV1 tD (min (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.siteDegree D v) env.p.degCap)).tag == tD then
            if (mkV1 tD (min (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.siteDegree D v) env.p.degCap)).a0 < env.p.degDMin ||
               (env.p.degDMax > 0 &&
                 (mkV1 tD (min (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.siteDegree D v) env.p.degCap)).a0 > env.p.degDMax) then none
            else some (mkV1 tD (min (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.siteDegree D v) env.p.degCap),
              deepDssCount D v, deepBranchCount D v, deepDddCount D v) else _) = _
          rw [show ((mkV1 tD (min (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.siteDegree D v) env.p.degCap)).tag == tD) = true from rfl]
          simp only [↓reduceIte]
          have hCF : ((mkV1 tD (min (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.siteDegree D v) env.p.degCap)).a0 < env.p.degDMin ||
              (env.p.degDMax > 0 &&
                (mkV1 tD (min (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.siteDegree D v) env.p.degCap)).a0 > env.p.degDMax)) = false :=
            hCondF
          rw [hCF]; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true]
          exact hvkEq.symm
    intCore_domain := hPB.intCore_domain
  }

/-! ## Section 6: `K4CorridorGeomDataA1`, Full `a = 1` Key Labeling & `k4OnlineKeyLabeling_a1` -/

/-- Exact CCW face-orientation and leaf-pad-apex invariants of a canonicalized `a = 1`
corridor decomposition `CD` (mirroring `FlowDuality.FrontendWiring.K4CorridorGeomData`, with the
`gL`-index offset skipping the excised leaf pad block on `isLp = true` fans). -/
structure K4CorridorGeomDataA1 (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) (E : K4ExcisedComplex D cert.B0)
    (CD : K4CorridorDecomp D cert E) : Prop where
  hR4 : 4 ≤ CD.R
  hB0_ge3 : 3 ≤ cert.B0
  coreFanFaces_ordered : ∀ (j : Fin CD.R) (t : Nat) (hf : t < (CD.coreFanFaces j).length),
    let s := CD.core_sig j
    let bIdx := if s.isLp && s.gL ≤ t then t + 1 else t
    ∃ hb : bIdx < (CD.coreFanBnds j).length,
      let b := (CD.coreFanBnds j)[bIdx]'hb
      let u := D.boundary.owner (E.blocks b).startIdx
      let v := D.boundary.owner (E.blocks (finRotate cert.B0 b)).startIdx
      directedEdges (positiveTriangle ((CD.coreFanFaces j)[t]'hf)) =
        {(u, v), (v, CD.core j), (CD.core j, u)}
  core_leaf_apex : ∀ j : Fin CD.R, (CD.core_sig j).isLp = true →
    let b := (CD.coreFanBnds j).getD (CD.core_sig j).gL (CD.coreStartPos j)
    match E.blocks b with
    | .leaf4 lf _ => lf.p = CD.core j
    | .leaf4Cm4 _ _ _ _ padV _ _ _ _ _ _ => padV.1 = CD.core j
    | _ => True
  ddsVerts_nodup : ∀ j : Fin CD.R, (CD.ddsVerts j).Nodup
  ddsChain_dir : ∀ (j : Fin CD.R) (r : Nat) (hr : r < (CD.ddsChain j).length),
    let dL := (CD.ddsVerts j)[r]'(by rw [CD.ddsVerts_len j]; omega)
    let dR := (CD.ddsVerts j)[r + 1]'(by rw [CD.ddsVerts_len j]; omega)
    directedEdges (positiveTriangle ((CD.ddsChain j)[r]'hr)) =
      {(CD.core j, dR), (dR, dL), (dL, CD.core j)}
  dssFace_dir : ∀ j : Fin CD.R,
    directedEdges (positiveTriangle (CD.dssFace j)) =
      {(CD.core j, CD.core (finRotate CD.R j)),
       (CD.core (finRotate CD.R j), CD.deepRight j),
       (CD.deepRight j, CD.core j)}
  step_geom : ∀ j : Fin CD.R,
    let s1 := CD.core j
    let s2 := CD.core (finRotate CD.R j)
    let oL := D.boundary.owner (E.blocks (CD.stepStartPos j)).startIdx
    let oR := D.boundary.owner (E.blocks (CD.coreStartPos (finRotate CD.R j))).startIdx
    match CD.step j with
    | .directSSO fSso =>
        directedEdges (positiveTriangle fSso) = {(s2, s1), (s1, oL), (oL, s2)}
    | .singlePocket tip tipSig fSss fSsoL fSsoR fanF fanB _ =>
        directedEdges (positiveTriangle fSss) = {(s2, s1), (s1, tip), (tip, s2)} ∧
        directedEdges (positiveTriangle fSsoL) = {(tip, s1), (s1, oL), (oL, tip)} ∧
        directedEdges (positiveTriangle fSsoR) = {(s2, tip), (tip, oR), (oR, s2)} ∧
        (∀ (t : Nat) (hf : t < fanF.length),
          let bIdx := if tipSig.isLp && tipSig.gL ≤ t then t + 1 else t
          ∃ hb : bIdx < fanB.length,
            let b := fanB[bIdx]'hb
            let u := D.boundary.owner (E.blocks b).startIdx
            let v := D.boundary.owner (E.blocks (finRotate cert.B0 b)).startIdx
            directedEdges (positiveTriangle (fanF[t]'hf)) = {(u, v), (v, tip), (tip, u)}) ∧
        (tipSig.isLp = true →
          let b := fanB.getD tipSig.gL (CD.stepStartPos j)
          match E.blocks b with
          | .leaf4 lf _ => lf.p = tip
          | .leaf4Cm4 _ _ _ _ padV _ _ _ _ _ _ => padV.1 = tip
          | _ => True)
    | .doublePocket .. => True

/-! ### 6A. `cmpVKey` Antisymmetry & `a = 1` Key Definitions -/

private theorem cmpNat_swap_a1 (a b : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpNat b a = (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpNat a b).swap := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpNat
  by_cases h1 : a < b
  · have h2 : ¬ b < a := by omega
    simp [h1, h2, Ordering.swap]
  · by_cases h2 : b < a
    · simp [h1, h2, Ordering.swap]
    · have hab : a = b := by omega
      subst hab; simp [Ordering.swap]

private theorem cmpNat_eq_iff_a1 (a b : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpNat a b = .eq ↔ a = b := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpNat
  split_ifs with h1 h2
  · simp; omega
  · simp; omega
  · simp; omega

private theorem cmpThen_swap_a1 (o1 o2 : Ordering) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpThen o1.swap o2.swap = (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpThen o1 o2).swap := by
  cases o1 <;> cases o2 <;> rfl

private theorem cmpVKey_swap (x y : VKey) :
    cmpVKey y x = (cmpVKey x y).swap := by
  unfold cmpVKey
  have h1 := cmpNat_swap_a1 x.tag y.tag
  have h2 := cmpNat_swap_a1 x.arity y.arity
  have h3 := cmpNat_swap_a1 x.a0 y.a0
  have h4 := cmpNat_swap_a1 x.a1 y.a1
  rw [h1]
  have hor1 : (y.arity == 0 || x.arity == 0) = (x.arity == 0 || y.arity == 0) := Bool.or_comm _ _
  have hor2 : (y.arity == 1 || x.arity == 1) = (x.arity == 1 || y.arity == 1) := Bool.or_comm _ _
  rw [hor1, hor2]
  split_ifs
  · rw [h2, cmpThen_swap_a1]
  · rw [h2, h3, cmpThen_swap_a1, cmpThen_swap_a1]
  · rw [h2, h3, h4, cmpThen_swap_a1, cmpThen_swap_a1, cmpThen_swap_a1]

private theorem cmpVKey_eq_iff_arity1 {x y : VKey}
    (hx : x.arity = 1) (hy : y.arity = 1) (hx1 : x.a1 = 0) (hy1 : y.a1 = 0) :
    cmpVKey x y = .eq ↔ x = y := by
  constructor
  · intro h
    unfold cmpVKey at h
    have hstep (o1 o2 : Ordering) : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpThen o1 o2 = .eq → o1 = .eq ∧ o2 = .eq := by
      cases o1 <;> cases o2 <;> simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpThen]
    have ⟨htag, hrest⟩ := hstep _ _ h
    simp only [hx, hy, Nat.one_ne_zero, beq_iff_eq, Bool.or_self, ↓reduceIte,
      beq_self_eq_true] at hrest
    have ⟨ha0, _⟩ := hstep _ _ hrest
    cases x; cases y
    dsimp only at hx hy hx1 hy1 htag ha0
    have h1 := (cmpNat_eq_iff_a1 _ _).mp htag
    have h2 := (cmpNat_eq_iff_a1 _ _).mp ha0
    subst h1; subst h2; subst hx; subst hy; subst hx1; subst hy1; rfl
  · rintro rfl
    unfold cmpVKey
    simp [hx, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpNat, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpThen]

private theorem onlineDeepVKeyOf_arity_eq_one (D : RadialStrictVoronoiCover 30 radius)
    (p : AutoParams) (d : Nat) (v : Fin D.m) :
    (onlineDeepVKeyOf D p d v).arity = 1 ∧ (onlineDeepVKeyOf D p d v).a1 = 0 := by
  unfold onlineDeepVKeyOf; dsimp only
  split_ifs
  · exact ⟨rfl, rfl⟩
  · unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.capTau; split_ifs <;> exact ⟨rfl, rfl⟩

/-- Directed `(Deep, Deep)` edge key for `a = 1` matching `mkSDDFace 1` (`sgn = +1` when
`t1 < t2`, `-1` when `t1 > t2`, `0` when `t1 = t2`). -/
def ddEdgeKeyA1 (t1 t2 : VKey) : EKey × Int :=
  let lo := if cmpVKey t1 t2 == .gt then t2 else t1
  let hi := if cmpVKey t1 t2 == .gt then t1 else t2
  let sgn : Int := if t1 == t2 then 0 else if cmpVKey t1 t2 == .lt then 1 else -1
  (mkE2 tDD (.vtx lo) (.vtx hi), sgn)

theorem ddEdgeKeyA1_swap {t1 t2 : VKey} (hEq : cmpVKey t1 t2 = .eq → t1 = t2) :
    ddEdgeKeyA1 t2 t1 = (ddEdgeKeyA1 t1 t2).map id (fun s => -s) := by
  unfold ddEdgeKeyA1
  have hsw := cmpVKey_swap t1 t2
  have hbeq : (t2 == t1) = (t1 == t2) := by
    by_cases h : t1 = t2 <;> simp [h, eq_comm]
  rw [hsw, hbeq]
  by_cases he : (t1 == t2) = true
  · have ht : t1 = t2 := beq_iff_eq.mp he; subst ht; simp
  · have hne : t1 ≠ t2 := fun h => he (beq_iff_eq.mpr h)
    cases hc : cmpVKey t1 t2
    · simp [he, Ordering.swap]
    · exact (hne (hEq hc)).elim
    · simp [he, Ordering.swap]

/-- Exact `VKey` on the boundary vertex at local offset `t` inside an `a = 1` fan with
signature `sig` and flanking codes `(gbP, gbN)`. -/
def fanBndVKeyA1_sig (sig : DPState) (gbP gbN t : Nat) : VKey :=
  if !sig.isLp then
    if sig.g = 0 then mkV0 tO5
    else if t = 0 then oSharedLp gbP 1
    else if t = sig.g then oSharedLp 1 gbN
    else mkV0 tO3
  else
    let oA := if sig.gL = 0 then oSharedLp gbP 3 else mkV0 tO_LA
    let oD := if sig.gR = 0 then oSharedLp 3 gbN else mkV0 tO_LD
    if t = 0 then if sig.gL = 0 then oA else oSharedLp gbP 1
    else if t < sig.gL then mkV0 tO3
    else if t = sig.gL then oA
    else if t = sig.gL + 1 then oD
    else if t < sig.gL + 1 + sig.gR then mkV0 tO3
    else oSharedLp 1 gbN

/-- Exact spoke `EKey` `(s, o_t)` inside an `a = 1` fan with signature `sig`. -/
def fanSpokeEkA1_sig (sig : DPState) (gbP gbN t : Nat) : EKey :=
  let ov := fanBndVKeyA1_sig sig gbP gbN t
  if !sig.isLp then
    if sig.g = 0 then mkE1 tSO_ss (.vtx (mkV0 tO5))
    else if t = 0 then mkE1 tSO_L (.vtx ov)
    else if t = sig.g then mkE1 tSO_R (.vtx ov)
    else mkE1 tSO_in (.vtx ov)
  else
    if t = sig.gL then mkE1 tSO_LP_A (.vtx ov)
    else if t = sig.gL + 1 then mkE1 tSO_LP_D (.vtx ov)
    else if t = 0 then mkE1 tSO_L (.vtx ov)
    else if t = sig.gL + 1 + sig.gR then mkE1 tSO_R (.vtx ov)
    else mkE1 tSO_in (.vtx ov)

/-- Exact boundary block `EKey` at local offset `t` inside an `a = 1` fan (`ooCutSep = 0`). -/
def fanBndEKeyA1_sig (sig : DPState) (gbP gbN t : Nat) : EKey :=
  let oa := fanBndVKeyA1_sig sig gbP gbN t
  let ob := fanBndVKeyA1_sig sig gbP gbN (t + 1)
  if sig.isLp && t = sig.gL then mkOOLad oa ob else mkOO oa ob

/-- Exact `VKey` assigned to a boundary block endpoint inside `a = 1` fan `k` at offset `t`. -/
def fanBndVKeyA1 {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (k : Fin (2 * CD.R)) (t : Nat) : VKey :=
  let j : Fin CD.R := ⟨k.val / 2, by omega⟩
  let s1 := DPState.ofShellSig (CD.core_sig j)
  if k.val % 2 = 0 then
    fanBndVKeyA1_sig s1 (CD.gbPrev j) (CD.gbNext j) t
  else
    match CD.step j with
    | .directSSO _ => default
    | .singlePocket _ tipSig .. =>
      let s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
      fanBndVKeyA1_sig (DPState.ofShellSig tipSig) s1.gbR s2.gbL t
    | .doublePocket .. => default

/-- Canonical `a = 1` `VKey` at the left endpoint of fan slot `k: Fin (2 * CD.R)`. -/
def fanStartVKeyA1 {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) (k : Fin (2 * CD.R)) : VKey :=
  let j : Fin CD.R := ⟨k.val / 2, by omega⟩
  let s1 := DPState.ofShellSig (CD.core_sig j)
  if k.val % 2 = 0 then oSharedLp (CD.gbPrev j) s1.gbL
  else oSharedLp s1.gbR (CD.gbNext j)

/-- Exact `EKey` of the boundary block edge at `a = 1` fan position `(k, t)` (`ooCutSep = 0`). -/
def fanBndEKeyA1 {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (k : Fin (2 * CD.R)) (t : Nat) : EKey :=
  let j : Fin CD.R := ⟨k.val / 2, by omega⟩
  let s1 := DPState.ofShellSig (CD.core_sig j)
  if k.val % 2 = 0 then
    fanBndEKeyA1_sig s1 (CD.gbPrev j) (CD.gbNext j) t
  else
    match CD.step j with
    | .directSSO _ => default
    | .singlePocket _ tipSig .. =>
      let s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
      fanBndEKeyA1_sig (DPState.ofShellSig tipSig) s1.gbR s2.gbL t
    | .doublePocket .. => default

/-- Full `a = 1` `VKey` labeling of `Fin D.m`, extending `witnessVkA1` with `fanBndVKeyA1`
on boundary vertices. -/
noncomputable def witnessVkA1Full
    (D : RadialStrictVoronoiCover 30 radius)
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E) :
    Fin D.m → VKey :=
  witnessVkA1 D E CD fun v =>
    if hB : ∃ pos : Fin (materializeK4SliceCert env pi1 entries).B0,
        D.boundary.owner (E.blocks pos).startIdx = v then
      let ex := exists_unique_fan_of_pos CD hB.choose
      fanBndVKeyA1 CD ex.choose.1 ex.choose.2
    else default

/-- Exact `EKey` of a directed `(Shell, Boundary)` spoke `(s, o)` at `a = 1`. -/
noncomputable def witnessSpokeEkA1 {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (s o : Fin D.m) : Option (EKey × Int) :=
  if hC : ∃ j : Fin CD.R, CD.core j = s then
    let j := hC.choose
    let sig := DPState.ofShellSig (CD.core_sig j)
    if hB : ∃ t : Nat, t ≤ sig.toShellSig.fanBlocks ∧
        o = D.boundary.owner (E.blocks ((finRotate cert.B0)^[t] (CD.coreStartPos j))).startIdx then
      some (fanSpokeEkA1_sig sig (CD.gbPrev j) (CD.gbNext j) hB.choose, 1)
    else none
  else if hSt : ∃ j : Fin CD.R, s ∈ (CD.step j).shellSites then
    let j := hSt.choose
    let s1 := DPState.ofShellSig (CD.core_sig j)
    let s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
    match CD.step j with
    | .directSSO _ => none
    | .singlePocket tip tipSig .. =>
      if s = tip then
        let tSig := DPState.ofShellSig tipSig
        if hB : ∃ t : Nat, t ≤ tipSig.fanBlocks ∧
            o = D.boundary.owner (E.blocks ((finRotate cert.B0)^[t] (CD.stepStartPos j))).startIdx then
          some (fanSpokeEkA1_sig tSig s1.gbR s2.gbL hB.choose, 1)
        else none
      else none
    | .doublePocket .. => none
  else none

/-- Forward `(Shell, Shell)` edge predicate for `a = 1` (no double pockets). -/
def isForwardSSEdgeA1 {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) (j : Fin CD.R)
    (a b : Fin D.m) : Prop :=
  let c1 := CD.core j
  let c2 := CD.core (finRotate CD.R j)
  match CD.step j with
  | .directSSO _ => a = c1 ∧ b = c2
  | .singlePocket tip .. => (a = c1 ∧ b = c2) ∨ (a = c1 ∧ b = tip) ∨ (a = tip ∧ b = c2)
  | .doublePocket .. => False

/-- Exact forward `(Shell, Shell)` `EKey` for step `j` at `a = 1`. -/
noncomputable def stepSSEkA1 {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) (a b : Fin D.m) : Option (EKey × Int) :=
  let c1 := CD.core j
  let c2 := CD.core (finRotate CD.R j)
  let s1 := DPState.ofShellSig (CD.core_sig j)
  let s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
  match CD.step j with
  | .directSSO _ => if a = c1 ∧ b = c2 then some (ssKeyLp s1 s2, 1) else none
  | .singlePocket tip tipSig .. =>
    let tSig := DPState.ofShellSig tipSig
    if a = c1 ∧ b = c2 then some (ssKeyLp s1 s2, 1)
    else if a = c1 ∧ b = tip then some (ssKeyLp s1 tSig, 1)
    else if a = tip ∧ b = c2 then some (ssKeyLp tSig s2, 1)
    else none
  | .doublePocket .. => none

noncomputable def witnessSSEkA1 {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (a b : Fin D.m) : Option (EKey × Int) :=
  open Classical in
  if hSt : ∃ j : Fin CD.R, isForwardSSEdgeA1 CD j a b then
    stepSSEkA1 CD hSt.choose a b
  else none

noncomputable def witnessSDEkA1 {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (env : SliceEnv)
    (CD : K4CorridorDecomp D cert E) (s d : Fin D.m) : Option (EKey × Int) :=
  if hC : ∃ j : Fin CD.R, CD.core j = s then
    some (sdKeyLp (DPState.ofShellSig (CD.core_sig hC.choose))
      (onlineDeepVKeyOf D env.p env.c.d d), 1)
  else none

/-- Raw collision-free directed edge-key table for `a = 1` (excluding `(Deep, Deep)`,
which is handled directly by `ddEdgeKeyA1` in `witnessEkA1`). -/
noncomputable def rawEkA1 {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (env : SliceEnv)
    (CD : K4CorridorDecomp D cert E) (e : Fin D.m × Fin D.m) : Option (EKey × Int) :=
  if e.1 ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D ∧
     e.2 ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D then
    if hB : ∃ pos : Fin cert.B0,
        D.boundary.owner (E.blocks pos).startIdx = e.1 ∧
        D.boundary.owner (E.blocks (finRotate cert.B0 pos)).startIdx = e.2 then
      let ex := exists_unique_fan_of_pos CD hB.choose
      some (fanBndEKeyA1 CD ex.choose.1 ex.choose.2, 1)
    else none
  else if e.1 ∈ ShellSites D ∧ e.2 ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D then
    witnessSpokeEkA1 CD e.1 e.2
  else if e.1 ∈ ShellSites D ∧ e.2 ∈ ShellSites D then
    witnessSSEkA1 CD e.1 e.2
  else if e.1 ∈ ShellSites D ∧ e.2 ∈ DeepSites D then
    witnessSDEkA1 env CD e.1 e.2
  else none

/-- Full antisymmetric `EKey` labeling of `Fin D.m × Fin D.m` for `a = 1`. -/
noncomputable def witnessEkA1 {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (env : SliceEnv)
    (CD : K4CorridorDecomp D cert E) (e : Fin D.m × Fin D.m) : Option (EKey × Int) :=
  if e.1 ∈ DeepSites D ∧ e.2 ∈ DeepSites D then
    if e.1 = e.2 then none
    else some (ddEdgeKeyA1 (onlineDeepVKeyOf D env.p env.c.d e.2)
      (onlineDeepVKeyOf D env.p env.c.d e.1))
  else antisymmEkOf (rawEkA1 env CD) e

/-! ### 6B. `witnessEkA1` Antisymmetry, Fan Endpoint Consistency & `ek_a1_*` Lemmas -/

private theorem isForwardSSEdgeA1_mem {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) {j : Fin CD.R} {a b : Fin D.m}
    (h : isForwardSSEdgeA1 CD j a b) :
    (a = CD.core j ∨ a ∈ (CD.step j).shellSites) ∧
    (b = CD.core (finRotate CD.R j) ∨ b ∈ (CD.step j).shellSites) := by
  unfold isForwardSSEdgeA1 at h
  cases hst : CD.step j with
  | directSSO _ => dsimp only at h; rw [hst] at h; exact ⟨Or.inl h.1, Or.inl h.2⟩
  | singlePocket tip _ _ _ _ _ _ _ =>
    dsimp only at h; rw [hst] at h; simp only [K4CorridorStep.shellSites, List.mem_singleton]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => dsimp only at h; rw [hst] at h; exact h.elim

private theorem isForwardSSEdgeA1_unique {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) {j1 j2 : Fin CD.R} {a b : Fin D.m}
    (h1 : isForwardSSEdgeA1 CD j1 a b) (h2 : isForwardSSEdgeA1 CD j2 a b) : j1 = j2 := by
  obtain ⟨ha1, hb1⟩ := isForwardSSEdgeA1_mem CD h1
  obtain ⟨ha2, hb2⟩ := isForwardSSEdgeA1_mem CD h2
  have hu := shell_step_unique CD
  rcases ha1 with ha1E | hSa1 <;> rcases ha2 with ha2E | hSa2
  · exact hu.1 (ha1E.symm.trans ha2E)
  · rw [ha1E] at hSa2; exact (hu.2.2.1 j1 j2 hSa2).elim
  · rw [ha2E] at hSa1; exact (hu.2.2.1 j2 j1 hSa1).elim
  · rcases hb1 with hb1E | hSb1 <;> rcases hb2 with hb2E | hSb2
    · exact (finRotate CD.R).injective (hu.1 (hb1E.symm.trans hb2E))
    · rw [hb1E] at hSb2; exact (hu.2.2.1 (finRotate CD.R j1) j2 hSb2).elim
    · rw [hb2E] at hSb1; exact (hu.2.2.1 (finRotate CD.R j2) j1 hSb1).elim
    · exact hu.2.1 j1 j2 _ hSb1 hSb2

private theorem isForwardSSEdgeA1_noOpp {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (hR4 : 4 ≤ CD.R) {j1 j2 : Fin CD.R} {a b : Fin D.m}
    (h1 : isForwardSSEdgeA1 CD j1 a b) (h2 : isForwardSSEdgeA1 CD j2 b a) : False := by
  obtain ⟨ha1, hb1⟩ := isForwardSSEdgeA1_mem CD h1
  obtain ⟨hb2, ha2⟩ := isForwardSSEdgeA1_mem CD h2
  have hu := shell_step_unique CD
  have hne1 : ∀ j : Fin CD.R, finRotate CD.R j ≠ j := finRotate_ne_self (by omega)
  have hne2 : ∀ j : Fin CD.R, finRotate CD.R (finRotate CD.R j) ≠ j := by
    intro j h
    have hv := congrArg Fin.val h
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
      DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hv
    have := j.isLt
    by_cases h1' : j.val + 1 < CD.R
    · rw [Nat.mod_eq_of_lt h1'] at hv
      by_cases h2' : j.val + 2 < CD.R
      · rw [Nat.mod_eq_of_lt (by omega : j.val + 1 + 1 < CD.R)] at hv; omega
      · rw [show j.val + 1 + 1 = CD.R by omega, Nat.mod_self] at hv; omega
    · rw [show j.val + 1 = CD.R by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hjEq : j1 = j2 ∨ j2 = finRotate CD.R j1 ∨ j1 = finRotate CD.R j2 := by
    rcases ha1 with ha1E | hSa1 <;> rcases ha2 with ha2E | hSa2
    · exact Or.inr (Or.inr (hu.1 (ha1E.symm.trans ha2E)))
    · rw [ha1E] at hSa2; exact (hu.2.2.1 j1 j2 hSa2).elim
    · rw [ha2E] at hSa1; exact (hu.2.2.1 (finRotate CD.R j2) j1 hSa1).elim
    · exact Or.inl (hu.2.1 j1 j2 _ hSa1 hSa2)
  rcases hjEq with rfl | rfl | rfl
  · unfold isForwardSSEdgeA1 at h1 h2
    cases hst : CD.step j1 with
    | directSSO _ =>
      dsimp only at h1 h2; rw [hst] at h1 h2; exact hne1 j1 (hu.1 (h1.1.symm.trans h2.2)).symm
    | singlePocket tip _ _ _ _ _ _ _ =>
      dsimp only at h1 h2; rw [hst] at h1 h2
      have hcNe : CD.core j1 ≠ CD.core (finRotate CD.R j1) := fun h => hne1 j1 (hu.1 h).symm
      have hTipM : tip ∈ (CD.step j1).shellSites := by simp [hst, K4CorridorStep.shellSites]
      have htNe1 : tip ≠ CD.core j1 := fun h => hu.2.2.1 j1 j1 (h ▸ hTipM)
      have htNe2 : tip ≠ CD.core (finRotate CD.R j1) := fun h =>
        hu.2.2.1 (finRotate CD.R j1) j1 (h ▸ hTipM)
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
        first | exact hcNe e1.symm | exact hcNe e2 | exact htNe1 e1 | exact htNe2 e1.symm
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => dsimp only at h1; rw [hst] at h1; exact h1.elim
  · rcases ha1 with ha1E | hSa1 <;> rcases ha2 with ha2E | hSa2
    · exact hne2 j1 (hu.1 (ha2E.symm.trans ha1E))
    · rw [ha1E] at hSa2; exact (hu.2.2.1 j1 (finRotate CD.R j1) hSa2).elim
    · rw [ha2E] at hSa1; exact (hu.2.2.1 (finRotate CD.R (finRotate CD.R j1)) j1 hSa1).elim
    · exact hne1 j1 (hu.2.1 j1 (finRotate CD.R j1) _ hSa1 hSa2).symm
  · rcases hb1 with hb1E | hSb1 <;> rcases hb2 with hb2E | hSb2
    · exact hne2 j2 (hu.1 (hb1E.symm.trans hb2E))
    · rw [hb1E] at hSb2; exact (hu.2.2.1 (finRotate CD.R (finRotate CD.R j2)) j2 hSb2).elim
    · rw [hb2E] at hSb1; exact (hu.2.2.1 j2 (finRotate CD.R j2) hSb1).elim
    · exact hne1 j2 (hu.2.1 (finRotate CD.R j2) j2 _ hSb1 hSb2)

private theorem finRotate_iter_owner_inj_a1 {D : RadialStrictVoronoiCover 30 radius} {B0 : Nat}
    (E : K4ExcisedComplex D B0) (p : Fin B0) {a b : Nat} (ha : a < B0) (hb : b < B0)
    (h : D.boundary.owner (E.blocks ((finRotate B0)^[a] p)).startIdx =
         D.boundary.owner (E.blocks ((finRotate B0)^[b] p)).startIdx) : a = b :=
  DiskCovering.N30.Lower.Residual.FlowDuality.FrontendExclusion.finRotate_iterate_inj_lt p ha hb (bndOwner_inj E h)

private theorem rawEkA1_noOpp {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (env : SliceEnv)
    (CD : K4CorridorDecomp D cert E) (hR4 : 4 ≤ CD.R) (hB0 : 3 ≤ cert.B0) :
    ∀ e : Fin D.m × Fin D.m, rawEkA1 env CD e ≠ none → rawEkA1 env CD e.swap = none := by
  intro ⟨a, b⟩ hne
  have hdisjSD := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D
  have hBndNotInt : ∀ x ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D, x ∉ D.interiorSites := by
    intro x hx; rw [DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff]; exact not_not.mpr hx
  have hdisjBS : Disjoint (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D) (ShellSites D) :=
    Finset.disjoint_left.mpr fun x hxB hxS => hBndNotInt x hxB (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D hxS)
  have hdisjBD : Disjoint (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D) (DeepSites D) :=
    Finset.disjoint_left.mpr fun x hxB hxD => hBndNotInt x hxB (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hxD)
  unfold rawEkA1 at hne ⊢
  by_cases hBB : a ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D ∧ b ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D
  · simp only [hBB, Prod.swap, and_self, ↓reduceIte] at hne ⊢
    split_ifs at hne with h1
    · split_ifs with h2
      · exfalso
        obtain ⟨p1, hp1a, hp1b⟩ := h1
        obtain ⟨p2, hp2b, hp2a⟩ := h2
        have hEq1 : p1 = finRotate cert.B0 p2 := bndOwner_inj E (hp1a.trans hp2a.symm)
        have hEq2 : finRotate cert.B0 p1 = p2 := bndOwner_inj E (hp1b.trans hp2b.symm)
        rw [hEq1] at hEq2
        have hv := congrArg Fin.val hEq2
        rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
          DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hv
        have := p2.isLt
        by_cases h1' : p2.val + 1 < cert.B0
        · rw [Nat.mod_eq_of_lt h1'] at hv
          by_cases h2' : p2.val + 2 < cert.B0
          · rw [Nat.mod_eq_of_lt (by omega : p2.val + 1 + 1 < cert.B0)] at hv; omega
          · rw [show p2.val + 1 + 1 = cert.B0 by omega, Nat.mod_self] at hv; omega
        · rw [show p2.val + 1 = cert.B0 by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rfl
    · exact (hne rfl).elim
  · simp only [hBB, ↓reduceIte] at hne
    by_cases hSB : a ∈ ShellSites D ∧ b ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D
    · have hnBB : ¬(b ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D ∧ a ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D) :=
        fun h => Finset.disjoint_left.mp hdisjBS h.2 hSB.1
      have hnSB : ¬(b ∈ ShellSites D ∧ a ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D) :=
        fun h => Finset.disjoint_left.mp hdisjBS h.2 hSB.1
      have hnSS : ¬(b ∈ ShellSites D ∧ a ∈ ShellSites D) :=
        fun h => Finset.disjoint_left.mp hdisjBS hSB.2 h.1
      have hnSD : ¬(b ∈ ShellSites D ∧ a ∈ DeepSites D) :=
        fun h => Finset.disjoint_left.mp hdisjBS hSB.2 h.1
      simp only [Prod.swap, hnBB, hnSB, hnSS, hnSD, ↓reduceIte]
    · simp only [hSB, ↓reduceIte] at hne
      by_cases hSS : a ∈ ShellSites D ∧ b ∈ ShellSites D
      · simp only [hSS] at hne
        have hnaB : a ∉ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D :=
          fun h => Finset.disjoint_left.mp hdisjBS h hSS.1
        have hnbB : b ∉ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D :=
          fun h => Finset.disjoint_left.mp hdisjBS h hSS.2
        have hnBB : ¬(b ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D ∧ a ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D) :=
          fun h => hnbB h.1
        have hnSB : ¬(b ∈ ShellSites D ∧ a ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D) :=
          fun h => hnaB h.2
        simp only [Prod.swap]
        rw [ite_eq_right hnBB, ite_eq_right hnSB, ite_eq_left ⟨hSS.2, hSS.1⟩]
        simp only [witnessSSEkA1] at hne ⊢
        by_cases h1 : ∃ j : Fin CD.R, isForwardSSEdgeA1 CD j a b
        · by_cases h2 : ∃ j : Fin CD.R, isForwardSSEdgeA1 CD j b a
          · exact (isForwardSSEdgeA1_noOpp CD hR4 h1.choose_spec h2.choose_spec).elim
          · exact dite_eq_right h2
        · rw [ite_eq_left (by simp)] at hne; exact (hne (dite_eq_right h1)).elim
      · simp only [hSS, ↓reduceIte] at hne
        by_cases hSD : a ∈ ShellSites D ∧ b ∈ DeepSites D
        · have hnBB : ¬(b ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D ∧ a ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D) :=
            fun h => Finset.disjoint_left.mp hdisjBD h.1 hSD.2
          have hnSB : ¬(b ∈ ShellSites D ∧ a ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D) :=
            fun h => Finset.disjoint_left.mp hdisjSD h.1 hSD.2
          have hnSS : ¬(b ∈ ShellSites D ∧ a ∈ ShellSites D) :=
            fun h => Finset.disjoint_left.mp hdisjSD h.1 hSD.2
          have hnSD : ¬(b ∈ ShellSites D ∧ a ∈ DeepSites D) :=
            fun h => Finset.disjoint_left.mp hdisjSD h.1 hSD.2
          simp only [Prod.swap, hnBB, hnSB, hnSS, hnSD, ↓reduceIte]
        · simp only [hSD, ↓reduceIte] at hne; exact (hne rfl).elim

theorem witnessEkA1_antisymm {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (env : SliceEnv)
    (CD : K4CorridorDecomp D cert E) (hR4 : 4 ≤ CD.R) (hB0 : 3 ≤ cert.B0)
    (e : Fin D.m × Fin D.m) :
    witnessEkA1 env CD e.swap = (witnessEkA1 env CD e).map fun p => (p.1, -p.2) := by
  unfold witnessEkA1
  by_cases hDD : e.1 ∈ DeepSites D ∧ e.2 ∈ DeepSites D
  · simp only [Prod.swap, hDD.1, hDD.2, and_self, ↓reduceIte]
    by_cases heq : e.1 = e.2
    · simp [heq]
    · have hne' : e.2 ≠ e.1 := Ne.symm heq
      simp only [heq, hne', ↓reduceIte]
      have h1 := onlineDeepVKeyOf_arity_eq_one D env.p env.c.d e.1
      have h2 := onlineDeepVKeyOf_arity_eq_one D env.p env.c.d e.2
      have hs := ddEdgeKeyA1_swap (t1 := onlineDeepVKeyOf D env.p env.c.d e.2)
        (t2 := onlineDeepVKeyOf D env.p env.c.d e.1)
        fun hcmp => (cmpVKey_eq_iff_arity1 h2.1 h1.1 h2.2 h1.2).mp hcmp
      simpa [Prod.map] using hs
  · have hDDs : ¬(e.swap.1 ∈ DeepSites D ∧ e.swap.2 ∈ DeepSites D) := fun h => hDD ⟨h.2, h.1⟩
    simp only [hDD, hDDs, ↓reduceIte]
    exact antisymmEkOf_symm _ (rawEkA1_noOpp env CD hR4 hB0) e

private theorem ek_a1_rev_of_pos {n : Nat} {raw : Fin n × Fin n → Option (EKey × Int)}
    (hNoOpp : ∀ e, raw e ≠ none → raw e.swap = none)
    {a b : Fin n} {ek : EKey} (h : raw (a, b) = some (ek, 1)) :
    antisymmEkOf raw (a, b) = some (ek, 1) ∧ antisymmEkOf raw (b, a) = some (ek, -1) := by
  have hnone : raw (b, a) = none := hNoOpp (a, b) (by rw [h]; simp)
  exact ⟨by unfold antisymmEkOf; simp [h], by unfold antisymmEkOf; simp [hnone, Prod.swap, h]⟩

private theorem fanBndVKeyA1_sig_zero (sig : DPState) (gbP gbN : Nat) :
    fanBndVKeyA1_sig sig gbP gbN 0 = oSharedLp gbP sig.gbL := by
  unfold fanBndVKeyA1_sig DPState.gbL
  cases hL : sig.isLp
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hg0 : sig.g = 0
    · simp only [hg0, ↓reduceIte]; exact (oSharedLp_zero_right gbP).symm
    · simp [hg0]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hgL0 : sig.gL = 0 <;> simp [hgL0]

private theorem fanBndVKeyA1_sig_end (sig : DPState) (gbP gbN : Nat) :
    fanBndVKeyA1_sig sig gbP gbN (if sig.isLp then 1 + sig.gL + sig.gR else sig.g) =
      oSharedLp sig.gbR gbN := by
  unfold fanBndVKeyA1_sig DPState.gbR
  cases hL : sig.isLp
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hg0 : sig.g = 0
    · simp only [hg0, ↓reduceIte]; exact (oSharedLp_zero_left gbN).symm
    · simp [hg0]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hgR0 : sig.gR = 0
    · simp only [hgR0, ↓reduceIte, Nat.add_zero]
      rw [ite_eq_right (by omega : 1 + sig.gL ≠ 0), ite_eq_right (by omega : ¬1 + sig.gL < sig.gL),
        ite_eq_right (by omega : 1 + sig.gL ≠ sig.gL), ite_eq_left (by omega : 1 + sig.gL = sig.gL + 1)]
      simp only [beq_self_eq_true, ↓reduceIte]
    · simp only [hgR0, ↓reduceIte]
      rw [ite_eq_right (by omega : 1 + sig.gL + sig.gR ≠ 0),
        ite_eq_right (by omega : ¬1 + sig.gL + sig.gR < sig.gL),
        ite_eq_right (by omega : 1 + sig.gL + sig.gR ≠ sig.gL),
        ite_eq_right (by omega : 1 + sig.gL + sig.gR ≠ sig.gL + 1),
        ite_eq_right (by omega : ¬1 + sig.gL + sig.gR < sig.gL + 1 + sig.gR)]
      simp only [beq_false_of_ne hgR0, Bool.false_eq_true, ↓reduceIte]

private theorem fanBndVKeyA1_zero_eq_start_pos {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (_hMatch : MatchesK4Family D cert)
    (ha1 : cert.a = 1) (hC2 : CD.c2Count = 0) (k : Fin (2 * CD.R))
    (hpos : 0 < (corridorFanBndsAt CD k).length) :
    fanBndVKeyA1 CD k 0 = fanStartVKeyA1 CD k := by
  unfold fanBndVKeyA1 fanStartVKeyA1
  let j : Fin CD.R := ⟨k.val / 2, by omega⟩
  by_cases hev : k.val % 2 = 0
  · simp only [hev, ↓reduceIte]; exact fanBndVKeyA1_sig_zero _ _ _
  · simp only [hev, ↓reduceIte]
    unfold corridorFanBndsAt at hpos; simp only [hev, ↓reduceIte] at hpos
    cases hst : CD.step j with
    | directSSO _ => rw [hst] at hpos; simp [K4CorridorStep.fanBnds] at hpos
    | singlePocket _ tipSig _ _ _ _ _ _ =>
      simp only [fanBndVKeyA1_sig_zero]
      unfold K4CorridorDecomp.gbNext; rw [hst]
      simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbFromPrev, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.gbL, ha1,
        DPState.gbL, DPState.ofShellSig]
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have hno := a1_no_doublePocket CD hC2 j
      rw [hst] at hno; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.isDoublePocket] at hno

private theorem fanBndVKeyA1_end_eq_next_start {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (_hMatch : MatchesK4Family D cert)
    (ha1 : cert.a = 1) (hC2 : CD.c2Count = 0) (k : Fin (2 * CD.R))
    (hpos : 0 < (corridorFanBndsAt CD k).length) :
    fanBndVKeyA1_sig
      (if k.val % 2 = 0 then DPState.ofShellSig (CD.core_sig ⟨k.val / 2, by omega⟩)
       else match CD.step ⟨k.val / 2, by omega⟩ with
         | .singlePocket _ tipSig .. => DPState.ofShellSig tipSig
         | _ => default)
      (if k.val % 2 = 0 then CD.gbPrev ⟨k.val / 2, by omega⟩
       else (DPState.ofShellSig (CD.core_sig ⟨k.val / 2, by omega⟩)).gbR)
      (if k.val % 2 = 0 then CD.gbNext ⟨k.val / 2, by omega⟩
       else (DPState.ofShellSig (CD.core_sig (finRotate CD.R ⟨k.val / 2, by omega⟩))).gbL)
      (corridorFanBndsAt CD k).length =
    fanStartVKeyA1 CD (finRotate (2 * CD.R) k) := by
  have hEnd (sig : DPState) (gbP gbN : Nat) :
      fanBndVKeyA1_sig sig gbP gbN sig.toShellSig.fanBlocks = oSharedLp sig.gbR gbN := by
    rw [DPState.toShellSig_fanBlocks]
    exact fanBndVKeyA1_sig_end sig gbP gbN
  let j : Fin CD.R := ⟨k.val / 2, by omega⟩
  unfold corridorFanBndsAt at hpos ⊢
  unfold fanStartVKeyA1
  by_cases hev : k.val % 2 = 0
  · simp only [hev, ↓reduceIte]
    have hrotVal : (finRotate (2 * CD.R) k).val = 2 * j.val + 1 := by
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
        Nat.mod_eq_of_lt (by omega : k.val + 1 < 2 * CD.R)]; dsimp [j]; omega
    have hNE : (finRotate (2 * CD.R) k).val % 2 ≠ 0 := by rw [hrotVal]; omega
    have hD : (⟨(finRotate (2 * CD.R) k).val / 2, by omega⟩ : Fin CD.R) = j := by
      apply Fin.ext; change (finRotate (2 * CD.R) k).val / 2 = j.val; rw [hrotVal]; omega
    simp only [hNE, hD, ↓reduceIte]
    rw [CD.coreFanBnds_len j]
    exact hEnd (DPState.ofShellSig (CD.core_sig j)) (CD.gbPrev j) (CD.gbNext j)
  · simp only [hev, ↓reduceIte] at hpos ⊢
    have hrotVal : (finRotate (2 * CD.R) k).val = 2 * (finRotate CD.R j).val := by
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
        DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      have hkEq : k.val = 2 * j.val + 1 := by dsimp [j]; omega
      by_cases hlast : j.val + 1 = CD.R
      · rw [show k.val + 1 = 2 * CD.R by omega, Nat.mod_self, hlast, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < 2 * CD.R),
          Nat.mod_eq_of_lt (by omega : j.val + 1 < CD.R)]; omega
    have hE : (finRotate (2 * CD.R) k).val % 2 = 0 := by rw [hrotVal]; omega
    have hD : (⟨(finRotate (2 * CD.R) k).val / 2, by omega⟩ : Fin CD.R) = finRotate CD.R j := by
      apply Fin.ext; change (finRotate (2 * CD.R) k).val / 2 = (finRotate CD.R j).val; rw [hrotVal]; omega
    simp only [hE, hD, ↓reduceIte]
    have hSL := CD.step_len_ok j
    cases hst : CD.step j with
    | directSSO _ => rw [hst] at hpos; simp [K4CorridorStep.fanBnds] at hpos
    | singlePocket _ tipSig _ _ _ _ fanB _ =>
      rw [hst] at hSL
      have hgbP : CD.gbPrev (finRotate CD.R j) = (DPState.ofShellSig tipSig).gbR := by
        unfold K4CorridorDecomp.gbPrev; rw [Equiv.symm_apply_apply, hst]
        simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbToNext, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.gbR, ha1,
          DPState.gbR, DPState.ofShellSig]
      rw [hgbP]; dsimp only [K4CorridorStep.fanBnds]
      rw [hSL.1]
      exact hEnd (DPState.ofShellSig tipSig) _ _
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have hno := a1_no_doublePocket CD hC2 j
      rw [hst] at hno; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.isDoublePocket] at hno

private theorem fanStartVKeyA1_of_empty {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (_hMatch : MatchesK4Family D cert)
    (ha1 : cert.a = 1) (hC2 : CD.c2Count = 0)
    (k : Fin (2 * CD.R)) (hemp : corridorFanBndsAt CD k = []) :
    fanStartVKeyA1 CD k = fanStartVKeyA1 CD (finRotate (2 * CD.R) k) := by
  let j : Fin CD.R := ⟨k.val / 2, by omega⟩
  have hlen0 : (corridorFanBndsAt CD k).length = 0 := by rw [hemp]; rfl
  unfold corridorFanBndsAt at hlen0
  unfold fanStartVKeyA1
  by_cases hev : k.val % 2 = 0
  · simp only [hev, ↓reduceIte] at hlen0 ⊢
    have hrotVal : (finRotate (2 * CD.R) k).val = 2 * j.val + 1 := by
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
        Nat.mod_eq_of_lt (by omega : k.val + 1 < 2 * CD.R)]; dsimp [j]; omega
    have hNE : (finRotate (2 * CD.R) k).val % 2 ≠ 0 := by rw [hrotVal]; omega
    have hD : (⟨(finRotate (2 * CD.R) k).val / 2, by omega⟩ : Fin CD.R) = j := by
      apply Fin.ext; change (finRotate (2 * CD.R) k).val / 2 = j.val; rw [hrotVal]; omega
    rw [CD.coreFanBnds_len j] at hlen0
    have hNLp : (CD.core_sig j).isLp = false := by
      cases hb : (CD.core_sig j).isLp <;> simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, hb] at hlen0 ⊢
    have hg0 : (CD.core_sig j).g = 0 := by
      simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, hNLp] at hlen0; exact hlen0
    have hgbL : (DPState.ofShellSig (CD.core_sig j)).gbL = 0 := by
      simp [DPState.gbL, DPState.ofShellSig, hNLp, hg0]
    have hgbR : (DPState.ofShellSig (CD.core_sig j)).gbR = 0 := by
      simp [DPState.gbR, DPState.ofShellSig, hNLp, hg0]
    simp only [hNE, hD, ↓reduceIte]
    change oSharedLp (CD.gbPrev j) (DPState.ofShellSig (CD.core_sig j)).gbL =
      oSharedLp (DPState.ofShellSig (CD.core_sig j)).gbR (CD.gbNext j)
    rw [hgbL, hgbR, oSharedLp_zero_right, oSharedLp_zero_left]
  · simp only [hev, ↓reduceIte] at hlen0 ⊢
    have hrotVal : (finRotate (2 * CD.R) k).val = 2 * (finRotate CD.R j).val := by
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
        DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      have hkEq : k.val = 2 * j.val + 1 := by dsimp [j]; omega
      by_cases hlast : j.val + 1 = CD.R
      · rw [show k.val + 1 = 2 * CD.R by omega, Nat.mod_self, hlast, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < 2 * CD.R),
          Nat.mod_eq_of_lt (by omega : j.val + 1 < CD.R)]; omega
    have hE : (finRotate (2 * CD.R) k).val % 2 = 0 := by rw [hrotVal]; omega
    have hD : (⟨(finRotate (2 * CD.R) k).val / 2, by omega⟩ : Fin CD.R) = finRotate CD.R j := by
      apply Fin.ext; change (finRotate (2 * CD.R) k).val / 2 = (finRotate CD.R j).val; rw [hrotVal]; omega
    simp only [hE, hD, ↓reduceIte]
    have hSL := CD.step_len_ok j
    cases hst : CD.step j with
    | directSSO _ =>
      have h1 : CD.gbNext j = (DPState.ofShellSig (CD.core_sig (finRotate CD.R j))).gbL := by
        unfold K4CorridorDecomp.gbNext; rw [hst]
        simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbFromPrev, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.gbL, ha1,
          DPState.gbL, DPState.ofShellSig]
      have h2 : CD.gbPrev (finRotate CD.R j) = (DPState.ofShellSig (CD.core_sig j)).gbR := by
        unfold K4CorridorDecomp.gbPrev; rw [Equiv.symm_apply_apply, hst]
        simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbToNext, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.gbR, ha1,
          DPState.gbR, DPState.ofShellSig]
      rw [h1, h2]
    | singlePocket _ tipSig _ _ _ _ fanB _ =>
      rw [hst] at hlen0 hSL
      change fanB.length = 0 at hlen0; rw [hSL.1] at hlen0
      have hNLp : tipSig.isLp = false := by
        cases hb : tipSig.isLp <;> simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, hb] at hlen0 ⊢
      have hg0 : tipSig.g = 0 := by
        simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, hNLp] at hlen0; exact hlen0
      have h1 : CD.gbNext j = 0 := by
        unfold K4CorridorDecomp.gbNext; rw [hst]
        simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbFromPrev, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.gbL, ha1, hNLp, hg0]
      have h2 : CD.gbPrev (finRotate CD.R j) = 0 := by
        unfold K4CorridorDecomp.gbPrev; rw [Equiv.symm_apply_apply, hst]
        simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbToNext, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.gbR, ha1, hNLp, hg0]
      rw [h1, h2, oSharedLp_zero_right, oSharedLp_zero_left]
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have hno := a1_no_doublePocket CD hC2 j
      rw [hst] at hno; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.isDoublePocket] at hno

private theorem fanStartVKeyA1_eq_unique {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (hMatch : MatchesK4Family D cert)
    (ha1 : cert.a = 1) (hC2 : CD.c2Count = 0)
    (k k' : Fin (2 * CD.R)) (t' : Nat) (ht' : t' < (corridorFanBndsAt CD k').length)
    (hPos : (corridorFanBndsAt CD k')[t']'ht' =
      (if k.val % 2 = 0 then CD.coreStartPos ⟨k.val / 2, by omega⟩
       else CD.stepStartPos ⟨k.val / 2, by omega⟩)) :
    fanBndVKeyA1 CD k' t' = fanStartVKeyA1 CD k := by
  have hEx : ∃ m : Nat, 0 < (corridorFanBndsAt CD ((finRotate (2 * CD.R))^[m] k)).length := by
    let dist := (k'.val + 2 * CD.R - k.val) % (2 * CD.R)
    have hreach : (finRotate (2 * CD.R))^[dist] k = k' := by
      apply Fin.ext; rw [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.finRotate_iterate_val]
      have h1 := k.isLt; have h2 := k'.isLt
      dsimp [dist]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show k.val + (k'.val + 2 * CD.R - k.val) = k'.val + 2 * CD.R by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    exact ⟨dist, by rw [hreach]; omega⟩
  let mMin := Nat.find hEx
  have hmPos : 0 < (corridorFanBndsAt CD ((finRotate (2 * CD.R))^[mMin] k)).length := Nat.find_spec hEx
  have hmEmp : ∀ r < mMin, corridorFanBndsAt CD ((finRotate (2 * CD.R))^[r] k) = [] := fun r hr =>
    List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos (Nat.find_min hEx hr))
  have hChain : ∀ r ≤ mMin,
      fanStartVKeyA1 CD k = fanStartVKeyA1 CD ((finRotate (2 * CD.R))^[r] k) ∧
      (if ((finRotate (2 * CD.R))^[r] k).val % 2 = 0 then
        CD.coreStartPos ⟨((finRotate (2 * CD.R))^[r] k).val / 2, by omega⟩
       else CD.stepStartPos ⟨((finRotate (2 * CD.R))^[r] k).val / 2, by omega⟩) =
      (if k.val % 2 = 0 then CD.coreStartPos ⟨k.val / 2, by omega⟩
       else CD.stepStartPos ⟨k.val / 2, by omega⟩) := by
    intro r; induction r with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ s ih =>
      intro hs
      obtain ⟨hvk, hposEq⟩ := ih (by omega)
      let ks := (finRotate (2 * CD.R))^[s] k
      have hksEmp : corridorFanBndsAt CD ks = [] := hmEmp s (by omega)
      have hstepK : (finRotate (2 * CD.R))^[s + 1] k = finRotate (2 * CD.R) ks :=
        Function.iterate_succ_apply' _ s k
      have hStepPosEq : ∀ (a b : Fin (2 * CD.R)), a = b →
          (if a.val % 2 = 0 then CD.coreStartPos ⟨a.val / 2, by omega⟩
           else CD.stepStartPos ⟨a.val / 2, by omega⟩) =
          (if b.val % 2 = 0 then CD.coreStartPos ⟨b.val / 2, by omega⟩
           else CD.stepStartPos ⟨b.val / 2, by omega⟩) := by rintro a _ rfl; rfl
      refine ⟨hvk.trans (by rw [hstepK]; exact fanStartVKeyA1_of_empty CD hMatch ha1 hC2 ks hksEmp), ?_⟩
      refine (hStepPosEq _ _ hstepK).trans ?_
      rw [← hposEq]
      let js : Fin CD.R := ⟨ks.val / 2, by omega⟩
      have hlen0 : (corridorFanBndsAt CD ks).length = 0 := by rw [hksEmp]; rfl
      unfold corridorFanBndsAt at hlen0
      by_cases hev : ks.val % 2 = 0
      · simp only [hev, ↓reduceIte] at hlen0 ⊢
        have hrotVal : (finRotate (2 * CD.R) ks).val = 2 * js.val + 1 := by
          rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
            Nat.mod_eq_of_lt (by have := ks.isLt; omega : ks.val + 1 < 2 * CD.R)]
          change ks.val + 1 = 2 * (ks.val / 2) + 1; omega
        have hNE : (finRotate (2 * CD.R) ks).val % 2 ≠ 0 := by rw [hrotVal]; omega
        have hD : (⟨(finRotate (2 * CD.R) ks).val / 2, by omega⟩ : Fin CD.R) = js := by
          apply Fin.ext; change (finRotate (2 * CD.R) ks).val / 2 = js.val; rw [hrotVal]; omega
        simp only [hNE, hD, ↓reduceIte]
        change CD.stepStartPos js = if ks.val % 2 = 0 then CD.coreStartPos js else CD.stepStartPos js
        rw [ite_eq_left hev, stepStartPos_eq_iterate, hlen0, Function.iterate_zero_apply]
      · simp only [hev, ↓reduceIte] at hlen0 ⊢
        have hrotVal : (finRotate (2 * CD.R) ks).val = 2 * (finRotate CD.R js).val := by
          rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
            DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
          have hkEq : ks.val = 2 * js.val + 1 := by change ks.val = 2 * (ks.val / 2) + 1; omega
          by_cases hlast : js.val + 1 = CD.R
          · rw [show ks.val + 1 = 2 * CD.R by omega, Nat.mod_self, hlast, Nat.mod_self]
          · rw [Nat.mod_eq_of_lt (by have := js.isLt; omega : ks.val + 1 < 2 * CD.R),
              Nat.mod_eq_of_lt (by have := js.isLt; omega : js.val + 1 < CD.R)]; omega
        have hE : (finRotate (2 * CD.R) ks).val % 2 = 0 := by rw [hrotVal]; omega
        have hD : (⟨(finRotate (2 * CD.R) ks).val / 2, by omega⟩ : Fin CD.R) = finRotate CD.R js := by
          apply Fin.ext; change (finRotate (2 * CD.R) ks).val / 2 = (finRotate CD.R js).val; rw [hrotVal]; omega
        simp only [hE, hD, ↓reduceIte]
        have hEnd := step_end_eq_next_core CD js
        rw [hlen0, Function.iterate_zero_apply] at hEnd
        change CD.coreStartPos (finRotate CD.R js) =
          if ks.val % 2 = 0 then CD.coreStartPos js else CD.stepStartPos js
        rw [ite_eq_right hev]; exact hEnd.symm
  obtain ⟨hvkM, hposM⟩ := hChain mMin le_rfl
  let km := (finRotate (2 * CD.R))^[mMin] k
  have hEqAt0 : (corridorFanBndsAt CD km)[0]'hmPos = (corridorFanBndsAt CD k')[t']'ht' := by
    rw [corridorFanBndsAt_startPos CD km 0 hmPos, Function.iterate_zero_apply, hposM, hPos]
  have hUniq : (k', t') = (km, 0) :=
    (exists_unique_fan_of_pos CD ((corridorFanBndsAt CD k')[t']'ht')).unique
      ⟨ht', rfl⟩ ⟨hmPos, hEqAt0⟩
  have hkEq : k' = km := congrArg Prod.fst hUniq
  have htEq : t' = 0 := congrArg Prod.snd hUniq
  subst hkEq; subst htEq
  rw [fanBndVKeyA1_zero_eq_start_pos CD hMatch ha1 hC2 km hmPos, ← hvkM]

private theorem witnessVkA1Full_bnd_at
    {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (k : Fin (2 * CD.R)) (t : Nat) (ht : t < (corridorFanBndsAt CD k).length) :
    witnessVkA1Full D E CD
      (D.boundary.owner (E.blocks ((corridorFanBndsAt CD k)[t]'ht)).startIdx) =
    fanBndVKeyA1 CD k t := by
  set pos := (corridorFanBndsAt CD k)[t]'ht
  set v := D.boundary.owner (E.blocks pos).startIdx
  have hB : v ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D := owner_mem_bnd_a1 E pos
  have hND : v ∉ DeepSites D := fun h =>
    (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D v).mp
      (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D h) hB
  have hNS : v ∉ ShellSites D := fun h =>
    (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D v).mp
      (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D h) hB
  have hEx : ∃ p, D.boundary.owner (E.blocks p).startIdx = v := ⟨pos, rfl⟩
  have hPosEq : hEx.choose = pos := bndOwner_inj E hEx.choose_spec
  have hUniq : (exists_unique_fan_of_pos CD hEx.choose).choose = (k, t) :=
    ((exists_unique_fan_of_pos CD hEx.choose).choose_spec.2 (k, t) ⟨ht, hPosEq.symm⟩).symm
  unfold witnessVkA1Full witnessVkA1
  simp only [hND, hNS, ↓reduceIte, hEx, ↓reduceDIte, hUniq]

private theorem witnessVkA1Full_bnd_next
    {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (ha1 : (materializeK4SliceCert env pi1 entries).a = 1)
    (hC2 : CD.c2Count = 0)
    (k : Fin (2 * CD.R)) (t : Nat) (ht : t < (corridorFanBndsAt CD k).length) :
    witnessVkA1Full D E CD
      (D.boundary.owner (E.blocks (finRotate _ ((corridorFanBndsAt CD k)[t]'ht))).startIdx) =
    if t + 1 < (corridorFanBndsAt CD k).length then fanBndVKeyA1 CD k (t + 1)
    else fanStartVKeyA1 CD (finRotate (2 * CD.R) k) := by
  by_cases hlt : t + 1 < (corridorFanBndsAt CD k).length
  · simp only [hlt, ↓reduceIte]
    have hRot : finRotate _ ((corridorFanBndsAt CD k)[t]'ht) = (corridorFanBndsAt CD k)[t + 1]'hlt := by
      rw [corridorFanBndsAt_startPos CD k t ht, corridorFanBndsAt_startPos CD k (t + 1) hlt]
      exact (Function.iterate_succ_apply' _ t _).symm
    rw [hRot]; exact witnessVkA1Full_bnd_at E CD k (t + 1) hlt
  · simp only [hlt, ↓reduceIte]
    have hLen : t + 1 = (corridorFanBndsAt CD k).length := by omega
    set posN := finRotate _ ((corridorFanBndsAt CD k)[t]'ht)
    have hPosN : posN =
        (if (finRotate (2 * CD.R) k).val % 2 = 0 then CD.coreStartPos ⟨(finRotate (2 * CD.R) k).val / 2, by omega⟩
         else CD.stepStartPos ⟨(finRotate (2 * CD.R) k).val / 2, by omega⟩) := by
      dsimp only [posN]; rw [corridorFanBndsAt_startPos CD k t ht,
        ← Function.iterate_succ_apply' (finRotate _) t, show t.succ = t + 1 from rfl, hLen]
      let j : Fin CD.R := ⟨k.val / 2, by omega⟩
      by_cases hev : k.val % 2 = 0
      · have hrotVal : (finRotate (2 * CD.R) k).val = 2 * j.val + 1 := by
          rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
            Nat.mod_eq_of_lt (by omega : k.val + 1 < 2 * CD.R)]; dsimp [j]; omega
        have hNE : (finRotate (2 * CD.R) k).val % 2 ≠ 0 := by rw [hrotVal]; omega
        have hD : (⟨(finRotate (2 * CD.R) k).val / 2, by omega⟩ : Fin CD.R) = j := by
          apply Fin.ext; change (finRotate (2 * CD.R) k).val / 2 = j.val; rw [hrotVal]; omega
        simp only [hev, hNE, hD, ↓reduceIte]
        unfold corridorFanBndsAt; simp only [hev, ↓reduceIte]
        exact (stepStartPos_eq_iterate CD j).symm
      · have hrotVal : (finRotate (2 * CD.R) k).val = 2 * (finRotate CD.R j).val := by
          rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
            DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
          have hkEq : k.val = 2 * j.val + 1 := by dsimp [j]; omega
          by_cases hlast : j.val + 1 = CD.R
          · rw [show k.val + 1 = 2 * CD.R by omega, Nat.mod_self, hlast, Nat.mod_self]
          · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < 2 * CD.R),
              Nat.mod_eq_of_lt (by omega : j.val + 1 < CD.R)]; omega
        have hE : (finRotate (2 * CD.R) k).val % 2 = 0 := by rw [hrotVal]; omega
        have hD : (⟨(finRotate (2 * CD.R) k).val / 2, by omega⟩ : Fin CD.R) = finRotate CD.R j := by
          apply Fin.ext; change (finRotate (2 * CD.R) k).val / 2 = (finRotate CD.R j).val; rw [hrotVal]; omega
        simp only [hev, hE, hD, ↓reduceIte]
        unfold corridorFanBndsAt; simp only [hev, ↓reduceIte]
        exact step_end_eq_next_core CD j
    obtain ⟨⟨k', t'⟩, ⟨ht', hEq⟩, _⟩ := exists_unique_fan_of_pos CD posN
    rw [← hEq, witnessVkA1Full_bnd_at E CD k' t' ht']
    exact fanStartVKeyA1_eq_unique CD hMatch ha1 hC2 (finRotate (2 * CD.R) k) k' t' ht' (hEq.trans hPosN)

private theorem witnessVkA1Full_start_pos
    {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (ha1 : (materializeK4SliceCert env pi1 entries).a = 1)
    (hC2 : CD.c2Count = 0)
    (k : Fin (2 * CD.R)) :
    witnessVkA1Full D E CD (D.boundary.owner (E.blocks
      (if k.val % 2 = 0 then CD.coreStartPos ⟨k.val / 2, by omega⟩
       else CD.stepStartPos ⟨k.val / 2, by omega⟩)).startIdx) =
    fanStartVKeyA1 CD k := by
  set pos := if k.val % 2 = 0 then CD.coreStartPos ⟨k.val / 2, by omega⟩
    else CD.stepStartPos ⟨k.val / 2, by omega⟩
  obtain ⟨⟨k', t'⟩, ⟨ht', hEq⟩, _⟩ := exists_unique_fan_of_pos CD pos
  rw [← hEq, witnessVkA1Full_bnd_at E CD k' t' ht']
  exact fanStartVKeyA1_eq_unique CD hMatch ha1 hC2 k k' t' ht' hEq

private theorem witnessVkA1Full_core_iter
    {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (ha1 : (materializeK4SliceCert env pi1 entries).a = 1)
    (hC2 : CD.c2Count = 0)
    (j : Fin CD.R) (t : Nat) (ht : t ≤ (CD.core_sig j).fanBlocks) :
    witnessVkA1Full D E CD
      (D.boundary.owner (E.blocks ((finRotate _)^[t] (CD.coreStartPos j))).startIdx) =
    fanBndVKeyA1_sig (DPState.ofShellSig (CD.core_sig j)) (CD.gbPrev j) (CD.gbNext j) t := by
  let k : Fin (2 * CD.R) := ⟨2 * j.val, by omega⟩
  have hEv : k.val % 2 = 0 := by dsimp [k]; omega
  have hDiv : (⟨k.val / 2, by omega⟩ : Fin CD.R) = j := by apply Fin.ext; dsimp [k]; omega
  have hFanLen : (corridorFanBndsAt CD k).length = (CD.core_sig j).fanBlocks := by
    unfold corridorFanBndsAt; simp [hEv, hDiv, CD.coreFanBnds_len j]
  by_cases hlt : t < (CD.core_sig j).fanBlocks
  · have ht' : t < (corridorFanBndsAt CD k).length := by rw [hFanLen]; exact hlt
    have hEq := corridorFanBndsAt_startPos CD k t ht'
    simp only [hEv, hDiv, ↓reduceIte] at hEq
    rw [← hEq, witnessVkA1Full_bnd_at E CD k t ht']
    unfold fanBndVKeyA1; simp [hEv, hDiv]
  · set s := DPState.ofShellSig (CD.core_sig j)
    have htEq : t = (CD.core_sig j).fanBlocks := by
      change t ≤ (CD.core_sig j).fanBlocks at ht; omega
    have hStep : (finRotate _)^[t] (CD.coreStartPos j) = CD.stepStartPos j := by
      rw [stepStartPos_eq_iterate, CD.coreFanBnds_len j, htEq]
    rw [hStep]
    have hEnd := witnessVkA1Full_start_pos E CD hMatch ha1 hC2 ⟨2 * j.val + 1, by omega⟩
    have hOd : (2 * j.val + 1) % 2 ≠ 0 := by omega
    have hDivO : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin CD.R) = j := by
      apply Fin.ext; dsimp only; omega
    simp only [hOd, hDivO, ↓reduceIte] at hEnd
    rw [hEnd]
    unfold fanStartVKeyA1; simp only [hOd, hDivO, ↓reduceIte]
    rw [htEq]; exact (fanBndVKeyA1_sig_end s (CD.gbPrev j) (CD.gbNext j)).symm

private theorem witnessVkA1Full_single_iter
    {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (ha1 : (materializeK4SliceCert env pi1 entries).a = 1)
    (hC2 : CD.c2Count = 0)
    (j : Fin CD.R) {tip tipSig fSss fL fR fanF fanB fanP}
    (hst : CD.step j = .singlePocket tip tipSig fSss fL fR fanF fanB fanP)
    (t : Nat) (ht : t ≤ tipSig.fanBlocks) :
    witnessVkA1Full D E CD
      (D.boundary.owner (E.blocks ((finRotate _)^[t] (CD.stepStartPos j))).startIdx) =
    fanBndVKeyA1_sig (DPState.ofShellSig tipSig)
      (DPState.ofShellSig (CD.core_sig j)).gbR
      (DPState.ofShellSig (CD.core_sig (finRotate CD.R j))).gbL t := by
  let k : Fin (2 * CD.R) := ⟨2 * j.val + 1, by omega⟩
  have hOd : k.val % 2 ≠ 0 := by dsimp [k]; omega
  have hDiv : (⟨k.val / 2, by omega⟩ : Fin CD.R) = j := by apply Fin.ext; dsimp [k]; omega
  have hSL := CD.step_len_ok j; rw [hst] at hSL
  have hFanLen : (corridorFanBndsAt CD k).length = tipSig.fanBlocks := by
    unfold corridorFanBndsAt; simp [hOd, hDiv, hst, K4CorridorStep.fanBnds, hSL.1]
  by_cases hlt : t < tipSig.fanBlocks
  · have ht' : t < (corridorFanBndsAt CD k).length := by rw [hFanLen]; exact hlt
    have hEq := corridorFanBndsAt_startPos CD k t ht'
    simp only [hOd, hDiv, ↓reduceIte] at hEq
    rw [← hEq, witnessVkA1Full_bnd_at E CD k t ht']
    unfold fanBndVKeyA1; simp [hOd, hDiv, hst]
  · have htEq : t = tipSig.fanBlocks := by omega
    have hEndPos : (finRotate _)^[t] (CD.stepStartPos j) = CD.coreStartPos (finRotate CD.R j) := by
      have h := step_end_eq_next_core CD j
      rw [hst] at h; dsimp only [K4CorridorStep.fanBnds] at h
      rw [hSL.1] at h; rw [htEq]; exact h
    rw [hEndPos]
    let kn : Fin (2 * CD.R) := ⟨2 * (finRotate CD.R j).val, by omega⟩
    have hEvN : kn.val % 2 = 0 := by dsimp [kn]; omega
    have hDivN : (⟨kn.val / 2, by omega⟩ : Fin CD.R) = finRotate CD.R j := by
      apply Fin.ext; dsimp [kn]; omega
    have hEnd := witnessVkA1Full_start_pos E CD hMatch ha1 hC2 kn
    simp only [hEvN, hDivN, ↓reduceIte] at hEnd
    rw [hEnd]; unfold fanStartVKeyA1; simp only [hEvN, hDivN, ↓reduceIte]
    have hgbP : CD.gbPrev (finRotate CD.R j) = (DPState.ofShellSig tipSig).gbR := by
      unfold K4CorridorDecomp.gbPrev; rw [Equiv.symm_apply_apply, hst]
      simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.gbToNext, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.gbR, ha1,
        DPState.gbR, DPState.ofShellSig]
    rw [hgbP, htEq]; exact (fanBndVKeyA1_sig_end (DPState.ofShellSig tipSig) _ _).symm

private theorem ek_a1_oo {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (env : SliceEnv)
    (CD : K4CorridorDecomp D cert E) (hR4 : 4 ≤ CD.R) (hB0 : 3 ≤ cert.B0)
    (k : Fin (2 * CD.R)) (t : Nat) (ht : t < (corridorFanBndsAt CD k).length) :
    let pos := (corridorFanBndsAt CD k)[t]'ht
    let u := D.boundary.owner (E.blocks pos).startIdx
    let v := D.boundary.owner (E.blocks (finRotate cert.B0 pos)).startIdx
    witnessEkA1 env CD (u, v) = some (fanBndEKeyA1 CD k t, 1) ∧
    witnessEkA1 env CD (v, u) = some (fanBndEKeyA1 CD k t, -1) := by
  intro pos u v
  have huB := owner_mem_bnd_a1 E pos
  have hvB := owner_mem_bnd_a1 E (finRotate cert.B0 pos)
  have huND : u ∉ DeepSites D := fun h =>
    (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D u).mp
      (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D h) huB
  have hEx : ∃ p : Fin cert.B0,
      D.boundary.owner (E.blocks p).startIdx = u ∧
      D.boundary.owner (E.blocks (finRotate cert.B0 p)).startIdx = v := ⟨pos, rfl, rfl⟩
  have hPEq : hEx.choose = pos := bndOwner_inj E hEx.choose_spec.1
  have hUniq : (exists_unique_fan_of_pos CD hEx.choose).choose = (k, t) :=
    ((exists_unique_fan_of_pos CD hEx.choose).choose_spec.2 (k, t) ⟨ht, hPEq.symm⟩).symm
  have hRaw : rawEkA1 env CD (u, v) = some (fanBndEKeyA1 CD k t, 1) := by
    unfold rawEkA1; dsimp only
    rw [ite_eq_left ⟨huB, hvB⟩, dite_eq_left hEx, hUniq]
  have hpair := ek_a1_rev_of_pos (rawEkA1_noOpp env CD hR4 hB0) hRaw
  have hnd1 : ¬(u ∈ DeepSites D ∧ v ∈ DeepSites D) := fun h => huND h.1
  have hnd2 : ¬(v ∈ DeepSites D ∧ u ∈ DeepSites D) := fun h => huND h.2
  exact ⟨by unfold witnessEkA1; simp only [hnd1, ↓reduceIte]; exact hpair.1,
         by unfold witnessEkA1; simp only [hnd2, ↓reduceIte]; exact hpair.2⟩

private theorem ek_a1_spoke_core {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (env : SliceEnv)
    (CD : K4CorridorDecomp D cert E) (hR4 : 4 ≤ CD.R) (hB0 : 3 ≤ cert.B0)
    (hFanLt : ∀ j : Fin CD.R, (CD.core_sig j).fanBlocks < cert.B0)
    (j : Fin CD.R) (t : Nat) (ht : t ≤ (CD.core_sig j).fanBlocks) :
    let s := CD.core j
    let o := D.boundary.owner (E.blocks ((finRotate cert.B0)^[t] (CD.coreStartPos j))).startIdx
    let ek := fanSpokeEkA1_sig (DPState.ofShellSig (CD.core_sig j)) (CD.gbPrev j) (CD.gbNext j) t
    witnessEkA1 env CD (s, o) = some (ek, 1) ∧ witnessEkA1 env CD (o, s) = some (ek, -1) := by
  intro s o ek
  have hsS := cd_core_mem_shell_a1 CD j
  have hoB := owner_mem_bnd_a1 E ((finRotate cert.B0)^[t] (CD.coreStartPos j))
  have hsND : s ∉ DeepSites D := Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) hsS
  have hsNB : s ∉ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D :=
    (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D s).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D hsS)
  have hExC : ∃ j', CD.core j' = s := ⟨j, rfl⟩
  have hJEq : hExC.choose = j := (shell_step_unique CD).1 hExC.choose_spec
  have hExB : ∃ t', t' ≤ (DPState.ofShellSig (CD.core_sig hExC.choose)).toShellSig.fanBlocks ∧
      o = D.boundary.owner (E.blocks ((finRotate cert.B0)^[t'] (CD.coreStartPos hExC.choose))).startIdx := by
    rw [hJEq, DPState.toShellSig_ofShellSig]; exact ⟨t, ht, rfl⟩
  have hTEq : hExB.choose = t := by
    have hAux : ∀ (j' : Fin CD.R), j' = j → ∀ (t' : Nat),
        t' ≤ (DPState.ofShellSig (CD.core_sig j')).toShellSig.fanBlocks →
        o = D.boundary.owner (E.blocks ((finRotate cert.B0)^[t'] (CD.coreStartPos j'))).startIdx →
        t' = t := by
      rintro j' hj' t' ht' ho'
      subst hj'
      rw [DPState.toShellSig_ofShellSig] at ht'
      have hlt := hFanLt j'
      exact finRotate_iter_owner_inj_a1 E (CD.coreStartPos j') (by omega) (by omega) ho'.symm
    exact hAux _ hJEq _ hExB.choose_spec.1 hExB.choose_spec.2
  have hRaw : rawEkA1 env CD (s, o) = some (ek, 1) := by
    unfold rawEkA1; dsimp only
    have hNotBB : ¬(s ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D ∧ o ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D) :=
      fun h => hsNB h.1
    rw [ite_eq_right hNotBB, ite_eq_left ⟨hsS, hoB⟩]
    unfold witnessSpokeEkA1
    rw [dite_eq_left hExC]; dsimp only
    rw [dite_eq_left hExB, hTEq]
    congr 1; congr 1
    have hC : ∀ (j' : Fin CD.R), j' = j →
        fanSpokeEkA1_sig (DPState.ofShellSig (CD.core_sig j')) (CD.gbPrev j') (CD.gbNext j') t = ek := by
      rintro _ rfl; rfl
    exact hC _ hJEq
  have hpair := ek_a1_rev_of_pos (rawEkA1_noOpp env CD hR4 hB0) hRaw
  have hnd1 : ¬(s ∈ DeepSites D ∧ o ∈ DeepSites D) := fun h => hsND h.1
  have hnd2 : ¬(o ∈ DeepSites D ∧ s ∈ DeepSites D) := fun h => hsND h.2
  exact ⟨by unfold witnessEkA1; simp only [hnd1, ↓reduceIte]; exact hpair.1,
         by unfold witnessEkA1; simp only [hnd2, ↓reduceIte]; exact hpair.2⟩

private theorem ek_a1_spoke_single {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (env : SliceEnv)
    (CD : K4CorridorDecomp D cert E) (hR4 : 4 ≤ CD.R) (hB0 : 3 ≤ cert.B0)
    (hFanLt : ∀ j : Fin CD.R, (CD.step j).fanBnds.length < cert.B0)
    (j : Fin CD.R) {tip tipSig fSss fL fR fanF fanB fanP}
    (hst : CD.step j = .singlePocket tip tipSig fSss fL fR fanF fanB fanP)
    (t : Nat) (ht : t ≤ tipSig.fanBlocks) :
    let s1 := DPState.ofShellSig (CD.core_sig j)
    let s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
    let o := D.boundary.owner (E.blocks ((finRotate cert.B0)^[t] (CD.stepStartPos j))).startIdx
    let ek := fanSpokeEkA1_sig (DPState.ofShellSig tipSig) s1.gbR s2.gbL t
    witnessEkA1 env CD (tip, o) = some (ek, 1) ∧ witnessEkA1 env CD (o, tip) = some (ek, -1) := by
  intro s1 s2 o ek
  have hMem : tip ∈ (CD.step j).shellSites := by simp [hst, K4CorridorStep.shellSites]
  have hsS := cd_step_shell_mem_a1 CD j hMem
  have hoB := owner_mem_bnd_a1 E ((finRotate cert.B0)^[t] (CD.stepStartPos j))
  have hsND : tip ∉ DeepSites D := Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) hsS
  have hsNB : tip ∉ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D :=
    (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D tip).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D hsS)
  have hNotC : ¬∃ j', CD.core j' = tip := fun ⟨j', hj'⟩ =>
    (shell_step_unique CD).2.2.1 j' j (hj' ▸ hMem)
  have hExSt : ∃ j', tip ∈ (CD.step j').shellSites := ⟨j, hMem⟩
  have hJEq : hExSt.choose = j := (shell_step_unique CD).2.1 hExSt.choose j tip hExSt.choose_spec hMem
  have hSL := CD.step_len_ok j; rw [hst] at hSL
  have hLt : tipSig.fanBlocks < cert.B0 := by
    have h := hFanLt j; rw [hst] at h; dsimp only [K4CorridorStep.fanBnds] at h; omega
  have hExB : ∃ t', t' ≤ tipSig.fanBlocks ∧
      o = D.boundary.owner (E.blocks ((finRotate cert.B0)^[t'] (CD.stepStartPos j))).startIdx :=
    ⟨t, ht, rfl⟩
  have hTEq : hExB.choose = t := by
    obtain ⟨htL, hoEq⟩ := hExB.choose_spec
    exact finRotate_iter_owner_inj_a1 E (CD.stepStartPos j) (by omega) (by omega) hoEq.symm
  have hRaw : rawEkA1 env CD (tip, o) = some (ek, 1) := by
    unfold rawEkA1; dsimp only
    have hNotBB : ¬(tip ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D ∧ o ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D) :=
      fun h => hsNB h.1
    rw [ite_eq_right hNotBB, ite_eq_left ⟨hsS, hoB⟩]
    unfold witnessSpokeEkA1
    rw [dite_eq_right hNotC, dite_eq_left hExSt]; dsimp only
    rw [hJEq, hst]; dsimp only
    rw [ite_eq_left rfl, dite_eq_left hExB, hTEq]
  have hpair := ek_a1_rev_of_pos (rawEkA1_noOpp env CD hR4 hB0) hRaw
  have hnd1 : ¬(tip ∈ DeepSites D ∧ o ∈ DeepSites D) := fun h => hsND h.1
  have hnd2 : ¬(o ∈ DeepSites D ∧ tip ∈ DeepSites D) := fun h => hsND h.2
  exact ⟨by unfold witnessEkA1; simp only [hnd1, ↓reduceIte]; exact hpair.1,
         by unfold witnessEkA1; simp only [hnd2, ↓reduceIte]; exact hpair.2⟩

private theorem ek_a1_ss {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (env : SliceEnv)
    (CD : K4CorridorDecomp D cert E) (hR4 : 4 ≤ CD.R) (hB0 : 3 ≤ cert.B0)
    (j : Fin CD.R) {a b : Fin D.m} {ek : EKey}
    (hFwd : isForwardSSEdgeA1 CD j a b) (hVal : stepSSEkA1 CD j a b = some (ek, 1)) :
    witnessEkA1 env CD (a, b) = some (ek, 1) ∧ witnessEkA1 env CD (b, a) = some (ek, -1) := by
  obtain ⟨haM, hbM⟩ := isForwardSSEdgeA1_mem CD hFwd
  have haS : a ∈ ShellSites D := haM.elim (fun h => h ▸ cd_core_mem_shell_a1 CD j) (cd_step_shell_mem_a1 CD j)
  have hbS : b ∈ ShellSites D := hbM.elim (fun h => h ▸ cd_core_mem_shell_a1 CD _) (cd_step_shell_mem_a1 CD j)
  have haNB : a ∉ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D :=
    (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D a).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D haS)
  have hbNB : b ∉ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D :=
    (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D b).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D hbS)
  have haND : a ∉ DeepSites D := Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) haS
  have hEx : ∃ j', isForwardSSEdgeA1 CD j' a b := ⟨j, hFwd⟩
  have hJEq : hEx.choose = j := isForwardSSEdgeA1_unique CD hEx.choose_spec hFwd
  have hRaw : rawEkA1 env CD (a, b) = some (ek, 1) := by
    unfold rawEkA1; dsimp only
    have h1 : ¬(a ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D ∧ b ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D) :=
      fun h => haNB h.1
    have h2 : ¬(a ∈ ShellSites D ∧ b ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D) := fun h => hbNB h.2
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left ⟨haS, hbS⟩]
    unfold witnessSSEkA1; rw [dite_eq_left hEx, hJEq, hVal]
  have hpair := ek_a1_rev_of_pos (rawEkA1_noOpp env CD hR4 hB0) hRaw
  have hnd1 : ¬(a ∈ DeepSites D ∧ b ∈ DeepSites D) := fun h => haND h.1
  have hnd2 : ¬(b ∈ DeepSites D ∧ a ∈ DeepSites D) := fun h => haND h.2
  exact ⟨by unfold witnessEkA1; simp only [hnd1, ↓reduceIte]; exact hpair.1,
         by unfold witnessEkA1; simp only [hnd2, ↓reduceIte]; exact hpair.2⟩

private theorem ek_a1_sd {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (env : SliceEnv)
    (CD : K4CorridorDecomp D cert E) (hR4 : 4 ≤ CD.R) (hB0 : 3 ≤ cert.B0)
    (j : Fin CD.R) {d : Fin D.m} (hd : d ∈ DeepSites D) :
    let ek := sdKeyLp (DPState.ofShellSig (CD.core_sig j)) (onlineDeepVKeyOf D env.p env.c.d d)
    witnessEkA1 env CD (CD.core j, d) = some (ek, 1) ∧
    witnessEkA1 env CD (d, CD.core j) = some (ek, -1) := by
  intro ek
  have hsS := cd_core_mem_shell_a1 CD j
  have hsNB : CD.core j ∉ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D :=
    (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D hsS)
  have hsND : CD.core j ∉ DeepSites D :=
    Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) hsS
  have hdNS : d ∉ ShellSites D := fun h =>
    Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) h hd
  have hExC : ∃ j', CD.core j' = CD.core j := ⟨j, rfl⟩
  have hJEq : hExC.choose = j := (shell_step_unique CD).1 hExC.choose_spec
  have hRaw : rawEkA1 env CD (CD.core j, d) = some (ek, 1) := by
    unfold rawEkA1; dsimp only
    have h1 : ¬(CD.core j ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D ∧ d ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D) :=
      fun h => hsNB h.1
    have h2 : ¬(CD.core j ∈ ShellSites D ∧ d ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D) := fun h =>
      (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D d).mp
        (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hd) h.2
    have h3 : ¬(CD.core j ∈ ShellSites D ∧ d ∈ ShellSites D) := fun h => hdNS h.2
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left ⟨hsS, hd⟩]
    unfold witnessSDEkA1; rw [dite_eq_left hExC, hJEq]
  have hpair := ek_a1_rev_of_pos (rawEkA1_noOpp env CD hR4 hB0) hRaw
  have hnd1 : ¬(CD.core j ∈ DeepSites D ∧ d ∈ DeepSites D) := fun h => hsND h.1
  have hnd2 : ¬(d ∈ DeepSites D ∧ CD.core j ∈ DeepSites D) := fun h => hsND h.2
  exact ⟨by unfold witnessEkA1; simp only [hnd1, ↓reduceIte]; exact hpair.1,
         by unfold witnessEkA1; simp only [hnd2, ↓reduceIte]; exact hpair.2⟩

private theorem ek_a1_dd {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (env : SliceEnv)
    (CD : K4CorridorDecomp D cert E) {d1 d2 : Fin D.m}
    (hd1 : d1 ∈ DeepSites D) (hd2 : d2 ∈ DeepSites D) (hne : d1 ≠ d2) :
    witnessEkA1 env CD (d1, d2) =
      some (ddEdgeKeyA1 (onlineDeepVKeyOf D env.p env.c.d d2)
        (onlineDeepVKeyOf D env.p env.c.d d1)) := by
  unfold witnessEkA1; simp [hd1, hd2, hne]

/-! ### 6C. `sooFanLp`, `resolveFaceList` Splitting & Face / Boundary / Pad Matching -/

private theorem resolveFaceList_append_a1 (env : SliceEnv) (l1 l2 : List FKey)
    {fIdxs pIdxs : List Nat} {tot : Int}
    (h : resolveFaceList env (l1 ++ l2) = some (fIdxs, pIdxs, tot)) :
    ∃ f1 p1 t1 f2 p2 t2,
      resolveFaceList env l1 = some (f1, p1, t1) ∧
      resolveFaceList env l2 = some (f2, p2, t2) ∧
      fIdxs = f1 ++ f2 ∧ pIdxs = p1 ++ p2 ∧ tot = t1 + t2 := by
  induction l1 generalizing fIdxs pIdxs tot with
  | nil =>
    exact ⟨[], [], 0, fIdxs, pIdxs, tot, rfl, h, rfl, rfl, by omega⟩
  | cons fk rest ih =>
    rw [List.cons_append] at h
    unfold resolveFaceList at h
    obtain ⟨⟨fs, ps, rtot⟩, hrec, htail⟩ := option_bind_inv_a1 h
    obtain ⟨f1, p1, t1, f2, p2, t2, hr1, hr2, hfs, hps, htot⟩ := ih hrec
    by_cases hpad : (fk.tag == tPAD) = true
    · simp only [hpad, ↓reduceIte] at htail
      obtain ⟨⟨idx, v⟩, hsp, hret⟩ := option_bind_inv_a1 htail
      simp only [Option.some.injEq, Prod.mk.injEq] at hret
      rcases hret with ⟨rfl, rfl, rfl⟩
      refine ⟨f1, idx :: p1, v + t1, f2, p2, t2, ?_, hr2, hfs, by rw [hps]; rfl, by omega⟩
      unfold resolveFaceList; simp [hr1, hpad, hsp]
    · have hpadF : (fk.tag == tPAD) = false := Bool.eq_false_iff.mpr hpad
      simp only [hpadF, Bool.false_eq_true, ↓reduceIte] at htail
      obtain ⟨⟨idx, v⟩, hsf, hret⟩ := option_bind_inv_a1 htail
      simp only [Option.some.injEq, Prod.mk.injEq] at hret
      rcases hret with ⟨rfl, rfl, rfl⟩
      refine ⟨idx :: f1, p1, v + t1, f2, p2, t2, ?_, hr2, by rw [hfs]; rfl, hps, by omega⟩
      unfold resolveFaceList; simp [hr1, hpadF, hsf]

private theorem resolveFaceList_lp_key_eq {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {fsL fsR : Array FKey} {fPad : FKey}
    (hnpL : ∀ fk ∈ fsL.toList, fk.tag ≠ tPAD)
    (hnpR : ∀ fk ∈ fsR.toList, fk.tag ≠ tPAD)
    (hPad : fPad.tag = tPAD)
    {fIdxs pIdxs : List Nat} {tot : Int}
    (hres : resolveFaceList env ((fsL.push fPad) ++ fsR).toList = some (fIdxs, pIdxs, tot)) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots env ((fsL.push fPad) ++ fsR).toList = (fIdxs, pIdxs) ∧
    (∀ (t : Nat) (ht : t < fsL.size + fsR.size),
      env.faceKeys.getD (fIdxs.getD t 0) default =
        if hlt : t < fsL.size then fsL[t]'hlt else fsR[t - fsL.size]'(by omega)) ∧
    pIdxs.length = 1 ∧
    env.padKeys.getD (pIdxs.getD 0 0) default = fPad := by
  have hList : ((fsL.push fPad) ++ fsR).toList = fsL.toList ++ ([fPad] ++ fsR.toList) := by
    simp [Array.toList_append, Array.toList_push, List.append_assoc]
  rw [hList] at hres ⊢
  obtain ⟨f1, p1, t1, fPR, pPR, tPR, hr1, hrPR, hfEq, hpEq, _⟩ :=
    resolveFaceList_append_a1 env fsL.toList ([fPad] ++ fsR.toList) hres
  obtain ⟨fP, pP, tP, f2, p2, t2, hrP, hr2, hfPR, hpPR, _⟩ :=
    resolveFaceList_append_a1 env [fPad] fsR.toList hrPR
  obtain ⟨hSpL, hKeyL⟩ := resolveFaceList_noPad_key_eq hcache hinit hr1 hnpL
  obtain ⟨hSpR, hKeyR⟩ := resolveFaceList_noPad_key_eq hcache hinit hr2 hnpR
  have hPInv : ∃ pIdx vP, env.padSlotOpt fPad = some (pIdx, vP) ∧
      fP = [] ∧ pP = [pIdx] ∧ env.padKeys.getD pIdx default = fPad := by
    unfold resolveFaceList at hrP
    simp only [hPad, beq_self_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind] at hrP
    obtain ⟨⟨idx, v⟩, hsp, hret⟩ := option_bind_inv_a1 hrP
    simp only [Option.some.injEq, Prod.mk.injEq] at hret
    rcases hret with ⟨rfl, rfl, _⟩
    exact ⟨idx, v, hsp, rfl, rfl, (padSlotOpt_spec hcache hinit hsp).2.2.1⟩
  obtain ⟨pIdx, vP, hPadOpt, rfl, rfl, hPadKey⟩ := hPInv
  have hSpSnd (l : List FKey) (hnp : ∀ fk ∈ l, fk.tag ≠ tPAD) :
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots env l).2 = [] := by
    induction l with
    | nil => rfl
    | cons fk rest ih =>
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots
      have hne : fk.tag ≠ tPAD := hnp fk (by simp)
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact ih fun x hx => hnp x (by simp [hx])
  have hResSp (l : List FKey) {fs' ps' : List Nat} {tt : Int}
      (hrl : resolveFaceList env l = some (fs', ps', tt)) :
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots env l = (fs', ps') := by
    induction l generalizing fs' ps' tt with
    | nil =>
      simp only [resolveFaceList, Option.some.injEq, Prod.mk.injEq] at hrl
      rcases hrl with ⟨rfl, rfl, rfl⟩; rfl
    | cons hd tl ih =>
      unfold resolveFaceList at hrl
      obtain ⟨⟨fa, pa, ta⟩, hrc, htl⟩ := option_bind_inv_a1 hrl
      by_cases hp : (hd.tag == tPAD) = true
      · simp only [hp, ↓reduceIte] at htl
        obtain ⟨⟨ix, vx⟩, hps, hret⟩ := option_bind_inv_a1 htl
        simp only [Option.some.injEq, Prod.mk.injEq] at hret
        rcases hret with ⟨rfl, rfl, rfl⟩
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots
        rw [hp, (padSlotOpt_spec hcache hinit hps).2.1, ih hrc]; simp
      · have hpF : (hd.tag == tPAD) = false := Bool.eq_false_iff.mpr hp
        simp only [hpF, Bool.false_eq_true, ↓reduceIte] at htl
        obtain ⟨⟨ix, vx⟩, hfs, hret⟩ := option_bind_inv_a1 htl
        simp only [Option.some.injEq, Prod.mk.injEq] at hret
        rcases hret with ⟨rfl, rfl, rfl⟩
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots
        rw [hpF, (faceSlotOpt_spec hcache hinit hfs).2.1, ih hrc]; simp
  have hP1Empty : p1 = [] := (congrArg Prod.snd (hResSp fsL.toList hr1)).symm.trans (hSpSnd fsL.toList hnpL)
  have hP2Empty : p2 = [] := (congrArg Prod.snd (hResSp fsR.toList hr2)).symm.trans (hSpSnd fsR.toList hnpR)
  subst hP1Empty; subst hP2Empty
  have hf1Eq : f1 = fsL.toList.map env.faceSlotOf :=
    (congrArg Prod.fst (hResSp fsL.toList hr1)).symm.trans
      (congrArg Prod.fst (splitFaceSlots_eq_map_of_noPad env fsL.toList hnpL))
  have hf2Eq : f2 = fsR.toList.map env.faceSlotOf :=
    (congrArg Prod.fst (hResSp fsR.toList hr2)).symm.trans
      (congrArg Prod.fst (splitFaceSlots_eq_map_of_noPad env fsR.toList hnpR))
  have hF1Len : f1.length = fsL.size := by rw [hf1Eq]; simp
  have hF2Len : f2.length = fsR.size := by rw [hf2Eq]; simp
  have hSpAppend (l1 l2 : List FKey) :
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots env (l1 ++ l2) =
        ((DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots env l1).1 ++ (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots env l2).1,
         (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots env l1).2 ++ (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots env l2).2) := by
    induction l1 with
    | nil => simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots]
    | cons fk rest ih =>
      simp only [List.cons_append]
      rw [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots, ih]
      by_cases htag : fk.tag = tPAD <;> simp [htag]
  have hSpP : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots env [fPad] = ([], [pIdx]) := by
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots
    simp only [hPad, beq_self_eq_true, ↓reduceIte, (padSlotOpt_spec hcache hinit hPadOpt).2.1]
    rfl
  refine ⟨?_, fun t ht => ?_, by rw [hpEq, hpPR]; simp, by rw [hpEq, hpPR]; simpa using hPadKey⟩
  · rw [hSpAppend, hSpAppend]
    apply Prod.ext
    · rw [hResSp fsL.toList hr1, hSpP, hResSp fsR.toList hr2, hfEq, hfPR]
    · rw [hResSp fsL.toList hr1, hSpP, hResSp fsR.toList hr2, hpEq, hpPR]
  rw [hfEq, hfPR, List.nil_append]
  by_cases hlt : t < fsL.size
  · simp only [hlt, ↓reduceDIte]
    have ht1 : t < f1.length := by omega
    rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega), List.getElem_append_left ht1]
    have h := hKeyL t (by simpa using hlt)
    have hIdx : f1[t]'ht1 = env.faceSlotOf (fsL.toList[t]'(by simpa using hlt)) := by
      simp [hf1Eq]
    rw [hIdx]
    simpa [Array.getElem_toList] using h
  · simp only [hlt, ↓reduceDIte]
    have ht2 : t - fsL.size < f2.length := by omega
    rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
      List.getElem_append_right (by omega)]
    have h := hKeyR (t - fsL.size) (by simp; omega)
    have hIdx : f2[t - f1.length]'(by omega) = env.faceSlotOf (fsR.toList[t - fsL.size]'(by simp; omega)) := by
      simp [hf2Eq, hF1Len]
    rw [hIdx]
    simpa [Array.getElem_toList] using h

private theorem sooFanLp_elem_nonLp (sig : DPState) (gbP gbN : Nat) (hNLp : sig.isLp = false) :
    let r := sooFanLp sig gbP gbN
    r.2.2.1 = none ∧ r.2.2.2 = #[] ∧ r.1.size = sig.g ∧ r.2.1.size = sig.g ∧
    (∀ fk ∈ r.1.toList, fk.tag ≠ tPAD) ∧
    (∀ (t : Nat) (ht : t < sig.g),
      r.1[t]'(by simp [r, sooFanLp, hNLp, show sig.g ≠ 0 by omega, ht]) =
        canonFKey tSOO
          ⟨sig.sv, some (mkOO (fanBndVKeyA1_sig sig gbP gbN t) (fanBndVKeyA1_sig sig gbP gbN (t + 1))), 1⟩
          ⟨fanBndVKeyA1_sig sig gbP gbN t, some (fanSpokeEkA1_sig sig gbP gbN (t + 1)), -1⟩
          ⟨fanBndVKeyA1_sig sig gbP gbN (t + 1), some (fanSpokeEkA1_sig sig gbP gbN t), 1⟩ ∧
      r.2.1[t]'(by simp [r, sooFanLp, hNLp, show sig.g ≠ 0 by omega, ht]) =
        ⟨fanBndVKeyA1_sig sig gbP gbN t, fanBndVKeyA1_sig sig gbP gbN (t + 1),
         mkOO (fanBndVKeyA1_sig sig gbP gbN t) (fanBndVKeyA1_sig sig gbP gbN (t + 1)), true, 0⟩) := by
  by_cases hg0 : sig.g = 0
  · refine ⟨by simp [sooFanLp, hNLp, hg0], by simp [sooFanLp, hNLp, hg0],
      by simp [sooFanLp, hNLp, hg0], by simp [sooFanLp, hNLp, hg0],
      by simp [sooFanLp, hNLp, hg0], fun t ht => by omega⟩
  · have hOSeq_eq (k : Nat) (hk : k ≤ sig.g) :
        ((#[oSharedLp gbP 1] ++ Array.replicate (sig.g - 1) (mkV0 tO3)).push (oSharedLp 1 gbN)).getD k default =
          fanBndVKeyA1_sig sig gbP gbN k := by
      unfold fanBndVKeyA1_sig
      simp only [hNLp, Bool.not_false, hg0, ↓reduceIte]
      have hszA : (#[oSharedLp gbP 1] ++ Array.replicate (sig.g - 1) (mkV0 tO3)).size = sig.g := by
        simp; omega
      have hsz : ((#[oSharedLp gbP 1] ++ Array.replicate (sig.g - 1) (mkV0 tO3)).push (oSharedLp 1 gbN)).size = sig.g + 1 := by
        simp; omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
      by_cases hk0 : k = 0
      · subst hk0
        rw [Array.getElem_push_lt (by omega : 0 < (#[oSharedLp gbP 1] ++ Array.replicate (sig.g - 1) (mkV0 tO3)).size)]
        simp
      · by_cases hkg : k = sig.g
        · subst hkg
          have h := Array.getElem_push_eq (xs := #[oSharedLp gbP 1] ++ Array.replicate (sig.g - 1) (mkV0 tO3)) (x := oSharedLp 1 gbN)
          simp only [hszA] at h
          rw [h]; simp [hk0]
        · have hltA : k < (#[oSharedLp gbP 1] ++ Array.replicate (sig.g - 1) (mkV0 tO3)).size := by omega
          rw [Array.getElem_push_lt hltA]
          simp [hk0, hkg, Array.getElem_append]
    have hEk_eq (k : Nat) (hk : k ≤ sig.g) :
        mkE1 (if k = 0 then tSO_L else if k = sig.g then tSO_R else tSO_in)
          (.vtx (fanBndVKeyA1_sig sig gbP gbN k)) =
        fanSpokeEkA1_sig sig gbP gbN k := by
      unfold fanSpokeEkA1_sig
      simp only [hNLp, Bool.not_false, hg0, ↓reduceIte]
      split_ifs <;> rfl
    refine ⟨by simp [sooFanLp, hNLp, hg0], by simp [sooFanLp, hNLp, hg0],
      by simp [sooFanLp, hNLp, hg0], by simp [sooFanLp, hNLp, hg0], ?_, ?_⟩
    · intro fk hfk
      simp only [sooFanLp, hNLp, Bool.not_false, beq_false_of_ne hg0, Bool.false_eq_true, ↓reduceIte,
        Array.toList_ofFn, List.mem_ofFn] at hfk
      obtain ⟨i, rfl⟩ := hfk
      exact canonFKey_tag_ne_tPAD (by decide) _ _ _
    · intro t ht
      have hOA := hOSeq_eq t (by omega)
      have hOB := hOSeq_eq (t + 1) (by omega)
      have hEA : mkE1 (if t == 0 then tSO_L else tSO_in) (.vtx (fanBndVKeyA1_sig sig gbP gbN t)) =
          fanSpokeEkA1_sig sig gbP gbN t := by
        rw [← hEk_eq t (by omega)]; congr 1
        by_cases ht0 : t = 0 <;> simp [ht0, show t ≠ sig.g by omega]
      have hEB : mkE1 (if t + 1 == sig.g then tSO_R else tSO_in) (.vtx (fanBndVKeyA1_sig sig gbP gbN (t + 1))) =
          fanSpokeEkA1_sig sig gbP gbN (t + 1) := by
        unfold fanSpokeEkA1_sig
        simp only [hNLp, Bool.not_false, hg0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        by_cases hlast : t + 1 = sig.g <;> simp [hlast]
      constructor
      · simp only [sooFanLp, hNLp, Bool.not_false, beq_false_of_ne hg0, Bool.false_eq_true, ↓reduceIte, Array.getElem_ofFn]
        rw [hOA, hOB, hEA, hEB]
      · simp only [sooFanLp, hNLp, Bool.not_false, beq_false_of_ne hg0, Bool.false_eq_true, ↓reduceIte, Array.getElem_ofFn]
        rw [hOA, hOB]

private theorem sooFanLp_elem_lp (sig : DPState) (gbP gbN : Nat) (hLp : sig.isLp = true) :
    let oA := fanBndVKeyA1_sig sig gbP gbN sig.gL
    let oD := fanBndVKeyA1_sig sig gbP gbN (sig.gL + 1)
    let ekPA := fanSpokeEkA1_sig sig gbP gbN sig.gL
    let ekPD := fanSpokeEkA1_sig sig gbP gbN (sig.gL + 1)
    let fPad : FKey := ⟨tPAD, ⟨sig.sv, some (mkOOLad oA oD), 1⟩, ⟨oA, some ekPD, -1⟩, ⟨oD, some ekPA, 1⟩⟩
    let bPad : BBase := ⟨oA, oD, mkOOLad oA oD, true, 1⟩
    ∃ (fsL fsR : Array FKey) (bsL bsR : Array BBase),
      sooFanLp sig gbP gbN = ((fsL.push fPad) ++ fsR, bsL, some bPad, bsR) ∧
      ∃ (hfsL : fsL.size = sig.gL) (hfsR : fsR.size = sig.gR)
        (hbsL : bsL.size = sig.gL) (hbsR : bsR.size = sig.gR),
      (∀ fk ∈ fsL.toList, fk.tag ≠ tPAD) ∧ (∀ fk ∈ fsR.toList, fk.tag ≠ tPAD) ∧
      fPad.tag = tPAD ∧
      (∀ (t : Nat) (ht : t < sig.gL),
        fsL[t]'(by omega) =
          canonFKey tSOO
            ⟨sig.sv, some (mkOO (fanBndVKeyA1_sig sig gbP gbN t) (fanBndVKeyA1_sig sig gbP gbN (t + 1))), 1⟩
            ⟨fanBndVKeyA1_sig sig gbP gbN t, some (fanSpokeEkA1_sig sig gbP gbN (t + 1)), -1⟩
            ⟨fanBndVKeyA1_sig sig gbP gbN (t + 1), some (fanSpokeEkA1_sig sig gbP gbN t), 1⟩ ∧
        bsL[t]'(by omega) =
          ⟨fanBndVKeyA1_sig sig gbP gbN t, fanBndVKeyA1_sig sig gbP gbN (t + 1),
           mkOO (fanBndVKeyA1_sig sig gbP gbN t) (fanBndVKeyA1_sig sig gbP gbN (t + 1)), true, 0⟩) ∧
      (∀ (u : Nat) (hu : u < sig.gR),
        let idx := sig.gL + 1 + u
        fsR[u]'(by omega) =
          canonFKey tSOO
            ⟨sig.sv, some (mkOO (fanBndVKeyA1_sig sig gbP gbN idx) (fanBndVKeyA1_sig sig gbP gbN (idx + 1))), 1⟩
            ⟨fanBndVKeyA1_sig sig gbP gbN idx, some (fanSpokeEkA1_sig sig gbP gbN (idx + 1)), -1⟩
            ⟨fanBndVKeyA1_sig sig gbP gbN (idx + 1), some (fanSpokeEkA1_sig sig gbP gbN idx), 1⟩ ∧
        bsR[u]'(by omega) =
          ⟨fanBndVKeyA1_sig sig gbP gbN idx, fanBndVKeyA1_sig sig gbP gbN (idx + 1),
           mkOO (fanBndVKeyA1_sig sig gbP gbN idx) (fanBndVKeyA1_sig sig gbP gbN (idx + 1)), true, 0⟩) := by
  have hoA : fanBndVKeyA1_sig sig gbP gbN sig.gL = if sig.gL == 0 then oSharedLp gbP 3 else mkV0 tO_LA := by
    unfold fanBndVKeyA1_sig
    simp only [hLp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : sig.gL = 0 <;> simp [h0]
  have hoD : fanBndVKeyA1_sig sig gbP gbN (sig.gL + 1) = if sig.gR == 0 then oSharedLp 3 gbN else mkV0 tO_LD := by
    unfold fanBndVKeyA1_sig
    simp only [hLp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show sig.gL + 1 ≠ 0 by omega, show ¬(sig.gL + 1 < sig.gL) by omega,
      show sig.gL + 1 ≠ sig.gL by omega]
    by_cases h0 : sig.gR = 0 <;> simp [h0]
  have hekPA : fanSpokeEkA1_sig sig gbP gbN sig.gL =
      mkE1 tSO_LP_A (.vtx (if sig.gL == 0 then oSharedLp gbP 3 else mkV0 tO_LA)) := by
    unfold fanSpokeEkA1_sig; simp only [hLp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hoA]
  have hekPD : fanSpokeEkA1_sig sig gbP gbN (sig.gL + 1) =
      mkE1 tSO_LP_D (.vtx (if sig.gR == 0 then oSharedLp 3 gbN else mkV0 tO_LD)) := by
    unfold fanSpokeEkA1_sig
    simp only [hLp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show sig.gL + 1 ≠ sig.gL by omega, hoD]
  set oA := if sig.gL == 0 then oSharedLp gbP 3 else mkV0 tO_LA
  set oD := if sig.gR == 0 then oSharedLp 3 gbN else mkV0 tO_LD
  set ekPA := mkE1 tSO_LP_A (.vtx oA)
  set ekPD := mkE1 tSO_LP_D (.vtx oD)
  let pL : Array FKey × Array BBase :=
    if sig.gL == 0 then (#[], #[])
    else
      let oSeqL := (#[oSharedLp gbP 1] ++ Array.replicate (sig.gL - 1) (mkV0 tO3)).push oA
      (Array.ofFn fun i : Fin sig.gL =>
        let oa := oSeqL.getD i.val default
        let ob := oSeqL.getD (i.val + 1) default
        let eka := mkE1 (if i.val == 0 then tSO_L else tSO_in) (.vtx oa)
        let ekb := if i.val + 1 == sig.gL then ekPA else mkE1 tSO_in (.vtx ob)
        canonFKey tSOO ⟨sig.sv, some (mkOO oa ob), 1⟩ ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩,
       Array.ofFn fun i : Fin sig.gL =>
        let oa := oSeqL.getD i.val default
        let ob := oSeqL.getD (i.val + 1) default
        ⟨oa, ob, mkOO oa ob, true, 0⟩)
  let pR : Array FKey × Array BBase :=
    if sig.gR == 0 then (#[], #[])
    else
      let oSeqR := (#[oD] ++ Array.replicate (sig.gR - 1) (mkV0 tO3)).push (oSharedLp 1 gbN)
      (Array.ofFn fun i : Fin sig.gR =>
        let oa := oSeqR.getD i.val default
        let ob := oSeqR.getD (i.val + 1) default
        let eka := if i.val == 0 then ekPD else mkE1 tSO_in (.vtx oa)
        let ekb := mkE1 (if i.val + 1 == sig.gR then tSO_R else tSO_in) (.vtx ob)
        canonFKey tSOO ⟨sig.sv, some (mkOO oa ob), 1⟩ ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩,
       Array.ofFn fun i : Fin sig.gR =>
        let oa := oSeqR.getD i.val default
        let ob := oSeqR.getD (i.val + 1) default
        ⟨oa, ob, mkOO oa ob, true, 0⟩)
  refine ⟨pL.1, pR.1, pL.2, pR.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · rw [hoA, hoD, hekPA, hekPD]
    unfold sooFanLp; simp only [hLp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
  · by_cases h0 : sig.gL = 0 <;> simp [pL, h0]
  · by_cases h0 : sig.gR = 0 <;> simp [pR, h0]
  · by_cases h0 : sig.gL = 0 <;> simp [pL, h0]
  · by_cases h0 : sig.gR = 0 <;> simp [pR, h0]
  · intro fk hfk
    by_cases h0 : sig.gL = 0
    · simp [pL, h0] at hfk
    · simp only [pL, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte,
        Array.toList_ofFn, List.mem_ofFn] at hfk
      obtain ⟨i, rfl⟩ := hfk; exact canonFKey_tag_ne_tPAD (by decide) _ _ _
  · intro fk hfk
    by_cases h0 : sig.gR = 0
    · simp [pR, h0] at hfk
    · simp only [pR, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte,
        Array.toList_ofFn, List.mem_ofFn] at hfk
      obtain ⟨i, rfl⟩ := hfk; exact canonFKey_tag_ne_tPAD (by decide) _ _ _
  · intro t ht
    have h0 : sig.gL ≠ 0 := by omega
    have hOSeqL (k : Nat) (hk : k ≤ sig.gL) :
        ((#[oSharedLp gbP 1] ++ Array.replicate (sig.gL - 1) (mkV0 tO3)).push oA).getD k default =
          fanBndVKeyA1_sig sig gbP gbN k := by
      have hszA : (#[oSharedLp gbP 1] ++ Array.replicate (sig.gL - 1) (mkV0 tO3)).size = sig.gL := by
        simp; omega
      have hsz : ((#[oSharedLp gbP 1] ++ Array.replicate (sig.gL - 1) (mkV0 tO3)).push oA).size = sig.gL + 1 := by
        simp; omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
      by_cases hkg : k = sig.gL
      · subst hkg; rw [hoA]
        have h := Array.getElem_push_eq (xs := #[oSharedLp gbP 1] ++ Array.replicate (sig.gL - 1) (mkV0 tO3)) (x := oA)
        simp only [hszA] at h; rw [h]
      · have hltA : k < (#[oSharedLp gbP 1] ++ Array.replicate (sig.gL - 1) (mkV0 tO3)).size := by omega
        rw [Array.getElem_push_lt hltA]
        unfold fanBndVKeyA1_sig; simp only [hLp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hk0 : k = 0
        · subst hk0; simp [h0]
        · simp only [hk0, show k < sig.gL by omega, ↓reduceIte, Array.getElem_append]
          simp [show ¬(k < 1) by omega]
    have hOA := hOSeqL t (by omega)
    have hOB := hOSeqL (t + 1) (by omega)
    have hEA : mkE1 (if t == 0 then tSO_L else tSO_in) (.vtx (fanBndVKeyA1_sig sig gbP gbN t)) =
        fanSpokeEkA1_sig sig gbP gbN t := by
      unfold fanSpokeEkA1_sig; simp only [hLp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases ht0 : t = 0
      · subst ht0
        simp only [beq_self_eq_true, ↓reduceIte, show 0 ≠ sig.gL by omega, show 0 ≠ sig.gL + 1 by omega]
      · simp only [beq_false_of_ne ht0, Bool.false_eq_true, ↓reduceIte,
          show t ≠ sig.gL by omega, show t ≠ sig.gL + 1 by omega, ht0,
          show t ≠ sig.gL + 1 + sig.gR by omega]
    have hEB : (if t + 1 == sig.gL then ekPA
        else mkE1 tSO_in (.vtx (fanBndVKeyA1_sig sig gbP gbN (t + 1)))) =
        fanSpokeEkA1_sig sig gbP gbN (t + 1) := by
      by_cases hlast : t + 1 = sig.gL
      · simp only [hlast, beq_self_eq_true, ↓reduceIte]; exact hekPA.symm
      · simp only [beq_false_of_ne hlast, Bool.false_eq_true, ↓reduceIte]
        unfold fanSpokeEkA1_sig; simp only [hLp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hlast, show t + 1 ≠ sig.gL + 1 by omega, show t + 1 ≠ 0 by omega,
          show t + 1 ≠ sig.gL + 1 + sig.gR by omega]
    constructor
    · simp only [pL, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte, Array.getElem_ofFn]
      rw [hOA, hOB, hEA, hEB]
    · simp only [pL, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte, Array.getElem_ofFn]
      rw [hOA, hOB]
  · intro u hu
    have h0 : sig.gR ≠ 0 := by omega
    have hOSeqR (k : Nat) (hk : k ≤ sig.gR) :
        ((#[oD] ++ Array.replicate (sig.gR - 1) (mkV0 tO3)).push (oSharedLp 1 gbN)).getD k default =
          fanBndVKeyA1_sig sig gbP gbN (sig.gL + 1 + k) := by
      have hszA : (#[oD] ++ Array.replicate (sig.gR - 1) (mkV0 tO3)).size = sig.gR := by
        simp; omega
      have hsz : ((#[oD] ++ Array.replicate (sig.gR - 1) (mkV0 tO3)).push (oSharedLp 1 gbN)).size = sig.gR + 1 := by
        simp; omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
      by_cases hk0 : k = 0
      · subst hk0; rw [Nat.add_zero, hoD]
        rw [Array.getElem_push_lt (by omega : 0 < (#[oD] ++ Array.replicate (sig.gR - 1) (mkV0 tO3)).size)]
        simp
      · by_cases hkg : k = sig.gR
        · subst hkg
          have h := Array.getElem_push_eq (xs := #[oD] ++ Array.replicate (sig.gR - 1) (mkV0 tO3)) (x := oSharedLp 1 gbN)
          simp only [hszA] at h; rw [h]
          unfold fanBndVKeyA1_sig; simp only [hLp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            show sig.gL + 1 + sig.gR ≠ 0 by omega, show ¬(sig.gL + 1 + sig.gR < sig.gL) by omega,
            show sig.gL + 1 + sig.gR ≠ sig.gL by omega, show sig.gL + 1 + sig.gR ≠ sig.gL + 1 by omega,
            lt_irrefl]
        · have hltA : k < (#[oD] ++ Array.replicate (sig.gR - 1) (mkV0 tO3)).size := by omega
          rw [Array.getElem_push_lt hltA]
          unfold fanBndVKeyA1_sig; simp only [hLp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            show sig.gL + 1 + k ≠ 0 by omega, show ¬(sig.gL + 1 + k < sig.gL) by omega,
            show sig.gL + 1 + k ≠ sig.gL by omega, show sig.gL + 1 + k ≠ sig.gL + 1 by omega,
            show sig.gL + 1 + k < sig.gL + 1 + sig.gR by omega, Array.getElem_append]
          simp [show ¬(k < 1) by omega]
    have hOA := hOSeqR u (by omega)
    have hOB := hOSeqR (u + 1) (by omega)
    have hEA : (if u == 0 then ekPD
        else mkE1 tSO_in (.vtx (fanBndVKeyA1_sig sig gbP gbN (sig.gL + 1 + u)))) =
        fanSpokeEkA1_sig sig gbP gbN (sig.gL + 1 + u) := by
      by_cases hu0 : u = 0
      · subst hu0; simp only [beq_self_eq_true, ↓reduceIte, Nat.add_zero]; exact hekPD.symm
      · simp only [beq_false_of_ne hu0, Bool.false_eq_true, ↓reduceIte]
        unfold fanSpokeEkA1_sig; simp only [hLp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          show sig.gL + 1 + u ≠ sig.gL by omega, show sig.gL + 1 + u ≠ sig.gL + 1 by omega,
          show sig.gL + 1 + u ≠ 0 by omega, show sig.gL + 1 + u ≠ sig.gL + 1 + sig.gR by omega]
    have hEB : mkE1 (if u + 1 == sig.gR then tSO_R else tSO_in)
        (.vtx (fanBndVKeyA1_sig sig gbP gbN (sig.gL + 1 + (u + 1)))) =
        fanSpokeEkA1_sig sig gbP gbN (sig.gL + 1 + (u + 1)) := by
      unfold fanSpokeEkA1_sig; simp only [hLp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hlast : u + 1 = sig.gR
      · simp only [hlast, beq_self_eq_true, ↓reduceIte,
          show sig.gL + 1 + sig.gR ≠ sig.gL by omega,
          show sig.gL + 1 + sig.gR ≠ sig.gL + 1 by omega,
          show sig.gL + 1 + sig.gR ≠ 0 by omega]
      · simp only [beq_false_of_ne hlast, Bool.false_eq_true, ↓reduceIte,
          show sig.gL + 1 + (u + 1) ≠ sig.gL by omega,
          show sig.gL + 1 + (u + 1) ≠ sig.gL + 1 by omega,
          show sig.gL + 1 + (u + 1) ≠ 0 by omega,
          show sig.gL + 1 + (u + 1) ≠ sig.gL + 1 + sig.gR by omega]
    constructor
    · simp only [pR, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte, Array.getElem_ofFn]
      rw [hOA, hOB, hEA, hEB, show sig.gL + 1 + u + 1 = sig.gL + 1 + (u + 1) by omega]
    · simp only [pR, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte, Array.getElem_ofFn]
      rw [hOA, hOB, show sig.gL + 1 + u + 1 = sig.gL + 1 + (u + 1) by omega]

private theorem directed_edge_verts_of_triple_a1 {D : RadialStrictVoronoiCover 30 radius}
    {f : D.Face} {a b c : Fin D.m}
    (hDir : directedEdges (positiveTriangle f) = {(a, b), (b, c), (c, a)}) :
    a ∈ f.val ∧ b ∈ f.val ∧ c ∈ f.val := by
  obtain ⟨_, _, ha, hb, _, _, _, _⟩ :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners
      D.normalizedCover f (a := a) (b := b) (by rw [hDir]; simp)
  obtain ⟨_, _, _, hc, _, _, _, _⟩ :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners
      D.normalizedCover f (a := b) (b := c) (by rw [hDir]; simp)
  exact ⟨ha, hb, hc⟩

private theorem cornerEdgeMatches_ddA1 {n : Nat}
    (ek : Fin n × Fin n → Option (EKey × Int)) {x y : Fin n} {tx ty : VKey}
    (h : ek (x, y) = some (ddEdgeKeyA1 ty tx)) (v : VKey) :
    cornerEdgeMatches ek (x, y)
      ⟨v, some (mkE2 tDD (.vtx (if cmpVKey ty tx == .gt then tx else ty))
          (.vtx (if cmpVKey ty tx == .gt then ty else tx))),
       if ty == tx then 0 else if cmpVKey ty tx == .lt then 1 else -1⟩ := by
  unfold cornerEdgeMatches
  unfold ddEdgeKeyA1 at h
  dsimp only at h ⊢
  by_cases heq : ty = tx
  · simp only [heq, beq_self_eq_true, ↓reduceIte] at h ⊢
    exact Or.inr ⟨_, h⟩
  · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hlt : cmpVKey ty tx = .lt
    · simp only [hlt, beq_self_eq_true, ↓reduceIte] at h ⊢
      exact h
    · simp only [beq_false_of_ne hlt, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact h

private theorem a1_soo_face_match {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (f : D.Face) (apex u v : Fin D.m)
    (sig : DPState) (gbP gbN t : Nat)
    (hDir : directedEdges (positiveTriangle f) = {(u, v), (v, apex), (apex, u)})
    (hVkApex : witnessVkA1Full D E CD apex = sig.sv)
    (hVkU : witnessVkA1Full D E CD u = fanBndVKeyA1_sig sig gbP gbN t)
    (hVkV : witnessVkA1Full D E CD v = fanBndVKeyA1_sig sig gbP gbN (t + 1))
    (hEkUV : witnessEkA1 env CD (u, v) =
      some (mkOO (fanBndVKeyA1_sig sig gbP gbN t) (fanBndVKeyA1_sig sig gbP gbN (t + 1)), 1))
    (hEkAV : witnessEkA1 env CD (v, apex) = some (fanSpokeEkA1_sig sig gbP gbN (t + 1), -1))
    (hEkAU : witnessEkA1 env CD (apex, u) = some (fanSpokeEkA1_sig sig gbP gbN t, 1))
    (huB : u ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D)
    (hvB : v ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D)
    (hApexS : apex ∈ ShellSites D) :
    let fk := canonFKey tSOO
      ⟨sig.sv, some (mkOO (fanBndVKeyA1_sig sig gbP gbN t) (fanBndVKeyA1_sig sig gbP gbN (t + 1))), 1⟩
      ⟨fanBndVKeyA1_sig sig gbP gbN t, some (fanSpokeEkA1_sig sig gbP gbN (t + 1)), -1⟩
      ⟨fanBndVKeyA1_sig sig gbP gbN (t + 1), some (fanSpokeEkA1_sig sig gbP gbN t), 1⟩
    let vk := witnessVkA1Full D E CD
    let ek := witnessEkA1 env CD
    ∃ (v0 v1 v2 : Fin D.m),
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      vk v0 = fk.c0.v ∧ vk v1 = fk.c1.v ∧ vk v2 = fk.c2.v ∧
      cornerEdgeMatches ek (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk.c0 ∧
      cornerEdgeMatches ek (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk.c1 ∧
      cornerEdgeMatches ek (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk.c2 := by
  have hNeUV : u ≠ v := by
    obtain ⟨_, _, _, _, hne, _, _, _⟩ :=
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners
        D.normalizedCover f (a := u) (b := v) (by rw [hDir]; exact Finset.mem_insert_self _ _)
    exact hne
  have hNeAU : apex ≠ u := fun h =>
    (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D apex).mp
      (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D hApexS) (h ▸ huB)
  have hNeAV : apex ≠ v := fun h =>
    (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D apex).mp
      (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D hApexS) (h ▸ hvB)
  have hm := directed_edge_verts_of_triple_a1 hDir
  have hMemU : u ∈ f.val := hm.1
  have hMemV : v ∈ f.val := hm.2.1
  have hMemA : apex ∈ f.val := hm.2.2
  have hDirRot : directedEdges (positiveTriangle f) = {(apex, u), (u, v), (v, apex)} := by
    rw [hDir]; ext e; simp [or_comm, or_left_comm]
  exact face_keys_match_of_canonFKey_any (witnessVkA1Full D E CD) (witnessEkA1 env CD)
    f apex u v hNeAU hNeUV hNeAV hMemA hMemU hMemV (Or.inl hDirRot) tSOO
    ⟨sig.sv, some (mkOO (fanBndVKeyA1_sig sig gbP gbN t) (fanBndVKeyA1_sig sig gbP gbN (t + 1))), 1⟩
    ⟨fanBndVKeyA1_sig sig gbP gbN t, some (fanSpokeEkA1_sig sig gbP gbN (t + 1)), -1⟩
    ⟨fanBndVKeyA1_sig sig gbP gbN (t + 1), some (fanSpokeEkA1_sig sig gbP gbN t), 1⟩
    hVkApex hVkU hVkV
    (by unfold cornerEdgeMatches; rw [show (if (u, v) ∈ directedEdges (positiveTriangle f) then (u, v) else (v, u)) = (u, v) from ite_eq_left (by rw [hDir]; simp)]; exact hEkUV)
    (by unfold cornerEdgeMatches; rw [show (if (v, apex) ∈ directedEdges (positiveTriangle f) then (v, apex) else (apex, v)) = (v, apex) from ite_eq_left (by rw [hDir]; simp)]; exact hEkAV)
    (by unfold cornerEdgeMatches; rw [show (if (apex, u) ∈ directedEdges (positiveTriangle f) then (apex, u) else (u, apex)) = (apex, u) from ite_eq_left (by rw [hDir]; simp)]; exact hEkAU)

theorem a1_coreFan_face_keys_match
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hpi1 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamRelaxA1 env.nL env.c.halfNeg env.pi0
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1Items env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf env)
      (Array.replicate env.nL env.c.negInf) = some pi1)
    (D : RadialStrictVoronoiCover 30 radius)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (P0 : K4DualPriceData D (materializeK4SliceCert env pi1 entries))
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (ha1 : env.c.a = 1) (hC2 : CD.c2Count = 0)
    (hoo0 : env.p.ooCutSep = 0)
    (hDom : DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge.K4OnlineCorridorDomain D (materializeK4SliceCert env pi1 entries) E P0
      (onlineAutomatonSchema env entries) env entries CD)
    (hGeom : K4CorridorGeomDataA1 D (materializeK4SliceCert env pi1 entries) E CD)
    (hAlignA1 : ∀ j : Fin CD.R,
      let ck := (CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i)
      let pL := cutPairAt E (CD.coreStartPos j)
      let pR := cutPairAt E (CD.stepStartPos j)
      (CD.coreFanFaces j).map (schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries)) =
        ((onlineAutomatonSchema env entries).a1Slots (CD.core_sig j) (CD.gbPrev j) (CD.gbNext j) ck pL pR).1)
    (hFanLt : ∀ j : Fin CD.R, (CD.core_sig j).fanBlocks < (materializeK4SliceCert env pi1 entries).B0)
    (j : Fin CD.R) (t : Nat) (hf : t < (CD.coreFanFaces j).length) :
    let fk := env.faceKeys.getD (schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries)
      ((CD.coreFanFaces j)[t]'hf)) default
    let f := (CD.coreFanFaces j)[t]'hf
    let vk := witnessVkA1Full D E CD
    let ek := witnessEkA1 env CD
    ∃ (v0 v1 v2 : Fin D.m),
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      vk v0 = fk.c0.v ∧ vk v1 = fk.c1.v ∧ vk v2 = fk.c2.v ∧
      cornerEdgeMatches ek (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk.c0 ∧
      cornerEdgeMatches ek (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk.c1 ∧
      cornerEdgeMatches ek (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk.c2 := by
  have ha1T : (env.c.a == 1) = true := by simp [ha1]
  set s := DPState.ofShellSig (CD.core_sig j)
  set ck := (CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i)
  set pL := cutPairAt E (CD.coreStartPos j)
  set pR := cutPairAt E (CD.stepStartPos j)
  set pat := cutPatFromKinds s.isLp s.gL ck pL pR
  obtain ⟨ew, hA1E⟩ := streamRelaxA1_some_of_mem hpi1 (hDom.a1_in_items j)
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf at hA1E
  dsimp only [bind, Option.bind] at hA1E
  obtain ⟨psv, _, hA1E1⟩ := option_bind_inv_a1 hA1E
  have hAl := hAlignA1 j
  dsimp only [onlineAutomatonSchema] at hAl
  have hIdxAt : schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries) ((CD.coreFanFaces j)[t]'hf) =
      (((onlineAutomatonSchema env entries).a1Slots (CD.core_sig j) (CD.gbPrev j) (CD.gbNext j) ck pL pR).1).getD t 0 := by
    have h := congrArg (fun l => l.getD t 0) hAl
    rw [List.getD_eq_getElem _ _ (by simp [hf]), List.getElem_map] at h
    exact h
  obtain ⟨hbIdx, hDir⟩ := hGeom.coreFanFaces_ordered j t hf
  set bIdx := if (CD.core_sig j).isLp && (CD.core_sig j).gL ≤ t then t + 1 else t
  have hBGet : (CD.coreFanBnds j)[bIdx]'hbIdx = (finRotate _)^[bIdx] (CD.coreStartPos j) :=
    coreFanBnds_getElem CD j bIdx hbIdx
  have hBNext : finRotate _ ((CD.coreFanBnds j)[bIdx]'hbIdx) = (finRotate _)^[bIdx + 1] (CD.coreStartPos j) := by
    rw [hBGet, Function.iterate_succ_apply']
  have hbIdxLt : bIdx < (CD.core_sig j).fanBlocks := by rw [← CD.coreFanBnds_len j]; exact hbIdx
  set u := D.boundary.owner (E.blocks ((CD.coreFanBnds j)[bIdx]'hbIdx)).startIdx
  set v := D.boundary.owner (E.blocks (finRotate _ ((CD.coreFanBnds j)[bIdx]'hbIdx))).startIdx
  have hVkApex : witnessVkA1Full D E CD (CD.core j) = s.sv := by
    unfold witnessVkA1Full; rw [witnessVkA1_core D E CD _ ha1 j]; simp [ha1T, s]
  have hVkU : witnessVkA1Full D E CD u = fanBndVKeyA1_sig s (CD.gbPrev j) (CD.gbNext j) bIdx := by
    dsimp only [u]; rw [hBGet]
    exact witnessVkA1Full_core_iter E CD hMatch ha1 hC2 j bIdx (by omega)
  have hVkV : witnessVkA1Full D E CD v = fanBndVKeyA1_sig s (CD.gbPrev j) (CD.gbNext j) (bIdx + 1) := by
    dsimp only [v]; rw [hBNext]
    exact witnessVkA1Full_core_iter E CD hMatch ha1 hC2 j (bIdx + 1) (by omega)
  have hEkUV : witnessEkA1 env CD (u, v) =
      some (mkOO (fanBndVKeyA1_sig s (CD.gbPrev j) (CD.gbNext j) bIdx)
        (fanBndVKeyA1_sig s (CD.gbPrev j) (CD.gbNext j) (bIdx + 1)), 1) := by
    let k : Fin (2 * CD.R) := ⟨2 * j.val, by omega⟩
    have hEv : k.val % 2 = 0 := by dsimp [k]; omega
    have hDiv : (⟨k.val / 2, by omega⟩ : Fin CD.R) = j := by apply Fin.ext; dsimp [k]; omega
    have hbK : bIdx < (corridorFanBndsAt CD k).length := by
      unfold corridorFanBndsAt; simp [hEv, hDiv, hbIdx]
    have hEq := ek_a1_oo env CD hGeom.hR4 hGeom.hB0_ge3 k bIdx hbK
    have hPosEq : (corridorFanBndsAt CD k)[bIdx]'hbK = (CD.coreFanBnds j)[bIdx]'hbIdx := by
      unfold corridorFanBndsAt; simp [hEv, hDiv]
    have hNotPad : ¬(s.isLp && bIdx = s.gL) := by
      change ¬((CD.core_sig j).isLp && (if (CD.core_sig j).isLp && (CD.core_sig j).gL ≤ t then t + 1 else t) = (CD.core_sig j).gL)
      cases hL : (CD.core_sig j).isLp
      · simp
      · simp only [Bool.true_and, decide_eq_true_eq]
        by_cases hle : (CD.core_sig j).gL ≤ t
        · simp [hle]; omega
        · simp [hle]; omega
    have hBEk : fanBndEKeyA1 CD k bIdx =
        mkOO (fanBndVKeyA1_sig s (CD.gbPrev j) (CD.gbNext j) bIdx)
          (fanBndVKeyA1_sig s (CD.gbPrev j) (CD.gbNext j) (bIdx + 1)) := by
      unfold fanBndEKeyA1 fanBndEKeyA1_sig
      simp only [hEv, hDiv, ↓reduceIte, s]
      rw [ite_eq_right (by simpa [s] using hNotPad)]
    have h1 := hEq.1; rw [hPosEq, hBEk] at h1; exact h1
  have hEkAV : witnessEkA1 env CD (v, CD.core j) =
      some (fanSpokeEkA1_sig s (CD.gbPrev j) (CD.gbNext j) (bIdx + 1), -1) := by
    dsimp only [v]; rw [hBNext]
    exact (ek_a1_spoke_core env CD hGeom.hR4 hGeom.hB0_ge3 hFanLt j (bIdx + 1) (by omega)).2
  have hEkAU : witnessEkA1 env CD (CD.core j, u) =
      some (fanSpokeEkA1_sig s (CD.gbPrev j) (CD.gbNext j) bIdx, 1) := by
    dsimp only [u]; rw [hBGet]
    exact (ek_a1_spoke_core env CD hGeom.hR4 hGeom.hB0_ge3 hFanLt j bIdx (by omega)).1
  cases hIsLp : s.isLp
  · have hSpec := sooFanLp_elem_nonLp s (CD.gbPrev j) (CD.gbNext j) hIsLp
    have ha1Fan : a1FanOf env s (CD.gbPrev j) (CD.gbNext j) =
        ((sooFanLp s (CD.gbPrev j) (CD.gbNext j)).1, (sooFanLp s (CD.gbPrev j) (CD.gbNext j)).2.1,
         DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPats (sooFanLp s (CD.gbPrev j) (CD.gbNext j)).2.1.size env.c.e1 env.c.e2 1,
         s.g, 0) := by
      unfold a1FanOf; simp [ha1T, hSpec.1]
    rw [ha1Fan] at hA1E1
    obtain ⟨⟨fIdxs, pIdxs, fTot⟩, hrf, _⟩ := option_bind_inv_a1 hA1E1
    have hApplyEq : (applyFanCutPat env.p.ooCutSep 0 (sooFanLp s (CD.gbPrev j) (CD.gbNext j)).1
        (sooFanLp s (CD.gbPrev j) (CD.gbNext j)).2.1 pat).1 =
        (sooFanLp s (CD.gbPrev j) (CD.gbNext j)).1.toList := by
      simp [applyFanCutPat, hoo0]
    rw [hApplyEq] at hrf
    obtain ⟨hSpEq, hKeyEq⟩ := resolveFaceList_noPad_key_eq hcache hinit hrf hSpec.2.2.2.2.1
    have htLt : t < s.g := by
      have : bIdx = t := by dsimp [bIdx]; rw [show (CD.core_sig j).isLp = false from hIsLp]; simp
      have h1 : bIdx < (CD.core_sig j).g := by
        simpa [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks,
          show (CD.core_sig j).isLp = false from hIsLp] using hbIdxLt
      rw [← this]; exact h1
    have hbEq : bIdx = t := by dsimp [bIdx]; rw [show (CD.core_sig j).isLp = false from hIsLp]; simp
    have hFkEq : env.faceKeys.getD (schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries)
        ((CD.coreFanFaces j)[t]'hf)) default =
        (sooFanLp s (CD.gbPrev j) (CD.gbNext j)).1[t]'(by rw [hSpec.2.2.1]; exact htLt) := by
      rw [hIdxAt]; dsimp only [onlineAutomatonSchema]
      rw [ha1Fan]; dsimp only; rw [hApplyEq, hSpEq]
      have h := hKeyEq t (by rw [Array.length_toList, hSpec.2.2.1]; exact htLt)
      rw [List.getD_eq_getElem _ _ (by simp [hSpec.2.2.1, htLt]), List.getElem_map]
      simpa [Array.getElem_toList] using h
    dsimp only; rw [hFkEq, (hSpec.2.2.2.2.2 t htLt).1]
    rw [hbEq] at hVkU hVkV hEkUV hEkAV hEkAU
    exact a1_soo_face_match E CD _ (CD.core j) u v s (CD.gbPrev j) (CD.gbNext j) t
      hDir hVkApex hVkU hVkV hEkUV hEkAV hEkAU (owner_mem_bnd_a1 E _) (owner_mem_bnd_a1 E _)
      (cd_core_mem_shell_a1 CD j)
  · obtain ⟨fsL, fsR, bsL, bsR, hEqLp, hSzL, hSzR, hBSzL, hBSzR, hNpL, hNpR, hPadT, hElemL, hElemR⟩ :=
      sooFanLp_elem_lp s (CD.gbPrev j) (CD.gbNext j) hIsLp
    set oA := fanBndVKeyA1_sig s (CD.gbPrev j) (CD.gbNext j) s.gL
    set oD := fanBndVKeyA1_sig s (CD.gbPrev j) (CD.gbNext j) (s.gL + 1)
    set ekPA := fanSpokeEkA1_sig s (CD.gbPrev j) (CD.gbNext j) s.gL
    set ekPD := fanSpokeEkA1_sig s (CD.gbPrev j) (CD.gbNext j) (s.gL + 1)
    set fPad : FKey := ⟨tPAD, ⟨s.sv, some (mkOOLad oA oD), 1⟩, ⟨oA, some ekPD, -1⟩, ⟨oD, some ekPA, 1⟩⟩
    set bPad : BBase := ⟨oA, oD, mkOOLad oA oD, true, 1⟩
    have ha1Fan : a1FanOf env s (CD.gbPrev j) (CD.gbNext j) =
        ((fsL.push fPad) ++ fsR, (bsL.push bPad) ++ bsR,
         DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandLpPats bsL.size bsR.size env.c.e1 env.c.e2, 1 + s.gL + s.gR, 1) := by
      unfold a1FanOf; simp [ha1T, hEqLp]
    rw [ha1Fan] at hA1E1
    obtain ⟨⟨fIdxs, pIdxs, fTot⟩, hrf, _⟩ := option_bind_inv_a1 hA1E1
    have hApplyEq : (applyFanCutPat env.p.ooCutSep 0 ((fsL.push fPad) ++ fsR) ((bsL.push bPad) ++ bsR) pat).1 =
        ((fsL.push fPad) ++ fsR).toList := by
      simp [applyFanCutPat, hoo0]
    rw [hApplyEq] at hrf
    obtain ⟨hSpEq, hKeyAt, _, _⟩ := resolveFaceList_lp_key_eq hcache hinit hNpL hNpR hPadT hrf
    have htSum : t < fsL.size + fsR.size := by
      have hbLtG : bIdx < 1 + s.gL + s.gR := by
        change bIdx < 1 + (CD.core_sig j).gL + (CD.core_sig j).gR
        simpa [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks,
          show (CD.core_sig j).isLp = true from hIsLp] using hbIdxLt
      by_cases hle : s.gL ≤ t
      · have : bIdx = t + 1 := by
          dsimp [bIdx]; rw [show (CD.core_sig j).isLp = true from hIsLp]; simp [show (CD.core_sig j).gL ≤ t from hle]
        omega
      · have : bIdx = t := by
          dsimp [bIdx]; rw [show (CD.core_sig j).isLp = true from hIsLp]; simp [show ¬(CD.core_sig j).gL ≤ t from hle]
        omega
    have hFkEq : env.faceKeys.getD (schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries)
        ((CD.coreFanFaces j)[t]'hf)) default =
        if hlt : t < fsL.size then fsL[t]'hlt else fsR[t - fsL.size]'(by rw [hSzL, hSzR] at htSum ⊢; omega) := by
      rw [hIdxAt]; dsimp only [onlineAutomatonSchema]
      rw [ha1Fan]; dsimp only; rw [hApplyEq, hSpEq]
      exact hKeyAt t htSum
    dsimp only; rw [hFkEq]
    by_cases hlt : t < s.gL
    · have hlt' : t < fsL.size := by rw [hSzL]; exact hlt
      have hbEq : bIdx = t := by
        dsimp [bIdx]; rw [show (CD.core_sig j).isLp = true from hIsLp]
        simp [show ¬(CD.core_sig j).gL ≤ t from Nat.not_le.mpr hlt]
      rw [dite_eq_left hlt', (hElemL t hlt).1]
      rw [hbEq] at hVkU hVkV hEkUV hEkAV hEkAU
      exact a1_soo_face_match E CD _ (CD.core j) u v s (CD.gbPrev j) (CD.gbNext j) t
        hDir hVkApex hVkU hVkV hEkUV hEkAV hEkAU (owner_mem_bnd_a1 E _) (owner_mem_bnd_a1 E _)
        (cd_core_mem_shell_a1 CD j)
    · have hltF : ¬t < fsL.size := by rw [hSzL]; exact hlt
      have huLt : t - s.gL < s.gR := by rw [hSzL, hSzR] at htSum; omega
      have hbEq : bIdx = s.gL + 1 + (t - s.gL) := by
        dsimp [bIdx]; rw [show (CD.core_sig j).isLp = true from hIsLp]
        have hle : (CD.core_sig j).gL ≤ t := Nat.le_of_not_lt hlt
        simp only [Bool.true_and, decide_eq_true hle, ↓reduceIte]
        change t + 1 = (CD.core_sig j).gL + 1 + (t - (CD.core_sig j).gL); omega
      rw [dite_eq_right hltF]
      have hRIdx : fsR[t - fsL.size]'(by rw [hSzL, hSzR] at htSum ⊢; omega) = fsR[t - s.gL]'(by rw [hSzR]; exact huLt) := by
        congr 1; exact congrArg (t - ·) hSzL
      rw [hRIdx, (hElemR (t - s.gL) huLt).1]
      rw [hbEq] at hVkU hVkV hEkUV hEkAV hEkAU
      exact a1_soo_face_match E CD _ (CD.core j) u v s (CD.gbPrev j) (CD.gbNext j) (s.gL + 1 + (t - s.gL))
        hDir hVkApex hVkU hVkV hEkUV hEkAV hEkAU (owner_mem_bnd_a1 E _) (owner_mem_bnd_a1 E _)
        (cd_core_mem_shell_a1 CD j)

private theorem buildPsiStageEdges_face_some_a1 {p : AutoParams} {c : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.SliceCtx}
    {tauBnd : Array VKey} {getTauAllI : VKey → Option Nat} {getFaceVal : FKey → Option Int}
    {psiSigs : Array DPState} {sk : VKey} {tagL tagR : Nat}
    {res : Array (Nat × Nat × Int)}
    (h : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildPsiStageEdges p c tauBnd getTauAllI getFaceVal psiSigs sk tagL tagR = some res)
    {s : DPState} (hs : s ∈ psiSigs.toList)
    (hsk : (if c.a == 1 then s.sv else s.svStd) = sk)
    {u v : Nat} (hu : u < tauBnd.size) (hv : v < tauBnd.size) :
    ∃ val : Int, getFaceVal (mkSDDFace p s (tauBnd.getD u default) (tauBnd.getD v default) tagL tagR) = some val := by
  have hfold {α β : Type} (l : List α) (f : β → α → Option β) (init out : β)
      (hf : l.foldlM f init = some out) {x : α} (hx : x ∈ l) :
      ∃ a b, f a x = some b := by
    induction l generalizing init with
    | nil => cases hx
    | cons hd tl ih =>
      rw [List.foldlM_cons] at hf
      cases h1 : f init hd with
      | none => simp [h1] at hf
      | some nxt =>
        simp only [h1] at hf
        rcases List.mem_cons.mp hx with rfl | htl
        · exact ⟨init, nxt, h1⟩
        · exact ih nxt hf htl
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildPsiStageEdges at h
  have hMemM : s ∈ (psiSigs.filter fun x => (if c.a == 1 then x.sv else x.svStd) == sk).toList := by
    rw [Array.mem_toList_iff, Array.mem_filter]
    exact ⟨Array.mem_toList_iff.mp hs, by rw [hsk]; exact beq_self_eq_true sk⟩
  rw [← Array.foldlM_toList] at h
  obtain ⟨_, _, hS⟩ := hfold _ _ _ _ h hMemM
  obtain ⟨_, _, hU⟩ := hfold _ _ _ _ hS (List.mem_range.mpr hu)
  dsimp only [bind, Option.bind] at hU
  cases htL : getTauAllI (tauBnd.getD u default) with
  | none => rw [htL] at hU; cases hU
  | some _ =>
    rw [htL] at hU
    obtain ⟨_, _, hV⟩ := hfold _ _ _ _ hU (List.mem_range.mpr hv)
    cases htR : getTauAllI (tauBnd.getD v default) with
    | none => rw [htR] at hV; cases hV
    | some _ =>
      rw [htR] at hV
      cases hfv : getFaceVal (mkSDDFace p s (tauBnd.getD u default) (tauBnd.getD v default) tagL tagR) with
      | none => rw [hfv] at hV; cases hV
      | some val => exact ⟨val, rfl⟩

private theorem streamAllOptSkip_some_a1 {α β : Type} {items : List α}
    {f : α → Option (Option β)} {chk : β → Bool}
    (h : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOptSkip items f chk = true) {x : α} (hx : x ∈ items) :
    ∃ ob, f x = some ob ∧ (∀ b, ob = some b → chk b = true) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOptSkip at h
  have hxOk := List.all_eq_true.mp h x hx
  cases hf : f x with
  | none => simp [hf] at hxOk
  | some ob =>
    refine ⟨ob, rfl, fun b hb => ?_⟩
    subst hb; simpa [hf] using hxOk

private theorem onlineDeepTauOf_getD_eq_a1 {eval : K2EvaluatorSpec}
    {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hwf : SliceEnvWF eval env)
    (P0 : K4DualPriceData D (materializeK4SliceCert env pi1 entries))
    (hDeepTau : ∀ v ∈ DeepSites D, onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList)
    (hPTau : ∀ v ∈ DeepSites D, P0.tauOf v = onlineDeepTauOf D env v)
    {v : Fin D.m} (hv : v ∈ DeepSites D) :
    env.tauAll.getD (P0.tauOf v) default = onlineDeepVKeyOf D env.p env.c.d v := by
  rw [hPTau v hv]
  exact (onlineDeepTauOf_spec hwf D (pi1 := pi1) (entries := entries) v (hDeepTau v hv)).2.2.2.2

theorem a1_dds_face_keys_match
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hSlOk : checkK4OnlineSliceEnv env = true)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hpi1 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamRelaxA1 env.nL env.c.halfNeg env.pi0
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1Items env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf env)
      (Array.replicate env.nL env.c.negInf) = some pi1)
    (D : RadialStrictVoronoiCover 30 radius)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (P0 : K4DualPriceData D (materializeK4SliceCert env pi1 entries))
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (ha1 : env.c.a = 1)
    (hDom : DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge.K4OnlineCorridorDomain D (materializeK4SliceCert env pi1 entries) E P0
      (onlineAutomatonSchema env entries) env entries CD)
    (hGeom : K4CorridorGeomDataA1 D (materializeK4SliceCert env pi1 entries) E CD)
    (hAlignDds : ∀ (j : Fin CD.R) (r : Nat) (hr : r < (CD.ddsChain j).length),
      let stage : Nat :=
        if (CD.ddsChain j).length = 1 then 0
        else if r = 0 then 1
        else if r + 1 = (CD.ddsChain j).length then 3
        else 2
      let ta := P0.tauOf ((CD.ddsVerts j)[r]'(by rw [CD.ddsVerts_len j]; omega))
      let tb := P0.tauOf ((CD.ddsVerts j)[r + 1]'(by rw [CD.ddsVerts_len j]; omega))
      schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries) ((CD.ddsChain j)[r]'hr) =
        (onlineAutomatonSchema env entries).ddsSlot (CD.core_sig j) stage ta tb)
    (hDeepTau : ∀ v ∈ DeepSites D, onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList)
    (hPTau : ∀ v ∈ DeepSites D, P0.tauOf v = onlineDeepTauOf D env v)
    (j : Fin CD.R) (r : Nat) (hr : r < (CD.ddsChain j).length) :
    let fk := env.faceKeys.getD (schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries)
      ((CD.ddsChain j)[r]'hr)) default
    let f := (CD.ddsChain j)[r]'hr
    let vk := witnessVkA1Full D E CD
    let ek := witnessEkA1 env CD
    ∃ (v0 v1 v2 : Fin D.m),
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      vk v0 = fk.c0.v ∧ vk v1 = fk.c1.v ∧ vk v2 = fk.c2.v ∧
      cornerEdgeMatches ek (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk.c0 ∧
      cornerEdgeMatches ek (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk.c1 ∧
      cornerEdgeMatches ek (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk.c2 := by
  have hwf := (initSliceEnv_wf hcache hinit).1
  have hpa1 : env.p.a = 1 := by rw [hwf.p_a_eq]; exact ha1
  have ha1T : (env.c.a == 1) = true := by simp [ha1]
  have hxbEq := CD.core_xb_eq j
  have hxbPos : (CD.core_sig j).xb = 1 ∨ (CD.core_sig j).xb = 2 := by omega
  let s := DPState.ofShellSig (CD.core_sig j)
  let L := (CD.ddsChain j).length
  let dL := (CD.ddsVerts j)[r]'(by rw [CD.ddsVerts_len j]; omega)
  let dR := (CD.ddsVerts j)[r + 1]'(by rw [CD.ddsVerts_len j]; omega)
  let stage : Nat := if L = 1 then 0 else if r = 0 then 1 else if r + 1 = L then 3 else 2
  let tgPair : Nat × Nat :=
    if stage = 0 then (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_L, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_R)
    else if stage = 1 then (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_L, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_M)
    else if stage = 2 then (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_M, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_M)
    else (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_M, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_R)
  have hSlotOpt : ∃ idx val,
      env.faceSlotOpt (mkSDDFace env.p s (env.tauAll.getD (P0.tauOf dL) default)
        (env.tauAll.getD (P0.tauOf dR) default) tgPair.1 tgPair.2) = some (idx, val) := by
    have hSlUnf := hSlOk
    unfold checkK4OnlineSliceEnv at hSlUnf
    set coreOk := if env.c.useIc then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineIntCore env
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondB env && DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondC env
    by_cases hcf : (!coreOk) = true
    · simp only [hcf, ↓reduceIte] at hSlUnf; cases hSlUnf
    · simp only [hcf, Bool.false_eq_true, ↓reduceIte, hpi1, Bool.and_eq_true] at hSlUnf
      rcases hxbPos with hxb1 | hxb2
      · have hL1 : L = 1 := by omega
        have hr0 : r = 0 := by omega
        have hdL : dL = CD.deepLeft j := by
          have hh := CD.ddsVerts_head j
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [CD.ddsVerts_len j]; omega)] at hh
          exact (show dL = (CD.ddsVerts j)[0]'(by rw [CD.ddsVerts_len j]; omega) by dsimp [dL]; congr 1).trans
            (Option.some.inj hh)
        have hdR : dR = CD.deepRight j := by
          have hl := CD.ddsVerts_last j
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [CD.ddsVerts_len j]; omega)] at hl
          exact (show dR = (CD.ddsVerts j)[(CD.ddsVerts j).length - 1]'(by rw [CD.ddsVerts_len j]; omega) by
            dsimp [dR]; congr 1; rw [CD.ddsVerts_len j]; omega).trans (Option.some.inj hl)
        have hMem := (hDom.a2_xb1_in_items j hxb1).1
        obtain ⟨ew, hE, _⟩ := streamAllOpt_some_of_mem hSlUnf.1.1.1.1.2 hMem
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2Xb1EdgeOf at hE
        obtain ⟨_, _, hE1⟩ := option_bind_inv_a1 hE
        obtain ⟨_, _, hE2⟩ := option_bind_inv_a1 hE1
        obtain ⟨_, _, hE3⟩ := option_bind_inv_a1 hE2
        obtain ⟨_, _, hE4⟩ := option_bind_inv_a1 hE3
        obtain ⟨⟨idx, hv⟩, hfs, _⟩ := option_bind_inv_a1 hE4
        exact ⟨idx, hv, by simpa [tgPair, stage, hL1, hdL, hdR, s] using hfs⟩
      · have hL2 : 2 ≤ L := by omega
        obtain ⟨hPsiMem, hVertBnd, _⟩ := hDom.a2_psi_in_items j hxb2
        have huLt := (hVertBnd dL (List.getElem_mem _)).1
        have hvLt := (hVertBnd dR (List.getElem_mem _)).1
        have huEq := (hVertBnd dL (List.getElem_mem _)).2
        have hvEq := (hVertBnd dR (List.getElem_mem _)).2
        have hPruneF : env.isD1Prune = false := by
          unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2PsiItems at hPsiMem
          cases hp : env.isD1Prune with
          | false => rfl
          | true => simp [hp] at hPsiMem
        have hSigMem : s ∈ env.sigs.toList := by
          unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2PsiItems at hPsiMem
          rw [hPruneF, ite_eq_right Bool.false_ne_true, List.mem_flatMap] at hPsiMem
          obtain ⟨s', hs', hmem'⟩ := hPsiMem
          by_cases hxb' : (s'.xb != 2) = true
          · rw [ite_eq_left hxb'] at hmem'; cases hmem'
          · rw [ite_eq_right hxb', List.mem_flatMap] at hmem'
            obtain ⟨gbN', _, hmem2⟩ := hmem'
            by_cases hskip' : (env.c.a == 1 && s'.isLp && gbN' == 3) = true
            · rw [ite_eq_left hskip'] at hmem2; cases hmem2
            · rw [ite_eq_right hskip'] at hmem2
              simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hmem2
              obtain ⟨_, _, _, _, _, _, _, _, hEq⟩ := hmem2
              cases hEq; exact hs'
        obtain ⟨_, hEqOpt, _⟩ := streamAllOptSkip_some_a1 hSlUnf.1.1.1.2 hPsiMem
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2PsiEdgeOf at hEqOpt; dsimp only [bind, Option.bind] at hEqOpt
        obtain ⟨bi, hsk, _⟩ := option_bind_inv_a1 hEqOpt
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.SliceEnv.getSkIdx at hsk; dsimp only [bind, Option.bind] at hsk
        rw [ha1T] at hsk
        cases hsm : env.skMap.getOpt s.sv with
        | none => change env.skMap.getOpt s.sv >>= _ = some bi at hsk; rw [hsm] at hsk; cases hsk
        | some vBi =>
          have hbiWf := hwf.skMap_wf.getOpt_sound hsm
          obtain ⟨fe, me, le, hfe, hme, hle, _⟩ := hwf.psi_spec vBi.toNat hbiWf.2.1
          have hMemPsi : s ∈ (if env.isD1Prune then #[] else env.sigs.filter fun x => x.xb == 2).toList := by
            rw [hPruneF, ite_eq_right Bool.false_ne_true, Array.mem_toList_iff, Array.mem_filter]
            exact ⟨Array.mem_toList_iff.mp hSigMem, by change ((CD.core_sig j).xb == 2) = true; rw [hxb2]; rfl⟩
          have hskEq : (if env.c.a == 1 then s.sv else s.svStd) = env.svKeys.getD vBi.toNat default := by
            simpa [ha1T] using hbiWf.2.2.symm
          have hSzT : env.tauBnd.size = env.c.nT := (hwf.nT_eq_not_prune hPruneF).symm
          have huLtB : P0.tauOf dL < env.tauBnd.size := by omega
          have hvLtB : P0.tauOf dR < env.tauBnd.size := by omega
          have hTgCases : tgPair = (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_L, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_M) ∨
              tgPair = (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_M, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_M) ∨
              tgPair = (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_M, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_R) := by
            have hne1 : L ≠ 1 := by omega
            simp only [tgPair, stage, hne1, ↓reduceIte]
            by_cases hr0 : r = 0
            · left; simp [hr0]
            · by_cases hrE : r + 1 = L
              · right; right; simp [hr0, hrE]
              · right; left; simp [hr0, hrE]
          rcases hTgCases with ht1 | ht2 | ht3
          · rw [ht1, ← huEq, ← hvEq]
            obtain ⟨_, hv⟩ := buildPsiStageEdges_face_some_a1 hfe hMemPsi hskEq huLtB hvLtB
            cases hfs : env.faceSlotOpt (mkSDDFace env.p s (env.tauBnd.getD (P0.tauOf dL) default)
                (env.tauBnd.getD (P0.tauOf dR) default) DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_L DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_M) with
            | none => rw [hfs] at hv; cases hv
            | some p => exact ⟨p.1, p.2, rfl⟩
          · rw [ht2, ← huEq, ← hvEq]
            obtain ⟨_, hv⟩ := buildPsiStageEdges_face_some_a1 hme hMemPsi hskEq huLtB hvLtB
            cases hfs : env.faceSlotOpt (mkSDDFace env.p s (env.tauBnd.getD (P0.tauOf dL) default)
                (env.tauBnd.getD (P0.tauOf dR) default) DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_M DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_M) with
            | none => rw [hfs] at hv; cases hv
            | some p => exact ⟨p.1, p.2, rfl⟩
          · rw [ht3, ← huEq, ← hvEq]
            obtain ⟨_, hv⟩ := buildPsiStageEdges_face_some_a1 hle hMemPsi hskEq huLtB hvLtB
            cases hfs : env.faceSlotOpt (mkSDDFace env.p s (env.tauBnd.getD (P0.tauOf dL) default)
                (env.tauBnd.getD (P0.tauOf dR) default) DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_M DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_R) with
            | none => rw [hfs] at hv; cases hv
            | some p => exact ⟨p.1, p.2, rfl⟩
  have hFkEq : env.faceKeys.getD (schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries)
      ((CD.ddsChain j)[r]'hr)) default =
      mkSDDFace env.p s (env.tauAll.getD (P0.tauOf dL) default)
        (env.tauAll.getD (P0.tauOf dR) default) tgPair.1 tgPair.2 := by
    rw [hAlignDds j r hr]
    dsimp only [onlineAutomatonSchema]
    have hSlotEq : (if (if L = 1 then 0 else if r = 0 then 1 else if r + 1 = L then 3 else 2) == 0
          then (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_L, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_R)
        else if (if L = 1 then 0 else if r = 0 then 1 else if r + 1 = L then 3 else 2) == 1
          then (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_L, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_M)
        else if (if L = 1 then 0 else if r = 0 then 1 else if r + 1 = L then 3 else 2) == 2
          then (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_M, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_M)
        else (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_M, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_R)) = tgPair := by
      dsimp only [tgPair, stage]
      by_cases h1 : L = 1 <;> by_cases h2 : r = 0 <;> by_cases h3 : r + 1 = L <;> simp [h1, h2, h3]
    rw [show (mkSDDFace env.p s (env.tauAll.getD (P0.tauOf dL) default)
        (env.tauAll.getD (P0.tauOf dR) default) _ _) =
        mkSDDFace env.p s (env.tauAll.getD (P0.tauOf dL) default)
        (env.tauAll.getD (P0.tauOf dR) default) tgPair.1 tgPair.2 by
      rw [congrArg Prod.fst hSlotEq, congrArg Prod.snd hSlotEq]]
    exact faceKey_eq_of_faceSlotOpt hcache hinit hSlotOpt
  have hdLM : dL ∈ DeepSites D := CD.ddsVerts_mem j dL (List.getElem_mem _)
  have hdRM : dR ∈ DeepSites D := CD.ddsVerts_mem j dR (List.getElem_mem _)
  have hGetL := onlineDeepTauOf_getD_eq_a1 hwf P0 hDeepTau hPTau hdLM
  have hGetR := onlineDeepTauOf_getD_eq_a1 hwf P0 hDeepTau hPTau hdRM
  set tL := onlineDeepVKeyOf D env.p env.c.d dL
  set tR := onlineDeepVKeyOf D env.p env.c.d dR
  have hDir := hGeom.ddsChain_dir j r hr
  have hm := directed_edge_verts_of_triple_a1 hDir
  have hNeLR : dR ≠ dL := by
    obtain ⟨_, _, _, _, hne, _, _, _⟩ :=
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners
        D.normalizedCover ((CD.ddsChain j)[r]'hr) (a := dR) (b := dL)
        (by rw [hDir]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    exact hne
  have hNeSL : CD.core j ≠ dL := fun h =>
    Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) (cd_core_mem_shell_a1 CD j) (h ▸ hdLM)
  have hNeSR : CD.core j ≠ dR := fun h =>
    Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) (cd_core_mem_shell_a1 CD j) (h ▸ hdRM)
  dsimp only; rw [hFkEq, hGetL, hGetR]
  unfold mkSDDFace; rw [ite_eq_left (by simp [hpa1])]
  have hVkS : witnessVkA1Full D E CD (CD.core j) = s.sv := by
    unfold witnessVkA1Full; rw [witnessVkA1_core D E CD _ ha1 j]; simp [ha1T, s]
  have hVkL : witnessVkA1Full D E CD dL = tL := by
    unfold witnessVkA1Full; exact witnessVkA1_deep D E CD _ hdLM
  have hVkR : witnessVkA1Full D E CD dR = tR := by
    unfold witnessVkA1Full; exact witnessVkA1_deep D E CD _ hdRM
  have hEk0 := ek_a1_dd env CD hdRM hdLM hNeLR
  have hEk1 := (ek_a1_sd env CD hGeom.hR4 hGeom.hB0_ge3 j hdRM).1
  have hEk2 := (ek_a1_sd env CD hGeom.hR4 hGeom.hB0_ge3 j hdLM).2
  have hDirRot : directedEdges (positiveTriangle ((CD.ddsChain j)[r]'hr)) =
      {(CD.core j, dR), (dR, dL), (dL, CD.core j)} := hDir
  exact face_keys_match_of_canonFKey_any (witnessVkA1Full D E CD) (witnessEkA1 env CD)
    ((CD.ddsChain j)[r]'hr) (CD.core j) dL dR hNeSL hNeLR.symm hNeSR
    hm.1 hm.2.2 hm.2.1 (Or.inr hDirRot) tSDD
    ⟨s.sv, some (mkE2 tDD (.vtx (if cmpVKey tL tR == .gt then tR else tL))
        (.vtx (if cmpVKey tL tR == .gt then tL else tR))),
      if tL == tR then 0 else if cmpVKey tL tR == .lt then 1 else -1⟩
    ⟨tL, some (sdKeyLp s tR), 1⟩
    ⟨tR, some (sdKeyLp s tL), -1⟩
    hVkS hVkL hVkR
    (by rw [show (if (dL, dR) ∈ directedEdges (positiveTriangle ((CD.ddsChain j)[r]'hr)) then (dL, dR) else (dR, dL)) = (dR, dL) from
          ite_eq_right fun h => by
            rw [hDir] at h; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hNeSL h1.symm
            · exact hNeLR h1.symm
            · exact hNeSR h2.symm]
        exact cornerEdgeMatches_ddA1 (witnessEkA1 env CD) hEk0 s.sv)
    (by unfold cornerEdgeMatches
        rw [show (if (dR, CD.core j) ∈ directedEdges (positiveTriangle ((CD.ddsChain j)[r]'hr)) then (dR, CD.core j) else (CD.core j, dR)) = (CD.core j, dR) from
          ite_eq_right fun h => by
            rw [hDir] at h; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
            rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hNeSR h1.symm
            · exact hNeSL h2
            · exact hNeLR h1]
        exact hEk1)
    (by unfold cornerEdgeMatches
        rw [show (if (CD.core j, dL) ∈ directedEdges (positiveTriangle ((CD.ddsChain j)[r]'hr)) then (CD.core j, dL) else (dL, CD.core j)) = (dL, CD.core j) from
          ite_eq_right fun h => by
            rw [hDir] at h; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
            rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hNeLR h2.symm
            · exact hNeSR h1
            · exact hNeSL h1]
        exact hEk2)

theorem a1_dss_face_keys_match
    {eval : K2EvaluatorSpec} {D : RadialStrictVoronoiCover 30 radius}
    {env : SliceEnv} {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hwf : SliceEnvWF eval env)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (P0 : K4DualPriceData D (materializeK4SliceCert env pi1 entries))
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (ha1 : env.c.a = 1) (hpa1 : env.p.a = 1)
    (hGeom : K4CorridorGeomDataA1 D (materializeK4SliceCert env pi1 entries) E CD)
    (hDeepTau : ∀ v ∈ DeepSites D, onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList)
    (hPTau : ∀ v ∈ DeepSites D, P0.tauOf v = onlineDeepTauOf D env v)
    (j : Fin CD.R) (ekSS : EKey)
    (hEkSS : witnessEkA1 env CD (CD.core j, CD.core (finRotate CD.R j)) = some (ekSS, 1)) :
    let s1 := DPState.ofShellSig (CD.core_sig j)
    let s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
    let fk := mkDSSFace env.p s1 s2 (env.tauAll.getD (P0.tauOf (CD.deepRight j)) default) ekSS
    let f := CD.dssFace j
    let vk := witnessVkA1Full D E CD
    let ek := witnessEkA1 env CD
    ∃ (v0 v1 v2 : Fin D.m),
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      vk v0 = fk.c0.v ∧ vk v1 = fk.c1.v ∧ vk v2 = fk.c2.v ∧
      cornerEdgeMatches ek (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk.c0 ∧
      cornerEdgeMatches ek (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk.c1 ∧
      cornerEdgeMatches ek (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk.c2 := by
  intro s1 s2 fk f vk ek
  have ha1T : (env.c.a == 1) = true := by simp [ha1]
  have hDir := hGeom.dssFace_dir j
  have hMem := directed_edge_verts_of_triple_a1 hDir
  have hcNe : CD.core j ≠ CD.core (finRotate CD.R j) := fun h =>
    finRotate_ne_self (by have := hGeom.hR4; omega) j ((shell_step_unique CD).1 h).symm
  have hdNe1 : CD.core (finRotate CD.R j) ≠ CD.deepRight j := fun h =>
    Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D)
      (cd_core_mem_shell_a1 CD _) (h ▸ CD.deepRight_mem j)
  have hdNe2 : CD.core j ≠ CD.deepRight j := fun h =>
    Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D)
      (cd_core_mem_shell_a1 CD j) (h ▸ CD.deepRight_mem j)
  have hTauR := onlineDeepTauOf_getD_eq_a1 hwf P0 hDeepTau hPTau (CD.deepRight_mem j)
  have hVk1 : vk (CD.core j) = s1.sv := by
    dsimp only [vk]; unfold witnessVkA1Full; rw [witnessVkA1_core D E CD _ ha1 j]; simp [ha1T, s1]
  have hVk2 : vk (CD.core (finRotate CD.R j)) = s2.sv := by
    dsimp only [vk]; unfold witnessVkA1Full; rw [witnessVkA1_core D E CD _ ha1 _]; simp [ha1T, s2]
  have hVkD : vk (CD.deepRight j) = onlineDeepVKeyOf D env.p env.c.d (CD.deepRight j) := by
    dsimp only [vk]; unfold witnessVkA1Full; exact witnessVkA1_deep D E CD _ (CD.deepRight_mem j)
  have hEk1 := (ek_a1_sd env CD hGeom.hR4 hGeom.hB0_ge3 j (CD.deepRight_mem j)).2
  have hEk2 := (ek_a1_sd env CD hGeom.hR4 hGeom.hB0_ge3 (finRotate CD.R j) (CD.deepRight_mem j)).1
  dsimp only [fk]; unfold mkDSSFace; rw [ite_eq_left (by simp [hpa1]), hTauR]
  exact face_keys_match_of_canonFKey_any vk ek f
    (CD.core j) (CD.core (finRotate CD.R j)) (CD.deepRight j)
    hcNe hdNe1 hdNe2 hMem.1 hMem.2.1 hMem.2.2 (Or.inl hDir) tDSS
    ⟨s1.sv, some (sdKeyLp s2 (onlineDeepVKeyOf D env.p env.c.d (CD.deepRight j))), 1⟩
    ⟨s2.sv, some (sdKeyLp s1 (onlineDeepVKeyOf D env.p env.c.d (CD.deepRight j))), -1⟩
    ⟨onlineDeepVKeyOf D env.p env.c.d (CD.deepRight j), some ekSS, 1⟩
    hVk1 hVk2 hVkD
    (by unfold cornerEdgeMatches; rw [show (if (CD.core (finRotate CD.R j), CD.deepRight j) ∈ directedEdges (positiveTriangle f) then (CD.core (finRotate CD.R j), CD.deepRight j) else (CD.deepRight j, CD.core (finRotate CD.R j))) = (CD.core (finRotate CD.R j), CD.deepRight j) from ite_eq_left (by rw [hDir]; simp)]; exact hEk2)
    (by unfold cornerEdgeMatches; rw [show (if (CD.deepRight j, CD.core j) ∈ directedEdges (positiveTriangle f) then (CD.deepRight j, CD.core j) else (CD.core j, CD.deepRight j)) = (CD.deepRight j, CD.core j) from ite_eq_left (by rw [hDir]; simp)]; exact hEk1)
    (by unfold cornerEdgeMatches; rw [show (if (CD.core j, CD.core (finRotate CD.R j)) ∈ directedEdges (positiveTriangle f) then (CD.core j, CD.core (finRotate CD.R j)) else (CD.core (finRotate CD.R j), CD.core j)) = (CD.core j, CD.core (finRotate CD.R j)) from ite_eq_left (by rw [hDir]; simp)]; exact hEkSS)

theorem a1_step_face_keys_match
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hSlOk : checkK4OnlineSliceEnv env = true)
    (hAllowS1 : env.c.allowS1 = true)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hpi1 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamRelaxA1 env.nL env.c.halfNeg env.pi0
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1Items env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf env)
      (Array.replicate env.nL env.c.negInf) = some pi1)
    (D : RadialStrictVoronoiCover 30 radius)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (P0 : K4DualPriceData D (materializeK4SliceCert env pi1 entries))
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (ha1 : env.c.a = 1) (hC2 : CD.c2Count = 0)
    (hDom : DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge.K4OnlineCorridorDomain D (materializeK4SliceCert env pi1 entries) E P0
      (onlineAutomatonSchema env entries) env entries CD)
    (hGeom : K4CorridorGeomDataA1 D (materializeK4SliceCert env pi1 entries) E CD)
    (hAlignStep : ∀ j : Fin CD.R,
      let s1 := CD.core_sig j
      let s2 := CD.core_sig (finRotate CD.R j)
      let tau := P0.tauOf (CD.deepRight j)
      let pL := cutPairAt E (CD.stepStartPos j)
      let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
      match CD.step j with
      | .directSSO fSso =>
          let (fDss, fSsoS) := (onlineAutomatonSchema env entries).a3Slots s1 s2 tau
          schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries) (CD.dssFace j) = fDss ∧
          schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries) fSso = fSsoS
      | .singlePocket _ tipSig fSss fSsoL fSsoR fanF fanB _ =>
          let ck := fanB.map fun i => blockCutKind (E.blocks i)
          let (fIdxs, _, _) := (onlineAutomatonSchema env entries).a3EarSlots s1 s2 tau tipSig ck pL pR
          (CD.dssFace j :: fSss :: fSsoL :: fSsoR :: fanF).map
            (schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries)) = fIdxs
      | .doublePocket .. => True)
    (hFanCoreLt : ∀ j : Fin CD.R, (CD.core_sig j).fanBlocks < (materializeK4SliceCert env pi1 entries).B0)
    (hFanStepLt : ∀ j : Fin CD.R, (CD.step j).fanBnds.length < (materializeK4SliceCert env pi1 entries).B0)
    (hDeepTau : ∀ v ∈ DeepSites D, onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList)
    (hPTau : ∀ v ∈ DeepSites D, P0.tauOf v = onlineDeepTauOf D env v)
    (j : Fin CD.R) (f : D.Face) (hf : f ∈ CD.dssFace j :: (CD.step j).nonDssFaces) :
    let fk := env.faceKeys.getD (schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries) f) default
    let vk := witnessVkA1Full D E CD
    let ek := witnessEkA1 env CD
    ∃ (v0 v1 v2 : Fin D.m),
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      vk v0 = fk.c0.v ∧ vk v1 = fk.c1.v ∧ vk v2 = fk.c2.v ∧
      cornerEdgeMatches ek (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk.c0 ∧
      cornerEdgeMatches ek (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk.c1 ∧
      cornerEdgeMatches ek (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk.c2 := by
  have hwf := (initSliceEnv_wf hcache hinit).1
  have hpa1 : env.p.a = 1 := by rw [hwf.p_a_eq]; exact ha1
  have ha1T : (env.c.a == 1) = true := by simp [ha1]
  have hSlUnf := hSlOk
  unfold checkK4OnlineSliceEnv at hSlUnf
  set coreOk := if env.c.useIc then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineIntCore env
    else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondB env && DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondC env
  by_cases hcf : (!coreOk) = true
  · simp only [hcf, ↓reduceIte] at hSlUnf; cases hSlUnf
  simp only [hcf, Bool.false_eq_true, ↓reduceIte, hpi1, Bool.and_eq_true] at hSlUnf
  have ha3Ok := hSlUnf.1.1.2
  have ha3EarOk := hSlUnf.1.2
  rw [ite_eq_left hAllowS1] at ha3EarOk
  have hAl := hAlignStep j
  have hGeomSt := hGeom.step_geom j
  have hMemA3 := hDom.a3_in_items j
  set c1 := CD.core j
  set c2 := CD.core (finRotate CD.R j)
  set s1 := DPState.ofShellSig (CD.core_sig j)
  set s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
  have hVk1 : witnessVkA1Full D E CD c1 = s1.sv := by
    unfold witnessVkA1Full; rw [witnessVkA1_core D E CD _ ha1 j]; simp [ha1T, s1]
  have hVk2 : witnessVkA1Full D E CD c2 = s2.sv := by
    unfold witnessVkA1Full; rw [witnessVkA1_core D E CD _ ha1 _]; simp [ha1T, s2]
  have hSoKeyL (sig : DPState) (gbP gbN : Nat) :
      fanSpokeEkA1_sig sig gbP gbN 0 = soKeyLp sig false (oSharedLp gbP sig.gbL) := by
    unfold fanSpokeEkA1_sig fanBndVKeyA1_sig soKeyLp DPState.gbL
    cases sig.isLp <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte]
    · by_cases hg0 : sig.g = 0
      · simp [hg0, oSharedLp_zero_right]
      · simp [hg0]
    · by_cases hgL0 : sig.gL = 0
      · simp [hgL0]
      · simp [hgL0]; intro h; exact (hgL0 h.symm).elim
  have hSoKeyR (sig : DPState) (gbP gbN : Nat) :
      fanSpokeEkA1_sig sig gbP gbN sig.toShellSig.fanBlocks = soKeyLp sig true (oSharedLp sig.gbR gbN) := by
    unfold fanSpokeEkA1_sig fanBndVKeyA1_sig soKeyLp DPState.gbR; rw [DPState.toShellSig_fanBlocks]
    cases sig.isLp <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte]
    · by_cases hg0 : sig.g = 0
      · simp [hg0, oSharedLp_zero_left]
      · simp [hg0]
    · by_cases hgR0 : sig.gR = 0
      · simp only [hgR0, ↓reduceIte, Nat.add_zero]
        rw [ite_eq_right (by omega : 1 + sig.gL ≠ sig.gL),
          ite_eq_left (by omega : 1 + sig.gL = sig.gL + 1),
          ite_eq_right (by omega : 1 + sig.gL ≠ 0),
          ite_eq_right (by omega : ¬1 + sig.gL < sig.gL),
          ite_eq_right (by omega : 1 + sig.gL ≠ sig.gL),
          ite_eq_left (by omega : 1 + sig.gL = sig.gL + 1)]
        simp only [beq_self_eq_true, ↓reduceIte]
      · simp only [hgR0, ↓reduceIte, show 1 + sig.gL + sig.gR = sig.gL + 1 + sig.gR by omega]
        rw [ite_eq_right (by omega : sig.gL + 1 + sig.gR ≠ sig.gL),
          ite_eq_right (by omega : sig.gL + 1 + sig.gR ≠ sig.gL + 1),
          ite_eq_right (by omega : sig.gL + 1 + sig.gR ≠ 0),
          ite_eq_right (by omega : ¬sig.gL + 1 + sig.gR < sig.gL),
          ite_eq_right (by omega : ¬sig.gL + 1 + sig.gR < sig.gL + 1 + sig.gR),
          ite_eq_right (by omega : sig.gL + 1 + sig.gR ≠ 0),
          ite_eq_right (by omega : sig.gL + 1 + sig.gR ≠ sig.gL),
          ite_eq_right (by omega : sig.gL + 1 + sig.gR ≠ sig.gL + 1)]
        simp only [beq_false_of_ne hgR0, Bool.false_eq_true, ↓reduceIte]
  have hSsoMatch (fSso : D.Face) (a b o : Fin D.m) (sa sb : DPState) (oM : VKey) (ekAB : EKey)
      (hDir : directedEdges (positiveTriangle fSso) = {(b, a), (a, o), (o, b)})
      (hVa : witnessVkA1Full D E CD a = sa.sv) (hVb : witnessVkA1Full D E CD b = sb.sv)
      (hVo : witnessVkA1Full D E CD o = oM)
      (hEa : witnessEkA1 env CD (a, b) = some (ekAB, 1))
      (hEoA : witnessEkA1 env CD (a, o) = some (soKeyLp sa true oM, 1))
      (hEoB : witnessEkA1 env CD (b, o) = some (soKeyLp sb false oM, 1))
      (haS : a ∈ ShellSites D) (hbS : b ∈ ShellSites D) (hoB : o ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.BoundarySites D) :
      let fk := canonFKey tSSO ⟨sa.sv, some (soKeyLp sb false oM), -1⟩
        ⟨oM, some ekAB, -1⟩ ⟨sb.sv, some (soKeyLp sa true oM), 1⟩
      ∃ (v0 v1 v2 : Fin D.m),
        v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ fSso.val ∧ v1 ∈ fSso.val ∧ v2 ∈ fSso.val ∧
        witnessVkA1Full D E CD v0 = fk.c0.v ∧ witnessVkA1Full D E CD v1 = fk.c1.v ∧
        witnessVkA1Full D E CD v2 = fk.c2.v ∧
        cornerEdgeMatches (witnessEkA1 env CD) (if (v1, v2) ∈ directedEdges (positiveTriangle fSso) then (v1, v2) else (v2, v1)) fk.c0 ∧
        cornerEdgeMatches (witnessEkA1 env CD) (if (v2, v0) ∈ directedEdges (positiveTriangle fSso) then (v2, v0) else (v0, v2)) fk.c1 ∧
        cornerEdgeMatches (witnessEkA1 env CD) (if (v0, v1) ∈ directedEdges (positiveTriangle fSso) then (v0, v1) else (v1, v0)) fk.c2 := by
    have hNeAB : a ≠ b := by
      obtain ⟨_, _, _, _, hne, _, _, _⟩ :=
        DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners
          D.normalizedCover fSso (a := b) (b := a) (by rw [hDir]; exact Finset.mem_insert_self _ _)
      exact hne.symm
    have hNeAO : a ≠ o := fun h =>
      (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D a).mp
        (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D haS) (h ▸ hoB)
    have hNeBO : b ≠ o := fun h =>
      (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D b).mp
        (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D hbS) (h ▸ hoB)
    have hm := directed_edge_verts_of_triple_a1 hDir
    have hRevAB : witnessEkA1 env CD (b, a) = some (ekAB, -1) := by
      have hs := witnessEkA1_antisymm env CD hGeom.hR4 hGeom.hB0_ge3 (a, b)
      dsimp only [Prod.swap] at hs; rw [hEa] at hs; exact hs
    have hRevB : witnessEkA1 env CD (o, b) = some (soKeyLp sb false oM, -1) := by
      have hs := witnessEkA1_antisymm env CD hGeom.hR4 hGeom.hB0_ge3 (b, o)
      dsimp only [Prod.swap] at hs; rw [hEoB] at hs; exact hs
    have hDirRot : directedEdges (positiveTriangle fSso) = {(a, o), (o, b), (b, a)} := by
      rw [hDir]; ext e; simp [or_comm, or_left_comm]
    exact face_keys_match_of_canonFKey_any (witnessVkA1Full D E CD) (witnessEkA1 env CD)
      fSso a o b hNeAO hNeBO.symm hNeAB hm.2.1 hm.2.2 hm.1 (Or.inl hDirRot) tSSO
      ⟨sa.sv, some (soKeyLp sb false oM), -1⟩
      ⟨oM, some ekAB, -1⟩
      ⟨sb.sv, some (soKeyLp sa true oM), 1⟩
      hVa hVo hVb
      (by unfold cornerEdgeMatches; rw [show (if (o, b) ∈ directedEdges (positiveTriangle fSso) then (o, b) else (b, o)) = (o, b) from ite_eq_left (by rw [hDir]; simp)]; exact hRevB)
      (by unfold cornerEdgeMatches; rw [show (if (b, a) ∈ directedEdges (positiveTriangle fSso) then (b, a) else (a, b)) = (b, a) from ite_eq_left (by rw [hDir]; simp)]; exact hRevAB)
      (by unfold cornerEdgeMatches; rw [show (if (a, o) ∈ directedEdges (positiveTriangle fSso) then (a, o) else (o, a)) = (a, o) from ite_eq_left (by rw [hDir]; simp)]; exact hEoA)
  cases hst : CD.step j with
  | directSSO fSso =>
    rw [hst] at hAl hGeomSt hMemA3 hf
    dsimp only at hMemA3
    simp only [K4CorridorStep.nonDssFaces, List.mem_cons, List.not_mem_nil, or_false] at hf
    obtain ⟨ew, hE, _⟩ := streamAllOpt_some_of_mem ha3Ok hMemA3.1
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOf at hE; dsimp only [bind, Option.bind] at hE
    obtain ⟨⟨iDss, vDss⟩, hFDss, hE1⟩ := option_bind_inv_a1 hE
    obtain ⟨⟨iSso, vSso⟩, hFSso, _⟩ := option_bind_inv_a1 hE1
    have hEkSS : witnessEkA1 env CD (c1, c2) = some (ssKeyLp s1 s2, 1) :=
      (ek_a1_ss env CD hGeom.hR4 hGeom.hB0_ge3 j (by simp [isForwardSSEdgeA1, hst, c1, c2])
        (by simp [stepSSEkA1, hst, c1, c2, s1, s2])).1
    rcases hf with rfl | rfl
    · dsimp only
      rw [hAl.1]; dsimp only [onlineAutomatonSchema]
      rw [show (if env.c.a == 1 then ssKeyLp s1 s2 else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyStd s1 s2) = ssKeyLp s1 s2
        from ite_eq_left ha1T]
      have hFDss' : env.faceSlotOpt (mkDSSFace env.p s1 s2
          (env.tauAll.getD (P0.tauOf (CD.deepRight j)) default) (ssKeyLp s1 s2)) = some (iDss, vDss) := by
        have h := hFDss
        rw [show (if env.c.a == 1 then ssKeyLp s1 s2 else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyStd s1 s2) = ssKeyLp s1 s2
          from ite_eq_left ha1T] at h
        exact h
      rw [faceKey_eq_of_faceSlotOpt hcache hinit ⟨iDss, vDss, hFDss'⟩]
      have hD := a1_dss_face_keys_match hwf E P0 CD ha1 hpa1 hGeom hDeepTau hPTau j (ssKeyLp s1 s2) hEkSS
      dsimp only at hD ⊢
      exact hD
    · dsimp only
      rw [hAl.2]; dsimp only [onlineAutomatonSchema]
      rw [show (if env.c.a == 1 then s1.gbR else s1.gbStd) = s1.gbR from ite_eq_left ha1T,
          show (if env.c.a == 1 then s2.gbL else s2.gbStd) = s2.gbL from ite_eq_left ha1T]
      have hFSso' : env.faceSlotOpt (mkSSOFace env.p s1 s2 s1.gbR s2.gbL) = some (iSso, vSso) := by
        have h := hFSso
        rw [show (if env.c.a == 1 then s1.gbR else s1.gbStd) = s1.gbR from ite_eq_left ha1T,
            show (if env.c.a == 1 then s2.gbL else s2.gbStd) = s2.gbL from ite_eq_left ha1T] at h
        exact h
      rw [faceKey_eq_of_faceSlotOpt hcache hinit ⟨iSso, vSso, hFSso'⟩]
      unfold mkSSOFace; rw [ite_eq_left (by simp [hpa1])]
      set oL := D.boundary.owner (E.blocks (CD.stepStartPos j)).startIdx
      have hCoreEnd : CD.stepStartPos j = (finRotate _)^[(CD.core_sig j).fanBlocks] (CD.coreStartPos j) := by
        rw [stepStartPos_eq_iterate, CD.coreFanBnds_len j]
      have hNextStart : CD.stepStartPos j = (finRotate _)^[0] (CD.coreStartPos (finRotate CD.R j)) := by
        have h := step_end_eq_next_core CD j
        rw [hst] at h; simpa [K4CorridorStep.fanBnds] using h
      have hgbNext : CD.gbNext j = s2.gbL := by
        unfold K4CorridorDecomp.gbNext; rw [hst]
        change (CD.core_sig (finRotate CD.R j)).gbL (materializeK4SliceCert env pi1 entries).a = s2.gbL
        rw [show (materializeK4SliceCert env pi1 entries).a = 1 from ha1]
        simp only [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.gbL, s2, DPState.gbL, beq_self_eq_true, ↓reduceIte]
        rfl
      have hgbPrev : CD.gbPrev (finRotate CD.R j) = s1.gbR := by
        unfold K4CorridorDecomp.gbPrev; rw [Equiv.symm_apply_apply, hst]
        change (CD.core_sig j).gbR (materializeK4SliceCert env pi1 entries).a = s1.gbR
        rw [show (materializeK4SliceCert env pi1 entries).a = 1 from ha1]
        simp only [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.gbR, s1, DPState.gbR, beq_self_eq_true, ↓reduceIte]
        rfl
      have hVoL : witnessVkA1Full D E CD oL = oSharedLp s1.gbR s2.gbL := by
        dsimp only [oL]; rw [hCoreEnd]
        have h := witnessVkA1Full_core_iter E CD hMatch ha1 hC2 j (CD.core_sig j).fanBlocks le_rfl
        rw [h, hgbNext, show (CD.core_sig j).fanBlocks = s1.toShellSig.fanBlocks from
          congrArg K4ShellSig.fanBlocks (DPState.toShellSig_ofShellSig (CD.core_sig j)).symm,
          DPState.toShellSig_fanBlocks]
        exact fanBndVKeyA1_sig_end s1 (CD.gbPrev j) s2.gbL
      have hEoA : witnessEkA1 env CD (c1, oL) = some (soKeyLp s1 true (oSharedLp s1.gbR s2.gbL), 1) := by
        dsimp only [oL]; rw [hCoreEnd]
        have h := (ek_a1_spoke_core env CD hGeom.hR4 hGeom.hB0_ge3 hFanCoreLt j
          (CD.core_sig j).fanBlocks le_rfl).1
        rw [h, hgbNext]
        congr 1; congr 1
        rw [show (CD.core_sig j).fanBlocks = s1.toShellSig.fanBlocks from congrArg K4ShellSig.fanBlocks
          (DPState.toShellSig_ofShellSig (CD.core_sig j)).symm]
        exact hSoKeyR s1 (CD.gbPrev j) s2.gbL
      have hEoB : witnessEkA1 env CD (c2, oL) = some (soKeyLp s2 false (oSharedLp s1.gbR s2.gbL), 1) := by
        dsimp only [oL]; rw [hNextStart]
        have h := (ek_a1_spoke_core env CD hGeom.hR4 hGeom.hB0_ge3 hFanCoreLt (finRotate CD.R j) 0
          (Nat.zero_le _)).1
        rw [h, hgbPrev, hSoKeyL s2 s1.gbR (CD.gbNext (finRotate CD.R j))]
      exact hSsoMatch f c1 c2 oL s1 s2 (oSharedLp s1.gbR s2.gbL) (ssKeyLp s1 s2)
        hGeomSt hVk1 hVk2 hVoL hEkSS hEoA hEoB (cd_core_mem_shell_a1 CD j)
        (cd_core_mem_shell_a1 CD _) (owner_mem_bnd_a1 E _)
  | singlePocket tip tipSig fSss fSsoL fSsoR fanF fanB fanP =>
    rw [hst] at hAl hGeomSt hMemA3 hf
    dsimp only at hMemA3
    obtain ⟨hDirSss, hDirL, hDirR, hDirFan, _⟩ := hGeomSt
    have hSL := CD.step_len_ok j; rw [hst] at hSL
    obtain ⟨ew, hE, _⟩ := streamAllOpt_some_of_mem ha3EarOk hMemA3.2
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarEdgeOf at hE; dsimp only [bind, Option.bind] at hE
    obtain ⟨psvT, _, hE1⟩ := option_bind_inv_a1 hE
    obtain ⟨⟨fIdxs, pIdxs, fTot⟩, hrf, _⟩ := option_bind_inv_a1 hE1
    set tSig := DPState.ofShellSig tipSig
    set oL := D.boundary.owner (E.blocks (CD.stepStartPos j)).startIdx
    set oR := D.boundary.owner (E.blocks (CD.coreStartPos (finRotate CD.R j))).startIdx
    set oLV := oSharedLp s1.gbR tSig.gbL
    set oRV := oSharedLp tSig.gbR s2.gbL
    set ekSS := ssKeyLp s1 s2
    set ekL := ssKeyLp s1 tSig
    set ekR := ssKeyLp tSig s2
    set fSSSK := canonFKey tSSS ⟨s1.sv, some ekR, 1⟩ ⟨tSig.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
    set fLK := canonFKey tSSO ⟨s1.sv, some (soKeyLp tSig false oLV), -1⟩ ⟨oLV, some ekL, -1⟩ ⟨tSig.sv, some (soKeyLp s1 true oLV), 1⟩
    set fRK := canonFKey tSSO ⟨tSig.sv, some (soKeyLp s2 false oRV), -1⟩ ⟨oRV, some ekR, -1⟩ ⟨s2.sv, some (soKeyLp tSig true oRV), 1⟩
    have hTipS : tip ∈ ShellSites D := cd_step_shell_mem_a1 CD j (by simp [hst, K4CorridorStep.shellSites])
    have hVkT : witnessVkA1Full D E CD tip = tSig.sv := by
      unfold witnessVkA1Full
      have h := witnessVkA1_step D E CD hMatch (fun v =>
        if hB : ∃ pos, D.boundary.owner (E.blocks pos).startIdx = v then
          fanBndVKeyA1 CD (exists_unique_fan_of_pos CD hB.choose).choose.1
            (exists_unique_fan_of_pos CD hB.choose).choose.2
        else default) ha1 hC2 j
      rw [hst] at h; dsimp only at h
      rw [ite_eq_left ha1T] at h; exact h
    have hEkSS : witnessEkA1 env CD (c1, c2) = some (ekSS, 1) :=
      (ek_a1_ss env CD hGeom.hR4 hGeom.hB0_ge3 j (by simp [isForwardSSEdgeA1, hst, c1, c2])
        (by simp [stepSSEkA1, hst, c1, c2, s1, s2, ekSS])).1
    have hTipM : tip ∈ (CD.step j).shellSites := by simp [hst, K4CorridorStep.shellSites]
    have hEkL : witnessEkA1 env CD (c1, tip) = some (ekL, 1) :=
      (ek_a1_ss env CD hGeom.hR4 hGeom.hB0_ge3 j
        (by unfold isForwardSSEdgeA1; rw [hst]; exact Or.inr (Or.inl ⟨rfl, rfl⟩))
        (by
          have hne : tip ≠ c2 := fun h => (shell_step_unique CD).2.2.1 (finRotate CD.R j) j (by rwa [show CD.core (finRotate CD.R j) = tip from h.symm])
          unfold stepSSEkA1; rw [hst]; dsimp only
          rw [ite_eq_right (fun h => hne h.2), ite_eq_left ⟨rfl, rfl⟩])).1
    have hEkR : witnessEkA1 env CD (tip, c2) = some (ekR, 1) :=
      (ek_a1_ss env CD hGeom.hR4 hGeom.hB0_ge3 j
        (by unfold isForwardSSEdgeA1; rw [hst]; exact Or.inr (Or.inr ⟨rfl, rfl⟩))
        (by
          have hne1 : tip ≠ c1 := fun h => (shell_step_unique CD).2.2.1 j j (by rwa [show CD.core j = tip from h.symm])
          unfold stepSSEkA1; rw [hst]; dsimp only
          rw [ite_eq_right (fun h => hne1 h.1), ite_eq_right (fun h => hne1 h.1), ite_eq_left ⟨rfl, rfl⟩])).1
    have hCoreEnd : CD.stepStartPos j = (finRotate _)^[(CD.core_sig j).fanBlocks] (CD.coreStartPos j) := by
      rw [stepStartPos_eq_iterate, CD.coreFanBnds_len j]
    have hStepEnd : (finRotate _)^[tipSig.fanBlocks] (CD.stepStartPos j) = CD.coreStartPos (finRotate CD.R j) := by
      have h := step_end_eq_next_core CD j; rw [hst] at h; dsimp only [K4CorridorStep.fanBnds] at h
      rw [hSL.1] at h; exact h
    have hgbNext : CD.gbNext j = tSig.gbL := by
      unfold K4CorridorDecomp.gbNext; rw [hst]
      change tipSig.gbL (materializeK4SliceCert env pi1 entries).a = tSig.gbL
      rw [show (materializeK4SliceCert env pi1 entries).a = 1 from ha1]
      simp only [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.gbL, tSig, DPState.gbL, beq_self_eq_true, ↓reduceIte]
      rfl
    have hgbPrev : CD.gbPrev (finRotate CD.R j) = tSig.gbR := by
      unfold K4CorridorDecomp.gbPrev; rw [Equiv.symm_apply_apply, hst]
      change tipSig.gbR (materializeK4SliceCert env pi1 entries).a = tSig.gbR
      rw [show (materializeK4SliceCert env pi1 entries).a = 1 from ha1]
      simp only [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.gbR, tSig, DPState.gbR, beq_self_eq_true, ↓reduceIte]
      rfl
    have hVoL : witnessVkA1Full D E CD oL = oLV := by
      dsimp only [oL]
      have h := witnessVkA1Full_single_iter E CD hMatch ha1 hC2 j hst 0 (Nat.zero_le _)
      simp only [Function.iterate_zero_apply] at h; rw [h]
      exact fanBndVKeyA1_sig_zero tSig s1.gbR s2.gbL
    have hVoR : witnessVkA1Full D E CD oR = oRV := by
      dsimp only [oR]; rw [← hStepEnd]
      have h := witnessVkA1Full_single_iter E CD hMatch ha1 hC2 j hst tipSig.fanBlocks le_rfl
      rw [h, show tipSig.fanBlocks = tSig.toShellSig.fanBlocks from
        congrArg K4ShellSig.fanBlocks (DPState.toShellSig_ofShellSig tipSig).symm,
        DPState.toShellSig_fanBlocks]
      exact fanBndVKeyA1_sig_end tSig s1.gbR s2.gbL
    have hEo1L : witnessEkA1 env CD (c1, oL) = some (soKeyLp s1 true oLV, 1) := by
      dsimp only [oL]; rw [hCoreEnd]
      have h := (ek_a1_spoke_core env CD hGeom.hR4 hGeom.hB0_ge3 hFanCoreLt j
        (CD.core_sig j).fanBlocks le_rfl).1
      rw [h, hgbNext, show (CD.core_sig j).fanBlocks = s1.toShellSig.fanBlocks from
        congrArg K4ShellSig.fanBlocks (DPState.toShellSig_ofShellSig (CD.core_sig j)).symm,
        hSoKeyR s1 (CD.gbPrev j) tSig.gbL]
    have hEoTL : witnessEkA1 env CD (tip, oL) = some (soKeyLp tSig false oLV, 1) := by
      dsimp only [oL]
      have h := (ek_a1_spoke_single env CD hGeom.hR4 hGeom.hB0_ge3 hFanStepLt j hst 0 (Nat.zero_le _)).1
      simp only [Function.iterate_zero_apply] at h; rw [h, hSoKeyL tSig s1.gbR s2.gbL]
    have hEoTR : witnessEkA1 env CD (tip, oR) = some (soKeyLp tSig true oRV, 1) := by
      dsimp only [oR]; rw [← hStepEnd]
      have h := (ek_a1_spoke_single env CD hGeom.hR4 hGeom.hB0_ge3 hFanStepLt j hst tipSig.fanBlocks le_rfl).1
      rw [h, show tipSig.fanBlocks = tSig.toShellSig.fanBlocks from
        congrArg K4ShellSig.fanBlocks (DPState.toShellSig_ofShellSig tipSig).symm,
        hSoKeyR tSig s1.gbR s2.gbL]
    have hEo2R : witnessEkA1 env CD (c2, oR) = some (soKeyLp s2 false oRV, 1) := by
      dsimp only [oR]
      have h := (ek_a1_spoke_core env CD hGeom.hR4 hGeom.hB0_ge3 hFanCoreLt (finRotate CD.R j) 0 (Nat.zero_le _)).1
      simp only [Function.iterate_zero_apply] at h; rw [h, hgbPrev, hSoKeyL s2 tSig.gbR (CD.gbNext (finRotate CD.R j))]
    -- Unfold `a3EarShapeOf` by cases on `tSig.isLp`
    simp only [K4CorridorStep.nonDssFaces, List.mem_cons] at hf
    have hApplyZ (fs : Array FKey) (bs : Array BBase) (pat : CutPat) :
        (applyFanCutPat (if env.c.a == 1 then 0 else env.p.ooCutSep) 3 fs bs pat).1 = fs.toList := by
      simp [ha1T, applyFanCutPat]
    rw [hApplyZ] at hrf
    have hSssMatch :
        let fk := fSSSK
        ∃ (v0 v1 v2 : Fin D.m),
          v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ fSss.val ∧ v1 ∈ fSss.val ∧ v2 ∈ fSss.val ∧
          witnessVkA1Full D E CD v0 = fk.c0.v ∧ witnessVkA1Full D E CD v1 = fk.c1.v ∧
          witnessVkA1Full D E CD v2 = fk.c2.v ∧
          cornerEdgeMatches (witnessEkA1 env CD) (if (v1, v2) ∈ directedEdges (positiveTriangle fSss) then (v1, v2) else (v2, v1)) fk.c0 ∧
          cornerEdgeMatches (witnessEkA1 env CD) (if (v2, v0) ∈ directedEdges (positiveTriangle fSss) then (v2, v0) else (v0, v2)) fk.c1 ∧
          cornerEdgeMatches (witnessEkA1 env CD) (if (v0, v1) ∈ directedEdges (positiveTriangle fSss) then (v0, v1) else (v1, v0)) fk.c2 := by
      have hNe12 : c1 ≠ c2 := fun h => finRotate_ne_self (by have := hGeom.hR4; omega) j ((shell_step_unique CD).1 h).symm
      have hNeT1 : tip ≠ c1 := fun h => (shell_step_unique CD).2.2.1 j j (by rwa [show CD.core j = tip from h.symm])
      have hNeT2 : tip ≠ c2 := fun h => (shell_step_unique CD).2.2.1 (finRotate CD.R j) j (by rwa [show CD.core (finRotate CD.R j) = tip from h.symm])
      have hm := directed_edge_verts_of_triple_a1 hDirSss
      have hRevSS : witnessEkA1 env CD (c2, c1) = some (ekSS, -1) := by
        have hs := witnessEkA1_antisymm env CD hGeom.hR4 hGeom.hB0_ge3 (c1, c2)
        dsimp only [Prod.swap] at hs; rw [hEkSS] at hs; exact hs
      have hDirRot : directedEdges (positiveTriangle fSss) = {(c1, tip), (tip, c2), (c2, c1)} := by
        rw [hDirSss]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h),
               fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h⟩
      exact face_keys_match_of_canonFKey_any (witnessVkA1Full D E CD) (witnessEkA1 env CD)
        fSss c1 tip c2 hNeT1.symm hNeT2 hNe12 hm.2.1 hm.2.2 hm.1 (Or.inl hDirRot) tSSS
        ⟨s1.sv, some ekR, 1⟩ ⟨tSig.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
        hVk1 hVkT hVk2
        (by unfold cornerEdgeMatches; rw [show (if (tip, c2) ∈ directedEdges (positiveTriangle fSss) then (tip, c2) else (c2, tip)) = (tip, c2) from ite_eq_left (by rw [hDirSss]; simp)]; exact hEkR)
        (by unfold cornerEdgeMatches; rw [show (if (c2, c1) ∈ directedEdges (positiveTriangle fSss) then (c2, c1) else (c1, c2)) = (c2, c1) from ite_eq_left (by rw [hDirSss]; simp)]; exact hRevSS)
        (by unfold cornerEdgeMatches; rw [show (if (c1, tip) ∈ directedEdges (positiveTriangle fSss) then (c1, tip) else (tip, c1)) = (c1, tip) from ite_eq_left (by rw [hDirSss]; simp)]; exact hEkL)
    have hLMatch := hSsoMatch fSsoL c1 tip oL s1 tSig oLV ekL hDirL hVk1 hVkT hVoL hEkL hEo1L hEoTL
      (cd_core_mem_shell_a1 CD j) hTipS (owner_mem_bnd_a1 E _)
    have hRMatch := hSsoMatch fSsoR tip c2 oR tSig s2 oRV ekR hDirR hVkT hVk2 hVoR hEkR hEoTR hEo2R
      hTipS (cd_core_mem_shell_a1 CD _) (owner_mem_bnd_a1 E _)
    have hDssMatch := a1_dss_face_keys_match hwf E P0 CD ha1 hpa1 hGeom hDeepTau hPTau j ekSS hEkSS
    have hUnpack3 : ∀ (tail : List FKey),
        resolveFaceList env
          (mkDSSFace env.p s1 s2 (env.tauAll.getD (P0.tauOf (CD.deepRight j)) default) ekSS ::
            fSSSK :: fLK :: fRK :: tail) = some (fIdxs, pIdxs, fTot) →
        ∃ (i0 i1 i2 i3 : Nat) (fsT : List Nat) (tT : Int),
          fIdxs = i0 :: i1 :: i2 :: i3 :: fsT ∧
          resolveFaceList env tail = some (fsT, pIdxs, tT) ∧
          env.faceKeys.getD i0 default = mkDSSFace env.p s1 s2 (env.tauAll.getD (P0.tauOf (CD.deepRight j)) default) ekSS ∧
          env.faceKeys.getD i1 default = fSSSK ∧
          env.faceKeys.getD i2 default = fLK ∧
          env.faceKeys.getD i3 default = fRK ∧
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots env
            (mkDSSFace env.p s1 s2 (env.tauAll.getD (P0.tauOf (CD.deepRight j)) default) ekSS ::
              fSSSK :: fLK :: fRK :: tail) = (fIdxs, pIdxs) := by
      intro tail h
      have hStep (fk : FKey) (rest : List FKey) (fs ps : List Nat) (tot : Int)
          (hnt : fk.tag ≠ tPAD) (hres : resolveFaceList env (fk :: rest) = some (fs, ps, tot)) :
          ∃ idx fs' t', fs = idx :: fs' ∧ resolveFaceList env rest = some (fs', ps, t') ∧
            env.faceKeys.getD idx default = fk ∧
            DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots env (fk :: rest) =
              (idx :: (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots env rest).1,
               (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots env rest).2) := by
        unfold resolveFaceList at hres
        obtain ⟨⟨fs0, ps0, t0⟩, hrec, ht⟩ := option_bind_inv_a1 hres
        rw [beq_false_of_ne hnt] at ht
        simp only [Bool.false_eq_true, ↓reduceIte] at ht
        obtain ⟨⟨idx, v⟩, hsf, hr⟩ := option_bind_inv_a1 ht
        simp only [Option.some.injEq, Prod.mk.injEq] at hr
        rcases hr with ⟨rfl, rfl, rfl⟩
        have hsp := faceSlotOpt_spec hcache hinit hsf
        refine ⟨idx, fs0, t0, rfl, hrec, hsp.2.2.1, ?_⟩
        rw [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots]; simp [beq_false_of_ne hnt, hsp.2.1]
      have hDssNp : (mkDSSFace env.p s1 s2 (env.tauAll.getD (P0.tauOf (CD.deepRight j)) default) ekSS).tag ≠ tPAD := by
        unfold mkDSSFace; rw [ite_eq_left (by simp [hpa1])]; exact canonFKey_tag_ne_tPAD (by decide) _ _ _
      obtain ⟨i0, fs1, t1, hF0, hR1, hK0, hS0⟩ := hStep _ _ _ _ _ hDssNp h
      obtain ⟨i1, fs2, t2, hF1, hR2, hK1, hS1⟩ := hStep _ _ _ _ _ (canonFKey_tag_ne_tPAD (by decide) _ _ _) hR1
      obtain ⟨i2, fs3, t3, hF2, hR3, hK2, hS2⟩ := hStep _ _ _ _ _ (canonFKey_tag_ne_tPAD (by decide) _ _ _) hR2
      obtain ⟨i3, fs4, t4, hF3, hR4, hK3, hS3⟩ := hStep _ _ _ _ _ (canonFKey_tag_ne_tPAD (by decide) _ _ _) hR3
      refine ⟨i0, i1, i2, i3, fs4, t4, by rw [hF0, hF1, hF2, hF3], hR4, hK0, hK1, hK2, hK3, ?_⟩
      rw [hS0, hS1, hS2, hS3]
      have haux (l : List FKey) {fs' ps' : List Nat} {tt : Int}
          (hrl : resolveFaceList env l = some (fs', ps', tt)) :
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots env l = (fs', ps') := by
        induction l generalizing fs' ps' tt with
        | nil =>
          simp only [resolveFaceList, Option.some.injEq, Prod.mk.injEq] at hrl
          rcases hrl with ⟨rfl, rfl, rfl⟩; rfl
        | cons hd tl ih =>
          unfold resolveFaceList at hrl
          obtain ⟨⟨fa, pa, ta⟩, hrc, htl⟩ := option_bind_inv_a1 hrl
          by_cases hp : hd.tag = tPAD
          · simp only [hp, beq_self_eq_true, ↓reduceIte] at htl
            obtain ⟨⟨ix, vx⟩, hps, hret⟩ := option_bind_inv_a1 htl
            simp only [Option.some.injEq, Prod.mk.injEq] at hret
            rcases hret with ⟨rfl, rfl, rfl⟩
            rw [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots, ih hrc]
            simp [hp, (padSlotOpt_spec hcache hinit hps).2.1]
          · simp only [beq_false_of_ne hp, Bool.false_eq_true, ↓reduceIte] at htl
            obtain ⟨⟨ix, vx⟩, hfs, hret⟩ := option_bind_inv_a1 htl
            simp only [Option.some.injEq, Prod.mk.injEq] at hret
            rcases hret with ⟨rfl, rfl, rfl⟩
            rw [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots, ih hrc]
            simp [beq_false_of_ne hp, (faceSlotOpt_spec hcache hinit hfs).2.1]
      have hTailSp := haux tail hR4
      rw [hTailSp, hF0, hF1, hF2, hF3]
    have hFanAt (bIdx : Nat) (t : Nat) (hfT : t < fanF.length) (hbIdx : bIdx < fanB.length)
        (hDirT : directedEdges (positiveTriangle (fanF[t]'hfT)) =
          {(D.boundary.owner (E.blocks (fanB[bIdx]'hbIdx)).startIdx,
            D.boundary.owner (E.blocks (finRotate _ (fanB[bIdx]'hbIdx))).startIdx),
           (D.boundary.owner (E.blocks (finRotate _ (fanB[bIdx]'hbIdx))).startIdx, tip),
           (tip, D.boundary.owner (E.blocks (fanB[bIdx]'hbIdx)).startIdx)})
        (hNotPad : ¬(tSig.isLp && bIdx = tSig.gL)) :
        let fk := canonFKey tSOO
          ⟨tSig.sv, some (mkOO (fanBndVKeyA1_sig tSig s1.gbR s2.gbL bIdx)
            (fanBndVKeyA1_sig tSig s1.gbR s2.gbL (bIdx + 1))), 1⟩
          ⟨fanBndVKeyA1_sig tSig s1.gbR s2.gbL bIdx,
            some (fanSpokeEkA1_sig tSig s1.gbR s2.gbL (bIdx + 1)), -1⟩
          ⟨fanBndVKeyA1_sig tSig s1.gbR s2.gbL (bIdx + 1),
            some (fanSpokeEkA1_sig tSig s1.gbR s2.gbL bIdx), 1⟩
        ∃ (v0 v1 v2 : Fin D.m),
          v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ (fanF[t]'hfT).val ∧ v1 ∈ (fanF[t]'hfT).val ∧
          v2 ∈ (fanF[t]'hfT).val ∧
          witnessVkA1Full D E CD v0 = fk.c0.v ∧ witnessVkA1Full D E CD v1 = fk.c1.v ∧
          witnessVkA1Full D E CD v2 = fk.c2.v ∧
          cornerEdgeMatches (witnessEkA1 env CD) (if (v1, v2) ∈ directedEdges (positiveTriangle (fanF[t]'hfT)) then (v1, v2) else (v2, v1)) fk.c0 ∧
          cornerEdgeMatches (witnessEkA1 env CD) (if (v2, v0) ∈ directedEdges (positiveTriangle (fanF[t]'hfT)) then (v2, v0) else (v0, v2)) fk.c1 ∧
          cornerEdgeMatches (witnessEkA1 env CD) (if (v0, v1) ∈ directedEdges (positiveTriangle (fanF[t]'hfT)) then (v0, v1) else (v1, v0)) fk.c2 := by
      have hBGet : fanB[bIdx]'hbIdx = (finRotate _)^[bIdx] (CD.stepStartPos j) := by
        have h := stepFanBnds_getElem CD j bIdx (by rw [hst]; exact hbIdx)
        simpa [hst, K4CorridorStep.fanBnds] using h
      have hBNext : finRotate _ (fanB[bIdx]'hbIdx) = (finRotate _)^[bIdx + 1] (CD.stepStartPos j) := by
        rw [hBGet, Function.iterate_succ_apply']
      have hbLtF : bIdx < tipSig.fanBlocks := by rw [← hSL.1]; exact hbIdx
      have hVkU : witnessVkA1Full D E CD (D.boundary.owner (E.blocks (fanB[bIdx]'hbIdx)).startIdx) =
          fanBndVKeyA1_sig tSig s1.gbR s2.gbL bIdx := by
        rw [hBGet]; exact witnessVkA1Full_single_iter E CD hMatch ha1 hC2 j hst bIdx (by omega)
      have hVkV : witnessVkA1Full D E CD (D.boundary.owner (E.blocks (finRotate _ (fanB[bIdx]'hbIdx))).startIdx) =
          fanBndVKeyA1_sig tSig s1.gbR s2.gbL (bIdx + 1) := by
        rw [hBNext]; exact witnessVkA1Full_single_iter E CD hMatch ha1 hC2 j hst (bIdx + 1) (by omega)
      have hEkUV : witnessEkA1 env CD
          (D.boundary.owner (E.blocks (fanB[bIdx]'hbIdx)).startIdx,
           D.boundary.owner (E.blocks (finRotate _ (fanB[bIdx]'hbIdx))).startIdx) =
          some (mkOO (fanBndVKeyA1_sig tSig s1.gbR s2.gbL bIdx)
            (fanBndVKeyA1_sig tSig s1.gbR s2.gbL (bIdx + 1)), 1) := by
        let k : Fin (2 * CD.R) := ⟨2 * j.val + 1, by omega⟩
        have hOd : k.val % 2 ≠ 0 := by dsimp [k]; omega
        have hDiv : (⟨k.val / 2, by omega⟩ : Fin CD.R) = j := by apply Fin.ext; dsimp [k]; omega
        have hbK : bIdx < (corridorFanBndsAt CD k).length := by
          unfold corridorFanBndsAt; simp [hOd, hDiv, hst, K4CorridorStep.fanBnds, hbIdx]
        have hPosEq : (corridorFanBndsAt CD k)[bIdx]'hbK = fanB[bIdx]'hbIdx := by
          unfold corridorFanBndsAt; simp [hOd, hDiv, hst, K4CorridorStep.fanBnds]
        have hBEk : fanBndEKeyA1 CD k bIdx =
            mkOO (fanBndVKeyA1_sig tSig s1.gbR s2.gbL bIdx)
              (fanBndVKeyA1_sig tSig s1.gbR s2.gbL (bIdx + 1)) := by
          unfold fanBndEKeyA1 fanBndEKeyA1_sig
          rw [ite_eq_right hOd]; dsimp only; rw [hDiv, hst]; dsimp only
          rw [ite_eq_right (by simpa [tSig] using hNotPad)]
        have h1 := (ek_a1_oo env CD hGeom.hR4 hGeom.hB0_ge3 k bIdx hbK).1
        rw [hPosEq, hBEk] at h1; exact h1
      have hEkAV : witnessEkA1 env CD
          (D.boundary.owner (E.blocks (finRotate _ (fanB[bIdx]'hbIdx))).startIdx, tip) =
          some (fanSpokeEkA1_sig tSig s1.gbR s2.gbL (bIdx + 1), -1) := by
        rw [hBNext]; exact (ek_a1_spoke_single env CD hGeom.hR4 hGeom.hB0_ge3 hFanStepLt j hst (bIdx + 1) (by omega)).2
      have hEkAU : witnessEkA1 env CD
          (tip, D.boundary.owner (E.blocks (fanB[bIdx]'hbIdx)).startIdx) =
          some (fanSpokeEkA1_sig tSig s1.gbR s2.gbL bIdx, 1) := by
        rw [hBGet]; exact (ek_a1_spoke_single env CD hGeom.hR4 hGeom.hB0_ge3 hFanStepLt j hst bIdx (by omega)).1
      exact a1_soo_face_match E CD (fanF[t]'hfT) tip _ _ tSig s1.gbR s2.gbL bIdx
        hDirT hVkT hVkU hVkV hEkUV hEkAV hEkAU (owner_mem_bnd_a1 E _) (owner_mem_bnd_a1 E _) hTipS
    cases hIsLp : tSig.isLp
    · have hSpec := sooFanLp_elem_nonLp tSig s1.gbR s2.gbL hIsLp
      have hShapeEq : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf env s1 s2 tSig =
          (tSig.sv, ekSS, #[fSSSK, fLK, fRK] ++ (sooFanLp tSig s1.gbR s2.gbL).1,
           (sooFanLp tSig s1.gbR s2.gbL).2.1,
           DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPats (sooFanLp tSig s1.gbR s2.gbL).2.1.size env.c.e1 env.c.e2 1,
           tSig.g, 0, tSig.gbL, tSig.gbR) := by
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf; simp [ha1T, hSpec.1, oLV, oRV, ekSS, ekL, ekR, fSSSK, fLK, fRK]
      rw [hShapeEq] at hrf; dsimp only at hrf
      rw [Array.toList_append] at hrf
      change resolveFaceList env
        (mkDSSFace env.p s1 s2 (env.tauAll.getD (P0.tauOf (CD.deepRight j)) default) ekSS ::
          fSSSK :: fLK :: fRK :: (sooFanLp tSig s1.gbR s2.gbL).1.toList) = some (fIdxs, pIdxs, fTot) at hrf
      obtain ⟨i0, i1, i2, i3, fsT, tT, hFIdxs, hResT, hK0, hK1, hK2, hK3, hSp⟩ := hUnpack3 _ hrf
      obtain ⟨hSpT, hKeyT⟩ := resolveFaceList_noPad_key_eq hcache hinit hResT hSpec.2.2.2.2.1
      have hAlEq : (CD.dssFace j :: fSss :: fSsoL :: fSsoR :: fanF).map
          (schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries)) = i0 :: i1 :: i2 :: i3 :: fsT := by
        rw [hAl, ← hFIdxs]
        change (let (_, ekSS', fsBase, bsAll, _, _, _, _, _) := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf env s1 s2 tSig
          let pat := cutPatFromKinds tSig.isLp tSig.gL (fanB.map fun b => blockCutKind (E.blocks b))
            (cutPairAt E (CD.stepStartPos j)) (cutPairAt E (CD.coreStartPos (finRotate CD.R j)))
          let (fksTail, _) := applyFanCutPat (if env.c.a == 1 then 0 else env.p.ooCutSep) 3 fsBase bsAll pat
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots env
            (mkDSSFace env.p s1 s2 (env.tauAll.getD (P0.tauOf (CD.deepRight j)) default) ekSS' :: fksTail)).1) = fIdxs
        rw [hShapeEq, ite_eq_left ha1T]
        have hAp : (applyFanCutPat 0 3
            (#[fSSSK, fLK, fRK] ++ (sooFanLp tSig s1.gbR s2.gbL).1)
            (sooFanLp tSig s1.gbR s2.gbL).2.1
            (cutPatFromKinds tSig.isLp tSig.gL (fanB.map fun b => blockCutKind (E.blocks b))
              (cutPairAt E (CD.stepStartPos j)) (cutPairAt E (CD.coreStartPos (finRotate CD.R j))))).1 =
            [fSSSK, fLK, fRK] ++ (sooFanLp tSig s1.gbR s2.gbL).1.toList := by
          simp [applyFanCutPat]
        dsimp only; rw [hAp]
        simpa only [List.cons_append, List.nil_append] using congrArg Prod.fst hSp
      rcases hf with rfl | hM
      · dsimp only; rw [show schemaFaceIdxOf _ _ _ (CD.dssFace j) = i0 by simpa using congrArg List.head? hAlEq, hK0]
        exact hDssMatch
      · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hM
        rcases hM with (rfl | rfl | rfl) | hFanM
        · dsimp only; rw [show schemaFaceIdxOf _ _ _ f = i1 by have := congrArg (fun l => l.getD 1 0) hAlEq; simpa using this, hK1]
          exact hSssMatch
        · dsimp only; rw [show schemaFaceIdxOf _ _ _ f = i2 by have := congrArg (fun l => l.getD 2 0) hAlEq; simpa using this, hK2]
          exact hLMatch
        · dsimp only; rw [show schemaFaceIdxOf _ _ _ f = i3 by have := congrArg (fun l => l.getD 3 0) hAlEq; simpa using this, hK3]
          exact hRMatch
        · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hFanM
          obtain ⟨hbIdx, hDirT⟩ := hDirFan t ht
          have hbEq : (if tipSig.isLp && tipSig.gL ≤ t then t + 1 else t) = t := by
            rw [show tipSig.isLp = false from hIsLp]; simp
          have hbIdx' : t < fanB.length := hbEq ▸ hbIdx
          have hDirT' : directedEdges (positiveTriangle (fanF[t]'ht)) =
              {(D.boundary.owner (E.blocks (fanB[t]'hbIdx')).startIdx,
                D.boundary.owner (E.blocks (finRotate _ (fanB[t]'hbIdx'))).startIdx),
               (D.boundary.owner (E.blocks (finRotate _ (fanB[t]'hbIdx'))).startIdx, tip),
               (tip, D.boundary.owner (E.blocks (fanB[t]'hbIdx')).startIdx)} := by
            simpa only [hbEq] using hDirT
          have htLt : t < tSig.g := by
            have h1 : t < tipSig.fanBlocks := by rw [← hSL.1]; exact hbIdx'
            change t < (if tipSig.isLp then 1 + tipSig.gL + tipSig.gR else tipSig.g) at h1
            rw [show tipSig.isLp = false from hIsLp] at h1; exact h1
          have hIdxT : schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries) (fanF[t]'ht) = fsT.getD t 0 := by
            have h := congrArg (fun l => l.getD (t + 4) 0) hAlEq
            simp only [List.map_cons, List.getD_cons_succ] at h
            rw [List.getD_eq_getElem _ _ (by simp only [List.length_map]; exact ht), List.getElem_map] at h
            exact h
          dsimp only; rw [hIdxT]
          have hFkT : env.faceKeys.getD (fsT.getD t 0) default =
              (sooFanLp tSig s1.gbR s2.gbL).1[t]'(by rw [hSpec.2.2.1]; exact htLt) := by
            have hAux : ∀ (l : List FKey) {fs' ps' : List Nat} {tt : Int},
                resolveFaceList env l = some (fs', ps', tt) →
                (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots env l).1 = fs' := by
              intro l; induction l with
              | nil =>
                intro fs' ps' tt h
                simp only [resolveFaceList, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl⟩; rfl
              | cons hd tl ih =>
                intro fs' ps' tt h; unfold resolveFaceList at h
                obtain ⟨⟨fa, pa, ta⟩, hrc, htl⟩ := option_bind_inv_a1 h
                by_cases hp : hd.tag = tPAD
                · simp only [hp, beq_self_eq_true, ↓reduceIte] at htl
                  obtain ⟨⟨ix, vx⟩, _, hret⟩ := option_bind_inv_a1 htl
                  simp only [Option.some.injEq, Prod.mk.injEq] at hret
                  rcases hret with ⟨rfl, rfl, rfl⟩
                  have h1 := ih hrc
                  rw [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots]
                  cases hS : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots env tl with
                  | mk fs0 ps0 => simp only [hS] at h1; subst h1; simp [hp]
                · simp only [beq_false_of_ne hp, Bool.false_eq_true, ↓reduceIte] at htl
                  obtain ⟨⟨ix, vx⟩, hfs, hret⟩ := option_bind_inv_a1 htl
                  simp only [Option.some.injEq, Prod.mk.injEq] at hret
                  rcases hret with ⟨rfl, rfl, rfl⟩
                  have h1 := ih hrc
                  rw [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots]
                  cases hS : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots env tl with
                  | mk fs0 ps0 =>
                    simp only [hS] at h1; subst h1
                    simp [beq_false_of_ne hp, (faceSlotOpt_spec hcache hinit hfs).2.1]
            have hFsT : fsT = (sooFanLp tSig s1.gbR s2.gbL).1.toList.map env.faceSlotOf :=
              (hAux _ hResT).symm.trans hSpT
            have hSlot : fsT.getD t 0 =
                env.faceSlotOf ((sooFanLp tSig s1.gbR s2.gbL).1[t]'(by rw [hSpec.2.2.1]; exact htLt)) := by
              rw [hFsT, List.getD_eq_getElem _ _ (by simp [hSpec.2.2.1]; exact htLt), List.getElem_map]
              simp [Array.getElem_toList]
            rw [hSlot]
            have := hKeyT t (by rw [Array.length_toList, hSpec.2.2.1]; exact htLt)
            simpa [Array.getElem_toList] using this
          rw [hFkT, (hSpec.2.2.2.2.2 t htLt).1]
          exact hFanAt t t ht hbIdx' hDirT' (by rw [hIsLp]; simp)
    · obtain ⟨fsL, fsR, bsL, bsR, hEqLp, hSzL, hSzR, _, _, hNpL, hNpR, hPadT, hElemL, hElemR⟩ :=
        sooFanLp_elem_lp tSig s1.gbR s2.gbL hIsLp
      set oA := fanBndVKeyA1_sig tSig s1.gbR s2.gbL tSig.gL
      set oD := fanBndVKeyA1_sig tSig s1.gbR s2.gbL (tSig.gL + 1)
      set ekPA := fanSpokeEkA1_sig tSig s1.gbR s2.gbL tSig.gL
      set ekPD := fanSpokeEkA1_sig tSig s1.gbR s2.gbL (tSig.gL + 1)
      set fPad : FKey := ⟨tPAD, ⟨tSig.sv, some (mkOOLad oA oD), 1⟩, ⟨oA, some ekPD, -1⟩, ⟨oD, some ekPA, 1⟩⟩
      set bPad : BBase := ⟨oA, oD, mkOOLad oA oD, true, 1⟩
      have hShapeEq : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf env s1 s2 tSig =
          (tSig.sv, ekSS, #[fSSSK, fLK, fRK] ++ ((fsL.push fPad) ++ fsR),
           (bsL.push bPad) ++ bsR,
           DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandLpPats bsL.size bsR.size env.c.e1 env.c.e2,
           1 + tSig.gL + tSig.gR, 1, tSig.gbL, tSig.gbR) := by
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf
        simp [ha1T, hEqLp, oLV, oRV, ekSS, ekL, ekR, fSSSK, fLK, fRK]
      rw [hShapeEq] at hrf; dsimp only at hrf
      rw [Array.toList_append] at hrf
      change resolveFaceList env
        (mkDSSFace env.p s1 s2 (env.tauAll.getD (P0.tauOf (CD.deepRight j)) default) ekSS ::
          fSSSK :: fLK :: fRK :: ((fsL.push fPad) ++ fsR).toList) = some (fIdxs, pIdxs, fTot) at hrf
      obtain ⟨i0, i1, i2, i3, fsT, tT, hFIdxs, hResT, hK0, hK1, hK2, hK3, hSp⟩ := hUnpack3 _ hrf
      obtain ⟨hSpT, hKeyT, _, _⟩ := resolveFaceList_lp_key_eq hcache hinit hNpL hNpR hPadT hResT
      have hAlEq : (CD.dssFace j :: fSss :: fSsoL :: fSsoR :: fanF).map
          (schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries)) = i0 :: i1 :: i2 :: i3 :: fsT := by
        rw [hAl, ← hFIdxs]
        change (let (_, ekSS', fsBase, bsAll, _, _, _, _, _) := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf env s1 s2 tSig
          let pat := cutPatFromKinds tSig.isLp tSig.gL (fanB.map fun b => blockCutKind (E.blocks b))
            (cutPairAt E (CD.stepStartPos j)) (cutPairAt E (CD.coreStartPos (finRotate CD.R j)))
          let (fksTail, _) := applyFanCutPat (if env.c.a == 1 then 0 else env.p.ooCutSep) 3 fsBase bsAll pat
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots env
            (mkDSSFace env.p s1 s2 (env.tauAll.getD (P0.tauOf (CD.deepRight j)) default) ekSS' :: fksTail)).1) = fIdxs
        rw [hShapeEq, ite_eq_left ha1T]
        have hAp : (applyFanCutPat 0 3
            (#[fSSSK, fLK, fRK] ++ ((fsL.push fPad) ++ fsR))
            ((bsL.push bPad) ++ bsR)
            (cutPatFromKinds tSig.isLp tSig.gL (fanB.map fun b => blockCutKind (E.blocks b))
              (cutPairAt E (CD.stepStartPos j)) (cutPairAt E (CD.coreStartPos (finRotate CD.R j))))).1 =
            [fSSSK, fLK, fRK] ++ ((fsL.push fPad) ++ fsR).toList := by
          simp [applyFanCutPat]
        dsimp only; rw [hAp]
        simpa only [List.cons_append, List.nil_append] using congrArg Prod.fst hSp
      rcases hf with rfl | hM
      · dsimp only; rw [show schemaFaceIdxOf _ _ _ (CD.dssFace j) = i0 by simpa using congrArg List.head? hAlEq, hK0]
        exact hDssMatch
      · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hM
        rcases hM with (rfl | rfl | rfl) | hFanM
        · dsimp only; rw [show schemaFaceIdxOf _ _ _ f = i1 by have := congrArg (fun l => l.getD 1 0) hAlEq; simpa using this, hK1]
          exact hSssMatch
        · dsimp only; rw [show schemaFaceIdxOf _ _ _ f = i2 by have := congrArg (fun l => l.getD 2 0) hAlEq; simpa using this, hK2]
          exact hLMatch
        · dsimp only; rw [show schemaFaceIdxOf _ _ _ f = i3 by have := congrArg (fun l => l.getD 3 0) hAlEq; simpa using this, hK3]
          exact hRMatch
        · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hFanM
          obtain ⟨hbIdx, hDirT⟩ := hDirFan t ht
          set bIdx := if tipSig.isLp && tipSig.gL ≤ t then t + 1 else t
          have hbLtF : bIdx < 1 + tSig.gL + tSig.gR := by
            have h1 : bIdx < tipSig.fanBlocks := by rw [← hSL.1]; exact hbIdx
            change bIdx < (if tipSig.isLp then 1 + tipSig.gL + tipSig.gR else tipSig.g) at h1
            rw [show tipSig.isLp = true from hIsLp] at h1; exact h1
          have htSum : t < fsL.size + fsR.size := by
            rw [hSzL, hSzR]
            by_cases hle : tSig.gL ≤ t
            · have : bIdx = t + 1 := by
                dsimp [bIdx]; rw [show tipSig.isLp = true from hIsLp]
                simp only [Bool.true_and, decide_eq_true (show tipSig.gL ≤ t from hle), ↓reduceIte]
              omega
            · have : bIdx = t := by
                dsimp [bIdx]; rw [show tipSig.isLp = true from hIsLp]
                simp only [Bool.true_and, decide_eq_false (show ¬tipSig.gL ≤ t from hle), Bool.false_eq_true, ↓reduceIte]
              omega
          have hIdxT : schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries) (fanF[t]'ht) = fsT.getD t 0 := by
            have h := congrArg (fun l => l.getD (t + 4) 0) hAlEq
            simp only [List.map_cons, List.getD_cons_succ] at h
            rw [List.getD_eq_getElem _ _ (by simp only [List.length_map]; exact ht), List.getElem_map] at h
            exact h
          dsimp only; rw [hIdxT, hKeyT t htSum]
          by_cases hlt : t < tSig.gL
          · have hbEq : bIdx = t := by
              dsimp [bIdx]; rw [show tipSig.isLp = true from hIsLp]
              simp only [Bool.true_and, decide_eq_false (show ¬tipSig.gL ≤ t from Nat.not_le.mpr hlt), Bool.false_eq_true, ↓reduceIte]
            rw [dite_eq_left (by rw [hSzL]; exact hlt), (hElemL t hlt).1]
            have h := hFanAt bIdx t ht hbIdx hDirT (by rw [hIsLp, hbEq]; simp; omega)
            exact h.imp fun v0 hv => by simpa only [hbEq] using hv
          · have hle : tSig.gL ≤ t := Nat.le_of_not_lt hlt
            have huLt : t - tSig.gL < tSig.gR := by rw [hSzL, hSzR] at htSum; omega
            have hbEq : bIdx = tSig.gL + 1 + (t - tSig.gL) := by
              dsimp [bIdx]; rw [show tipSig.isLp = true from hIsLp]
              simp only [Bool.true_and, decide_eq_true (show tipSig.gL ≤ t from hle), ↓reduceIte]; omega
            rw [dite_eq_right (by rw [hSzL]; exact hlt)]
            have hRIdx : fsR[t - fsL.size]'(by rw [hSzL, hSzR] at htSum ⊢; omega) =
                fsR[t - tSig.gL]'(by rw [hSzR]; exact huLt) := by
              congr 1; exact congrArg (t - ·) hSzL
            rw [hRIdx, (hElemR (t - tSig.gL) huLt).1]
            have h := hFanAt bIdx t ht hbIdx hDirT (by rw [hIsLp, hbEq]; simp; omega)
            exact h.imp fun v0 hv => by simpa only [hbEq] using hv
  | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    have hno := a1_no_doublePocket CD hC2 j
    rw [hst] at hno; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.isDoublePocket] at hno

/-! ### 6D. `DDD` Faces (`ddEdgesZeroPriceA1`), Boundary Arcs, Leaf Pads & Full `k4OnlineKeyLabeling_a1` -/

/-- Computable zero-DD-price predicate for an `a = 1` slice environment:
every unordered pair of distinct keys `{t1, t2}` in `env.tauAll` yields `lx = 0` and
`le = 0` on its canonical `DD` edge key `mkE2 tDD (.vtx lo) (.vtx hi)` (with absent
entries defaulting to `0`, since `cornerLM` rejects absent active edges).
Verified `38/38` on all `fHi > 0, a = 1` slices (and vacuously true when `fHi = 0`
or `d = 1`) after the certificate `DD`-zero re-solve. -/
def ddEdgesZeroPriceA1 (env : SliceEnv) : Bool :=
  let n := env.tauAll.size
  (List.range n).all fun i =>
    (List.range (n - i)).all fun dj =>
      let t1 := env.tauAll.getD i default
      let t2 := env.tauAll.getD (i + dj) default
      if t1 == t2 then true
      else
        let lo := if cmpVKey t1 t2 == .gt then t2 else t1
        let hi := if cmpVKey t1 t2 == .gt then t1 else t2
        let ek := mkE2 tDD (.vtx lo) (.vtx hi)
        ((env.dm.lxMap.getOpt ek).getD 0 == 0) &&
        ((env.dm.leMap.getOpt ek).getD 0 == 0)

private theorem ddEdge_lo_hi_symm {t1 t2 : VKey} (hEq : cmpVKey t1 t2 = .eq → t1 = t2)
    (hne : t1 ≠ t2) :
    (if cmpVKey t2 t1 == .gt then t1 else t2) = (if cmpVKey t1 t2 == .gt then t2 else t1) ∧
    (if cmpVKey t2 t1 == .gt then t2 else t1) = (if cmpVKey t1 t2 == .gt then t1 else t2) := by
  have hsw := cmpVKey_swap t1 t2
  cases hc : cmpVKey t1 t2
  · simp [hsw, hc, Ordering.swap]
  · exact (hne (hEq hc)).elim
  · simp [hsw, hc, Ordering.swap]

/-- From `ddEdgesZeroPriceA1 env = true`, any resolved `DD` edge key formed from two
keys `t1, t2 ∈ env.tauAll.toList` has `(lxMap.getOpt ek).getD 0 = 0` and
`(leMap.getOpt ek).getD 0 = 0`. -/
theorem ddEdgesZeroPriceA1_maps_zero {env : SliceEnv}
    (hZero : ddEdgesZeroPriceA1 env = true)
    {t1 t2 : VKey} (h1 : t1 ∈ env.tauAll.toList) (h2 : t2 ∈ env.tauAll.toList)
    (hne : t1 ≠ t2) (hEq : cmpVKey t1 t2 = .eq → t1 = t2) :
    let lo := if cmpVKey t1 t2 == .gt then t2 else t1
    let hi := if cmpVKey t1 t2 == .gt then t1 else t2
    let ek := mkE2 tDD (.vtx lo) (.vtx hi)
    (env.dm.lxMap.getOpt ek).getD 0 = 0 ∧ (env.dm.leMap.getOpt ek).getD 0 = 0 := by
  dsimp only
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h1
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h2
  have hiS : i < env.tauAll.size := by simpa [Array.length_toList] using hi
  have hjS : j < env.tauAll.size := by simpa [Array.length_toList] using hj
  have hGetI : env.tauAll.getD i default = env.tauAll.toList[i]'hi := by
    simp [Array.getD_eq_getD_getElem?, hiS, Array.getElem_toList]
  have hGetJ : env.tauAll.getD j default = env.tauAll.toList[j]'hj := by
    simp [Array.getD_eq_getD_getElem?, hjS, Array.getElem_toList]
  unfold ddEdgesZeroPriceA1 at hZero
  by_cases hij : i ≤ j
  · have hA := List.all_eq_true.mp hZero i (List.mem_range.mpr hiS)
    have hB := List.all_eq_true.mp hA (j - i) (List.mem_range.mpr (by omega))
    dsimp only at hB
    rw [show i + (j - i) = j by omega, hGetI, hGetJ,
      ite_eq_right (show ¬((env.tauAll.toList[i]'hi == env.tauAll.toList[j]'hj) = true) from
        fun hb => hne (beq_iff_eq.mp hb))] at hB
    simp only [Bool.and_eq_true, beq_iff_eq] at hB ⊢
    exact hB
  · have hji : j ≤ i := by omega
    have hA := List.all_eq_true.mp hZero j (List.mem_range.mpr hjS)
    have hB := List.all_eq_true.mp hA (i - j) (List.mem_range.mpr (by omega))
    dsimp only at hB
    rw [show j + (i - j) = i by omega, hGetJ, hGetI,
      ite_eq_right (show ¬((env.tauAll.toList[j]'hj == env.tauAll.toList[i]'hi) = true) from
        fun hb => hne (beq_iff_eq.mp hb).symm)] at hB
    have hsym := ddEdge_lo_hi_symm hEq hne
    rw [hsym.1, hsym.2] at hB
    simp only [Bool.and_eq_true, beq_iff_eq] at hB ⊢
    exact hB

/-- Every `cornerLM` evaluation on a `DD` corner under `ddEdgesZeroPriceA1 env = true`
returns `(0, 0)` (regardless of corner sign `sgn`). -/
theorem ddEdgesZeroPriceA1_cornerLM {env : SliceEnv}
    (hZero : ddEdgesZeroPriceA1 env = true)
    {t1 t2 : VKey} (h1 : t1 ∈ env.tauAll.toList) (h2 : t2 ∈ env.tauAll.toList)
    (hEq : cmpVKey t1 t2 = .eq → t1 = t2)
    {v : VKey} {sgn : Int} (htEq : t1 = t2 → sgn = 0)
    {lxVal leVal : Int}
    (hLM : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM env.dm
      ⟨v, some (mkE2 tDD
        (.vtx (if cmpVKey t1 t2 == .gt then t2 else t1))
        (.vtx (if cmpVKey t1 t2 == .gt then t1 else t2))), sgn⟩ = some (lxVal, leVal)) :
    lxVal = 0 ∧ leVal = 0 := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM at hLM
  by_cases hne : t1 = t2
  · have hs0 := htEq hne
    simp only [hs0, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLM
    exact ⟨hLM.1.symm, hLM.2.symm⟩
  · by_cases hs0 : (sgn == 0) = true
    · simp only [hs0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLM
      exact ⟨hLM.1.symm, hLM.2.symm⟩
    · simp only [hs0, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hLM
      have hz := ddEdgesZeroPriceA1_maps_zero hZero h1 h2 hne hEq
      dsimp only at hz
      cases hlx : env.dm.lxMap.getOpt (mkE2 tDD
          (.vtx (if cmpVKey t1 t2 == .gt then t2 else t1))
          (.vtx (if cmpVKey t1 t2 == .gt then t1 else t2))) with
      | none => rw [hlx] at hLM; cases hLM
      | some lx0 =>
        rw [hlx] at hLM hz
        cases hle : env.dm.leMap.getOpt (mkE2 tDD
            (.vtx (if cmpVKey t1 t2 == .gt then t2 else t1))
            (.vtx (if cmpVKey t1 t2 == .gt then t1 else t2))) with
        | none => rw [hle] at hLM; cases hLM
        | some le0 =>
          rw [hle] at hLM hz
          simp only [Option.getD_some] at hz
          simp only [Option.some.injEq, Prod.mk.injEq] at hLM
          rw [hz.1, hz.2] at hLM
          simp only [mul_zero] at hLM
          exact ⟨hLM.1.symm, hLM.2.symm⟩

private theorem sort3Key_zero_eval_a1 (a b c : Int) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sort3Key (a, 0, 0) (b, 0, 0) (c, 0, 0) =
      if a ≤ b then
        if b ≤ c then ((a, 0, 0), (b, 0, 0), (c, 0, 0))
        else if a ≤ c then ((a, 0, 0), (c, 0, 0), (b, 0, 0))
        else ((c, 0, 0), (a, 0, 0), (b, 0, 0))
      else
        if a ≤ c then ((b, 0, 0), (a, 0, 0), (c, 0, 0))
        else if b ≤ c then ((b, 0, 0), (c, 0, 0), (a, 0, 0))
        else ((c, 0, 0), (b, 0, 0), (a, 0, 0)) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sort3Key
  dsimp only
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : a ≤ c <;>
    split_ifs <;> simp_all [beq_iff_eq] <;> omega

private theorem sort3Key_zero_comm12_a1 (a b c : Int) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sort3Key (b, 0, 0) (a, 0, 0) (c, 0, 0) =
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sort3Key (a, 0, 0) (b, 0, 0) (c, 0, 0) := by
  rw [sort3Key_zero_eval_a1, sort3Key_zero_eval_a1]
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ a <;> by_cases h3 : a ≤ c <;> by_cases h4 : b ≤ c <;>
    simp [h1, h2, h3, h4] <;> omega

private theorem sort3Key_zero_comm23_a1 (a b c : Int) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sort3Key (a, 0, 0) (c, 0, 0) (b, 0, 0) =
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sort3Key (a, 0, 0) (b, 0, 0) (c, 0, 0) := by
  rw [sort3Key_zero_eval_a1, sort3Key_zero_eval_a1]
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : c ≤ b <;> by_cases h4 : a ≤ c <;>
    simp [h1, h2, h3, h4] <;> omega

private def mkK2TripleZeroA1 (den p0 p1 p2 : Int) : Option (Int × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.K2FaceKey) :=
  let c := min p0 (min p1 p2)
  let (t0, t1, t2) := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sort3Key (p0 - c, 0, 0) (p1 - c, 0, 0) (p2 - c, 0, 0)
  some (c, {
    den,
    p0 := t0.1, l0 := t0.2.1, m0 := t0.2.2,
    p1 := t1.1, l1 := t1.2.1, m1 := t1.2.2,
    p2 := t2.1, l2 := t2.2.1, m2 := t2.2.2
  })

private theorem mkK2TripleZeroA1_comm12 (den p0 p1 p2 : Int) :
    mkK2TripleZeroA1 den p1 p0 p2 = mkK2TripleZeroA1 den p0 p1 p2 := by
  unfold mkK2TripleZeroA1; dsimp only
  rw [show min p1 (min p0 p2) = min p0 (min p1 p2) by omega, sort3Key_zero_comm12_a1]

private theorem mkK2TripleZeroA1_comm23 (den p0 p1 p2 : Int) :
    mkK2TripleZeroA1 den p0 p2 p1 = mkK2TripleZeroA1 den p0 p1 p2 := by
  unfold mkK2TripleZeroA1; dsimp only
  rw [show min p0 (min p2 p1) = min p0 (min p1 p2) by omega, sort3Key_zero_comm23_a1]

private theorem mkK2FaceKey_of_zero_corners_a1 (dm : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DonorMaps) (den tag : Int)
    (tagN : Nat) (c0 c1 c2 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FCorner) (p0 p1 p2 : Int)
    (hp0 : dm.pMap.getOpt c0.v = some p0) (hp1 : dm.pMap.getOpt c1.v = some p1)
    (hp2 : dm.pMap.getOpt c2.v = some p2)
    (hl0 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM dm c0 = some (0, 0))
    (hl1 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM dm c1 = some (0, 0))
    (hl2 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM dm c2 = some (0, 0)) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkK2FaceKey dm den ⟨tagN, c0, c1, c2⟩ = mkK2TripleZeroA1 den p0 p1 p2 := by
  let _ := tag
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkK2FaceKey mkK2TripleZeroA1
  simp [hp0, hp1, hp2, hl0, hl1, hl2]

private theorem mkK2FaceKey_canonFKey_zero_a1 (dm : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DonorMaps) (den : Int)
    (tagN : Nat) (c0 c1 c2 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FCorner) (p0 p1 p2 : Int)
    (hp0 : dm.pMap.getOpt c0.v = some p0) (hp1 : dm.pMap.getOpt c1.v = some p1)
    (hp2 : dm.pMap.getOpt c2.v = some p2)
    (hl0 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM dm c0 = some (0, 0))
    (hl1 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM dm c1 = some (0, 0))
    (hl2 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM dm c2 = some (0, 0)) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkK2FaceKey dm den (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey tagN c0 c1 c2) =
      mkK2TripleZeroA1 den p0 p1 p2 := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey
  by_cases h1 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFCorner c1 c0 = .lt
  · simp only [h1, beq_self_eq_true, ↓reduceIte]
    by_cases h2 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFCorner c2 c0 = .lt
    · simp only [h2, beq_self_eq_true, ↓reduceIte]
      by_cases h3 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFCorner c2 c1 = .lt
      · simp only [h3, beq_self_eq_true, ↓reduceIte]
        rw [mkK2FaceKey_of_zero_corners_a1 dm den 0 tagN c2 c1 c0 p2 p1 p0 hp2 hp1 hp0 hl2 hl1 hl0,
          mkK2TripleZeroA1_comm12, mkK2TripleZeroA1_comm23, mkK2TripleZeroA1_comm12]
      · simp only [beq_false_of_ne h3, Bool.false_eq_true, ↓reduceIte]
        rw [mkK2FaceKey_of_zero_corners_a1 dm den 0 tagN c1 c2 c0 p1 p2 p0 hp1 hp2 hp0 hl1 hl2 hl0,
          mkK2TripleZeroA1_comm23, mkK2TripleZeroA1_comm12]
    · simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFCorner c0 c1 = .lt
      · simp only [h3, beq_self_eq_true, ↓reduceIte]
        rw [mkK2FaceKey_of_zero_corners_a1 dm den 0 tagN c0 c1 c2 p0 p1 p2 hp0 hp1 hp2 hl0 hl1 hl2]
      · simp only [beq_false_of_ne h3, Bool.false_eq_true, ↓reduceIte]
        rw [mkK2FaceKey_of_zero_corners_a1 dm den 0 tagN c1 c0 c2 p1 p0 p2 hp1 hp0 hp2 hl1 hl0 hl2,
          mkK2TripleZeroA1_comm12]
  · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFCorner c2 c1 = .lt
    · simp only [h2, beq_self_eq_true, ↓reduceIte]
      by_cases h3 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFCorner c2 c0 = .lt
      · simp only [h3, beq_self_eq_true, ↓reduceIte]
        rw [mkK2FaceKey_of_zero_corners_a1 dm den 0 tagN c2 c0 c1 p2 p0 p1 hp2 hp0 hp1 hl2 hl0 hl1,
          mkK2TripleZeroA1_comm12, mkK2TripleZeroA1_comm23]
      · simp only [beq_false_of_ne h3, Bool.false_eq_true, ↓reduceIte]
        rw [mkK2FaceKey_of_zero_corners_a1 dm den 0 tagN c0 c2 c1 p0 p2 p1 hp0 hp2 hp1 hl0 hl2 hl1,
          mkK2TripleZeroA1_comm23]
    · simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFCorner c1 c0 = .lt
      · simp only [h3, beq_self_eq_true, ↓reduceIte]
        rw [mkK2FaceKey_of_zero_corners_a1 dm den 0 tagN c1 c0 c2 p1 p0 p2 hp1 hp0 hp2 hl1 hl0 hl2,
          mkK2TripleZeroA1_comm12]
      · simp only [beq_false_of_ne h3, Bool.false_eq_true, ↓reduceIte]
        rw [mkK2FaceKey_of_zero_corners_a1 dm den 0 tagN c0 c1 c2 p0 p1 p2 hp0 hp1 hp2 hl0 hl1 hl2]

/-- **Orientation-Invariance of `K2FaceKey` / `eta` Under `ddEdgesZeroPriceA1`**:
when `ddEdgesZeroPriceA1 env = true`, `mkDDDFace 1 t0 t1 t2` and `mkDDDFace 1 t0 t2 t1`
produce the Exact same `(shift, K2FaceKey)` (and therefore the exact same certified K2
bound / `eta` contribution) whenever the vertex prices and DD edge maps are populated. -/
theorem mkDDDFace_a1_swap_zero_dd_k2FaceKey_eq {env : SliceEnv} (den : Int)
    (hZero : ddEdgesZeroPriceA1 env = true)
    {t0 t1 t2 : VKey}
    (ht0 : t0 ∈ env.tauAll.toList) (ht1 : t1 ∈ env.tauAll.toList) (ht2 : t2 ∈ env.tauAll.toList)
    (hEq01 : cmpVKey t0 t1 = .eq → t0 = t1)
    (hEq12 : cmpVKey t1 t2 = .eq → t1 = t2)
    (hEq20 : cmpVKey t2 t0 = .eq → t2 = t0)
    {p0 p1 p2 : Int}
    (hp0 : env.dm.pMap.getOpt t0 = some p0)
    (hp1 : env.dm.pMap.getOpt t1 = some p1)
    (hp2 : env.dm.pMap.getOpt t2 = some p2)
    (hSome12 : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM env.dm
      ⟨t0, some (mkE2 tDD (.vtx (if cmpVKey t1 t2 == .gt then t2 else t1))
        (.vtx (if cmpVKey t1 t2 == .gt then t1 else t2))),
        if t1 == t2 then 0 else if cmpVKey t1 t2 == .lt then 1 else -1⟩).isSome)
    (hSome20 : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM env.dm
      ⟨t1, some (mkE2 tDD (.vtx (if cmpVKey t2 t0 == .gt then t0 else t2))
        (.vtx (if cmpVKey t2 t0 == .gt then t2 else t0))),
        if t2 == t0 then 0 else if cmpVKey t2 t0 == .lt then 1 else -1⟩).isSome)
    (hSome01 : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM env.dm
      ⟨t2, some (mkE2 tDD (.vtx (if cmpVKey t0 t1 == .gt then t1 else t0))
        (.vtx (if cmpVKey t0 t1 == .gt then t0 else t1))),
        if t0 == t1 then 0 else if cmpVKey t0 t1 == .lt then 1 else -1⟩).isSome) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkK2FaceKey env.dm den (mkDDDFace 1 t0 t1 t2) =
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkK2FaceKey env.dm den (mkDDDFace 1 t0 t2 t1) := by
  have hzeroCorner (x y : VKey) (hx : x ∈ env.tauAll.toList) (hy : y ∈ env.tauAll.toList)
      (hEqXY : cmpVKey x y = .eq → x = y) (v1 v2 : VKey)
      (hS : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM env.dm
        ⟨v1, some (mkE2 tDD (.vtx (if cmpVKey x y == .gt then y else x))
          (.vtx (if cmpVKey x y == .gt then x else y))),
          if x == y then 0 else if cmpVKey x y == .lt then 1 else -1⟩).isSome) :
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM env.dm
        ⟨v1, some (mkE2 tDD (.vtx (if cmpVKey x y == .gt then y else x))
          (.vtx (if cmpVKey x y == .gt then x else y))),
          if x == y then 0 else if cmpVKey x y == .lt then 1 else -1⟩ = some (0, 0) ∧
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM env.dm
        ⟨v2, some (mkE2 tDD (.vtx (if cmpVKey y x == .gt then x else y))
          (.vtx (if cmpVKey y x == .gt then y else x))),
          if y == x then 0 else if cmpVKey y x == .lt then 1 else -1⟩ = some (0, 0) := by
    obtain ⟨⟨lx, le⟩, hlm⟩ := Option.isSome_iff_exists.mp hS
    have ⟨hlx0, hle0⟩ := ddEdgesZeroPriceA1_cornerLM hZero hx hy hEqXY
      (fun h => by simp [h]) hlm
    rw [hlx0, hle0] at hlm
    refine ⟨hlm, ?_⟩
    by_cases hne : x = y
    · subst hne; simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM]
    · have hsym := ddEdge_lo_hi_symm hEqXY hne
      have hne' : y ≠ x := Ne.symm hne
      have hsgn : (if x == y then (0 : Int) else if cmpVKey x y == .lt then 1 else -1) ≠ 0 := by
        simp [hne]; split_ifs <;> decide
      have hsgn' : (if y == x then (0 : Int) else if cmpVKey y x == .lt then 1 else -1) ≠ 0 := by
        simp [hne']; split_ifs <;> decide
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM at hlm ⊢
      simp only [beq_eq_false_iff_ne.mpr hsgn, Bool.false_eq_true, ↓reduceIte,
        bind, Option.bind] at hlm
      simp only [beq_eq_false_iff_ne.mpr hsgn', Bool.false_eq_true, ↓reduceIte,
        bind, Option.bind, hsym.1, hsym.2]
      cases hlxE : env.dm.lxMap.getOpt (mkE2 tDD
          (.vtx (if cmpVKey x y == .gt then y else x))
          (.vtx (if cmpVKey x y == .gt then x else y))) with
      | none => rw [hlxE] at hlm; cases hlm
      | some lxV =>
        rw [hlxE] at hlm
        cases hleE : env.dm.leMap.getOpt (mkE2 tDD
            (.vtx (if cmpVKey x y == .gt then y else x))
            (.vtx (if cmpVKey x y == .gt then x else y))) with
        | none => rw [hleE] at hlm; cases hlm
        | some leV =>
          rw [hleE] at hlm
          simp only [Option.some.injEq, Prod.mk.injEq] at hlm
          have hzx : lxV = 0 := by
            rcases Int.mul_eq_zero.mp hlm.1 with h | h
            · exact (hsgn h).elim
            · exact h
          have hze : leV = 0 := by
            rcases Int.mul_eq_zero.mp hlm.2 with h | h
            · exact (hsgn h).elim
            · exact h
          simp [hzx, hze]
  have h12 := hzeroCorner t1 t2 ht1 ht2 hEq12 t0 t0 hSome12
  have h20 := hzeroCorner t2 t0 ht2 ht0 hEq20 t1 t1 hSome20
  have h01 := hzeroCorner t0 t1 ht0 ht1 hEq01 t2 t2 hSome01
  unfold mkDDDFace
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [mkK2FaceKey_canonFKey_zero_a1 env.dm den tDDD _ _ _ p0 p1 p2 hp0 hp1 hp2 h12.1 h20.1 h01.1,
    mkK2FaceKey_canonFKey_zero_a1 env.dm den tDDD _ _ _ p0 p2 p1 hp0 hp2 hp1 h12.2 h01.2 h20.2,
    mkK2TripleZeroA1_comm23]

private theorem ddEdgesZeroPriceA1_corner_some_zero {env : SliceEnv}
    (hZero : ddEdgesZeroPriceA1 env = true)
    {t1 t2 : VKey} (h1 : t1 ∈ env.tauAll.toList) (h2 : t2 ∈ env.tauAll.toList)
    (hne : t1 ≠ t2) (hEq : cmpVKey t1 t2 = .eq → t1 = t2)
    {v : VKey} {sgn : Int} (hsNe : sgn ≠ 0)
    (hSome : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM env.dm
      ⟨v, some (mkE2 tDD
        (.vtx (if cmpVKey t1 t2 == .gt then t2 else t1))
        (.vtx (if cmpVKey t1 t2 == .gt then t1 else t2))), sgn⟩).isSome) :
    let lo := if cmpVKey t1 t2 == .gt then t2 else t1
    let hi := if cmpVKey t1 t2 == .gt then t1 else t2
    let ek := mkE2 tDD (.vtx lo) (.vtx hi)
    env.dm.lxMap.getOpt ek = some 0 ∧ env.dm.leMap.getOpt ek = some 0 := by
  dsimp only
  have hz := ddEdgesZeroPriceA1_maps_zero hZero h1 h2 hne hEq
  dsimp only at hz
  obtain ⟨⟨lx, le⟩, hlm⟩ := Option.isSome_iff_exists.mp hSome
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM at hlm
  simp only [beq_eq_false_iff_ne.mpr hsNe, Bool.false_eq_true, ↓reduceIte,
    bind, Option.bind] at hlm
  cases hlx : env.dm.lxMap.getOpt (mkE2 tDD
      (.vtx (if cmpVKey t1 t2 == .gt then t2 else t1))
      (.vtx (if cmpVKey t1 t2 == .gt then t1 else t2))) with
  | none => rw [hlx] at hlm; cases hlm
  | some lx0 =>
    rw [hlx] at hlm hz
    cases hle : env.dm.leMap.getOpt (mkE2 tDD
        (.vtx (if cmpVKey t1 t2 == .gt then t2 else t1))
        (.vtx (if cmpVKey t1 t2 == .gt then t1 else t2))) with
    | none => rw [hle] at hlm; cases hlm
    | some le0 =>
      rw [hle] at hz
      simp only [Option.getD_some] at hz
      rw [hz.1, hz.2]
      exact ⟨rfl, rfl⟩

private theorem toUnshiftedFaceSpec_corners_isSome {dm : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DonorMaps}
    {den : Int} {fk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FKey}
    {sp : DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle.FaceSpec}
    (h : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.toUnshiftedFaceSpec dm den fk = some sp) :
    (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM dm fk.c0).isSome ∧
    (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM dm fk.c1).isSome ∧
    (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM dm fk.c2).isSome := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.toUnshiftedFaceSpec at h
  dsimp only [bind, Option.bind] at h
  cases hp0 : dm.pMap.getOpt fk.c0.v with
  | none => rw [hp0] at h; cases h
  | some _ =>
    rw [hp0] at h
    cases hp1 : dm.pMap.getOpt fk.c1.v with
    | none => rw [hp1] at h; cases h
    | some _ =>
      rw [hp1] at h
      cases hp2 : dm.pMap.getOpt fk.c2.v with
      | none => rw [hp2] at h; cases h
      | some _ =>
        rw [hp2] at h
        cases h0 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM dm fk.c0 with
        | none => rw [h0] at h; cases h
        | some _ =>
          rw [h0] at h
          cases h1 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM dm fk.c1 with
          | none => rw [h1] at h; cases h
          | some _ =>
            rw [h1] at h
            cases h2 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM dm fk.c2 with
            | none => rw [h2] at h; cases h
            | some _ => simp

private theorem canonFKey_cases_a1 (tag : Nat) (c0 c1 c2 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FCorner) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey tag c0 c1 c2 = ⟨tag, c0, c1, c2⟩ ∨
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey tag c0 c1 c2 = ⟨tag, c0, c2, c1⟩ ∨
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey tag c0 c1 c2 = ⟨tag, c1, c0, c2⟩ ∨
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey tag c0 c1 c2 = ⟨tag, c1, c2, c0⟩ ∨
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey tag c0 c1 c2 = ⟨tag, c2, c0, c1⟩ ∨
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey tag c0 c1 c2 = ⟨tag, c2, c1, c0⟩ := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey
  by_cases h1 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFCorner c1 c0 = .lt
  · simp only [h1, beq_self_eq_true, ↓reduceIte]
    by_cases h2 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFCorner c2 c0 = .lt
    · simp only [h2, beq_self_eq_true, ↓reduceIte]
      by_cases h3 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFCorner c2 c1 = .lt <;> simp [h3]
    · simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFCorner c0 c1 = .lt <;> simp [h3]
  · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFCorner c2 c1 = .lt
    · simp only [h2, beq_self_eq_true, ↓reduceIte]
      by_cases h3 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFCorner c2 c0 = .lt <;> simp [h3]
    · simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFCorner c1 c0 = .lt <;> simp [h3]

private theorem face_keys_match_of_canonFKey_any_dm {D : RadialStrictVoronoiCover 30 radius}
    (dm : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DonorMaps)
    (vkOf : Fin D.m → VKey) (ekOf : Fin D.m × Fin D.m → Option (EKey × Int))
    (f : D.Face) (u0 u1 u2 : Fin D.m)
    (h01 : u0 ≠ u1) (h12 : u1 ≠ u2) (h02 : u0 ≠ u2)
    (hu0 : u0 ∈ f.val) (hu1 : u1 ∈ f.val) (hu2 : u2 ∈ f.val)
    (hDir : directedEdges (positiveTriangle f) = {(u0, u1), (u1, u2), (u2, u0)} ∨
            directedEdges (positiveTriangle f) = {(u0, u2), (u2, u1), (u1, u0)})
    (tag : Nat) (c0 c1 c2 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FCorner)
    (hv0 : vkOf u0 = c0.v) (hv1 : vkOf u1 = c1.v) (hv2 : vkOf u2 = c2.v)
    (he0 : cornerEdgeMatchesDM dm ekOf
      (if (u1, u2) ∈ directedEdges (positiveTriangle f) then (u1, u2) else (u2, u1)) c0)
    (he1 : cornerEdgeMatchesDM dm ekOf
      (if (u2, u0) ∈ directedEdges (positiveTriangle f) then (u2, u0) else (u0, u2)) c1)
    (he2 : cornerEdgeMatchesDM dm ekOf
      (if (u0, u1) ∈ directedEdges (positiveTriangle f) then (u0, u1) else (u1, u0)) c2) :
    let fk := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey tag c0 c1 c2
    ∃ (v0 v1 v2 : Fin D.m),
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      vkOf v0 = fk.c0.v ∧ vkOf v1 = fk.c1.v ∧ vkOf v2 = fk.c2.v ∧
      cornerEdgeMatchesDM dm ekOf
        (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk.c0 ∧
      cornerEdgeMatchesDM dm ekOf
        (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk.c1 ∧
      cornerEdgeMatchesDM dm ekOf
        (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk.c2 := by
  have hSwap (a b : Fin D.m)
      (hOne : ((a, b) ∈ directedEdges (positiveTriangle f) ∧ (b, a) ∉ directedEdges (positiveTriangle f)) ∨
              ((b, a) ∈ directedEdges (positiveTriangle f) ∧ (a, b) ∉ directedEdges (positiveTriangle f))) :
      (if (b, a) ∈ directedEdges (positiveTriangle f) then (b, a) else (a, b)) =
      (if (a, b) ∈ directedEdges (positiveTriangle f) then (a, b) else (b, a)) := by
    rcases hOne with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hNotBoth (a b c : Fin D.m)
      (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
      (hr : (b, a) ∈ ({(a, b), (b, c), (c, a)} : Finset (Fin D.m × Fin D.m))) : False := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hr
    rcases hr with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hab h1.symm
    · exact hac h2
    · exact hbc h1
  have h01o : ((u0, u1) ∈ directedEdges (positiveTriangle f) ∧ (u1, u0) ∉ directedEdges (positiveTriangle f)) ∨
      ((u1, u0) ∈ directedEdges (positiveTriangle f) ∧ (u0, u1) ∉ directedEdges (positiveTriangle f)) := by
    rcases hDir with h | h <;> rw [h]
    · left; exact ⟨by simp, fun hr => hNotBoth u0 u1 u2 h01 h12 h02 hr⟩
    · right; exact ⟨by simp, fun hr => hNotBoth u1 u0 u2 h01.symm h02 h12
        (by simpa [or_comm, or_left_comm] using hr)⟩
  have h12o : ((u1, u2) ∈ directedEdges (positiveTriangle f) ∧ (u2, u1) ∉ directedEdges (positiveTriangle f)) ∨
      ((u2, u1) ∈ directedEdges (positiveTriangle f) ∧ (u1, u2) ∉ directedEdges (positiveTriangle f)) := by
    rcases hDir with h | h <;> rw [h]
    · left; exact ⟨by simp, fun hr => hNotBoth u1 u2 u0 h12 h02.symm h01.symm
        (by simpa [or_comm, or_left_comm] using hr)⟩
    · right; exact ⟨by simp, fun hr => hNotBoth u2 u1 u0 h12.symm h01.symm h02.symm
        (by simpa [or_comm, or_left_comm] using hr)⟩
  have h20o : ((u2, u0) ∈ directedEdges (positiveTriangle f) ∧ (u0, u2) ∉ directedEdges (positiveTriangle f)) ∨
      ((u0, u2) ∈ directedEdges (positiveTriangle f) ∧ (u2, u0) ∉ directedEdges (positiveTriangle f)) := by
    rcases hDir with h | h <;> rw [h]
    · left; exact ⟨by simp, fun hr => hNotBoth u2 u0 u1 h02.symm h01 h12.symm
        (by simpa [or_comm, or_left_comm] using hr)⟩
    · right; exact ⟨by simp, fun hr => hNotBoth u0 u2 u1 h02 h12.symm h01
        (by simpa [or_comm, or_left_comm] using hr)⟩
  dsimp only
  rcases canonFKey_cases_a1 tag c0 c1 c2 with h | h | h | h | h | h <;> rw [h]
  · exact ⟨u0, u1, u2, h01, h12, h02, hu0, hu1, hu2, hv0, hv1, hv2, he0, he1, he2⟩
  · exact ⟨u0, u2, u1, h02, h12.symm, h01, hu0, hu2, hu1, hv0, hv2, hv1,
      by rwa [hSwap u1 u2 h12o], by rwa [hSwap u0 u1 h01o], by rwa [hSwap u2 u0 h20o]⟩
  · exact ⟨u1, u0, u2, h01.symm, h02, h12, hu1, hu0, hu2, hv1, hv0, hv2,
      by rwa [hSwap u2 u0 h20o], by rwa [hSwap u1 u2 h12o], by rwa [hSwap u0 u1 h01o]⟩
  · exact ⟨u1, u2, u0, h12, h02.symm, h01.symm, hu1, hu2, hu0, hv1, hv2, hv0, he1, he2, he0⟩
  · exact ⟨u2, u0, u1, h02.symm, h01, h12.symm, hu2, hu0, hu1, hv2, hv0, hv1, he2, he0, he1⟩
  · exact ⟨u2, u1, u0, h12.symm, h01.symm, h02.symm, hu2, hu1, hu0, hv2, hv1, hv0,
      by rwa [hSwap u0 u1 h01o], by rwa [hSwap u2 u0 h20o], by rwa [hSwap u1 u2 h12o]⟩

theorem a1_ddd_face_keys_match
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hSlOk : checkK4OnlineSliceEnv env = true)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (P0 : K4DualPriceData D (materializeK4SliceCert env pi1 entries))
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (ha1 : env.c.a = 1)
    (hDeepTau : ∀ v ∈ DeepSites D, onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList)
    (hPTau : P0.tauOf = onlineDeepTauOf D env)
    (hIcDddOpt : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∀ f ∈ DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D,
        ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val))
    (hDdZero : 0 < (materializeK4SliceCert env pi1 entries).fHi →
      2 < (materializeK4SliceCert env pi1 entries).d → ddEdgesZeroPriceA1 env = true)
    {f : D.Face} (hf : f ∈ DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D) :
    let fk := env.faceKeys.getD (schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries) f) default
    let vk := witnessVkA1Full D E CD
    let ek := witnessEkA1 env CD
    ∃ (v0 v1 v2 : Fin D.m),
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      vk v0 = fk.c0.v ∧ vk v1 = fk.c1.v ∧ vk v2 = fk.c2.v ∧
      cornerEdgeMatchesDM env.dm ek (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk.c0 ∧
      cornerEdgeMatchesDM env.dm ek (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk.c1 ∧
      cornerEdgeMatchesDM env.dm ek (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk.c2 := by
  have hwf := (initSliceEnv_wf hcache hinit).1
  have hSlotOpt : ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val) := by
    by_cases hIc : env.c.useIc = true
    · exact hIcDddOpt hIc f hf
    · exact dddFace_slotOpt_of_condB hcache hinit hSlOk D hMatch hDeepTau
        (Bool.eq_false_iff.mpr hIc) hf
  obtain ⟨idx, val, hOpt⟩ := hSlotOpt
  obtain ⟨_, _, _, sp, hToSp, _⟩ := faceSlotOpt_spec hcache hinit hOpt
  have hSorted := DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.dddFace_sorted_tau_triple P0 hf
  obtain ⟨v0, v1, v2, h01, h12, h20, _, _, _, hfv, hle01, hle12⟩ := hSorted
  rw [hPTau] at hle01 hle12
  have hCard3 : v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 := ⟨h01, h12, h20.symm⟩
  have hSubD : f.val ⊆ DeepSites D := by
    have h3 : f.val.card = 3 := D.face_card f
    have hc : (f.val ∩ DeepSites D).card = 3 := (Finset.mem_filter.mp hf).2
    have hEq := Finset.eq_of_subset_of_card_le (s := f.val ∩ DeepSites D) (t := f.val)
      Finset.inter_subset_left (by rw [h3, hc])
    rw [← hEq]; exact Finset.inter_subset_right
  have hm0 : v0 ∈ f.val := by rw [hfv]; simp
  have hm1 : v1 ∈ f.val := by rw [hfv]; simp
  have hm2 : v2 ∈ f.val := by rw [hfv]; simp
  have hD0 : v0 ∈ DeepSites D := hSubD hm0
  have hD1 : v1 ∈ DeepSites D := hSubD hm1
  have hD2 : v2 ∈ DeepSites D := hSubD hm2
  have hKeyEq := onlineDddFKeyOf_eq_sorted hfv hle01 hle12
  have hIdxEq : schemaFaceIdxOf CD P0 (onlineAutomatonSchema env entries) f =
      env.faceSlotOf (onlineDddFKeyOf D env f) := by
    rw [DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction.schemaFaceIdxOf_ddd_eq_onlineDddSlotOf CD P0 hPTau hf]; rfl
  have hTauGet (v : Fin D.m) (hv : v ∈ DeepSites D) :
      env.tauAll.getD (onlineDeepTauOf D env v) default = onlineDeepVKeyOf D env.p env.c.d v :=
    (onlineDeepTauOf_spec hwf D (pi1 := pi1) (entries := entries) v (hDeepTau v hv)).2.2.2.2
  rw [hKeyEq] at hToSp
  unfold mkDDDFace at hToSp
  rw [ite_eq_left (by simp [ha1]), hTauGet v0 hD0, hTauGet v1 hD1, hTauGet v2 hD2] at hToSp
  have hAllSome := toUnshiftedFaceSpec_corners_isSome hToSp
  dsimp only; rw [hIdxEq, faceKey_eq_of_faceSlotOpt hcache hinit ⟨idx, val, hOpt⟩, hKeyEq]
  unfold mkDDDFace; rw [ite_eq_left (by simp [ha1]), hTauGet v0 hD0, hTauGet v1 hD1, hTauGet v2 hD2]
  set t0 := onlineDeepVKeyOf D env.p env.c.d v0
  set t1 := onlineDeepVKeyOf D env.p env.c.d v1
  set t2 := onlineDeepVKeyOf D env.p env.c.d v2
  have hRawSome :
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM env.dm ⟨t0, some (mkE2 tDD
          (.vtx (if cmpVKey t1 t2 == .gt then t2 else t1))
          (.vtx (if cmpVKey t1 t2 == .gt then t1 else t2))),
          if t1 == t2 then 0 else if cmpVKey t1 t2 == .lt then 1 else -1⟩).isSome ∧
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM env.dm ⟨t1, some (mkE2 tDD
          (.vtx (if cmpVKey t2 t0 == .gt then t0 else t2))
          (.vtx (if cmpVKey t2 t0 == .gt then t2 else t0))),
          if t2 == t0 then 0 else if cmpVKey t2 t0 == .lt then 1 else -1⟩).isSome ∧
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM env.dm ⟨t2, some (mkE2 tDD
          (.vtx (if cmpVKey t0 t1 == .gt then t1 else t0))
          (.vtx (if cmpVKey t0 t1 == .gt then t0 else t1))),
          if t0 == t1 then 0 else if cmpVKey t0 t1 == .lt then 1 else -1⟩).isSome := by
    dsimp only at hAllSome
    rcases canonFKey_cases_a1 tDDD _ _ _ with h | h | h | h | h | h
    · rw [h] at hAllSome; exact ⟨hAllSome.1, hAllSome.2.1, hAllSome.2.2⟩
    · rw [h] at hAllSome; exact ⟨hAllSome.1, hAllSome.2.2, hAllSome.2.1⟩
    · rw [h] at hAllSome; exact ⟨hAllSome.2.1, hAllSome.1, hAllSome.2.2⟩
    · rw [h] at hAllSome; exact ⟨hAllSome.2.2, hAllSome.1, hAllSome.2.1⟩
    · rw [h] at hAllSome; exact ⟨hAllSome.2.1, hAllSome.2.2, hAllSome.1⟩
    · rw [h] at hAllSome; exact ⟨hAllSome.2.2, hAllSome.2.1, hAllSome.1⟩
  have hCorner (x y : Fin D.m) (hx : x ∈ DeepSites D) (hy : y ∈ DeepSites D) (hxy : x ≠ y)
      (vc : VKey)
      (hSome : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM env.dm
        ⟨vc, some (mkE2 tDD
          (.vtx (if cmpVKey (onlineDeepVKeyOf D env.p env.c.d x) (onlineDeepVKeyOf D env.p env.c.d y) == .gt
            then onlineDeepVKeyOf D env.p env.c.d y else onlineDeepVKeyOf D env.p env.c.d x))
          (.vtx (if cmpVKey (onlineDeepVKeyOf D env.p env.c.d x) (onlineDeepVKeyOf D env.p env.c.d y) == .gt
            then onlineDeepVKeyOf D env.p env.c.d x else onlineDeepVKeyOf D env.p env.c.d y))),
          if onlineDeepVKeyOf D env.p env.c.d x == onlineDeepVKeyOf D env.p env.c.d y then 0
          else if cmpVKey (onlineDeepVKeyOf D env.p env.c.d x) (onlineDeepVKeyOf D env.p env.c.d y) == .lt then 1
          else -1⟩).isSome) :
      cornerEdgeMatchesDM env.dm (witnessEkA1 env CD)
        (if (x, y) ∈ directedEdges (positiveTriangle f) then (x, y) else (y, x))
        ⟨vc, some (mkE2 tDD
          (.vtx (if cmpVKey (onlineDeepVKeyOf D env.p env.c.d x) (onlineDeepVKeyOf D env.p env.c.d y) == .gt
            then onlineDeepVKeyOf D env.p env.c.d y else onlineDeepVKeyOf D env.p env.c.d x))
          (.vtx (if cmpVKey (onlineDeepVKeyOf D env.p env.c.d x) (onlineDeepVKeyOf D env.p env.c.d y) == .gt
            then onlineDeepVKeyOf D env.p env.c.d x else onlineDeepVKeyOf D env.p env.c.d y))),
          if onlineDeepVKeyOf D env.p env.c.d x == onlineDeepVKeyOf D env.p env.c.d y then 0
          else if cmpVKey (onlineDeepVKeyOf D env.p env.c.d x) (onlineDeepVKeyOf D env.p env.c.d y) == .lt then 1
          else -1⟩ := by
    have hkx := onlineDeepVKeyOf_arity_eq_one D env.p env.c.d x
    have hky := onlineDeepVKeyOf_arity_eq_one D env.p env.c.d y
    have hEqXY : cmpVKey (onlineDeepVKeyOf D env.p env.c.d x) (onlineDeepVKeyOf D env.p env.c.d y) = .eq →
        onlineDeepVKeyOf D env.p env.c.d x = onlineDeepVKeyOf D env.p env.c.d y :=
      (cmpVKey_eq_iff_arity1 hkx.1 hky.1 hkx.2 hky.2).mp
    set tx := onlineDeepVKeyOf D env.p env.c.d x
    set ty := onlineDeepVKeyOf D env.p env.c.d y
    set lo := if cmpVKey tx ty == .gt then ty else tx
    set hi := if cmpVKey tx ty == .gt then tx else ty
    set ekD := mkE2 tDD (.vtx lo) (.vtx hi)
    unfold cornerEdgeMatchesDM
    by_cases heqk : tx = ty
    · have hself : cmpVKey ty ty = .eq := (cmpVKey_eq_iff_arity1 hky.1 hky.1 hky.2 hky.2).mpr rfl
      simp only [heqk, beq_self_eq_true, ↓reduceIte]
      by_cases hDirXY : (x, y) ∈ directedEdges (positiveTriangle f)
      · simp only [hDirXY, ↓reduceIte]
        exact Or.inr ⟨ekD, by
          have h := ek_a1_dd env CD hx hy hxy
          change witnessEkA1 env CD (x, y) = some (ddEdgeKeyA1 ty tx) at h
          rw [h]; simp [ddEdgeKeyA1, heqk, ekD, lo, hi, hself]⟩
      · simp only [hDirXY, ↓reduceIte]
        exact Or.inr ⟨ekD, by
          have h := ek_a1_dd env CD hy hx hxy.symm
          change witnessEkA1 env CD (y, x) = some (ddEdgeKeyA1 tx ty) at h
          rw [h]; simp [ddEdgeKeyA1, heqk, ekD, lo, hi, hself]⟩
    · have hneB : (tx == ty) = false := beq_false_of_ne heqk
      have hsNe : (if cmpVKey tx ty == .lt then (1 : Int) else -1) ≠ 0 := by split_ifs <;> decide
      have hsNeB : ((if cmpVKey tx ty == .lt then (1 : Int) else -1) == 0) = false :=
        beq_eq_false_iff_ne.mpr hsNe
      simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hSome ⊢
      have hfHiPos : 0 < (materializeK4SliceCert env pi1 entries).fHi :=
        lt_of_lt_of_le (Finset.card_pos.mpr ⟨f, hf⟩) hMatch.f_le
      have hdGt2 : 2 < (materializeK4SliceCert env pi1 entries).d := by
        by_contra hle; push Not at hle
        have hddLe2 : DiskCovering.N30.Lower.Geometry.GraphTopology.deepCount D ≤ 2 := by rw [hMatch.d_eq]; exact hle
        have hf0 := DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount_eq_zero_of_deepCount_le_two D hddLe2
        rw [← DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.dddFaces_card_eq_dddFaceCount] at hf0
        have hpos := Finset.card_pos.mpr ⟨f, hf⟩
        omega
      obtain ⟨hlx0, hle0⟩ := ddEdgesZeroPriceA1_corner_some_zero (hDdZero hfHiPos hdGt2)
        (hDeepTau x hx) (hDeepTau y hy) heqk hEqXY hsNe hSome
      simp only [hsNeB, Bool.false_eq_true, ↓reduceIte]
      have hDirEq : ddEdgeKeyA1 tx ty = (ekD, if cmpVKey tx ty == .lt then 1 else -1) := by
        simp [ddEdgeKeyA1, heqk, ekD, lo, hi]
      have hFlipEq : ddEdgeKeyA1 ty tx = (ekD, -(if cmpVKey tx ty == .lt then 1 else -1)) := by
        simpa [hDirEq, Prod.map] using ddEdgeKeyA1_swap hEqXY
      by_cases hDirXY : (x, y) ∈ directedEdges (positiveTriangle f)
      · simp only [hDirXY, ↓reduceIte]
        exact Or.inr ⟨by rw [ek_a1_dd env CD hx hy hxy, hFlipEq], hlx0, hle0⟩
      · simp only [hDirXY, ↓reduceIte]
        exact Or.inl (by rw [ek_a1_dd env CD hy hx hxy.symm, hDirEq])
  have hVk0 : witnessVkA1Full D E CD v0 = t0 := by unfold witnessVkA1Full; exact witnessVkA1_deep D E CD _ hD0
  have hVk1 : witnessVkA1Full D E CD v1 = t1 := by unfold witnessVkA1Full; exact witnessVkA1_deep D E CD _ hD1
  have hVk2 : witnessVkA1Full D E CD v2 = t2 := by unfold witnessVkA1Full; exact witnessVkA1_deep D E CD _ hD2
  have hC0 := hCorner v1 v2 hD1 hD2 hCard3.2.1 t0 hRawSome.1
  have hC1 := hCorner v2 v0 hD2 hD0 hCard3.2.2.symm t1 hRawSome.2.1
  have hC2 := hCorner v0 v1 hD0 hD1 hCard3.1 t2 hRawSome.2.2
  have hDirCases :
      directedEdges (positiveTriangle f) = {(v0, v1), (v1, v2), (v2, v0)} ∨
      directedEdges (positiveTriangle f) = {(v0, v2), (v2, v1), (v1, v0)} := by
    rcases DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.directed_edge_mem_or_rev_of_face f hCard3.1 hm0 hm1 with h | h
    · left; exact DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.directedEdges_of_val_and_edge hCard3.2.2.symm hCard3.2.1.symm hfv h
    · right
      have hfv' : f.val = {v1, v0, v2} := by rw [hfv]; ext w; simp [or_left_comm]
      have := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.directedEdges_of_val_and_edge hCard3.2.1.symm hCard3.2.2.symm hfv' h
      ext e; rw [this]; simp [or_comm, or_left_comm]
  exact face_keys_match_of_canonFKey_any_dm env.dm (witnessVkA1Full D E CD) (witnessEkA1 env CD)
    f v0 v1 v2 hCard3.1 hCard3.2.1 hCard3.2.2 hm0 hm1 hm2 hDirCases tDDD _ _ _
    hVk0 hVk1 hVk2 hC0 hC1 hC2

theorem a1_bnd_keys_match
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hSlOk : checkK4OnlineSliceEnv env = true)
    (hAllowS1 : env.c.allowS1 = true)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hpi1 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamRelaxA1 env.nL env.c.halfNeg env.pi0
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1Items env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf env)
      (Array.replicate env.nL env.c.negInf) = some pi1)
    (D : RadialStrictVoronoiCover 30 radius)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (P0 : K4DualPriceData D (materializeK4SliceCert env pi1 entries))
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (ha1 : env.c.a = 1) (hC2 : CD.c2Count = 0)
    (hoo0 : env.p.ooCutSep = 0)
    (hDom : DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge.K4OnlineCorridorDomain D (materializeK4SliceCert env pi1 entries) E P0
      (onlineAutomatonSchema env entries) env entries CD)
    (hGeom : K4CorridorGeomDataA1 D (materializeK4SliceCert env pi1 entries) E CD)
    (hAlignBnd :
      (∀ j : Fin CD.R,
        let ck := (CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i)
        let pL := cutPairAt E (CD.coreStartPos j)
        let pR := cutPairAt E (CD.stepStartPos j)
        (CD.coreFanBnds j).map (schemaBndIdxOf CD P0 (onlineAutomatonSchema env entries)) =
          ((onlineAutomatonSchema env entries).a1Slots (CD.core_sig j) (CD.gbPrev j) (CD.gbNext j) ck pL pR).2.1) ∧
      (∀ j : Fin CD.R,
        let s1 := CD.core_sig j; let s2 := CD.core_sig (finRotate CD.R j)
        let tau := P0.tauOf (CD.deepRight j)
        let pL := cutPairAt E (CD.stepStartPos j)
        let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
        match CD.step j with
        | .directSSO _ => True
        | .singlePocket _ tipSig _ _ _ _ fanB _ =>
            fanB.map (schemaBndIdxOf CD P0 (onlineAutomatonSchema env entries)) =
              ((onlineAutomatonSchema env entries).a3EarSlots s1 s2 tau tipSig
                (fanB.map fun i => blockCutKind (E.blocks i)) pL pR).2.1
        | .doublePocket .. => True))
    (i : Fin (materializeK4SliceCert env pi1 entries).B0) :
    let bsp := env.bndKeys.getD (schemaBndIdxOf CD P0 (onlineAutomatonSchema env entries) i) default
    let u := D.boundary.owner (E.blocks i).startIdx
    let v := D.boundary.owner (ownerStep D (E.blocks i).stepLen (E.blocks i).startIdx)
    witnessVkA1Full D E CD u = bsp.bs.ou ∧
    witnessVkA1Full D E CD v = bsp.bs.ov ∧
    witnessEkA1 env CD (u, v) = some (bsp.bs.ek, 1) := by
  have ha1T : (env.c.a == 1) = true := by simp [ha1]
  have hSlUnf := hSlOk
  unfold checkK4OnlineSliceEnv at hSlUnf
  set coreOk := if env.c.useIc then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineIntCore env
    else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondB env && DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondC env
  by_cases hcf : (!coreOk) = true
  · simp only [hcf, ↓reduceIte] at hSlUnf; cases hSlUnf
  simp only [hcf, Bool.false_eq_true, ↓reduceIte, hpi1, Bool.and_eq_true] at hSlUnf
  obtain ⟨⟨k, t⟩, ⟨ht, hiEq⟩, _⟩ := exists_unique_fan_of_pos CD i
  have hStepV : ownerStep D (E.blocks i).stepLen (E.blocks i).startIdx =
      (E.blocks (finRotate _ i)).startIdx := E.chained i
  have hEkOO := (ek_a1_oo env CD hGeom.hR4 hGeom.hB0_ge3 k t ht).1
  have hVkU := witnessVkA1Full_bnd_at E CD k t ht
  have hVkV := witnessVkA1Full_bnd_next E CD hMatch ha1 hC2 k t ht
  have hBSpec_ou_ov_ek (fs : Array FKey) (bs : Array BBase) (pat : CutPat)
      (hResB : ∃ bIdxs bTot, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveBndList env
        (applyFanCutPat 0 0 fs bs pat).2 = some (bIdxs, bTot))
      (hMap : schemaBndIdxOf CD P0 (onlineAutomatonSchema env entries) i =
        ((applyFanCutPat 0 0 fs bs pat).2.map env.bndSlotOf).getD t 0)
      (htB : t < bs.size) :
      let bsp := env.bndKeys.getD (schemaBndIdxOf CD P0 (onlineAutomatonSchema env entries) i) default
      bsp.bs.ou = (bs[t]'htB).ou ∧ bsp.bs.ov = (bs[t]'htB).ov ∧ bsp.bs.ek = (bs[t]'htB).ek := by
    obtain ⟨bIdxs, bTot, hb⟩ := hResB
    have hKey := resolveBndList_key_eq hcache hinit hb
    have hlen : (applyFanCutPat 0 0 fs bs pat).2.length = bs.size := by simp [applyFanCutPat]
    have htL : t < (applyFanCutPat 0 0 fs bs pat).2.length := by omega
    have hAt : (applyFanCutPat 0 0 fs bs pat).2[t]'htL =
        ⟨bs[t]'htB, (pat.specs.getD t (0, 0, 0)).1, (pat.specs.getD t (0, 0, 0)).2.1,
         (pat.specs.getD t (0, 0, 0)).2.2⟩ := by
      dsimp only [applyFanCutPat, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk]
      simp only [List.getElem_map, List.getElem_range,
        Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem htB, Option.getD_some]
      cases bs[t]'htB; rfl
    have hBspEq : env.bndKeys.getD (schemaBndIdxOf CD P0 (onlineAutomatonSchema env entries) i) default =
        (applyFanCutPat 0 0 fs bs pat).2[t]'htL := by
      rw [hMap, List.getD_eq_getElem _ _ (by simp [htL]), List.getElem_map]
      exact hKey t htL
    rw [hBspEq, hAt]; exact ⟨rfl, rfl, rfl⟩
  let j : Fin CD.R := ⟨k.val / 2, by omega⟩
  by_cases hev : k.val % 2 = 0
  · have htC : t < (CD.coreFanBnds j).length := by unfold corridorFanBndsAt at ht; simpa [hev, j] using ht
    have hiC : (CD.coreFanBnds j)[t]'htC = i := by unfold corridorFanBndsAt at hiEq; simpa [hev, j] using hiEq
    set s := DPState.ofShellSig (CD.core_sig j)
    obtain ⟨ew, hE⟩ := streamRelaxA1_some_of_mem hpi1 (hDom.a1_in_items j)
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf at hE; dsimp only [bind, Option.bind] at hE
    obtain ⟨_, _, hE1⟩ := option_bind_inv_a1 hE
    obtain ⟨_, _, hE2⟩ := option_bind_inv_a1 hE1
    obtain ⟨⟨bIdxs, bTot⟩, hrb, _⟩ := option_bind_inv_a1 hE2
    have hMap : schemaBndIdxOf CD P0 (onlineAutomatonSchema env entries) i =
        ((applyFanCutPat 0 0 (a1FanOf env s (CD.gbPrev j) (CD.gbNext j)).1
          (a1FanOf env s (CD.gbPrev j) (CD.gbNext j)).2.1
          (cutPatFromKinds s.isLp s.gL ((CD.coreFanBnds j).map fun b => blockCutKind (E.blocks b))
            (cutPairAt E (CD.coreStartPos j)) (cutPairAt E (CD.stepStartPos j)))).2.map
          env.bndSlotOf).getD t 0 := by
      have h := congrArg (fun l => l.getD t 0) (hAlignBnd.1 j)
      rw [List.getD_eq_getElem _ _ (by simp [htC]), List.getElem_map, hiC] at h
      simpa [onlineAutomatonSchema, hoo0, s] using h
    have hRB' : ∃ bI bT, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveBndList env
        (applyFanCutPat 0 0 (a1FanOf env s (CD.gbPrev j) (CD.gbNext j)).1
          (a1FanOf env s (CD.gbPrev j) (CD.gbNext j)).2.1
          (cutPatFromKinds s.isLp s.gL ((CD.coreFanBnds j).map fun b => blockCutKind (E.blocks b))
            (cutPairAt E (CD.coreStartPos j)) (cutPairAt E (CD.stepStartPos j)))).2 = some (bI, bT) :=
      ⟨bIdxs, bTot, by simpa [hoo0, s] using hrb⟩
    have hBsAt : ∃ (htB : t < (a1FanOf env s (CD.gbPrev j) (CD.gbNext j)).2.1.size),
        ((a1FanOf env s (CD.gbPrev j) (CD.gbNext j)).2.1[t]'htB).ou = fanBndVKeyA1 CD k t ∧
        ((a1FanOf env s (CD.gbPrev j) (CD.gbNext j)).2.1[t]'htB).ov =
          fanBndVKeyA1_sig s (CD.gbPrev j) (CD.gbNext j) (t + 1) ∧
        ((a1FanOf env s (CD.gbPrev j) (CD.gbNext j)).2.1[t]'htB).ek = fanBndEKeyA1 CD k t := by
      cases hIsLp : s.isLp
      · have hSp := sooFanLp_elem_nonLp s (CD.gbPrev j) (CD.gbNext j) hIsLp
        have htLt : t < s.g := by
          have hL := CD.coreFanBnds_len j
          rw [hL] at htC
          change t < (CD.core_sig j).g
          simpa [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, show (CD.core_sig j).isLp = false from hIsLp] using htC
        have ha1F : (a1FanOf env s (CD.gbPrev j) (CD.gbNext j)).2.1 = (sooFanLp s (CD.gbPrev j) (CD.gbNext j)).2.1 := by
          unfold a1FanOf; simp [ha1T, hSp.1]
        have htB : t < (a1FanOf env s (CD.gbPrev j) (CD.gbNext j)).2.1.size := by rw [ha1F, hSp.2.2.2.1]; exact htLt
        refine ⟨htB, ?_, ?_, ?_⟩
        · simp only [ha1F, (hSp.2.2.2.2.2 t htLt).2]; unfold fanBndVKeyA1; simp [hev, j, s]
        · simp only [ha1F, (hSp.2.2.2.2.2 t htLt).2]
        · simp only [ha1F, (hSp.2.2.2.2.2 t htLt).2]; unfold fanBndEKeyA1 fanBndEKeyA1_sig; simp [hev, j, s, hIsLp]
      · obtain ⟨fsL, fsR, bsL, bsR, hEqLp, _, _, hBSzL, hBSzR, _, _, _, hEL, hER⟩ :=
          sooFanLp_elem_lp s (CD.gbPrev j) (CD.gbNext j) hIsLp
        set oA := fanBndVKeyA1_sig s (CD.gbPrev j) (CD.gbNext j) s.gL
        set oD := fanBndVKeyA1_sig s (CD.gbPrev j) (CD.gbNext j) (s.gL + 1)
        set bPad : BBase := ⟨oA, oD, mkOOLad oA oD, true, 1⟩
        have ha1F : (a1FanOf env s (CD.gbPrev j) (CD.gbNext j)).2.1 = (bsL.push bPad) ++ bsR := by
          unfold a1FanOf; simp [ha1T, hEqLp]
        have htLt : t < 1 + s.gL + s.gR := by
          have hL := CD.coreFanBnds_len j
          rw [hL] at htC
          change t < 1 + (CD.core_sig j).gL + (CD.core_sig j).gR
          simpa [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, show (CD.core_sig j).isLp = true from hIsLp] using htC
        have htB : t < (a1FanOf env s (CD.gbPrev j) (CD.gbNext j)).2.1.size := by
          rw [ha1F]; simp [hBSzL, hBSzR]; omega
        have hEqAt : (a1FanOf env s (CD.gbPrev j) (CD.gbNext j)).2.1[t]'htB =
            ⟨fanBndVKeyA1_sig s (CD.gbPrev j) (CD.gbNext j) t,
             fanBndVKeyA1_sig s (CD.gbPrev j) (CD.gbNext j) (t + 1),
             fanBndEKeyA1_sig s (CD.gbPrev j) (CD.gbNext j) t, true, if t = s.gL then 1 else 0⟩ := by
          simp only [ha1F]
          by_cases hlt : t < s.gL
          · rw [Array.getElem_append_left (by simp [hBSzL]; omega),
              Array.getElem_push_lt (by omega), (hEL t hlt).2]
            unfold fanBndEKeyA1_sig; simp [hIsLp, show t ≠ s.gL by omega]
          · by_cases heq : t = s.gL
            · have hszP : bsL.size = t := by rw [hBSzL, heq]
              rw [Array.getElem_append_left (by simp [hszP])]
              have hEqP : (bsL.push bPad)[t]'(by simp [hszP]) = bPad := by
                have h := Array.getElem_push_eq (xs := bsL) (x := bPad)
                simpa [hszP] using h
              rw [hEqP]; unfold fanBndEKeyA1_sig; simp [hIsLp, heq, bPad, oA, oD]
            · have hu : t - (s.gL + 1) < s.gR := by omega
              rw [Array.getElem_append_right (by simp [hBSzL]; omega)]
              have h := (hER (t - (s.gL + 1)) hu).2
              have hIdxR : bsR[t - (bsL.push bPad).size]'(by simp [hBSzL, hBSzR]; omega) =
                  bsR[t - (s.gL + 1)]'(by rw [hBSzR]; exact hu) := by
                congr 1; simp [hBSzL]
              rw [hIdxR, h, show s.gL + 1 + (t - (s.gL + 1)) = t by omega]
              unfold fanBndEKeyA1_sig; simp [hIsLp, heq]
        refine ⟨htB, ?_, ?_, ?_⟩
        · rw [hEqAt]; unfold fanBndVKeyA1; simp [hev, j, s]
        · rw [hEqAt]
        · rw [hEqAt]; unfold fanBndEKeyA1; simp [hev, j, s]
    obtain ⟨htB, hOU, hOV, hEK⟩ := hBsAt
    obtain ⟨bOU, bOV, bEK⟩ := hBSpec_ou_ov_ek _ _ _ hRB' hMap htB
    have hNextEq : (if t + 1 < (corridorFanBndsAt CD k).length then fanBndVKeyA1 CD k (t + 1)
        else fanStartVKeyA1 CD (finRotate (2 * CD.R) k)) =
        fanBndVKeyA1_sig s (CD.gbPrev j) (CD.gbNext j) (t + 1) := by
      have hL := fanBndVKeyA1_end_eq_next_start CD hMatch ha1 hC2 k (Nat.zero_lt_of_lt ht)
      have hLen : (corridorFanBndsAt CD k).length = s.toShellSig.fanBlocks := by
        unfold corridorFanBndsAt; simp [hev, j, CD.coreFanBnds_len j, s, DPState.toShellSig_ofShellSig]
      by_cases hlt : t + 1 < (corridorFanBndsAt CD k).length
      · simp [hlt, fanBndVKeyA1, hev, j, s]
      · simp only [hlt, ↓reduceIte]
        have hEqL : (corridorFanBndsAt CD k).length = t + 1 := Nat.le_antisymm (Nat.le_of_not_lt hlt) ht
        rw [← hL, hEqL]; simp [hev, j, s]
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [bOU, hOU, ← hiEq, hVkU]
    · rw [bOV, hOV, hStepV, ← hiEq, hVkV, hNextEq]
    · rw [bEK, hEK]
      have hEqU : D.boundary.owner (ownerStep D (E.blocks i).stepLen (E.blocks i).startIdx) =
          D.boundary.owner (E.blocks (finRotate _ i)).startIdx := by rw [hStepV]
      rw [hEqU]
      have hEkOO' := hEkOO; rw [hiEq] at hEkOO'; exact hEkOO'
  · have htC : t < (CD.step j).fanBnds.length := by unfold corridorFanBndsAt at ht; simpa [hev, j] using ht
    have hAlS := hAlignBnd.2 j
    have hMemS := hDom.a3_in_items j
    cases hst : CD.step j with
    | directSSO _ => rw [hst] at htC; simp [K4CorridorStep.fanBnds] at htC
    | singlePocket tip tipSig fSss fL fR fanF fanB fanP =>
      rw [hst] at hAlS hMemS htC
      dsimp only at hMemS
      have hList : corridorFanBndsAt CD k = fanB := by
        unfold corridorFanBndsAt; simp [hev, j, hst, K4CorridorStep.fanBnds]
      have hiC : fanB[t]'htC = i := (List.getElem_of_eq (i := t) hList ht).symm.trans hiEq
      have hSL := CD.step_len_ok j; rw [hst] at hSL
      set s1 := DPState.ofShellSig (CD.core_sig j)
      set s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
      set tSig := DPState.ofShellSig tipSig
      have hEarOk := hSlUnf.1.2; rw [ite_eq_left hAllowS1] at hEarOk
      obtain ⟨ew, hE, _⟩ := streamAllOpt_some_of_mem hEarOk hMemS.2
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarEdgeOf at hE; dsimp only [bind, Option.bind] at hE
      obtain ⟨_, _, hE1⟩ := option_bind_inv_a1 hE
      obtain ⟨_, _, hE2⟩ := option_bind_inv_a1 hE1
      obtain ⟨⟨bIdxs, bTot⟩, hrb, _⟩ := option_bind_inv_a1 hE2
      have hMap : schemaBndIdxOf CD P0 (onlineAutomatonSchema env entries) i =
          ((applyFanCutPat 0 3 (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf env s1 s2 tSig).2.2.1
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf env s1 s2 tSig).2.2.2.1
            (cutPatFromKinds tSig.isLp tSig.gL (fanB.map fun b => blockCutKind (E.blocks b))
              (cutPairAt E (CD.stepStartPos j)) (cutPairAt E (CD.coreStartPos (finRotate CD.R j))))).2.map
            env.bndSlotOf).getD t 0 := by
        have h := congrArg (fun l => l.getD t 0) hAlS
        have hLHS : (fanB.map (schemaBndIdxOf CD P0 (onlineAutomatonSchema env entries))).getD t 0 =
            schemaBndIdxOf CD P0 (onlineAutomatonSchema env entries) i := by
          rw [List.getD_eq_getElem _ _ (by simp only [List.length_map]; exact htC), List.getElem_map]
          exact congrArg _ hiC
        rw [hLHS] at h
        have hRHS : ((onlineAutomatonSchema env entries).a3EarSlots (CD.core_sig j)
            (CD.core_sig (finRotate CD.R j)) (P0.tauOf (CD.deepRight j)) tipSig
            (fanB.map fun b => blockCutKind (E.blocks b))
            (cutPairAt E (CD.stepStartPos j)) (cutPairAt E (CD.coreStartPos (finRotate CD.R j)))).2.1 =
          ((applyFanCutPat 0 3 (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf env s1 s2 tSig).2.2.1
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf env s1 s2 tSig).2.2.2.1
            (cutPatFromKinds tSig.isLp tSig.gL (fanB.map fun b => blockCutKind (E.blocks b))
              (cutPairAt E (CD.stepStartPos j)) (cutPairAt E (CD.coreStartPos (finRotate CD.R j))))).2.map
            env.bndSlotOf) := by
          dsimp only [onlineAutomatonSchema]
          rw [ite_eq_left ha1T]
        rw [hRHS] at h
        exact h
      have hRB' : ∃ bI bT, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveBndList env
          (applyFanCutPat 0 0 (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf env s1 s2 tSig).2.2.1
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf env s1 s2 tSig).2.2.2.1
            (cutPatFromKinds tSig.isLp tSig.gL (fanB.map fun b => blockCutKind (E.blocks b))
              (cutPairAt E (CD.stepStartPos j)) (cutPairAt E (CD.coreStartPos (finRotate CD.R j))))).2 = some (bI, bT) := by
        rw [show (if env.c.a == 1 then 0 else env.p.ooCutSep) = 0 from ite_eq_left ha1T] at hrb
        exact ⟨bIdxs, bTot, hrb⟩
      have hBsAt : ∃ (htB : t < (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf env s1 s2 tSig).2.2.2.1.size),
          ((DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf env s1 s2 tSig).2.2.2.1[t]'htB).ou = fanBndVKeyA1 CD k t ∧
          ((DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf env s1 s2 tSig).2.2.2.1[t]'htB).ov =
            fanBndVKeyA1_sig tSig s1.gbR s2.gbL (t + 1) ∧
          ((DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf env s1 s2 tSig).2.2.2.1[t]'htB).ek = fanBndEKeyA1 CD k t := by
        cases hIsLp : tSig.isLp
        · have hSp := sooFanLp_elem_nonLp tSig s1.gbR s2.gbL hIsLp
          have htLt : t < tSig.g := by
            have h1 : t < fanB.length := htC; rw [hSL.1] at h1
            change t < (if tipSig.isLp then 1 + tipSig.gL + tipSig.gR else tipSig.g) at h1
            have hLpF : tipSig.isLp = false := hIsLp
            rw [hLpF] at h1; exact h1
          have hBsEq : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf env s1 s2 tSig).2.2.2.1 =
              (sooFanLp tSig s1.gbR s2.gbL).2.1 := by
            unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf; simp [ha1T, hSp.1]
          have htB : t < (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf env s1 s2 tSig).2.2.2.1.size := by
            rw [hBsEq, hSp.2.2.2.1]; exact htLt
          refine ⟨htB, ?_, ?_, ?_⟩
          · simp only [hBsEq, (hSp.2.2.2.2.2 t htLt).2]; unfold fanBndVKeyA1; simp [hev, j, hst, s1, s2, tSig]
          · simp only [hBsEq, (hSp.2.2.2.2.2 t htLt).2]
          · simp only [hBsEq, (hSp.2.2.2.2.2 t htLt).2]; unfold fanBndEKeyA1 fanBndEKeyA1_sig; simp [hev, j, hst, s1, s2, tSig, hIsLp]
        · obtain ⟨fsL, fsR, bsL, bsR, hEqLp, _, _, hBSzL, hBSzR, _, _, _, hEL, hER⟩ :=
            sooFanLp_elem_lp tSig s1.gbR s2.gbL hIsLp
          set oA := fanBndVKeyA1_sig tSig s1.gbR s2.gbL tSig.gL
          set oD := fanBndVKeyA1_sig tSig s1.gbR s2.gbL (tSig.gL + 1)
          set bPad : BBase := ⟨oA, oD, mkOOLad oA oD, true, 1⟩
          have hBsEq : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf env s1 s2 tSig).2.2.2.1 = (bsL.push bPad) ++ bsR := by
            unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf; simp [ha1T, hEqLp]
          have htLt : t < 1 + tSig.gL + tSig.gR := by
            have h1 : t < fanB.length := htC; rw [hSL.1] at h1
            change t < (if tipSig.isLp then 1 + tipSig.gL + tipSig.gR else tipSig.g) at h1
            have hLpT : tipSig.isLp = true := hIsLp
            rw [hLpT] at h1; exact h1
          have htB : t < (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf env s1 s2 tSig).2.2.2.1.size := by
            rw [hBsEq]; simp [hBSzL, hBSzR]; omega
          have hEqAt : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf env s1 s2 tSig).2.2.2.1[t]'htB =
              ⟨fanBndVKeyA1_sig tSig s1.gbR s2.gbL t,
               fanBndVKeyA1_sig tSig s1.gbR s2.gbL (t + 1),
               fanBndEKeyA1_sig tSig s1.gbR s2.gbL t, true, if t = tSig.gL then 1 else 0⟩ := by
            simp only [hBsEq]
            by_cases hlt : t < tSig.gL
            · rw [Array.getElem_append_left (by simp [hBSzL]; omega),
                Array.getElem_push_lt (by omega), (hEL t hlt).2]
              unfold fanBndEKeyA1_sig; simp [hIsLp, show t ≠ tSig.gL by omega]
            · by_cases heq : t = tSig.gL
              · have hszP : bsL.size = t := by rw [hBSzL, heq]
                rw [Array.getElem_append_left (by simp [hszP])]
                have hEqP : (bsL.push bPad)[t]'(by simp [hszP]) = bPad := by
                  simpa [hszP] using Array.getElem_push_eq (xs := bsL) (x := bPad)
                rw [hEqP]; unfold fanBndEKeyA1_sig; simp [hIsLp, heq, bPad, oA, oD]
              · have hu : t - (tSig.gL + 1) < tSig.gR := by omega
                rw [Array.getElem_append_right (by simp [hBSzL]; omega)]
                have h := (hER (t - (tSig.gL + 1)) hu).2
                have hIdxR : bsR[t - (bsL.push bPad).size]'(by simp [hBSzL, hBSzR]; omega) =
                    bsR[t - (tSig.gL + 1)]'(by rw [hBSzR]; exact hu) := by
                  congr 1; simp [hBSzL]
                rw [hIdxR, h, show tSig.gL + 1 + (t - (tSig.gL + 1)) = t by omega]
                unfold fanBndEKeyA1_sig; simp [hIsLp, heq]
          refine ⟨htB, ?_, ?_, ?_⟩
          · rw [hEqAt]; unfold fanBndVKeyA1; simp [hev, j, hst, s1, s2, tSig]
          · rw [hEqAt]
          · rw [hEqAt]; unfold fanBndEKeyA1; simp [hev, j, hst, s1, s2, tSig]
      obtain ⟨htB, hOU, hOV, hEK⟩ := hBsAt
      obtain ⟨bOU, bOV, bEK⟩ := hBSpec_ou_ov_ek _ _ _ hRB'
        (by simpa [applyFanCutPat] using hMap) htB
      have hNextEq : (if t + 1 < (corridorFanBndsAt CD k).length then fanBndVKeyA1 CD k (t + 1)
          else fanStartVKeyA1 CD (finRotate (2 * CD.R) k)) =
          fanBndVKeyA1_sig tSig s1.gbR s2.gbL (t + 1) := by
        have hL := fanBndVKeyA1_end_eq_next_start CD hMatch ha1 hC2 k (Nat.zero_lt_of_lt ht)
        by_cases hlt : t + 1 < (corridorFanBndsAt CD k).length
        · simp [hlt, fanBndVKeyA1, hev, j, hst, s1, s2, tSig]
        · simp only [hlt, ↓reduceIte]
          have hEqL : (corridorFanBndsAt CD k).length = t + 1 := Nat.le_antisymm (Nat.le_of_not_lt hlt) ht
          rw [← hL, hEqL]; simp [hev, j, hst, s1, s2, tSig]
      refine ⟨?_, ?_, ?_⟩
      · rw [bOU, hOU, ← hiEq, hVkU]
      · rw [bOV, hOV, hStepV, ← hiEq, hVkV, hNextEq]
      · rw [bEK, hEK]
        have hEqU : D.boundary.owner (ownerStep D (E.blocks i).stepLen (E.blocks i).startIdx) =
            D.boundary.owner (E.blocks (finRotate _ i)).startIdx := by rw [hStepV]
        rw [hEqU]
        have hEkOO' := hEkOO; rw [hiEq] at hEkOO'; exact hEkOO'
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have hno := a1_no_doublePocket CD hC2 j
      rw [hst] at hno; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.isDoublePocket] at hno

theorem a1_pad_keys_match
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hpi1 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamRelaxA1 env.nL env.c.halfNeg env.pi0
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1Items env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf env)
      (Array.replicate env.nL env.c.negInf) = some pi1)
    (hSlOk : checkK4OnlineSliceEnv env = true)
    (hAllowS1 : env.c.allowS1 = true)
    (D : RadialStrictVoronoiCover 30 radius)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (P0 : K4DualPriceData D (materializeK4SliceCert env pi1 entries))
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (ha1 : env.c.a = 1) (hC2 : CD.c2Count = 0)
    (hoo0 : env.p.ooCutSep = 0)
    (hDom : DiskCovering.N30.Lower.Residual.FlowDuality.ExclusionBridge.K4OnlineCorridorDomain D (materializeK4SliceCert env pi1 entries) E P0
      (onlineAutomatonSchema env entries) env entries CD)
    (hAutoDom : K4AutoParamsDomain D (materializeK4SliceCert env pi1 entries) E env entries CD)
    (hGeom : K4CorridorGeomDataA1 D (materializeK4SliceCert env pi1 entries) E CD)
    (hFanCoreLt : ∀ j : Fin CD.R, (CD.core_sig j).fanBlocks < (materializeK4SliceCert env pi1 entries).B0)
    (hFanStepLt : ∀ j : Fin CD.R, (CD.step j).fanBnds.length < (materializeK4SliceCert env pi1 entries).B0)
    (hAlignPad :
      (∀ j : Fin CD.R,
        let ck := (CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i)
        let pL := cutPairAt E (CD.coreStartPos j)
        let pR := cutPairAt E (CD.stepStartPos j)
        (CD.coreFanPads j).map (schemaPadIdxOf CD P0 (onlineAutomatonSchema env entries)) =
          ((onlineAutomatonSchema env entries).a1Slots (CD.core_sig j) (CD.gbPrev j) (CD.gbNext j) ck pL pR).2.2) ∧
      (∀ j : Fin CD.R,
        let s1 := CD.core_sig j; let s2 := CD.core_sig (finRotate CD.R j)
        let tau := P0.tauOf (CD.deepRight j)
        let pL := cutPairAt E (CD.stepStartPos j)
        let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
        match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ fanB fanP =>
            fanP.map (schemaPadIdxOf CD P0 (onlineAutomatonSchema env entries)) =
              ((onlineAutomatonSchema env entries).a3EarSlots s1 s2 tau tipSig
                (fanB.map fun i => blockCutKind (E.blocks i)) pL pR).2.2
        | _ => True))
    (i : Fin (materializeK4SliceCert env pi1 entries).B0)
    (hi : i ∈ excisedLeafPadBlocks E) :
    let fk := env.padKeys.getD (schemaPadIdxOf CD P0 (onlineAutomatonSchema env entries) i) default
    match E.blocks i with
    | .leaf4 lf _ =>
        let a := D.boundary.owner lf.k0
        let q := D.boundary.owner (ownerStep D 2 lf.k0)
        witnessVkA1Full D E CD lf.p = fk.c0.v ∧
        witnessVkA1Full D E CD a = fk.c1.v ∧
        witnessVkA1Full D E CD q = fk.c2.v ∧
        cornerEdgeMatches (witnessEkA1 env CD) (a, q) fk.c0 ∧
        cornerEdgeMatches (witnessEkA1 env CD) (q, lf.p) fk.c1 ∧
        cornerEdgeMatches (witnessEkA1 env CD) (lf.p, a) fk.c2
    | .leaf4Cm4 kStart _ _ _ padV _ _ _ _ _ _ =>
        let a := D.boundary.owner kStart
        let q := D.boundary.owner (ownerStep D 3 kStart)
        witnessVkA1Full D E CD padV.1 = fk.c0.v ∧
        witnessVkA1Full D E CD a = fk.c1.v ∧
        witnessVkA1Full D E CD q = fk.c2.v ∧
        cornerEdgeMatches (witnessEkA1 env CD) (a, q) fk.c0 ∧
        cornerEdgeMatches (witnessEkA1 env CD) (q, padV.1) fk.c1 ∧
        cornerEdgeMatches (witnessEkA1 env CD) (padV.1, a) fk.c2
    | _ => True := by
  have ha1T : (env.c.a == 1) = true := by simp [ha1]
  have hiLeaf : isLeafBlock (E.blocks i) = true := by
    have h := (Finset.mem_filter.mp hi).2
    revert h; cases E.blocks i <;> simp [DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter.blockIsLeafPad, isLeafBlock]
  have hLeafUniq : ∀ b, isLeafBlock (E.blocks b) = true → b = i := by
    intro b hb
    have h1 := CD.leaf_blocks_count.trans ha1
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    have hbx : b = x := by
      have hm : b ∈ Finset.univ.filter fun y => isLeafBlock (E.blocks y) = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
      rw [hx, Finset.mem_singleton] at hm; exact hm
    have hix : i = x := by
      have hm : i ∈ Finset.univ.filter fun y => isLeafBlock (E.blocks y) = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiLeaf⟩
      rw [hx, Finset.mem_singleton] at hm; exact hm
    exact hbx.trans hix.symm
  have hFinish (apex : Fin D.m) (sig : DPState) (gbP gbN : Nat)
      (hApexEq : match E.blocks i with
        | .leaf4 lf _ => lf.p = apex
        | .leaf4Cm4 _ _ _ _ padV _ _ _ _ _ _ => padV.1 = apex
        | _ => True)
      (hVkApex : witnessVkA1Full D E CD apex = sig.sv)
      (hVkA : witnessVkA1Full D E CD (D.boundary.owner (E.blocks i).startIdx) =
        fanBndVKeyA1_sig sig gbP gbN sig.gL)
      (hVkQ : witnessVkA1Full D E CD (D.boundary.owner (E.blocks (finRotate _ i)).startIdx) =
        fanBndVKeyA1_sig sig gbP gbN (sig.gL + 1))
      (hEkAQ : witnessEkA1 env CD
        (D.boundary.owner (E.blocks i).startIdx,
         D.boundary.owner (E.blocks (finRotate _ i)).startIdx) =
        some (mkOOLad (fanBndVKeyA1_sig sig gbP gbN sig.gL)
          (fanBndVKeyA1_sig sig gbP gbN (sig.gL + 1)), 1))
      (hEkQ : witnessEkA1 env CD
        (D.boundary.owner (E.blocks (finRotate _ i)).startIdx, apex) =
        some (fanSpokeEkA1_sig sig gbP gbN (sig.gL + 1), -1))
      (hEkA : witnessEkA1 env CD
        (apex, D.boundary.owner (E.blocks i).startIdx) =
        some (fanSpokeEkA1_sig sig gbP gbN sig.gL, 1))
      (hFk : env.padKeys.getD (schemaPadIdxOf CD P0 (onlineAutomatonSchema env entries) i) default =
        ⟨tPAD,
          ⟨sig.sv, some (mkOOLad (fanBndVKeyA1_sig sig gbP gbN sig.gL)
            (fanBndVKeyA1_sig sig gbP gbN (sig.gL + 1))), 1⟩,
          ⟨fanBndVKeyA1_sig sig gbP gbN sig.gL,
            some (fanSpokeEkA1_sig sig gbP gbN (sig.gL + 1)), -1⟩,
          ⟨fanBndVKeyA1_sig sig gbP gbN (sig.gL + 1),
            some (fanSpokeEkA1_sig sig gbP gbN sig.gL), 1⟩⟩) :
      let fk := (env.padKeys.getD (schemaPadIdxOf CD P0 (onlineAutomatonSchema env entries) i) default)
      match E.blocks i with
      | .leaf4 lf _ =>
          let a := D.boundary.owner lf.k0
          let q := D.boundary.owner (ownerStep D 2 lf.k0)
          witnessVkA1Full D E CD lf.p = fk.c0.v ∧
          witnessVkA1Full D E CD a = fk.c1.v ∧ witnessVkA1Full D E CD q = fk.c2.v ∧
          cornerEdgeMatches (witnessEkA1 env CD) (a, q) fk.c0 ∧
          cornerEdgeMatches (witnessEkA1 env CD) (q, lf.p) fk.c1 ∧
          cornerEdgeMatches (witnessEkA1 env CD) (lf.p, a) fk.c2
      | .leaf4Cm4 kStart _ _ _ padV _ _ _ _ _ _ =>
          let a := D.boundary.owner kStart
          let q := D.boundary.owner (ownerStep D 3 kStart)
          witnessVkA1Full D E CD padV.1 = fk.c0.v ∧
          witnessVkA1Full D E CD a = fk.c1.v ∧ witnessVkA1Full D E CD q = fk.c2.v ∧
          cornerEdgeMatches (witnessEkA1 env CD) (a, q) fk.c0 ∧
          cornerEdgeMatches (witnessEkA1 env CD) (q, padV.1) fk.c1 ∧
          cornerEdgeMatches (witnessEkA1 env CD) (padV.1, a) fk.c2
      | _ => True := by
    have hCh := E.chained i
    cases hb : E.blocks i with
    | leaf4 lf pp' =>
      rw [hb] at hApexEq hVkA hEkAQ hEkA hCh
      change ownerStep D 2 lf.k0 = (E.blocks (finRotate _ i)).startIdx at hCh
      change lf.p = apex at hApexEq
      dsimp only
      rw [hFk, hCh, hApexEq]
      exact ⟨hVkApex, hVkA, hVkQ, hEkAQ, hEkQ, hEkA⟩
    | leaf4Cm4 kStart uMid lSite lShell padV pp' hPA hPD hAu hUb excF =>
      rw [hb] at hApexEq hVkA hEkAQ hEkA hCh
      change ownerStep D 3 kStart = (E.blocks (finRotate _ i)).startIdx at hCh
      change padV.1 = apex at hApexEq
      dsimp only
      rw [hFk, hCh, hApexEq]
      exact ⟨hVkApex, hVkA, hVkQ, hEkAQ, hEkQ, hEkA⟩
    | ordinary _ | singleEar _ _ | forwardQuad _ _ | backwardQuad _ _ => trivial
  have hInPads : i ∈ (List.finRange CD.R).flatMap fun j => CD.coreFanPads j ++ (CD.step j).fanPads :=
    CD.pads_perm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiLeaf⟩))
  obtain ⟨j, _, hjM⟩ := List.mem_flatMap.mp hInPads
  rcases List.mem_append.mp hjM with hCore | hStep
  · have hPL := CD.coreFanPads_len j
    have hLp : (CD.core_sig j).isLp = true := by
      have hpos : 0 < (CD.coreFanPads j).length := List.length_pos_of_mem hCore
      rw [hPL] at hpos; cases hb : (CD.core_sig j).isLp <;> simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.leafCount, hb] at hpos ⊢
    set s := DPState.ofShellSig (CD.core_sig j)
    have hCB := (hAutoDom.core_sig_bounds j).2.2.1 hLp
    have hglFan : s.gL < (CD.core_sig j).fanBlocks := by
      simp only [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, hLp, ↓reduceIte]
      change (CD.core_sig j).gL < 1 + (CD.core_sig j).gL + (CD.core_sig j).gR; omega
    have hglLt : s.gL < (CD.coreFanBnds j).length := by
      rw [CD.coreFanBnds_len j]; exact hglFan
    have hiAt : (CD.coreFanBnds j)[s.gL]'hglLt = i := by
      have hm := (Finset.mem_filter.mp hCB.2.2.2.1).2
      have hglRaw : (CD.core_sig j).gL < (CD.coreFanBnds j).length := hglLt
      rw [List.getD_eq_getElem _ _ hglRaw] at hm
      exact hLeafUniq _ hm
    have hBGet : i = (finRotate _)^[s.gL] (CD.coreStartPos j) := by
      rw [← hiAt]; exact coreFanBnds_getElem CD j s.gL hglLt
    have hBNext : finRotate _ i = (finRotate _)^[s.gL + 1] (CD.coreStartPos j) := by
      rw [hBGet, Function.iterate_succ_apply']
    have hApex := hGeom.core_leaf_apex j hLp
    change (match E.blocks ((CD.coreFanBnds j).getD s.gL (CD.coreStartPos j)) with
      | .leaf4 lf _ => lf.p = CD.core j
      | .leaf4Cm4 _ _ _ _ padV _ _ _ _ _ _ => padV.1 = CD.core j
      | _ => True) at hApex
    rw [List.getD_eq_getElem _ _ hglLt, hiAt] at hApex
    obtain ⟨ew, hE⟩ := streamRelaxA1_some_of_mem hpi1 (hDom.a1_in_items j)
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf at hE; dsimp only [bind, Option.bind] at hE
    obtain ⟨_, _, hE1⟩ := option_bind_inv_a1 hE
    obtain ⟨⟨fIdxs, pIdxs, fTot⟩, hrf, _⟩ := option_bind_inv_a1 hE1
    obtain ⟨fsL, fsR, bsL, bsR, hEqLp, _, _, _, _, hNpL, hNpR, hPadT, _, _⟩ :=
      sooFanLp_elem_lp s (CD.gbPrev j) (CD.gbNext j) hLp
    set oA := fanBndVKeyA1_sig s (CD.gbPrev j) (CD.gbNext j) s.gL
    set oD := fanBndVKeyA1_sig s (CD.gbPrev j) (CD.gbNext j) (s.gL + 1)
    set ekPA := fanSpokeEkA1_sig s (CD.gbPrev j) (CD.gbNext j) s.gL
    set ekPD := fanSpokeEkA1_sig s (CD.gbPrev j) (CD.gbNext j) (s.gL + 1)
    set fPad : FKey := ⟨tPAD, ⟨s.sv, some (mkOOLad oA oD), 1⟩, ⟨oA, some ekPD, -1⟩, ⟨oD, some ekPA, 1⟩⟩
    have ha1Fan : a1FanOf env s (CD.gbPrev j) (CD.gbNext j) =
        ((fsL.push fPad) ++ fsR, (bsL.push ⟨oA, oD, mkOOLad oA oD, true, 1⟩) ++ bsR,
         DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandLpPats bsL.size bsR.size env.c.e1 env.c.e2, 1 + s.gL + s.gR, 1) := by
      unfold a1FanOf; simp [ha1T, hEqLp]
    rw [ha1Fan] at hrf; dsimp only at hrf
    have hApplyEq : (applyFanCutPat env.p.ooCutSep 0 ((fsL.push fPad) ++ fsR)
        ((bsL.push ⟨oA, oD, mkOOLad oA oD, true, 1⟩) ++ bsR)
        (cutPatFromKinds s.isLp s.gL ((CD.coreFanBnds j).map fun b => blockCutKind (E.blocks b))
          (cutPairAt E (CD.coreStartPos j)) (cutPairAt E (CD.stepStartPos j)))).1 =
        ((fsL.push fPad) ++ fsR).toList := by simp [applyFanCutPat, hoo0]
    rw [hApplyEq] at hrf
    obtain ⟨hSp, _, _, hPadKey⟩ := resolveFaceList_lp_key_eq hcache hinit hNpL hNpR hPadT hrf
    have hIdxEq : schemaPadIdxOf CD P0 (onlineAutomatonSchema env entries) i = pIdxs.getD 0 0 := by
      have hlen1 : (CD.coreFanPads j).length = 1 := by rw [hPL]; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.leafCount, hLp]
      obtain ⟨r, hr, hri⟩ := List.mem_iff_getElem.mp hCore
      have hr0 : r = 0 := by omega
      subst hr0
      have h := congrArg (fun l => l.getD 0 0) (hAlignPad.1 j)
      rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_map, hri] at h
      rw [h]; dsimp only [onlineAutomatonSchema]; rw [ha1Fan]; dsimp only; rw [hApplyEq, hSp]
    have hFk : env.padKeys.getD (schemaPadIdxOf CD P0 (onlineAutomatonSchema env entries) i) default = fPad := by
      rw [hIdxEq]; exact hPadKey
    have hEkAQ : witnessEkA1 env CD
        (D.boundary.owner (E.blocks i).startIdx, D.boundary.owner (E.blocks (finRotate _ i)).startIdx) =
        some (mkOOLad oA oD, 1) := by
      let k : Fin (2 * CD.R) := ⟨2 * j.val, by omega⟩
      have hEv : k.val % 2 = 0 := by dsimp [k]; omega
      have hDiv : (⟨k.val / 2, by omega⟩ : Fin CD.R) = j := by apply Fin.ext; dsimp [k]; omega
      have hbK : s.gL < (corridorFanBndsAt CD k).length := by unfold corridorFanBndsAt; simp [hEv, hDiv, hglLt]
      have hPosEq : (corridorFanBndsAt CD k)[s.gL]'hbK = i := by
        unfold corridorFanBndsAt; simp [hEv, hDiv, hiAt]
      have h1 := (ek_a1_oo env CD hGeom.hR4 hGeom.hB0_ge3 k s.gL hbK).1
      rw [hPosEq] at h1
      have hBEk : fanBndEKeyA1 CD k s.gL = mkOOLad oA oD := by
        unfold fanBndEKeyA1 fanBndEKeyA1_sig
        rw [ite_eq_left hEv]; dsimp only
        rw [hDiv]
        change (if s.isLp && decide (s.gL = s.gL) then mkOOLad oA oD else mkOO oA oD) = mkOOLad oA oD
        rw [ite_eq_left (by rw [show s.isLp = true from hLp]; simp)]
      rwa [hBEk] at h1
    exact hFinish (CD.core j) s (CD.gbPrev j) (CD.gbNext j) hApex
      (by unfold witnessVkA1Full; rw [witnessVkA1_core D E CD _ ha1 j]; simp [ha1T, s])
      (by rw [hBGet]; exact witnessVkA1Full_core_iter E CD hMatch ha1 hC2 j s.gL (by omega))
      (by rw [hBNext]; exact witnessVkA1Full_core_iter E CD hMatch ha1 hC2 j (s.gL + 1) (by omega))
      hEkAQ
      (by rw [hBNext]; exact (ek_a1_spoke_core env CD hGeom.hR4 hGeom.hB0_ge3 hFanCoreLt j (s.gL + 1) (by omega)).2)
      (by rw [hBGet]; exact (ek_a1_spoke_core env CD hGeom.hR4 hGeom.hB0_ge3 hFanCoreLt j s.gL (by omega)).1)
      hFk
  · have hSL := CD.step_len_ok j
    have hSB := hAutoDom.step_bounds j
    have hGeomSt := hGeom.step_geom j
    have hAlP := hAlignPad.2 j
    have hMemS := hDom.a3_in_items j
    have hSlUnf := hSlOk
    unfold checkK4OnlineSliceEnv at hSlUnf
    set coreOk := if env.c.useIc then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineIntCore env
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondB env && DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondC env
    by_cases hcf : (!coreOk) = true
    · simp only [hcf, ↓reduceIte] at hSlUnf; cases hSlUnf
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, hpi1, Bool.and_eq_true] at hSlUnf
    cases hst : CD.step j with
    | directSSO _ => rw [hst] at hStep; cases hStep
    | singlePocket tip tipSig fSss fL fR fanF fanB fanP =>
      rw [hst] at hStep hSL hSB hGeomSt hAlP hMemS
      have hLp : tipSig.isLp = true := by
        have hpos : 0 < fanP.length := List.length_pos_of_mem hStep
        rw [hSL.2.1] at hpos; cases hb : tipSig.isLp <;> simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.leafCount, hb] at hpos ⊢
      set s1 := DPState.ofShellSig (CD.core_sig j)
      set s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
      set tSig := DPState.ofShellSig tipSig
      have hglFan : tSig.gL < tipSig.fanBlocks := by
        simp only [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4ShellSig.fanBlocks, hLp, ↓reduceIte]
        change tipSig.gL < 1 + tipSig.gL + tipSig.gR; omega
      have hglLt : tSig.gL < fanB.length := by
        rw [hSL.1]; exact hglFan
      have hiAt : fanB[tSig.gL]'hglLt = i := by
        have hm := (Finset.mem_filter.mp ((hSB.2.2.2 hLp).2.2.2.2.2.2.2)).2
        have hglRaw : tipSig.gL < fanB.length := hglLt
        rw [List.getD_eq_getElem _ _ hglRaw] at hm
        exact hLeafUniq _ hm
      have hBGet : i = (finRotate _)^[tSig.gL] (CD.stepStartPos j) := by
        rw [← hiAt]
        have h := stepFanBnds_getElem CD j tSig.gL (by rw [hst]; exact hglLt)
        simpa [hst, K4CorridorStep.fanBnds] using h
      have hBNext : finRotate _ i = (finRotate _)^[tSig.gL + 1] (CD.stepStartPos j) := by
        rw [hBGet, Function.iterate_succ_apply']
      have hApex := hGeomSt.2.2.2.2 hLp
      change (match E.blocks (fanB.getD tSig.gL (CD.stepStartPos j)) with
        | .leaf4 lf _ => lf.p = tip
        | .leaf4Cm4 _ _ _ _ padV _ _ _ _ _ _ => padV.1 = tip
        | _ => True) at hApex
      rw [List.getD_eq_getElem _ _ hglLt, hiAt] at hApex
      have hEarOk := hSlUnf.1.2; rw [ite_eq_left hAllowS1] at hEarOk
      obtain ⟨ew, hE, _⟩ := streamAllOpt_some_of_mem hEarOk hMemS.2
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarEdgeOf at hE; dsimp only [bind, Option.bind] at hE
      obtain ⟨_, _, hE1⟩ := option_bind_inv_a1 hE
      obtain ⟨⟨fIdxs, pIdxs, fTot⟩, hrf, _⟩ := option_bind_inv_a1 hE1
      obtain ⟨fsL, fsR, bsL, bsR, hEqLp, _, _, _, _, hNpL, hNpR, hPadT, _, _⟩ :=
        sooFanLp_elem_lp tSig s1.gbR s2.gbL hLp
      set oA := fanBndVKeyA1_sig tSig s1.gbR s2.gbL tSig.gL
      set oD := fanBndVKeyA1_sig tSig s1.gbR s2.gbL (tSig.gL + 1)
      set ekPA := fanSpokeEkA1_sig tSig s1.gbR s2.gbL tSig.gL
      set ekPD := fanSpokeEkA1_sig tSig s1.gbR s2.gbL (tSig.gL + 1)
      set fPad : FKey := ⟨tPAD, ⟨tSig.sv, some (mkOOLad oA oD), 1⟩, ⟨oA, some ekPD, -1⟩, ⟨oD, some ekPA, 1⟩⟩
      set ekSS := ssKeyLp s1 s2
      set fSSSK := canonFKey tSSS ⟨s1.sv, some (ssKeyLp tSig s2), 1⟩ ⟨tSig.sv, some ekSS, -1⟩ ⟨s2.sv, some (ssKeyLp s1 tSig), 1⟩
      set fLK := canonFKey tSSO ⟨s1.sv, some (soKeyLp tSig false (oSharedLp s1.gbR tSig.gbL)), -1⟩
        ⟨oSharedLp s1.gbR tSig.gbL, some (ssKeyLp s1 tSig), -1⟩ ⟨tSig.sv, some (soKeyLp s1 true (oSharedLp s1.gbR tSig.gbL)), 1⟩
      set fRK := canonFKey tSSO ⟨tSig.sv, some (soKeyLp s2 false (oSharedLp tSig.gbR s2.gbL)), -1⟩
        ⟨oSharedLp tSig.gbR s2.gbL, some (ssKeyLp tSig s2), -1⟩ ⟨s2.sv, some (soKeyLp tSig true (oSharedLp tSig.gbR s2.gbL)), 1⟩
      have hShapeEq : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf env s1 s2 tSig =
          (tSig.sv, ekSS, #[fSSSK, fLK, fRK] ++ ((fsL.push fPad) ++ fsR),
           (bsL.push ⟨oA, oD, mkOOLad oA oD, true, 1⟩) ++ bsR,
           DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandLpPats bsL.size bsR.size env.c.e1 env.c.e2,
           1 + tSig.gL + tSig.gR, 1, tSig.gbL, tSig.gbR) := by
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf; simp [ha1T, hEqLp, ekSS, fSSSK, fLK, fRK]
      rw [hShapeEq] at hrf; dsimp only at hrf
      have hApplyEq : (applyFanCutPat (if env.c.a == 1 then 0 else env.p.ooCutSep) 3
          (#[fSSSK, fLK, fRK] ++ ((fsL.push fPad) ++ fsR))
          ((bsL.push ⟨oA, oD, mkOOLad oA oD, true, 1⟩) ++ bsR)
          (cutPatFromKinds tSig.isLp tSig.gL (fanB.map fun b => blockCutKind (E.blocks b))
            (cutPairAt E (CD.stepStartPos j)) (cutPairAt E (CD.coreStartPos (finRotate CD.R j))))).1 =
          [fSSSK, fLK, fRK] ++ ((fsL.push fPad) ++ fsR).toList := by
        simp [ha1T, applyFanCutPat]
      rw [hApplyEq] at hrf
      have hHeadNp : ∀ fk ∈ (mkDSSFace env.p s1 s2
          (env.tauAll.getD (P0.tauOf (CD.deepRight j)) default) ekSS :: [fSSSK, fLK, fRK]),
          fk.tag ≠ tPAD := by
        intro fk hfk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hfk
        rcases hfk with rfl | rfl | rfl | rfl
        · unfold mkDSSFace; rw [ite_eq_left (by simp [(initSliceEnv_wf hcache hinit).1.p_a_eq.trans ha1])]
          exact canonFKey_tag_ne_tPAD (by decide) _ _ _
        · exact canonFKey_tag_ne_tPAD (by decide) _ _ _
        · exact canonFKey_tag_ne_tPAD (by decide) _ _ _
        · exact canonFKey_tag_ne_tPAD (by decide) _ _ _
      have hCons : mkDSSFace env.p s1 s2 (env.tauAll.getD (P0.tauOf (CD.deepRight j)) default) ekSS ::
          ([fSSSK, fLK, fRK] ++ ((fsL.push fPad) ++ fsR).toList) =
          (mkDSSFace env.p s1 s2 (env.tauAll.getD (P0.tauOf (CD.deepRight j)) default) ekSS ::
            [fSSSK, fLK, fRK]) ++ ((fsL.push fPad) ++ fsR).toList := rfl
      rw [hCons] at hrf
      obtain ⟨fH, pH, tH, fT, pT, tT, hrH, hrT, _, hpEq, _⟩ := resolveFaceList_append_a1 env _ _ hrf
      obtain ⟨hSpH, _⟩ := resolveFaceList_noPad_key_eq hcache hinit hrH hHeadNp
      have hpHEmp : pH = [] := by
        have hAux (l : List FKey) {fs' ps' : List Nat} {tt : Int}
            (hnp : ∀ fk ∈ l, fk.tag ≠ tPAD)
            (hrl : resolveFaceList env l = some (fs', ps', tt)) : ps' = [] := by
          induction l generalizing fs' ps' tt with
          | nil =>
            simp only [resolveFaceList, Option.some.injEq, Prod.mk.injEq] at hrl; exact hrl.2.1.symm
          | cons hd tl ih =>
            unfold resolveFaceList at hrl
            obtain ⟨⟨fa, pa, ta⟩, hrc, htl⟩ := option_bind_inv_a1 hrl
            rw [beq_false_of_ne (hnp hd (by simp))] at htl
            simp only [Bool.false_eq_true, ↓reduceIte] at htl
            obtain ⟨⟨ix, vx⟩, _, hret⟩ := option_bind_inv_a1 htl
            simp only [Option.some.injEq, Prod.mk.injEq] at hret
            exact hret.2.1.symm.trans (ih (fun x hx => hnp x (by simp [hx])) hrc)
        exact hAux _ hHeadNp hrH
      subst hpHEmp; rw [List.nil_append] at hpEq
      obtain ⟨hSpT, _, _, hPadKey⟩ := resolveFaceList_lp_key_eq hcache hinit hNpL hNpR hPadT hrT
      have hIdxEq : schemaPadIdxOf CD P0 (onlineAutomatonSchema env entries) i = pIdxs.getD 0 0 := by
        have hlen1 : fanP.length = 1 := by
          have h1 := hSL.2.1
          change fanP.length = (if tipSig.isLp then 1 else 0) at h1
          rw [hLp] at h1; exact h1
        obtain ⟨r, hr, hri⟩ := List.mem_iff_getElem.mp hStep
        change r < fanP.length at hr
        have hr0 : r = 0 := by omega
        subst hr0
        change fanP[0]'hr = i at hri
        have h := congrArg (fun l => l.getD 0 0) hAlP
        rw [List.getD_eq_getElem _ _ (by simp only [List.length_map]; exact hr), List.getElem_map, hri] at h
        rw [h]; dsimp only [onlineAutomatonSchema]
        rw [show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf env s1 s2 (DPState.ofShellSig tipSig) = _ from hShapeEq]
        dsimp only; rw [hApplyEq, hCons]
        have hSpAppend (l1 l2 : List FKey) :
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots env (l1 ++ l2)).2 =
              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots env l1).2 ++ (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots env l2).2 := by
          induction l1 with
          | nil => rfl
          | cons hd tl ih =>
            simp only [List.cons_append]
            rw [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.splitFaceSlots]
            by_cases htag : hd.tag = tPAD <;> simp [htag, ih]
        rw [hSpAppend, splitFaceSlots_eq_map_of_noPad env _ hHeadNp, List.nil_append, hSpT, hpEq]
      have hFk : env.padKeys.getD (schemaPadIdxOf CD P0 (onlineAutomatonSchema env entries) i) default = fPad := by
        rw [hIdxEq, hpEq]; exact hPadKey
      have hEkAQ : witnessEkA1 env CD
          (D.boundary.owner (E.blocks i).startIdx, D.boundary.owner (E.blocks (finRotate _ i)).startIdx) =
          some (mkOOLad oA oD, 1) := by
        let k : Fin (2 * CD.R) := ⟨2 * j.val + 1, by omega⟩
        have hOd : k.val % 2 ≠ 0 := by dsimp [k]; omega
        have hDiv : (⟨k.val / 2, by omega⟩ : Fin CD.R) = j := by apply Fin.ext; dsimp [k]; omega
        have hbK : tSig.gL < (corridorFanBndsAt CD k).length := by
          unfold corridorFanBndsAt; simp [hOd, hDiv, hst, K4CorridorStep.fanBnds, hglLt]
        have hPosEq : (corridorFanBndsAt CD k)[tSig.gL]'hbK = i := by
          unfold corridorFanBndsAt; simp [hOd, hDiv, hst, K4CorridorStep.fanBnds, hiAt]
        have h1 := (ek_a1_oo env CD hGeom.hR4 hGeom.hB0_ge3 k tSig.gL hbK).1
        rw [hPosEq] at h1
        have hBEk : fanBndEKeyA1 CD k tSig.gL = mkOOLad oA oD := by
          unfold fanBndEKeyA1 fanBndEKeyA1_sig
          rw [ite_eq_right hOd]; dsimp only; rw [hDiv, hst]; dsimp only
          change (if tSig.isLp && decide (tSig.gL = tSig.gL) then mkOOLad oA oD else mkOO oA oD) = mkOOLad oA oD
          rw [ite_eq_left (by rw [show tSig.isLp = true from hLp]; simp)]
        rwa [hBEk] at h1
      exact hFinish tip tSig s1.gbR s2.gbL hApex
        (by unfold witnessVkA1Full
            have h := witnessVkA1_step D E CD hMatch (fun v =>
              if hB : ∃ pos, D.boundary.owner (E.blocks pos).startIdx = v then
                fanBndVKeyA1 CD (exists_unique_fan_of_pos CD hB.choose).choose.1
                  (exists_unique_fan_of_pos CD hB.choose).choose.2
              else default) ha1 hC2 j
            rw [hst] at h; dsimp only at h
            rw [ite_eq_left ha1T] at h; exact h)
        (by rw [hBGet]; exact witnessVkA1Full_single_iter E CD hMatch ha1 hC2 j hst tSig.gL (by omega))
        (by rw [hBNext]; exact witnessVkA1Full_single_iter E CD hMatch ha1 hC2 j hst (tSig.gL + 1) (by omega))
        hEkAQ
        (by rw [hBNext]; exact (ek_a1_spoke_single env CD hGeom.hR4 hGeom.hB0_ge3 hFanStepLt j hst (tSig.gL + 1) (by omega)).2)
        (by rw [hBGet]; exact (ek_a1_spoke_single env CD hGeom.hR4 hGeom.hB0_ge3 hFanStepLt j hst tSig.gL (by omega)).1)
        hFk
    | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have hno := a1_no_doublePocket CD hC2 j
      rw [hst] at hno; simp [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.isDoublePocket] at hno

/-- **Full `K4OnlineKeyLabelingDM` Constructor for ALL `a = 1` Slices**:
builds `vkOf:= witnessVkA1Full`, `ekOf:= witnessEkA1`, and discharges EVERY field of
`FlowDuality.WitnessConstruction.K4OnlineKeyLabelingDM` (including `vkOf_core` using `s.sv`, `vkOf_step`
using `t.sv`, `face_keys_match` on `coreFanFaces`, `ddsChain`, `dssFace`, `directSSO`,
`singlePocket`, `dddFaces` via `ddEdgesZeroPriceA1` + `cornerEdgeMatchesDM` with NO
`DddSignCompatA1`, `bnd_keys_match`, and `pad_keys_match` on both `.leaf4` and `.leaf4Cm4`). -/
noncomputable def k4OnlineKeyLabeling_a1
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hcache : K2CacheVerified eval cache)
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hSlOk : checkK4OnlineSliceEnv env = true)
    (hNd : checkArrNodup (tauAllOf (sliceAutoParams bun sl)) = true)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hpi1 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamRelaxA1 env.nL env.c.halfNeg env.pi0
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1Items env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf env)
      (Array.replicate env.nL env.c.negInf) = some pi1)
    (D : RadialStrictVoronoiCover 30 radius)
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hGuards : K4PocketGuardsAt D (materializeK4SliceCert env pi1 entries) CD.sCount CD.c2Count)
    (hFaceLens : K4CorridorFaceLengths D (materializeK4SliceCert env pi1 entries) E CD)
    (hNoLeafInNonLp :
      (∀ j : Fin CD.R, (CD.core_sig j).isLp = false → ∀ i ∈ CD.coreFanBnds j, isLeafBlock (E.blocks i) = false) ∧
      (∀ j : Fin CD.R, match CD.step j with
        | .singlePocket _ tipSig _ _ _ _ fanB _ =>
            tipSig.isLp = false → ∀ i ∈ fanB, isLeafBlock (E.blocks i) = false
        | _ => True))
    (hAutoDom : K4AutoParamsDomain D (materializeK4SliceCert env pi1 entries) E env entries CD)
    (hGeom : K4CorridorGeomDataA1 D (materializeK4SliceCert env pi1 entries) E CD)
    (ha1 : env.c.a = 1)
    (hAllowS1 : env.c.allowS1 = true)
    (hc2 : (materializeK4SliceCert env pi1 entries).maxC2 = false)
    (hoo0 : env.p.ooCutSep = 0)
    (hFanLt : ∀ j : Fin CD.R,
      (CD.core_sig j).fanBlocks < (materializeK4SliceCert env pi1 entries).B0 ∧
      (CD.step j).fanBnds.length < (materializeK4SliceCert env pi1 entries).B0)
    (hIcDddOpt : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∀ f ∈ DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D,
        ∃ idx val, env.faceSlotOpt (onlineDddFKeyOf D env f) = some (idx, val))
    (hDdZero : 0 < (materializeK4SliceCert env pi1 entries).fHi →
      2 < (materializeK4SliceCert env pi1 entries).d → ddEdgesZeroPriceA1 env = true) :
    K4OnlineKeyLabelingDM D (initSliceEnv_wf hcache hinit).1 E CD hAutoDom.deep_tau_mem := by
  have hwf := (initSliceEnv_wf hcache hinit).1
  have hC2 : CD.c2Count = 0 := hGuards.c2_zero hc2
  let P0 := onlineTauPriceData D (pi1 := pi1) (entries := entries) hwf hAutoDom.deep_tau_mem
  have hDom := k4OnlineCorridorDomain_of_autoParams hcache hinit hNd D E P0 rfl CD hMatch
    hGuards hFaceLens ⟨hNoLeafInNonLp.1, fun j => by
      have h := hNoLeafInNonLp.2 j
      cases hst : CD.step j <;> rw [hst] at h <;> exact h⟩ hAutoDom
  have hSchLen := k4SchemaSlotLengths_of_excised_online hwf D E P0 CD hFaceLens
  obtain ⟨hAlDds, hAlA1, hAlStep⟩ :=
    k4SlotAlignments_of_slotLengths D E P0 (onlineAutomatonSchema env entries) CD hSchLen
  have hLift : ∀ {f : D.Face} {fk : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FKey},
      (∃ (v0 v1 v2 : Fin D.m),
        v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
        witnessVkA1Full D E CD v0 = fk.c0.v ∧ witnessVkA1Full D E CD v1 = fk.c1.v ∧
        witnessVkA1Full D E CD v2 = fk.c2.v ∧
        cornerEdgeMatches (witnessEkA1 env CD) (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk.c0 ∧
        cornerEdgeMatches (witnessEkA1 env CD) (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk.c1 ∧
        cornerEdgeMatches (witnessEkA1 env CD) (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk.c2) →
      (∃ (v0 v1 v2 : Fin D.m),
        v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧ v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
        witnessVkA1Full D E CD v0 = fk.c0.v ∧ witnessVkA1Full D E CD v1 = fk.c1.v ∧
        witnessVkA1Full D E CD v2 = fk.c2.v ∧
        cornerEdgeMatchesDM env.dm (witnessEkA1 env CD) (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) fk.c0 ∧
        cornerEdgeMatchesDM env.dm (witnessEkA1 env CD) (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) fk.c1 ∧
        cornerEdgeMatchesDM env.dm (witnessEkA1 env CD) (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) fk.c2) := by
    intro _ _ h
    rcases h with ⟨v0, v1, v2, h01, h12, h02, hm0, hm1, hm2, hv0, hv1, hv2, he0, he1, he2⟩
    exact ⟨v0, v1, v2, h01, h12, h02, hm0, hm1, hm2, hv0, hv1, hv2,
      he0.toDM env.dm, he1.toDM env.dm, he2.toDM env.dm⟩
  refine {
    vkOf := witnessVkA1Full D E CD
    ekOf := witnessEkA1 env CD
    ekOf_antisymm := witnessEkA1_antisymm env CD hGeom.hR4 hGeom.hB0_ge3
    vkOf_deep := fun v hv => by unfold witnessVkA1Full; exact witnessVkA1_deep D E CD _ hv
    vkOf_core := fun j => by unfold witnessVkA1Full; exact witnessVkA1_core D E CD _ ha1 j
    vkOf_step := fun j => by
      unfold witnessVkA1Full; exact witnessVkA1_step D E CD hMatch _ ha1 hC2 j
    face_keys_match := fun f hf => by
      by_cases hDdd : f ∈ DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D
      · exact a1_ddd_face_keys_match hcache hinit hSlOk D E P0 CD hMatch ha1
          hAutoDom.deep_tau_mem rfl hIcDddOpt hDdZero hDdd
      · have hMemAll : f ∈ ((List.finRange CD.R).flatMap fun j =>
            CD.coreFanFaces j ++ CD.ddsChain j ++ (CD.dssFace j :: (CD.step j).nonDssFaces)) :=
          CD.faces_perm.symm.mem_iff.mp (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hf, hDdd⟩))
        obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hMemAll
        rcases List.mem_append.mp hj with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp h1
            exact hLift (a1_coreFan_face_keys_match hcache hinit hpi1 D E P0 CD hMatch ha1 hC2 hoo0
              hDom hGeom (fun j' => (hAlA1 j').1) (fun j' => (hFanLt j').1) j t ht)
          · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp h2
            exact hLift (a1_dds_face_keys_match hcache hinit hSlOk hpi1 D E P0 CD ha1 hDom hGeom
              hAlDds hAutoDom.deep_tau_mem (fun _ _ => rfl) j r hr)
        · exact hLift (a1_step_face_keys_match hcache hinit hSlOk hAllowS1 hpi1 D E P0 CD hMatch ha1 hC2
            hDom hGeom (fun j' => by
              have h := hAlStep j'
              cases hst : CD.step j' with
              | directSSO _ => rw [hst] at h; exact h
              | singlePocket _ _ _ _ _ _ _ _ => rw [hst] at h; exact h.1
              | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
            (fun j' => (hFanLt j').1) (fun j' => (hFanLt j').2)
            hAutoDom.deep_tau_mem (fun _ _ => rfl) j f h3)
    bnd_keys_match := fun i =>
      a1_bnd_keys_match hcache hinit hSlOk hAllowS1 hpi1 D E P0 CD hMatch ha1 hC2 hoo0 hDom hGeom
        ⟨fun j => (hAlA1 j).2.1, fun j => by
          have h := hAlStep j
          cases hst : CD.step j with
          | directSSO _ => trivial
          | singlePocket _ _ _ _ _ _ _ _ => rw [hst] at h; exact h.2.1
          | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩ i
    pad_keys_match := fun i hi => by
      have h := a1_pad_keys_match hcache hinit hpi1 hSlOk hAllowS1 D E P0 CD hMatch ha1 hC2 hoo0 hDom hAutoDom hGeom
        (fun j => (hFanLt j).1) (fun j => (hFanLt j).2)
        ⟨fun j => (hAlA1 j).2.2, fun j => by
          have h' := hAlStep j
          cases hst : CD.step j with
          | directSSO _ => trivial
          | singlePocket _ _ _ _ _ _ _ _ => rw [hst] at h'; exact h'.2.2
          | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩ i hi
      dsimp only at h ⊢
      cases hb : E.blocks i with
      | leaf4 lf _ =>
        rw [hb] at h
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.toDM env.dm, h.2.2.2.2.1.toDM env.dm, h.2.2.2.2.2.toDM env.dm⟩
      | leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ =>
        rw [hb] at h
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.toDM env.dm, h.2.2.2.2.1.toDM env.dm, h.2.2.2.2.2.toDM env.dm⟩
      | ordinary _ | singleEar _ _ | forwardQuad _ _ | backwardQuad _ _ => trivial
  }

/-! ### 6E. Composition Sequence for `a = 1` Flow-Duality Closure

With `K4PocketReduction`, `K4ExcisedPocketGuards`, and `FlowDuality.FrontendWiring`:
1. Build `lk` via `k4LeafKindMatchesCert_of_a1_classify`, `ec:= k4ExcisedClosureData_of_cover ... lk zeroPadParams`,
   `hRed:= k4PocketReduction_ordinaryLeaf_a1 ...`, and `hGuards:= k4ExcisedPocketGuards_a1_of_m30 ...`.
2. Obtain `hCoreE:= excisedCoreBlockCover_of_excised ...`, `hWF:= (k4ExcisedClosureData_core_and_wf ...).2`,
   `hNoP3:= noP3_a1_of_m30 ...`, `hNo00:= no00_a1_of_false ...`, and canonicalized
   `CDsub:= canonicalizeCorridorDecomp ...` with `hGeom: K4CorridorGeomDataA1 ...`.
3. Call `hAutoDom:= k4AutoParamsDomain_a1 ...`, `L:= k4OnlineKeyLabeling_a1 ... hDdZero`,
   `hClosed:= k4Witness_balance_and_compat_of_keyLabelingDM ... L (fun pp P hPad => excisedComplexWithPad_zeroFootprintBalance_of_cm4 ec pp P hPad)`,
   and `exact k4Online_slice_excluded_of_excised ...`. -/

end DiskCovering.N30.Lower.Residual.FlowDuality.OneCapFrontend
