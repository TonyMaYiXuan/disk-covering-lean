module

public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part00
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part01
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part02
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part03
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part04
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part05
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part06
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part07
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part08
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part09
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part10
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part11
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part12
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part13
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part14
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part15
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part16
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part17
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part18
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part19
public import DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
public import DiskCovering.N30.Lower.Residual.FlowDuality.SliceHooks
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapFrontend
public import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapGeometry
public import DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams
public import DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
public import DiskCovering.N30.Lower.Residual.Frontend.Realization
public import DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part00
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part01
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part02
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part03
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part04
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part05
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part06
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part07
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part08
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part09
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part10
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part11
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part12
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part13
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part14
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part15
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part16
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part17
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part18
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part19
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.SliceHooks
public meta import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapFrontend
public meta import DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
meta import DiskCovering.N30.Lower.Residual.FlowDuality.OneCapGeometry
meta import DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams

@[expose] public section

/-!
Per-slice cutoff audit & geometric closure layer for `K4A0FiniteCutoffs` (293 `a = 0` slices)
and `K4SliceParamBoundsA1` (67 `a = 1` slices) across all `20/20` `FlowDuality/Part00..19` shards


1. **`maxMp > 0` (`15/15` `a = 0` slices, `0` `a = 1` slices) (`Section 1`)**:
   - Proves `all_20_maxMp_profile_ok` (`native_decide`): all `15/15` `maxMp > 0` slices have
     `d = 1, a = 0, e2 = 0, f = 0..0, gMax = 4, s1gMax = 4, maxC2 = 1, maxMp = 5, factoredC6 = 1`,
     living exclusively in `fd[156]` (`Part06[18][2,4,8]`, `3` slices) and `fd[148]`
     (`Part09[5][4,6,8,12,13,18,19,21,23,25,26,28]`, `12` slices).
   - **Closes `2/15` unconditionally**: `fd[156][2,4]` (`B = 19`) are vacuous by
     `Frontend.RemainingCases.b19_doublePocketCount_eq_zero_of_cover` (`doublePocket_g_le_of_b19`).
   - Also closes all `84/99` `maxC2 = 1, maxMp = 0` slices (`doublePocket_g_le_of_maxMp_zero`)
     and all `194/194` `maxC2 = 0` slices (`doublePocket_g_le_of_maxC2_false`).
   - On the remaining `13/15` slices (`7` `B = 18, e1 ∈ {1,2}` + `5` `B = 17, e1 ∈ {1,2}`
     + `1` `B = 17, e1 = 0, deg = 9`), `doublePocket_g_le_of_dpFanSum_le_five` isolates the
     exact `gT + gM ≤ 5` obligation, which is discharged downstream before final assembly in
     `DiskCovering.N30.Lower.Residual.Complete`.

2. **`0 < degDMax < degCap` (`15+5`), `degDMin > 4` (`58+16`), & `d = 1` (`46+14`) (`Section 2`)**:
   - **Closes `20/20` (`15` `a = 0` + `5` `a = 1`) `0 < degDMax < degCap` unconditionally**
     (`all_20_degMax_profile_ok` + `hDegMax_of_shard_and_cover`): every single slice has
     `kind = 101, d ≥ 2, e2 = 0, degDMax = 7, degCap = 8`, and `(B, e1) ∈ {(16, 1), (17, 2)}`,
     discharged by `Frontend.OverflowBounds.deep_star_deg_cap_unconditional_of_cover`.
   - **Closes `14/14` (`12` `a = 0` + `2` `a = 1`) `d ≥ 2, degDMin > 4` unconditionally**
     (`all_20_degMin_profile_ok` + `hDegMin_dge2_of_shard_and_cover`): every single slice has
     `kind = 101, e2 = 0, degDMin = 5`, and `(B, e1) ∈ {(16, 1), (17, 2), (18, 2), (18, 3)}`,
     discharged by `Frontend.Realization.deep_star_no_deg4_for_tight_ear_rows` +
     `cleanSingleEarLayout_of_cover`.
   - **Closes `56/60` (`46` `a = 0` + `10` `a = 1`) `kind = 101, d = 1` exact-degree slices**
     (`hD1_exact_deg_of_match`): all `56` have `degDMin = degDMax`, matching the exact `siteDegree D v₀ = deg`
     route split.
   - **Characterizes the `4/60` `kind = 103` (`m_orig = 3`, `BFull = B + 1`) `d = 1, a = 1` slices**
     (`fd[196][5,6], fd[197][3], fd[199][3]`): `fd[196][5]` has `B = 17, BFull = 18, deg = 5..8`
     (`degDMin = 5`), while `fd[196][6], fd[197][3], fd[199][3]` have `B = 16, BFull = 17, degDMin = 6`
     (flagged honestly: needs `6 ≤ siteDegree D v₀` on `m_orig = 3, B = 16, BFull = 17, d = 1, a = 1`).

3. **`useIntCore = 1` (`101` `a = 0` + `4` `a = 1` = `105` slices) (`Section 3`)**:
   - Proves `all_20_intCore_profile_ok` (`native_decide`): all `105/105` slices satisfy
     `d ∈ {2, 3, 4}`, `a = 0 → kOff = sMin + 2 * maxC2`, `a = 1 → kOff = 1 ∧ sMin = 1 ∧ maxC2 = 0 ∧ icLe = 1 ∧ exclCore.isEmpty`,
     `maxD4 = 0 → e2 = 0 ∧ (B, e1) ∈ {(17, 2), (18, 2), (18, 3)}` (`11/11`),
     `maxD4 = 1 → e2 = 0 ∧ (B, e1) ∈ {(16, 0), (17, 1), (18, 0), (18, 1)}` (`40/40`),
     `twoD4AdjGe8 = 1 → e2 = 0 ∧ (B, e1) ∈ {(17, 0), (17, 1), (18, 0), (18, 1)}` (`30/30`),
     `mTauMode = 1 → e1 = 1 ∧ e2 = 0 ∧ a = 0 ∧ maxC2 = 0 ∧ 2 * (degCap - 3) ≤ mAlphaArr.size` (`9/9`),
     and `!exclCore.isEmpty → kind = 102` (`23/23`).
   - **Closes `11/11` `maxD4 = 0` unconditionally** (`maxD4_zero_of_shard_and_cover`).
   - **Closes `5/40` `(16, 0), d = 2, maxD4 = 1` unconditionally** (`maxD4_one_b16_d2_of_cover`
     via `d2_deepSites_adjacent_of_cover` + `unconditional_b16_no_adjacent_deg4_deep`), and proves
     `mAlpha_ok_of_vert_mem` (`9/9` `mTauMode = 1` slices) + generic `intCore_domain_of_item_mem`
     across all `105` slices.
   - *Honest gaps isolated*: `d = 2, B ∈ {17, 18}` `maxD4 = 1`/`twoD4AdjGe8 = 1` need
     `lemma_2B_adjacent_deg4_deep_deficit` scoped to `innerFaces D` (instead of `∑ f: D.Face`),
     `d ∈ {3, 4}, (16, 0)` needs `b16_e0_deep_four`, `d ∈ {3, 4}, (17,1)/(18,0)/(18,1)` need
     `S8` disjointness for non-adjacent `deg = 4` deep pairs, and `d ∈ {3, 4}, (17, 0)` needs
     `two_d4_forbid_nonadj_8`.

4. **`factoredC6 = 1` (`65/65` `a = 0` slices) (`Section 4`)**:
   - Re-exports `FlowDuality.SliceParams.checkFc6AllEarCutWords` &
     `fc6_weights_ok_of_checkFc6AllEarCutWords` (covers all `e1 ∈ {0, 1, 2, 3}`, `e2 = 0`:
     `24 + 18 + 19 + 4 = 65` slices) via `fc6_weights_ok_of_shard_check`.
   - Proves `all_20_fc6_profile_ok` (`native_decide`): all `65/65` satisfy `a = 0, e2 = 0, maxC2 = 1, e1 ≤ 3`.
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Root (radius)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology (deepCount interior_degree_ge_four)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (DeepSites DeepSites_subset_interior siteDegree singleEarCount quadCapCount doublePocketCount)
open DiskCovering.N30.Lower.Energy.FlowDuality (K4SliceCert)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (MatchesK4Family dddFaces)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec (K4CorridorDecomp K4CorridorStep)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (K4ExcisedComplex deepDssCount deepBranchCount)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K2EvaluatorSpec K2VerifiedCache K2CacheVerified SliceEnv
   K4RawBundle K4RawSlice K4PotSlice Fc6PortEntry
   allIdx allIdx_iff initSliceEnv initSliceEnv_wf decodeK4RawBundle
   materializeK4SliceCert onlineAutomatonSchema mAlphaIndex mAlphaAdmissible mkV1 tD)
open DiskCovering.N30.Lower.Residual.FlowDuality.WitnessConstruction
  (onlineDeepVKeyOf onlineDeepTauOf onlineDddSlotOf)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (cleanSingleEarLayout_of_ooo_empty deep_star_no_deg4_for_tight_ear_rows
   unconditional_b16_no_adjacent_deg4_deep)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (cleanSingleEarLayout_of_cover deep_star_deg_cap_unconditional_of_cover
   d2_deepSites_adjacent_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
  (b19_doublePocketCount_eq_zero_of_cover)
open DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable (k4BunPayloads)
open DiskCovering.N30.Lower.Residual.FlowDuality.SliceParams
  (checkFc6AllEarCutWords fc6_weights_ok_of_checkFc6AllEarCutWords)

/-! ## Generic Shard-Boolean Unpacking Helper -/

private theorem shardSliceProp_of_all {pred : K4RawBundle → K4RawSlice → Bool}
    (hAll : ∀ i : Fin 20,
      allIdx (k4BunPayloads i).size (fun bi =>
        match (k4BunPayloads i)[bi]? with
        | some p =>
          match p.decode with
          | some raw =>
            match decodeK4RawBundle raw with
            | some bun => allIdx bun.slices.size fun si => pred bun (bun.slices.getD si default)
            | none => false
          | none => false
        | none => false) = true)
    {pi : Fin 20} {bi si : Nat} (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size) :
    pred bun (bun.slices.getD si default) = true := by
  have hBi := (allIdx_iff _ _).mp (hAll pi) bi hbi
  simp only [Array.getElem?_eq_getElem hbi, hdB, hB] at hBi
  exact (allIdx_iff _ _).mp hBi si hsi

/-! ## Section 1: `maxMp > 0` (`15/15` `a = 0` slices; `2` `B=19` closed, `13` `B=17/18` isolated) -/

@[inline] def checkMaxMpProfile (pi : Nat) (bi si : Nat) (bun : K4RawBundle) (sl : K4RawSlice) : Bool :=
  if sl.maxMp == 0 then true
  else
    bun.kind == 101 &&
    sl.d == 1 && sl.a == 0 && sl.e2 == 0 &&
    sl.fLo == 0 && sl.fHi == 0 &&
    sl.gMax == 4 && sl.s1gMax == 4 &&
    sl.maxC2 == 1 && sl.maxMp == 5 && sl.factoredC6 == 1 &&
    sl.degDMin == sl.degDMax &&
    (if pi == 6 && bi == 18 then
      (si == 2 && sl.B == 19 && sl.K == 10 && sl.e1 == 0 && sl.degDMin == 7) ||
      (si == 4 && sl.B == 19 && sl.K == 10 && sl.e1 == 0 && sl.degDMin == 8) ||
      (si == 8 && sl.B == 17 && sl.K == 12 && sl.e1 == 0 && sl.degDMin == 9)
     else if pi == 9 && bi == 5 then
      ((sl.B == 17 && sl.K == 12 &&
        ((sl.e1 == 1 && (si == 4 || si == 6 || si == 8)) ||
         (sl.e1 == 2 && (si == 12 || si == 13)))) ||
       (sl.B == 18 && sl.K == 11 &&
        ((sl.e1 == 1 && (si == 18 || si == 19 || si == 21 || si == 23)) ||
         (sl.e1 == 2 && (si == 25 || si == 26 || si == 28)))))
     else false)

def checkShardMaxMpProfile (pi : Fin 20) : Bool :=
  let bps := k4BunPayloads pi
  allIdx bps.size fun bi =>
    match bps[bi]? with
    | some p =>
      match p.decode with
      | some raw =>
        match decodeK4RawBundle raw with
        | some bun => allIdx bun.slices.size fun si =>
            checkMaxMpProfile pi.val bi si bun (bun.slices.getD si default)
        | none => false
      | none => false
    | none => false

theorem all_20_maxMp_profile_ok :
    (List.finRange 20).all checkShardMaxMpProfile = true := by
  native_decide

theorem maxMp_profile_of_loc {pi : Fin 20} {bi si : Nat}
    (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size) :
    checkMaxMpProfile pi.val bi si bun (bun.slices.getD si default) = true := by
  have hSh := List.all_eq_true.mp all_20_maxMp_profile_ok pi (List.mem_finRange pi)
  unfold checkShardMaxMpProfile at hSh
  have hBi := (allIdx_iff _ _).mp hSh bi hbi
  simp only [Array.getElem?_eq_getElem hbi, hdB, hB] at hBi
  exact (allIdx_iff _ _).mp hBi si hsi

/-- Exact count verification: `15` `a = 0` slices and `0` `a = 1` slices have `maxMp > 0`. -/
def countMaxMpPos : Nat × Nat :=
  (List.finRange 20).foldl (init := (0, 0)) fun acc pi =>
    let bps := k4BunPayloads pi
    (List.range bps.size).foldl (init := acc) fun acc2 bi =>
      match bps[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
      | none => acc2
      | some bun =>
        (List.range bun.slices.size).foldl (init := acc2) fun (c0, c1) si =>
          let sl := bun.slices.getD si default
          if sl.maxMp > 0 then (if sl.a == 0 then (c0 + 1, c1) else (c0, c1 + 1)) else (c0, c1)

theorem exact_15_maxMp_count_ok : countMaxMpPos = (15, 0) := by native_decide

/-- **Vacuous `doublePocket_g_le` for all `194/194` `maxC2 = false` slices**. -/
theorem doublePocket_g_le_of_maxC2_false
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    {env : SliceEnv} (hC2Zero : cert.maxC2 = false → CD.c2Count = 0)
    (hmc : cert.maxC2 = false) :
    ∀ j : Fin CD.R, match CD.step j with
      | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
          gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax ∧ (0 < env.p.maxMp → gT + gM ≤ env.p.maxMp)
      | _ => True := by
  intro j
  have hc0 : ((List.finRange CD.R).filter fun j' => (CD.step j').isDoublePocket).length = 0 :=
    CD.doublePocket_count_eq.trans (hC2Zero hmc)
  cases hst : CD.step j with
  | directSSO _ => trivial
  | singlePocket _ _ _ _ _ _ _ _ => trivial
  | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    have hm : j ∈ (List.finRange CD.R).filter fun j' => (CD.step j').isDoublePocket :=
      List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hst, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.isDoublePocket]⟩
    have hpos : 0 < ((List.finRange CD.R).filter fun j' => (CD.step j').isDoublePocket).length :=
      List.length_pos_iff_exists_mem.mpr ⟨j, hm⟩
    omega

/-- **Closes all `2/15` `B = 19` `maxMp = 5` slices (`fd[156][2,4]`) unconditionally**
via `Frontend.RemainingCases.b19_doublePocketCount_eq_zero_of_cover`. -/
theorem doublePocket_g_le_of_b19
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hB19 : D.B = 19)
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    {env : SliceEnv} (hC2Eq : CD.c2Count = doublePocketCount D) :
    ∀ j : Fin CD.R, match CD.step j with
      | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
          gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax ∧ (0 < env.p.maxMp → gT + gM ≤ env.p.maxMp)
      | _ => True := by
  intro j
  have hc0 : ((List.finRange CD.R).filter fun j' => (CD.step j').isDoublePocket).length = 0 :=
    CD.doublePocket_count_eq.trans (hC2Eq.trans (b19_doublePocketCount_eq_zero_of_cover D hT hm30 hB19))
  cases hst : CD.step j with
  | directSSO _ => trivial
  | singlePocket _ _ _ _ _ _ _ _ => trivial
  | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    have hm : j ∈ (List.finRange CD.R).filter fun j' => (CD.step j').isDoublePocket :=
      List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hst, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CorridorStep.isDoublePocket]⟩
    have hpos : 0 < ((List.finRange CD.R).filter fun j' => (CD.step j').isDoublePocket).length :=
      List.length_pos_iff_exists_mem.mpr ⟨j, hm⟩
    omega

/-- **Closes all `84/99` `maxC2 = 1, maxMp = 0` slices** once `gT, gM ≤ gMax`. -/
theorem doublePocket_g_le_of_maxMp_zero
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    {env : SliceEnv} (hMp0 : env.p.maxMp = 0)
    (hG : ∀ j : Fin CD.R, match CD.step j with
      | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ => gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax
      | _ => True) :
    ∀ j : Fin CD.R, match CD.step j with
      | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
          gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax ∧ (0 < env.p.maxMp → gT + gM ≤ env.p.maxMp)
      | _ => True := by
  intro j
  have h := hG j
  cases hst : CD.step j with
  | directSSO _ => trivial
  | singlePocket _ _ _ _ _ _ _ _ => trivial
  | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
    rw [hst] at h
    exact ⟨h.1, h.2, fun hp => by omega⟩

/-- Reduction of the `13/15` live `B ∈ {17, 18}, d = 1, maxMp = 5` slices
(`fd[156][8]` and `fd[148][4,6,8,12,13,18,19,21,23,25,26,28]`) to `gT + gM ≤ 5`. -/
theorem doublePocket_g_le_of_dpFanSum_le_five
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    {env : SliceEnv} (hMp5 : env.p.maxMp = 5)
    (hG : ∀ j : Fin CD.R, match CD.step j with
      | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
          gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax ∧ gT + gM ≤ 5
      | _ => True) :
    ∀ j : Fin CD.R, match CD.step j with
      | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
          gT ≤ env.p.gMax ∧ gM ≤ env.p.gMax ∧ (0 < env.p.maxMp → gT + gM ≤ env.p.maxMp)
      | _ => True := by
  intro j
  have h := hG j
  cases hst : CD.step j with
  | directSSO _ => trivial
  | singlePocket _ _ _ _ _ _ _ _ => trivial
  | doublePocket _ _ _ gT gM _ _ _ _ _ _ _ _ =>
    rw [hst] at h
    exact ⟨h.1, h.2.1, fun _ => by rw [hMp5]; exact h.2.2⟩

/-! ## Section 2: `0 < degDMax < degCap` (`20/20`), `degDMin > 4` (`74`), & `d = 1` (`60`) -/

/-- Exact profile of all `20/20` (`15` `a = 0` + `5` `a = 1`) slices with `0 < degDMax < degCap`. -/
@[inline] def checkDegMaxSliceProfile (bun : K4RawBundle) (sl : K4RawSlice) : Bool :=
  if !(0 < sl.degDMax && sl.degDMax < sl.degCap) then true
  else
    bun.kind == 101 &&
    decide (2 ≤ sl.d) &&
    sl.e2 == 0 &&
    sl.degDMax == 7 &&
    sl.degCap == 8 &&
    ((sl.B == 16 && sl.e1 == 1) || (sl.B == 17 && sl.e1 == 2))

theorem all_20_degMax_profile_ok (i : Fin 20) :
    allIdx (k4BunPayloads i).size (fun bi =>
      match (k4BunPayloads i)[bi]? with
      | some p =>
        match p.decode with
        | some raw =>
          match decodeK4RawBundle raw with
          | some bun => allIdx bun.slices.size fun si =>
              checkDegMaxSliceProfile bun (bun.slices.getD si default)
          | none => false
        | none => false
      | none => false) = true := by
  have h : (List.finRange 20).all (fun j =>
      allIdx (k4BunPayloads j).size fun bi =>
        match (k4BunPayloads j)[bi]? with
        | some p =>
          match p.decode with
          | some raw =>
            match decodeK4RawBundle raw with
            | some bun => allIdx bun.slices.size fun si =>
                checkDegMaxSliceProfile bun (bun.slices.getD si default)
            | none => false
          | none => false
        | none => false) = true := by native_decide
  exact List.all_eq_true.mp h i (List.mem_finRange i)

/-- Helper: when `bun.kind = 101`, `materializeK4SliceCert` has `kind = .v4f` (`≠ .v4fCm4`). -/
private theorem cert_ne_v4fCm4_of_kind_101
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hk101 : bun.kind = 101)
    {pi1 : Array Int} {entries : List Fc6PortEntry} :
    (materializeK4SliceCert env pi1 entries).kind ≠ .v4fCm4 := by
  have hwf := initSliceEnv_wf hcache hinit
  have hk := hwf.1.kind_eq
  rw [hwf.2.1, hk101] at hk
  simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat] at hk
  change env.knd ≠ .v4fCm4
  rw [← hk]; decide

/-- Extract `(D.B = sl.B, singleEarCount D = sl.e1, quadCapCount D = sl.e2)` when `bun.kind = 101`. -/
private theorem match_B_e1_e2_of_kind_101
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hk101 : bun.kind = 101)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    {D : RadialStrictVoronoiCover 30 radius}
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries)) :
    D.B = sl.B ∧ singleEarCount D = sl.e1 ∧ quadCapCount D = sl.e2 := by
  have hwf := initSliceEnv_wf hcache hinit
  have hne := cert_ne_v4fCm4_of_kind_101 hcache hinit hk101 (pi1 := pi1) (entries := entries)
  have hB := hMatch.B_eq; have hE1 := hMatch.e1_eq; have hE2 := hMatch.e2_eq
  simp only [hne, ↓reduceIte] at hB hE1 hE2
  exact ⟨hB.symm.trans hwf.2.2.2.2.2.2.1,
    hE1.trans hwf.2.2.2.2.2.2.2.2.2.1,
    hE2.trans hwf.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- **Closes all `20/20` (`15` `a = 0` + `5` `a = 1`) `0 < degDMax < degCap` slices unconditionally**
via `Frontend.OverflowBounds.deep_star_deg_cap_unconditional_of_cover`. -/
theorem hDegMax_of_shard_and_cover
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {pi : Fin 20} {bi si : Nat} (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle} {pot : K4PotSlice}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun (bun.slices.getD si default) pot bFullOverride = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries)) :
    0 < env.p.degDMax → env.p.degDMax < env.p.degCap →
      ∀ v ∈ DeepSites D, min (siteDegree D v) env.p.degCap ≤ env.p.degDMax := by
  intro hpos hlt v hv
  have hwf := initSliceEnv_wf hcache hinit
  have hpEq := hwf.2.2.2.2.1
  have hPr := shardSliceProp_of_all all_20_degMax_profile_ok hbi hdB hB hsi
  unfold checkDegMaxSliceProfile at hPr
  have hposSl : 0 < (bun.slices.getD si default).degDMax := by
    have : env.p.degDMax = (bun.slices.getD si default).degDMax := congrArg (·.degDMax) hpEq
    omega
  have hltSl : (bun.slices.getD si default).degDMax < (bun.slices.getD si default).degCap := by
    have h1 : env.p.degDMax = (bun.slices.getD si default).degDMax := congrArg (·.degDMax) hpEq
    have h2 : env.p.degCap = (bun.slices.getD si default).degCap := congrArg (·.degCap) hpEq
    omega
  have hcond : (!(decide (0 < (bun.slices.getD si default).degDMax) &&
      decide ((bun.slices.getD si default).degDMax < (bun.slices.getD si default).degCap))) = false := by
    rw [decide_eq_true hposSl, decide_eq_true hltSl]; rfl
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hPr
  obtain ⟨⟨⟨⟨⟨hk101, _⟩, _⟩, hdMax7⟩, _⟩, hBe1⟩ := hPr
  have hcap := deep_star_deg_cap_unconditional_of_cover D hT hm30
  obtain ⟨hBEq, hE1Eq, _⟩ := match_B_e1_e2_of_kind_101 hcache hinit hk101 hMatch
  have h7 : siteDegree D v ≤ 7 := by
    rcases hBe1 with ⟨hB16, hE11⟩ | ⟨hB17, hE12⟩
    · exact hcap.2.2.1 (hBEq.trans hB16) (hE1Eq.trans hE11) v hv
    · exact hcap.2.2.2.2.2.1 (hBEq.trans hB17) (hE1Eq.trans hE12) v hv
  have hdMaxEq : env.p.degDMax = 7 := (congrArg (·.degDMax) hpEq).trans hdMax7
  omega

/-- Exact profile of all `74` `degDMin > 4` slices (`58` `a = 0` + `16` `a = 1`) and
all `60` `d = 1` slices (`46` `a = 0` + `14` `a = 1`). -/
@[inline] def checkDegMinAndD1Profile (bun : K4RawBundle) (sl : K4RawSlice) : Bool :=
  if sl.d == 1 then
    if bun.kind == 101 then
      sl.degDMin == sl.degDMax && decide (5 ≤ sl.degDMin)
    else
      bun.kind == 103 && sl.a == 1 && sl.e2 == 0 &&
      ((sl.B == 17 && sl.K == 10 && sl.e1 == 0 && sl.degDMin == 5 && sl.degDMax == 8) ||
       (sl.B == 16 && sl.K == 11 && sl.e1 ≤ 1 && sl.degDMin == 6 &&
        (sl.degDMax == 8 || sl.degDMax == 9)))
  else if sl.degDMin ≤ 4 then true
  else
    bun.kind == 101 && sl.e2 == 0 && sl.degDMin == 5 &&
    ((sl.B == 16 && sl.e1 == 1) ||
     (sl.B == 17 && sl.e1 == 2) ||
     (sl.B == 18 && sl.e1 == 2) ||
     (sl.B == 18 && sl.e1 == 3))

theorem all_20_degMin_and_d1_profile_ok (i : Fin 20) :
    allIdx (k4BunPayloads i).size (fun bi =>
      match (k4BunPayloads i)[bi]? with
      | some p =>
        match p.decode with
        | some raw =>
          match decodeK4RawBundle raw with
          | some bun => allIdx bun.slices.size fun si =>
              checkDegMinAndD1Profile bun (bun.slices.getD si default)
          | none => false
        | none => false
      | none => false) = true := by
  have h : (List.finRange 20).all (fun j =>
      allIdx (k4BunPayloads j).size fun bi =>
        match (k4BunPayloads j)[bi]? with
        | some p =>
          match p.decode with
          | some raw =>
            match decodeK4RawBundle raw with
            | some bun => allIdx bun.slices.size fun si =>
                checkDegMinAndD1Profile bun (bun.slices.getD si default)
            | none => false
          | none => false
        | none => false) = true := by native_decide
  exact List.all_eq_true.mp h i (List.mem_finRange i)

/-- Exact count verification of `(degDMin > 4, 0 < degDMax < degCap, d = 1)` for `(a = 0, a = 1)`. -/
def countDegObligations : (Nat × Nat) × (Nat × Nat) × (Nat × Nat) :=
  (List.finRange 20).foldl (init := ((0, 0), (0, 0), (0, 0))) fun acc pi =>
    let bps := k4BunPayloads pi
    (List.range bps.size).foldl (init := acc) fun acc2 bi =>
      match bps[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
      | none => acc2
      | some bun =>
        (List.range bun.slices.size).foldl (init := acc2) fun ((m0, m1), (x0, x1), (d0, d1)) si =>
          let sl := bun.slices.getD si default
          let m0' := if sl.a == 0 && sl.degDMin > 4 then m0 + 1 else m0
          let m1' := if sl.a == 1 && sl.degDMin > 4 then m1 + 1 else m1
          let x0' := if sl.a == 0 && 0 < sl.degDMax && sl.degDMax < sl.degCap then x0 + 1 else x0
          let x1' := if sl.a == 1 && 0 < sl.degDMax && sl.degDMax < sl.degCap then x1 + 1 else x1
          let d0' := if sl.a == 0 && sl.d == 1 then d0 + 1 else d0
          let d1' := if sl.a == 1 && sl.d == 1 then d1 + 1 else d1
          ((m0', m1'), (x0', x1'), (d0', d1'))

theorem exact_deg_obligation_counts_ok :
    countDegObligations = ((58, 16), (15, 5), (46, 14)) := by
  native_decide

/-- **Closes all `14/14` (`12` `a = 0` + `2` `a = 1`) `d ≥ 2, degDMin > 4` slices unconditionally**
via `Frontend.Realization.deep_star_no_deg4_for_tight_ear_rows` + `cleanSingleEarLayout_of_cover`. -/
theorem hDegMin_dge2_of_shard_and_cover
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {pi : Fin 20} {bi si : Nat} (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle} {pot : K4PotSlice}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun (bun.slices.getD si default) pot bFullOverride = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hd2 : 2 ≤ (bun.slices.getD si default).d) :
    4 < env.p.degDMin → ∀ v ∈ DeepSites D, env.p.degDMin ≤ siteDegree D v := by
  intro hgt4 v hv
  have hwf := initSliceEnv_wf hcache hinit
  have hpEq := hwf.2.2.2.2.1
  have hPr := shardSliceProp_of_all all_20_degMin_and_d1_profile_ok hbi hdB hB hsi
  unfold checkDegMinAndD1Profile at hPr
  have hnd1 : ((bun.slices.getD si default).d == 1) = false := beq_false_of_ne (by omega)
  have hMinEqSl : env.p.degDMin = (bun.slices.getD si default).degDMin := congrArg (·.degDMin) hpEq
  have hng4 : ¬ (bun.slices.getD si default).degDMin ≤ 4 := by omega
  simp only [hnd1, Bool.false_eq_true, ↓reduceIte, hng4, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at hPr
  obtain ⟨⟨⟨hk101, he20⟩, hdMin5⟩, hBe1⟩ := hPr
  obtain ⟨hBEq, hE1Eq, hE2Eq⟩ := match_B_e1_e2_of_kind_101 hcache hinit hk101 hMatch
  have hClean := cleanSingleEarLayout_of_cover D hT (hE2Eq.trans he20)
  have hCase : (D.B = 16 ∧ singleEarCount D = 1) ∨ (D.B = 17 ∧ singleEarCount D = 2) ∨
      (D.B = 18 ∧ singleEarCount D = 2) ∨ (D.B = 18 ∧ singleEarCount D = 3) ∨
      (D.B = 19 ∧ singleEarCount D = 1) ∨ (D.B = 19 ∧ singleEarCount D = 2) := by
    rcases hBe1 with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact Or.inl ⟨hBEq.trans h1, hE1Eq.trans h2⟩
    · exact Or.inr (Or.inl ⟨hBEq.trans h1, hE1Eq.trans h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hBEq.trans h1, hE1Eq.trans h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hBEq.trans h1, hE1Eq.trans h2⟩)))
  have hne4 := deep_star_no_deg4_for_tight_ear_rows D hT hm30 hClean hCase v hv
  have hge4 : 4 ≤ siteDegree D v := interior_degree_ge_four D (DeepSites_subset_interior D hv)
  have hdMinEq : env.p.degDMin = 5 := hMinEqSl.trans hdMin5
  omega

/-- **Closes all `56/60` `kind = 101, d = 1` exact-degree slices (`46` `a = 0` + `10` `a = 1`)**
from the exact route predicate `siteDegree D v = env.p.degDMin` (which also forces
`env.p.degDMax = env.p.degDMin`). -/
theorem hD1_exact_deg_of_match
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {pi : Fin 20} {bi si : Nat} (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle} {pot : K4PotSlice}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun (bun.slices.getD si default) pot bFullOverride = some env)
    (hKind101 : bun.kind = 101) (hd1 : (bun.slices.getD si default).d = 1)
    (D : RadialStrictVoronoiCover 30 radius)
    (hExactDeg : ∀ v ∈ DeepSites D, siteDegree D v = env.p.degDMin) :
    (∀ v ∈ DeepSites D, env.p.degDMin ≤ siteDegree D v) ∧
    (∀ v ∈ DeepSites D, siteDegree D v ≤
      (if env.p.degDMax > 0 then env.p.degDMax else min env.c.K env.p.degCap)) := by
  have hwf := initSliceEnv_wf hcache hinit
  have hpEq := hwf.2.2.2.2.1
  have hPr := shardSliceProp_of_all all_20_degMin_and_d1_profile_ok hbi hdB hB hsi
  unfold checkDegMinAndD1Profile at hPr
  simp only [hd1, hKind101, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hPr
  have hMaxEq : env.p.degDMax = env.p.degDMin :=
    (congrArg (·.degDMax) hpEq).trans (hPr.1.symm.trans (congrArg (·.degDMin) hpEq).symm)
  have hPos : env.p.degDMax > 0 := by
    have : env.p.degDMin = (bun.slices.getD si default).degDMin := congrArg (·.degDMin) hpEq
    omega
  refine ⟨fun v hv => by rw [hExactDeg v hv], fun v hv => ?_⟩
  rw [ite_eq_left hPos, hMaxEq, hExactDeg v hv]

/-! ## Section 3: `useIntCore = 1` (`101` `a = 0` + `4` `a = 1` = `105` slices) -/

/-- Exact static profile verified across all `105/105` `useIntCore = 1` slices in `Part00..19`. -/
@[inline] def checkIntCoreSliceProfile (bun : K4RawBundle) (sl : K4RawSlice) : Bool :=
  if sl.useIc != 1 then true
  else
    decide (2 ≤ sl.d && sl.d ≤ 4) &&
    (if sl.a == 0 then sl.kOff == sl.sMin + 2 * sl.maxC2
     else sl.a == 1 && sl.kOff == 1 && sl.sMin == 1 && sl.maxC2 == 0 &&
          sl.icLe == 1 && sl.exclCore.isEmpty) &&
    (if sl.maxD4 == 0 then
       bun.kind == 101 && sl.e2 == 0 &&
       ((sl.B == 17 && sl.e1 == 2) || (sl.B == 18 && (sl.e1 == 2 || sl.e1 == 3)))
     else if sl.maxD4 == 1 then
       sl.e2 == 0 && ((sl.B == 16 && sl.e1 == 0) || (sl.B == 17 && sl.e1 == 1) ||
                      (sl.B == 18 && (sl.e1 == 0 || sl.e1 == 1)))
     else true) &&
    (if sl.twoD4AdjGe8 > 0 then
       sl.e2 == 0 && ((sl.B == 17 && (sl.e1 == 0 || sl.e1 == 1)) ||
                      (sl.B == 18 && (sl.e1 == 0 || sl.e1 == 1)))
     else true) &&
    (if sl.mTauMode != 0 then
       sl.mTauMode == 1 && sl.e1 == 1 && sl.e2 == 0 && sl.a == 0 && sl.maxC2 == 0 &&
       decide (2 * (sl.degCap - 3) ≤ sl.mAlphaArr.size)
     else true) &&
    (sl.exclCore.isEmpty || bun.kind == 102)

theorem all_20_intCore_profile_ok (i : Fin 20) :
    allIdx (k4BunPayloads i).size (fun bi =>
      match (k4BunPayloads i)[bi]? with
      | some p =>
        match p.decode with
        | some raw =>
          match decodeK4RawBundle raw with
          | some bun => allIdx bun.slices.size fun si =>
              checkIntCoreSliceProfile bun (bun.slices.getD si default)
          | none => false
        | none => false
      | none => false) = true := by
  have h : (List.finRange 20).all (fun j =>
      allIdx (k4BunPayloads j).size fun bi =>
        match (k4BunPayloads j)[bi]? with
        | some p =>
          match p.decode with
          | some raw =>
            match decodeK4RawBundle raw with
            | some bun => allIdx bun.slices.size fun si =>
                checkIntCoreSliceProfile bun (bun.slices.getD si default)
            | none => false
          | none => false
        | none => false) = true := by native_decide
  exact List.all_eq_true.mp h i (List.mem_finRange i)

def countIntCoreStats : (Nat × Nat) × Nat × Nat × Nat × Nat × Nat :=
  (List.finRange 20).foldl (init := ((0, 0), 0, 0, 0, 0, 0)) fun acc pi =>
    let bps := k4BunPayloads pi
    (List.range bps.size).foldl (init := acc) fun acc2 bi =>
      match bps[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
      | none => acc2
      | some bun =>
        (List.range bun.slices.size).foldl (init := acc2) fun ((c0, c1), md0, md1, adj, mt, ex) si =>
          let sl := bun.slices.getD si default
          if sl.useIc != 1 then ((c0, c1), md0, md1, adj, mt, ex)
          else
            ((if sl.a == 0 then c0 + 1 else c0, if sl.a == 1 then c1 + 1 else c1),
             if sl.maxD4 == 0 then md0 + 1 else md0,
             if sl.maxD4 == 1 then md1 + 1 else md1,
             if sl.twoD4AdjGe8 > 0 then adj + 1 else adj,
             if sl.mTauMode == 1 then mt + 1 else mt,
             if !sl.exclCore.isEmpty then ex + 1 else ex)

theorem exact_105_intCore_stats_ok :
    countIntCoreStats = ((101, 4), 11, 40, 30, 9, 23) := by
  native_decide

/-- **Closes all `11/11` `maxD4 = 0` `useIntCore = 1` slices unconditionally**
via `Frontend.Realization.deep_star_no_deg4_for_tight_ear_rows`. -/
theorem maxD4_zero_of_shard_and_cover
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {pi : Fin 20} {bi si : Nat} (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle} {pot : K4PotSlice}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun (bun.slices.getD si default) pot bFullOverride = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hMatch : MatchesK4Family D (materializeK4SliceCert env pi1 entries))
    (hIc : (bun.slices.getD si default).useIc = 1)
    (hMd0 : (bun.slices.getD si default).maxD4 = 0) :
    ((DeepSites D).filter fun v => siteDegree D v = 4).card = 0 := by
  have hwf := initSliceEnv_wf hcache hinit
  have hPr := shardSliceProp_of_all all_20_intCore_profile_ok hbi hdB hB hsi
  unfold checkIntCoreSliceProfile at hPr
  have hne : ((bun.slices.getD si default).useIc != 1) = false := by rw [hIc]; rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hMd0, beq_self_eq_true, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq] at hPr
  obtain ⟨⟨hk101, he20⟩, hBe1⟩ := hPr.1.1.1.2
  obtain ⟨hBEq, hE1Eq, hE2Eq⟩ := match_B_e1_e2_of_kind_101 hcache hinit hk101 hMatch
  have hClean := cleanSingleEarLayout_of_cover D hT (hE2Eq.trans he20)
  have hCase : (D.B = 16 ∧ singleEarCount D = 1) ∨ (D.B = 17 ∧ singleEarCount D = 2) ∨
      (D.B = 18 ∧ singleEarCount D = 2) ∨ (D.B = 18 ∧ singleEarCount D = 3) ∨
      (D.B = 19 ∧ singleEarCount D = 1) ∨ (D.B = 19 ∧ singleEarCount D = 2) := by
    rcases hBe1 with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
    · exact Or.inr (Or.inl ⟨hBEq.trans h1, hE1Eq.trans h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hBEq.trans h1, hE1Eq.trans h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hBEq.trans h1, hE1Eq.trans h2⟩)))
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun v hv => ?_)
  have hv' := Finset.mem_filter.mp hv
  exact deep_star_no_deg4_for_tight_ear_rows D hT hm30 hClean hCase v hv'.1 hv'.2

/-- **Closes all `5/40` `(B = 16, e1 = 0, d = 2)` `maxD4 = 1` slices unconditionally**
via `d2_deepSites_adjacent_of_cover` + `unconditional_b16_no_adjacent_deg4_deep`. -/
theorem maxD4_one_b16_d2_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB16 : D.B = 16) (hd2 : deepCount D = 2) :
    ((DeepSites D).filter fun v => siteDegree D v = 4).card ≤ 1 := by
  by_contra hgt
  have hlt1 : 1 < ((DeepSites D).filter fun v => siteDegree D v = 4).card := by omega
  obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.mp hlt1
  have h1 := Finset.mem_filter.mp hv₁
  have h2 := Finset.mem_filter.mp hv₂
  have hadj := d2_deepSites_adjacent_of_cover D hT hm30 hd2 h1.1 h2.1 hne
  exact unconditional_b16_no_adjacent_deg4_deep D hT hm30 hB16 h1.1 h2.1 hadj h1.2 h2.2

/-- **Closes the `mTau = true` sub-clause across all `9/9` `mTauMode = 1` `useIntCore = 1` slices**
whenever `r.taus` / `r.tVec` mirror `onlineDeepVKeyOf` / `deepDssCount` along `e: Fin d ≃ DeepSites D`. -/
theorem intCore_mAlpha_ok_of_vert_mem
    {D : RadialStrictVoronoiCover 30 radius} {env : SliceEnv}
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hMTau : env.p.mTauMode = 1)
    (hSizeOk : 2 * (env.p.degCap - 3) ≤ (materializeK4SliceCert env pi1 entries).mAlphaList.size)
    (hDegCap4 : 4 ≤ env.p.degCap)
    (r : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ICRow)
    (e : Fin (materializeK4SliceCert env pi1 entries).d ≃ DeepSites D)
    (hTausSz : r.taus.size = (materializeK4SliceCert env pi1 entries).d)
    (hVerts : ∀ i : Fin (materializeK4SliceCert env pi1 entries).d,
      r.taus.getD i.val default = onlineDeepVKeyOf D env.p env.c.d (e i).val ∧
      r.tVec.getD i.val 0 = deepDssCount D (e i).val ∧
      r.bVec.getD i.val 0 = deepBranchCount D (e i).val)
    (hTauMem : ∀ v ∈ DeepSites D, 1 ≤ deepDssCount D v →
      onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList)
    (hBrPos : ∀ v ∈ DeepSites D, 1 ≤ deepDssCount D v → 0 < deepBranchCount D v) :
    ∀ v ∈ DeepSites D, ∀ isXb0 : Bool,
      (if isXb0 then 2 else 1) ≤ deepDssCount D v →
      (onlineAutomatonSchema env entries).mAlphaIdxOf (onlineDeepTauOf D env v) isXb0 <
        (materializeK4SliceCert env pi1 entries).mAlphaList.size ∧
      mAlphaAdmissible env.p.degCap
        ((onlineAutomatonSchema env entries).mAlphaIdxOf (onlineDeepTauOf D env v) isXb0) r = true := by
  intro v hv isXb0 hDss
  have h1 : 1 ≤ deepDssCount D v := by cases isXb0 <;> simp at hDss <;> omega
  have hbPos : 0 < deepBranchCount D v := hBrPos v hv h1
  have hMem : onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList := hTauMem v hv h1
  have hGetTau : env.tauAll.getD (onlineDeepTauOf D env v) default =
      onlineDeepVKeyOf D env.p env.c.d v := by
    have hlt : onlineDeepTauOf D env v < env.tauAll.toList.length :=
      List.idxOf_lt_length_iff.mpr hMem
    have hltSz : onlineDeepTauOf D env v < env.tauAll.size := by simpa using hlt
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltSz, Option.getD_some,
      ← Array.getElem_toList]
    exact List.getElem_idxOf hlt
  have hVkEq : onlineDeepVKeyOf D env.p env.c.d v =
      mkV1 tD (min (siteDegree D v) env.p.degCap) := by
    unfold onlineDeepVKeyOf
    simp only [hbPos, or_true, ↓reduceIte]
    have hpart := DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deep_dss_run_n2_n3_on_cover D hv
    rw [hpart.2.2.1]
  have hDeg4 : 4 ≤ siteDegree D v := interior_degree_ge_four D (DeepSites_subset_interior D hv)
  have hMinLo : 4 ≤ min (siteDegree D v) env.p.degCap := le_min hDeg4 hDegCap4
  have hMinHi : min (siteDegree D v) env.p.degCap ≤ env.p.degCap := Nat.min_le_right _ _
  have hAiEq :
      (onlineAutomatonSchema env entries).mAlphaIdxOf (onlineDeepTauOf D env v) isXb0 =
      (min (siteDegree D v) env.p.degCap - 4) * 2 + (if isXb0 then 1 else 0) := by
    dsimp only [onlineAutomatonSchema]
    rw [hGetTau, hVkEq]
    unfold mAlphaIndex
    simp only [hMTau, mkV1, beq_self_eq_true,
      show 4 ≤ min (siteDegree D v) env.p.degCap from hMinLo,
      show min (siteDegree D v) env.p.degCap ≤ env.p.degCap from hMinHi,
      decide_true, Bool.and_self, ↓reduceIte]
  rw [hAiEq]
  refine ⟨by cases isXb0 <;> simp <;> omega, ?_⟩
  unfold mAlphaAdmissible
  refine List.any_eq_true.mpr ?_
  let i := e.symm ⟨v, hv⟩
  have hei : (e i).val = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)
  refine ⟨i.val, List.mem_range.mpr (by rw [hTausSz]; exact i.isLt), ?_⟩
  have hvi := hVerts i
  rw [hei] at hvi
  rw [hvi.1, hvi.2.1, hVkEq]
  simp only [mkV1, beq_self_eq_true, Bool.true_and]
  cases isXb0 <;> simp at hDss ⊢ <;> omega

/-- **Generic `intCore_domain` Constructor across all `105/105` `useIntCore = 1` slices**
(reduces `intCore_domain` directly to `r ∈ intCoreItems env`, `r.fv = (dddFaces D).card`,
`exclCoreTuples`, `dddFs` slot alignment, and `hTauMem` + `hSizeOk` for `mTau = true`). -/
theorem intCore_domain_of_item_mem
    {D : RadialStrictVoronoiCover 30 radius} {env : SliceEnv}
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hItem : (materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∃ (r : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ICRow) (e : Fin (materializeK4SliceCert env pi1 entries).d ≃ DeepSites D),
        r ∈ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.intCoreItems env ∧
        r.fv = (dddFaces D).card ∧
        r.toIntCoreTuple ∉ (materializeK4SliceCert env pi1 entries).exclCoreTuples ∧
        r.taus.size = (materializeK4SliceCert env pi1 entries).d ∧
        (∀ i : Fin (materializeK4SliceCert env pi1 entries).d,
          r.taus.getD i.val default = onlineDeepVKeyOf D env.p env.c.d (e i).val ∧
          r.tVec.getD i.val 0 = deepDssCount D (e i).val ∧
          r.bVec.getD i.val 0 = deepBranchCount D (e i).val) ∧
        r.dddFs.toList.map env.faceSlotOf =
          (dddFaces D).toList.map (onlineDddSlotOf D env) ∧
        ((materializeK4SliceCert env pi1 entries).mTau = true →
          ∀ v ∈ DeepSites D, 1 ≤ deepDssCount D v →
            onlineDeepVKeyOf D env.p env.c.d v ∈ env.tauAll.toList ∧
            0 < deepBranchCount D v ∧
            env.p.mTauMode = 1 ∧
            4 ≤ env.p.degCap ∧
            2 * (env.p.degCap - 3) ≤ (materializeK4SliceCert env pi1 entries).mAlphaList.size)) :
    (materializeK4SliceCert env pi1 entries).useIntCore = true →
      ∃ (r : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ICRow) (e : Fin (materializeK4SliceCert env pi1 entries).d ≃ DeepSites D),
        r ∈ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.intCoreItems env ∧
        r.fv = (dddFaces D).card ∧
        r.toIntCoreTuple ∉ (materializeK4SliceCert env pi1 entries).exclCoreTuples ∧
        (∀ i : Fin (materializeK4SliceCert env pi1 entries).d,
          r.taus.getD i.val default = onlineDeepVKeyOf D env.p env.c.d (e i).val ∧
          r.tVec.getD i.val 0 = deepDssCount D (e i).val ∧
          r.bVec.getD i.val 0 = deepBranchCount D (e i).val) ∧
        r.dddFs.toList.map env.faceSlotOf =
          (dddFaces D).toList.map (onlineDddSlotOf D env) ∧
        ((materializeK4SliceCert env pi1 entries).mTau = true → ∀ v ∈ DeepSites D, ∀ isXb0 : Bool,
          (if isXb0 then 2 else 1) ≤ deepDssCount D v →
          (onlineAutomatonSchema env entries).mAlphaIdxOf (onlineDeepTauOf D env v) isXb0 <
            (materializeK4SliceCert env pi1 entries).mAlphaList.size ∧
          mAlphaAdmissible env.p.degCap
            ((onlineAutomatonSchema env entries).mAlphaIdxOf (onlineDeepTauOf D env v) isXb0) r = true) := by
  intro hIc
  obtain ⟨r, e, hMem, hFv, hNotExcl, hTausSz, hVerts, hDdd, hMt⟩ := hItem hIc
  refine ⟨r, e, hMem, hFv, hNotExcl, hVerts, hDdd, fun hmTau v hv isXb0 hDss => ?_⟩
  have h1 : 1 ≤ deepDssCount D v := by cases isXb0 <;> simp at hDss <;> omega
  obtain ⟨hTauMem, hbPos, hMode1, hCap4, hSzOk⟩ := hMt hmTau v hv h1
  exact intCore_mAlpha_ok_of_vert_mem hMode1 hSzOk hCap4 r e hTausSz hVerts
    (fun w hw hw1 => (hMt hmTau w hw hw1).1) (fun w hw hw1 => (hMt hmTau w hw hw1).2.1) v hv isXb0 hDss

/-! ## Section 4: `factoredC6 = 1` (`65/65` `a = 0` slices, `e1 ∈ {0, 1, 2, 3}`, `e2 = 0`) -/

@[inline] def checkFc6SliceProfile (sl : K4RawSlice) : Bool :=
  if sl.factoredC6 != 1 then true
  else sl.a == 0 && sl.e2 == 0 && sl.maxC2 == 1 && decide (sl.e1 ≤ 3)

theorem all_20_fc6_profile_ok (i : Fin 20) :
    allIdx (k4BunPayloads i).size (fun bi =>
      match (k4BunPayloads i)[bi]? with
      | some p =>
        match p.decode with
        | some raw =>
          match decodeK4RawBundle raw with
          | some bun => allIdx bun.slices.size fun si =>
              checkFc6SliceProfile (bun.slices.getD si default)
          | none => false
        | none => false
      | none => false) = true := by
  have h : (List.finRange 20).all (fun j =>
      allIdx (k4BunPayloads j).size fun bi =>
        match (k4BunPayloads j)[bi]? with
        | some p =>
          match p.decode with
          | some raw =>
            match decodeK4RawBundle raw with
            | some bun => allIdx bun.slices.size fun si =>
                checkFc6SliceProfile (bun.slices.getD si default)
            | none => false
          | none => false
        | none => false) = true := by native_decide
  exact List.all_eq_true.mp h i (List.mem_finRange i)

def countFc6ByE1 : Nat × Nat × Nat × Nat × Nat :=
  (List.finRange 20).foldl (init := (0, 0, 0, 0, 0)) fun acc pi =>
    let bps := k4BunPayloads pi
    (List.range bps.size).foldl (init := acc) fun acc2 bi =>
      match bps[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
      | none => acc2
      | some bun =>
        (List.range bun.slices.size).foldl (init := acc2) fun (c0, c1, c2, c3, cO) si =>
          let sl := bun.slices.getD si default
          if sl.factoredC6 != 1 then (c0, c1, c2, c3, cO)
          else match sl.e1 with
            | 0 => (c0 + 1, c1, c2, c3, cO)
            | 1 => (c0, c1 + 1, c2, c3, cO)
            | 2 => (c0, c1, c2 + 1, c3, cO)
            | 3 => (c0, c1, c2, c3 + 1, cO)
            | _ => (c0, c1, c2, c3, cO + 1)

theorem exact_65_fc6_dist_ok : countFc6ByE1 = (24, 18, 19, 4, 0) := by native_decide

/-- Clean re-export of `FlowDuality.SliceParams.fc6_weights_ok_of_checkFc6AllEarCutWords`
discharging the exact `hFc6` argument of `FlowDuality.OneCapGeometry.k4A0FiniteCutoffs_of_reduced`
for all `65/65` `factoredC6 = 1, a = 0` slices (`e1 ∈ {0, 1, 2, 3}`, `e2 = 0`). -/
theorem fc6_weights_ok_of_shard_check
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {pi : Fin 20} {bi si : Nat} (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle} {pot : K4PotSlice}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size)
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun (bun.slices.getD si default) pot bFullOverride = some env)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    {D : RadialStrictVoronoiCover 30 radius}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hFac : env.p.factoredC6 = 1)
    (hCheck : checkFc6AllEarCutWords env entries = true)
    (hDomMem : ∀ j : Fin CD.R, match CD.step j with
      | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ _ =>
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DPState.ofShellSig (CD.core_sig j),
           DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DPState.ofShellSig (CD.core_sig (finRotate CD.R j)),
           orient, gT, gM) ∈ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ear2DomainItems env ∧
          gT + gM + 2 ≤ (materializeK4SliceCert env pi1 entries).B0
      | _ => True) :
    env.p.factoredC6 = 1 → (materializeK4SliceCert env pi1 entries).maxC2 = true →
      ∀ j : Fin CD.R,
      match CD.step j with
      | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ fanB =>
          let s1 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DPState.ofShellSig (CD.core_sig j)
          let s2 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
          let ck := fanB.map fun i => DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.blockCutKind (E.blocks i)
          let pL := DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cutPairAt E (CD.stepStartPos j)
          let pR := DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cutPairAt E (CD.coreStartPos (finRotate CD.R j))
          let cb := fanB.map fun i => decide (DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.blockCutKind (E.blocks i) ≠ .ord)
          ∃ (idx : Nat) (hidx : idx < entries.length),
            let ent := entries[idx]'hidx
            ent.s1 = s1 ∧ ent.s2 = s2 ∧ ent.orient = orient ∧ ent.gT = gT ∧ ent.gM = gM ∧
            ent.pLi = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.pairIdxOf env.c.pairs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair pL) ∧
            ent.pRi = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.pairIdxOf env.c.pairs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cutPairToPair pR) ∧
            (∀ t < gT + gM,
              let bp := if t == 0 then (if pL.1 then 1 else 0)
                        else (if cb.getD (t - 1) false then 1 else 0)
              let bn := if t + 1 < gT + gM then (if cb.getD (t + 1) false then 1 else 0)
                        else (if pR.2 then 1 else 0)
              ((materializeK4SliceCert env pi1 entries).fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg <
                DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6GetW ent.edgeW t (ck.getD t .ord).toNat bp bn
                  (((materializeK4SliceCert env pi1 entries).fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg * 2))
      | _ => True := by
  intro hf _
  have hwf := initSliceEnv_wf hcache hinit
  have hPr := shardSliceProp_of_all all_20_fc6_profile_ok hbi hdB hB hsi
  unfold checkFc6SliceProfile at hPr
  have hfacSl : (bun.slices.getD si default).factoredC6 = 1 :=
    (congrArg (·.factoredC6) hwf.2.2.2.2.1).symm.trans hFac
  have hne : ((bun.slices.getD si default).factoredC6 != 1) = false := by rw [hfacSl]; rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hPr
  have haZ : env.c.a = 0 := hwf.2.2.2.2.2.2.2.2.2.2.1.trans hPr.1.1.1
  have he2Z : env.c.e2 = 0 := hwf.2.2.2.2.2.2.2.2.2.2.2.1.trans hPr.1.1.2
  have hMaxC2 : env.c.maxC2 = true := by
    have hmc := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hmc, hPr.1.2]; rfl
  intro j
  have h := fc6_weights_ok_of_checkFc6AllEarCutWords E CD he2Z haZ hMaxC2 hFac hCheck
    (fun k => by have hk := hDomMem k; cases hst : CD.step k <;> rw [hst] at hk <;> exact hk) hf j
  cases hst : CD.step j <;> rw [hst] at h <;> exact h

end DiskCovering.N30.Lower.Residual.FlowDuality.Cutoffs
