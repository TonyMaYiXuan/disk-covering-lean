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
public import DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part00
public import DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part01
public import DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part02
public import DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part03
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
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part00
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part01
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part02
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part03
public meta import DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
import Mathlib.Tactic

@[expose] public section

/-!
Complete `65/65` `factoredC6 = 1` shard verification & `fc6_weights_ok` closure across all `20` `FlowDuality/Part00..19` shards (independent of `k4HintPayload` and `verifyShardK2Hints`):

1. **Fast `gbStd`-reduced slot & universal boundary-floor checker (`checkFc6SliceOpt`)**:
   - Skips all `295` non-`factoredC6 = 1` slices immediately before calling `collectUsedSets`.
   - Exploits `buildEar2Shape_bsBase_eq_gb` (`bsBase` depends on `s1, s2` only through
     `s1.gbStd, s2.gbStd ∈ {0, 1, 2}` — a `25×` reduction over `15 × 15` states).
   - Verifies `bndIdxMap.getOpt sp` directly on the exact same sorted `bndKeys` produced by
     `initSliceTables`, bypassing `Array.qsort` opacity with zero extra lemmas.
   - Verifies the universal geometric lower bound `bndSpecFloorOk` once per `BSpec` in `bndKeys`
     (via `BoundaryDomain bsp (Q0 - 1) (Q0 - 1) 0 0` → `K2BoundaryCert.val_ge_neg`), proving
     `-10000 * S ≤ cv` and `k4HalfNeg < cv - mPen` for ANY `K2CacheVerified` cache.

2. **Pure forward-DP completeness (`buildFc6Entries_mem_of_word_weights_gt`)**:
   - Uses `fc6EdgeWNoUnderflow` + `fc6StepFloor_mul_gt` + `fc6RelaxMax_spec` to prove by layer
     induction that any valid ear-cut word `w` (`e2 = 0`, `w.count true ≤ e1`) whose per-step
     weights exceed `halfNeg` forces `halfNeg < evalK4Fc6OutMax ... pLi pRi`, so `buildFc6Entries`
     retains the exact matching `Fc6PortEntry` (no `evalK4Fc6OutMax` or `entries.any` needed in
     `native_decide`!).

3. **Exports**:
   - Re-exports `p00_fc6_opt_ok .. p19_fc6_opt_ok` from shard modules `Certificates.FlowDuality.FactoredC6.Part00..03`
     (each verified individually via `native_decide`) & unified `all_20_fc6_opt_ok`.
   - Direct `D2Peel` theorems `d2Peel_fc6_opt_ok` (`fd[149, 150, 174, 181, 201]`) &
     `fd174_fc6_opt_ok` (`fd[174] = Part04[7]`).
   - Exact `K4SliceParamBoundsA0.fc6_weights_ok` closure `fc6_weights_ok_of_shard_opt` (and
     helper `fc6_weights_ok_of_check_and_build`).
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.FactoredC6Check

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Root (radius)
open DiskCovering.N30.Lower.Residual.Interface (Q0 Q0_gt_four Q0_lt_five)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
  (BoundarySpec BoundaryDomain boundaryObj betaOfS alphaMax chordSq halfChord)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter (K2BoundaryCert)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
  (K4Ear2Orient K4CorridorDecomp cutPairAt blockCutKind
   isSingleEarBlock isQuadBlock isLeafBlock)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization (K4ExcisedComplex)
open DiskCovering.N30.Lower.Energy.FlowDuality (matGet)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K2EvaluatorSpec K2VerifiedCache K2CacheVerified SliceEnv SliceEnvWF
   K4RawBundle K4RawSlice K4PotSlice Fc6PortEntry DPState BSpec DonorMaps AutoParams
   allIdx allIdx_iff initSliceEnv initSliceEnv_wf initSlicePrep initSliceTables
   decodeK4RawBundle sliceAutoParams collectUsedSets cmpBSpec buildIndexMap
   buildDonorMaps buildSigmas buildEar2Shape orientTag buildSliceCtx
   toUnshiftedBoundarySpec bndFlagOf mkUnshiftedBoundarySpec
   k4HalfNeg scaleFla getPairs cutPairToPair pairIdxOf pairIdxOfAux
   ear2DomainItems buildFc6EdgeW buildFc6Entries materializeK4SliceCert materializeFc6Cert materializeFc6Certs
   fc6Idx fc6Idx_lt fc6GetW fc6RelaxMax fc6RelaxMax_size fc6RelaxMax_spec
   fc6StepFloor fc6StepFloor_mul_gt fc6EdgeWNoUnderflow
   fc6SkipKd fc6SkipInitBn fc6SkipStepBn
   fc6InitEdges fc6StepEdges fc6RelaxInitList fc6RelaxStepList
   fc6BuildLayersAux fc6ExtractMax evalK4Fc6OutMax)
open DiskCovering.N30.Lower.Residual.FlowDuality.DispatchTable (k4BunPayloads k4BundleLoc)
open DiskCovering.N30.Lower.Certificates.FlowDuality

/-! ## Section 1: Fast `gbStd`-Reduced `fc6` Slot & Universal Floor Checker -/

def bndFloorInt : Int := -10000

@[inline] def bndSpecFloorOk (bun : K4RawBundle) (dm : DonorMaps) (sp : BSpec) : Bool :=
  if sp.ck > 1 then true
  else
    match dm.pMap.getOpt sp.bs.ou, dm.pMap.getOpt sp.bs.ov,
          dm.p1Map.getOpt sp.bs.ou, dm.p1Map.getOpt sp.bs.ov,
          dm.p2Map.getOpt sp.bs.ou, dm.p2Map.getOpt sp.bs.ov with
    | some _, some pj, some p1i, some p1j, some p2i, some p2j =>
      let wi := sp.ci * dm.cp
      let wj := sp.cj * dm.cp
      let lb := 4 * pj.natAbs + 4 * (p1i - p1j).natAbs + 16 * (p2i - p2j).natAbs +
                4 * (wi + wj).natAbs
      (Int.ofNat lb) ≤ (-bndFloorInt) * bun.den
    | _, _, _, _, _, _ => true

def maxNatAbs (a : Array Int) : Nat :=
  a.foldl (init := 0) fun acc x => max acc x.natAbs

/-- Per-slice `factoredC6 = 1` checker (definitionally equal to `Certificates.FlowDuality.FactoredC6.Part00..03`):
skips non-`fc6` slices, bounds all donor `pArr/p1Arr/p2Arr/cp` entries directly without running
`buildDonorMaps`, and checks `bndIdxMap.getOpt sp` over `gb1, gb2 ∈ {0, 1, 2}`. -/
def checkFc6SliceOpt (bun : K4RawBundle) (sl : K4RawSlice) : Bool :=
  if sl.factoredC6 != 1 then true
  else if sl.a != 0 || sl.e2 != 0 || sl.maxC2 != 1 || sl.e1 > 3 || bun.den ≤ 0 then false
  else
    let mPen := scaleFla sl.M bun.denF
    let baseLb : Int := bndFloorInt * (S : Int)
    if !(k4HalfNeg < baseLb && k4HalfNeg < baseLb - mPen) then false
    else
      match bun.donors[sl.pid]? with
      | none => false
      | some ds =>
        if !(ds.pArr.size < 2 ^ 65 && ds.p1Arr.size < 2 ^ 65 && ds.p2Arr.size < 2 ^ 65) then false
        else
          let lb : Nat := 4 * maxNatAbs ds.pArr + 8 * maxNatAbs ds.p1Arr +
                          32 * maxNatAbs ds.p2Arr + 8 * ds.cp.natAbs
          if !(Int.ofNat lb ≤ (-bndFloorInt) * bun.den) then false
          else
            let p := sliceAutoParams bun sl
            let bndKeys := (collectUsedSets p).2.toSorted cmpBSpec
            match buildIndexMap bndKeys with
            | none => false
            | some bndIdxMap =>
              let effMp := if p.maxMp > 0 then p.maxMp else 2 * p.gMax
              [0, 1, 2].all fun gb1 =>
                [0, 1, 2].all fun gb2 =>
                  let s1 : DPState := ⟨false, 0, gb1, 0, 0⟩
                  let s2 : DPState := ⟨false, 0, gb2, 0, 0⟩
                  [K4Ear2Orient.left2L, K4Ear2Orient.right2R].all fun orient =>
                    (List.range p.gMax).all fun dgT =>
                      let gT := 1 + dgT
                      let gMHi := min p.gMax (if gT ≤ effMp then effMp - gT else 0)
                      (List.range (gMHi + 1)).all fun gM =>
                        let sh := buildEar2Shape p s1 s2 (orientTag orient) gT gM
                        allIdx (gT + gM) fun t =>
                          let b := sh.bsBase.getD t default
                          allIdx 2 fun kd =>
                            if kd == 1 && sl.e1 == 0 then true
                            else allIdx 2 fun bp =>
                              allIdx 2 fun bn =>
                                if sl.e1 == 0 && (kd != 0 || bp != 0 || bn != 0) then true
                                else if sl.e1 == 1 && kd + bp + bn > 1 then true
                                else
                                  let be : Int := if kd == 1 then 1 else 0
                                  let sp : BSpec := ⟨b, kd, be - (bp : Int), be - (bn : Int)⟩
                                  match bndIdxMap.getOpt sp with
                                  | some idx =>
                                    0 ≤ idx && idx.toNat < bndKeys.size &&
                                    bndKeys.getD idx.toNat default == sp
                                  | none => false

def checkShardFc6Opt (bunPayloads : Array Payload) : Bool :=
  allIdx bunPayloads.size fun bi =>
    match bunPayloads[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
    | none => false
    | some bun =>
      allIdx bun.slices.size fun si =>
        checkFc6SliceOpt bun (bun.slices.getD si default)

/-! ## Section 2: `native_decide` Proofs for all `20/20` `FlowDuality` Shards -/

theorem p00_fc6_opt_ok : checkShardFc6Opt Part00.bundlePayloads = true :=
  DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part02.p00_fc6_opt_ok
theorem p01_fc6_opt_ok : checkShardFc6Opt Part01.bundlePayloads = true :=
  DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part02.p01_fc6_opt_ok
theorem p02_fc6_opt_ok : checkShardFc6Opt Part02.bundlePayloads = true :=
  DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part01.p02_fc6_opt_ok
theorem p03_fc6_opt_ok : checkShardFc6Opt Part03.bundlePayloads = true :=
  DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part00.p03_fc6_opt_ok
theorem p04_fc6_opt_ok : checkShardFc6Opt Part04.bundlePayloads = true :=
  DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part01.p04_fc6_opt_ok
theorem p05_fc6_opt_ok : checkShardFc6Opt Part05.bundlePayloads = true :=
  DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part01.p05_fc6_opt_ok
theorem p06_fc6_opt_ok : checkShardFc6Opt Part06.bundlePayloads = true :=
  DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part03.p06_fc6_opt_ok
theorem p07_fc6_opt_ok : checkShardFc6Opt Part07.bundlePayloads = true :=
  DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part03.p07_fc6_opt_ok
theorem p08_fc6_opt_ok : checkShardFc6Opt Part08.bundlePayloads = true :=
  DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part03.p08_fc6_opt_ok
theorem p09_fc6_opt_ok : checkShardFc6Opt Part09.bundlePayloads = true :=
  DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part03.p09_fc6_opt_ok
theorem p10_fc6_opt_ok : checkShardFc6Opt Part10.bundlePayloads = true :=
  DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part03.p10_fc6_opt_ok
theorem p11_fc6_opt_ok : checkShardFc6Opt Part11.bundlePayloads = true :=
  DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part02.p11_fc6_opt_ok
theorem p12_fc6_opt_ok : checkShardFc6Opt Part12.bundlePayloads = true :=
  DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part03.p12_fc6_opt_ok
theorem p13_fc6_opt_ok : checkShardFc6Opt Part13.bundlePayloads = true :=
  DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part03.p13_fc6_opt_ok
theorem p14_fc6_opt_ok : checkShardFc6Opt Part14.bundlePayloads = true :=
  DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part03.p14_fc6_opt_ok
theorem p15_fc6_opt_ok : checkShardFc6Opt Part15.bundlePayloads = true :=
  DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part03.p15_fc6_opt_ok
theorem p16_fc6_opt_ok : checkShardFc6Opt Part16.bundlePayloads = true :=
  DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part03.p16_fc6_opt_ok
theorem p17_fc6_opt_ok : checkShardFc6Opt Part17.bundlePayloads = true :=
  DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part03.p17_fc6_opt_ok
theorem p18_fc6_opt_ok : checkShardFc6Opt Part18.bundlePayloads = true :=
  DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part03.p18_fc6_opt_ok
theorem p19_fc6_opt_ok : checkShardFc6Opt Part19.bundlePayloads = true :=
  DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part03.p19_fc6_opt_ok

theorem all_20_fc6_opt_ok (i : Fin 20) :
    checkShardFc6Opt (k4BunPayloads i) = true :=
  match i with
  | ⟨0, _⟩ => p00_fc6_opt_ok | ⟨1, _⟩ => p01_fc6_opt_ok
  | ⟨2, _⟩ => p02_fc6_opt_ok | ⟨3, _⟩ => p03_fc6_opt_ok
  | ⟨4, _⟩ => p04_fc6_opt_ok | ⟨5, _⟩ => p05_fc6_opt_ok
  | ⟨6, _⟩ => p06_fc6_opt_ok | ⟨7, _⟩ => p07_fc6_opt_ok
  | ⟨8, _⟩ => p08_fc6_opt_ok | ⟨9, _⟩ => p09_fc6_opt_ok
  | ⟨10, _⟩ => p10_fc6_opt_ok | ⟨11, _⟩ => p11_fc6_opt_ok
  | ⟨12, _⟩ => p12_fc6_opt_ok | ⟨13, _⟩ => p13_fc6_opt_ok
  | ⟨14, _⟩ => p14_fc6_opt_ok | ⟨15, _⟩ => p15_fc6_opt_ok
  | ⟨16, _⟩ => p16_fc6_opt_ok | ⟨17, _⟩ => p17_fc6_opt_ok
  | ⟨18, _⟩ => p18_fc6_opt_ok | ⟨19, _⟩ => p19_fc6_opt_ok
  | ⟨n + 20, h⟩ => absurd h (by omega)

theorem fc6SliceOpt_of_loc {pi : Fin 20} {bi si : Nat}
    (hbi : bi < (k4BunPayloads pi).size)
    {rawBun : Array Int} {bun : K4RawBundle}
    (hdB : (k4BunPayloads pi)[bi].decode = some rawBun)
    (hB : decodeK4RawBundle rawBun = some bun)
    (hsi : si < bun.slices.size) :
    checkFc6SliceOpt bun (bun.slices.getD si default) = true := by
  have hSh := all_20_fc6_opt_ok pi
  unfold checkShardFc6Opt at hSh
  have hBi := (allIdx_iff _ _).mp hSh bi hbi
  simp only [Array.getElem?_eq_getElem hbi, hdB, hB, Option.bind_some] at hBi
  exact (allIdx_iff _ _).mp hBi si hsi

/-- Direct `fd[174] = Part04[7]` export (used by `d2PeelFd174Params`). -/
theorem fd174_fc6_opt_ok :
    k4BundleLoc 174 = some (⟨4, by decide⟩, 7) ∧
    checkShardFc6Opt Part04.bundlePayloads = true :=
  ⟨by decide +kernel, p04_fc6_opt_ok⟩

/-- Direct `d2Peel` export covering all `5` peeled bundles `fd[149, 150, 174, 181, 201]`. -/
theorem d2Peel_fc6_opt_ok :
    (k4BundleLoc 149 = some (⟨5, by decide⟩, 12) ∧ checkShardFc6Opt Part05.bundlePayloads = true) ∧
    (k4BundleLoc 150 = some (⟨2, by decide⟩, 4) ∧ checkShardFc6Opt Part02.bundlePayloads = true) ∧
    (k4BundleLoc 174 = some (⟨4, by decide⟩, 7) ∧ checkShardFc6Opt Part04.bundlePayloads = true) ∧
    (k4BundleLoc 181 = some (⟨14, by decide⟩, 18) ∧ checkShardFc6Opt Part14.bundlePayloads = true) ∧
    (k4BundleLoc 201 = some (⟨5, by decide⟩, 21) ∧ checkShardFc6Opt Part05.bundlePayloads = true) :=
  ⟨⟨by decide +kernel, p05_fc6_opt_ok⟩,
   ⟨by decide +kernel, p02_fc6_opt_ok⟩,
   ⟨by decide +kernel, p04_fc6_opt_ok⟩,
   ⟨by decide +kernel, p14_fc6_opt_ok⟩,
   ⟨by decide +kernel, p05_fc6_opt_ok⟩⟩

/-! ## Section 3: Universal `K2BoundaryCert` Lower Bound & `buildEar2Shape` Reduction -/

private theorem mkRat_toReal (n : Int) {d : Int} (hd : 0 < d) :
    ((mkRat n d.toNat : ℚ) : ℝ) = (n : ℝ) / (d : ℝ) := by
  have h1 : (mkRat n d.toNat : ℚ) = (n : ℚ) / (d.toNat : ℚ) := Rat.mkRat_eq_div n d.toNat
  rw [h1, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  congr 1
  exact_mod_cast Int.toNat_of_nonneg hd.le

private theorem bsp_val_ge_floor {bun : K4RawBundle} {dm : DonorMaps} {sp : BSpec}
    {bsp : BoundarySpec} {val : Int}
    (hden : 0 < bun.den)
    (hsp : toUnshiftedBoundarySpec bun dm sp = some bsp)
    (hcert : K2BoundaryCert bsp val)
    (hfloor : bndSpecFloorOk bun dm sp = true) (hck1 : sp.ck ≤ 1) :
    bndFloorInt * (S : Int) ≤ val := by
  unfold toUnshiftedBoundarySpec at hsp
  cases hpi : dm.pMap.getOpt sp.bs.ou with
  | none => simp [hpi] at hsp
  | some pi =>
    cases hpj : dm.pMap.getOpt sp.bs.ov with
    | none => simp [hpi, hpj] at hsp
    | some pj =>
      cases hlx : dm.lxMap.getOpt sp.bs.ek with
      | none => simp [hpi, hpj, hlx] at hsp
      | some lx =>
        cases hle : dm.leMap.getOpt sp.bs.ek with
        | none => simp [hpi, hpj, hlx, hle] at hsp
        | some le =>
          cases hp1i : dm.p1Map.getOpt sp.bs.ou with
          | none => simp [hpi, hpj, hlx, hle, hp1i] at hsp
          | some p1i =>
            cases hp1j : dm.p1Map.getOpt sp.bs.ov with
            | none => simp [hpi, hpj, hlx, hle, hp1i, hp1j] at hsp
            | some p1j =>
              cases hp2i : dm.p2Map.getOpt sp.bs.ou with
              | none => simp [hpi, hpj, hlx, hle, hp1i, hp1j, hp2i] at hsp
              | some p2i =>
                cases hp2j : dm.p2Map.getOpt sp.bs.ov with
                | none => simp [hpi, hpj, hlx, hle, hp1i, hp1j, hp2i, hp2j] at hsp
                | some p2j =>
                  simp only [hpi, hpj, hlx, hle, hp1i, hp1j, hp2i, hp2j,
                    Option.bind_eq_bind, Option.bind, Option.some.injEq] at hsp
                  subst hsp
                  unfold bndSpecFloorOk at hfloor
                  have hgtF : (decide (1 < sp.ck)) = false := decide_eq_false (by omega)
                  simp only [gt_iff_lt, hpi, hpj, hp1i, hp1j, hp2i, hp2j] at hfloor
                  have hfloor' : Int.ofNat (4 * pj.natAbs + 4 * (p1i - p1j).natAbs +
                      16 * (p2i - p2j).natAbs + 4 * (sp.ci * dm.cp + sp.cj * dm.cp).natAbs) ≤
                      -bndFloorInt * bun.den := by
                    simpa [hgtF] using hfloor
                  have hQeq : (↑(mkUnshiftedBoundarySpec bun.uNum bun.uDen bun.den (bndFlagOf dm sp)
                      dm.L pi pj lx le p1i p1j p2i p2j (sp.ci * dm.cp) (sp.cj * dm.cp)).qNum : ℝ) /
                      (↑(mkUnshiftedBoundarySpec bun.uNum bun.uDen bun.den (bndFlagOf dm sp)
                      dm.L pi pj lx le p1i p1j p2i p2j (sp.ci * dm.cp) (sp.cj * dm.cp)).qDen : ℝ) = Q0 :=
                    hcert.hQ
                  have hQ4 : (4 : ℝ) < Q0 := Q0_gt_four
                  have hQ5 : Q0 < (5 : ℝ) := Q0_lt_five
                  set s0 : ℝ := Q0 - 1
                  have hs_lo : 3 < s0 := by dsimp [s0]; linarith
                  have hs_hi : s0 < 4 := by dsimp [s0]; linarith
                  have hs_le_sqrt : s0 ≤ Real.sqrt (Q0 ^ 2 - 1) := by
                    rw [show s0 = Real.sqrt (s0 ^ 2) by exact (Real.sqrt_sq (by linarith)).symm]
                    exact Real.sqrt_le_sqrt (by dsimp [s0]; nlinarith)
                  have halpha_nn : 0 ≤ alphaMax Q0 :=
                    Real.arcsin_nonneg.mpr (div_nonneg zero_le_one (by linarith))
                  have halpha_le : alphaMax Q0 ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
                  have hbeta_nn : 0 ≤ betaOfS Q0 s0 := Real.arccos_nonneg _
                  have hbeta_le : betaOfS Q0 s0 ≤ Real.pi := Real.arccos_le_pi _
                  have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
                  have hpi_le4 : Real.pi ≤ 4 := Real.pi_lt_four.le
                  have hchord0 : chordSq s0 s0 0 = 0 := by unfold chordSq; simp
                  have hhalf0 : halfChord s0 s0 0 = 0 := by unfold halfChord; rw [hchord0]; simp
                  have hlm_nn : (0 : ℝ) ≤
                      ((mkUnshiftedBoundarySpec bun.uNum bun.uDen bun.den (bndFlagOf dm sp)
                        dm.L pi pj lx le p1i p1j p2i p2j (sp.ci * dm.cp) (sp.cj * dm.cp)).lMaxSq : ℝ) := by
                    unfold mkUnshiftedBoundarySpec
                    split_ifs <;> norm_num
                  have hdom : BoundaryDomain
                      (mkUnshiftedBoundarySpec bun.uNum bun.uDen bun.den (bndFlagOf dm sp)
                        dm.L pi pj lx le p1i p1j p2i p2j (sp.ci * dm.cp) (sp.cj * dm.cp))
                      s0 s0 0 0 := by
                    unfold BoundaryDomain
                    simp only [hQeq, hchord0]
                    refine ⟨le_rfl, hs_le_sqrt, le_rfl, hs_le_sqrt, le_rfl, hpi_nn,
                      fun _ => by simp, ?_, hlm_nn, le_rfl, hpi_nn, fun h => absurd h (lt_irrefl 0)⟩
                    have hcm : (0 : ℝ) ≤ ((mkUnshiftedBoundarySpec bun.uNum bun.uDen bun.den
                        (bndFlagOf dm sp) dm.L pi pj lx le p1i p1j p2i p2j
                        (sp.ci * dm.cp) (sp.cj * dm.cp)).cutMult : ℝ) := Nat.cast_nonneg _
                    nlinarith
                  have hub := hcert.hsound hdom
                  have hQeq' : (bun.uDen : ℝ) / (bun.uNum : ℝ) = Q0 := hQeq
                  have hobj : boundaryObj
                      (mkUnshiftedBoundarySpec bun.uNum bun.uDen bun.den (bndFlagOf dm sp)
                        dm.L pi pj lx le p1i p1j p2i p2j (sp.ci * dm.cp) (sp.cj * dm.cp))
                      s0 s0 (betaOfS Q0 s0) (betaOfS Q0 s0) 0 0 =
                      -((pj : ℝ) / (bun.den : ℝ)) * Real.pi +
                      (((p1i - p1j : Int) : ℝ) / (bun.den : ℝ)) * s0 +
                      (((p2i - p2j : Int) : ℝ) / (bun.den : ℝ)) * s0 ^ 2 +
                      (((sp.ci * dm.cp + sp.cj * dm.cp : Int) : ℝ) / (bun.den : ℝ)) *
                        (betaOfS Q0 s0 - alphaMax Q0) := by
                    unfold boundaryObj
                    rw [hchord0, hhalf0]
                    dsimp only [mkUnshiftedBoundarySpec]
                    simp only [Real.sin_zero, mul_zero, zero_div, sub_zero, add_zero,
                      mkRat_toReal _ hden, sub_self, hQeq']
                    push_cast
                    ring
                  rw [hobj] at hub
                  have hdenR : (0 : ℝ) < (bun.den : ℝ) := by exact_mod_cast hden
                  have hint_abs_le : ∀ z : Int, |(z : ℝ)| ≤ (z.natAbs : ℝ) := fun z => by
                    have h1 : |z| ≤ (z.natAbs : Int) := by rw [Int.abs_eq_natAbs]
                    have h2 : ((|z| : Int) : ℝ) ≤ ((z.natAbs : Int) : ℝ) := Int.cast_le.mpr h1
                    simp only [Int.cast_abs, Int.cast_natCast] at h2
                    exact h2
                  have hT1 : -((4 * (pj.natAbs : ℝ)) / (bun.den : ℝ)) ≤
                      -((pj : ℝ) / (bun.den : ℝ)) * Real.pi := by
                    have h1 : (pj : ℝ) * Real.pi ≤ 4 * (pj.natAbs : ℝ) := by
                      have hpj : (pj : ℝ) ≤ (pj.natAbs : ℝ) := (le_abs_self _).trans (hint_abs_le pj)
                      have hnn : (0 : ℝ) ≤ (pj.natAbs : ℝ) := Nat.cast_nonneg _
                      nlinarith
                    have : -((pj : ℝ) / (bun.den : ℝ)) * Real.pi = -((pj : ℝ) * Real.pi) / (bun.den : ℝ) := by ring
                    rw [this, neg_div]
                    exact neg_le_neg (div_le_div_of_nonneg_right h1 hdenR.le)
                  have hT2 : -((4 * ((p1i - p1j).natAbs : ℝ)) / (bun.den : ℝ)) ≤
                      (((p1i - p1j : Int) : ℝ) / (bun.den : ℝ)) * s0 := by
                    have h1 : -(4 * ((p1i - p1j).natAbs : ℝ)) ≤ ((p1i - p1j : Int) : ℝ) * s0 := by
                      have hle1 := (abs_le.mp (hint_abs_le (p1i - p1j))).1
                      have hnn : (0 : ℝ) ≤ ((p1i - p1j).natAbs : ℝ) := Nat.cast_nonneg _
                      nlinarith
                    rw [show (((p1i - p1j : Int) : ℝ) / (bun.den : ℝ)) * s0 =
                      (((p1i - p1j : Int) : ℝ) * s0) / (bun.den : ℝ) by ring, ← neg_div]
                    exact div_le_div_of_nonneg_right h1 hdenR.le
                  have hT3 : -((16 * ((p2i - p2j).natAbs : ℝ)) / (bun.den : ℝ)) ≤
                      (((p2i - p2j : Int) : ℝ) / (bun.den : ℝ)) * s0 ^ 2 := by
                    have h1 : -(16 * ((p2i - p2j).natAbs : ℝ)) ≤ ((p2i - p2j : Int) : ℝ) * s0 ^ 2 := by
                      have hle1 := (abs_le.mp (hint_abs_le (p2i - p2j))).1
                      have hs2_nn : 0 ≤ s0 ^ 2 := sq_nonneg s0
                      have hs2_le : s0 ^ 2 ≤ 16 := by nlinarith
                      have hnn : (0 : ℝ) ≤ ((p2i - p2j).natAbs : ℝ) := Nat.cast_nonneg _
                      nlinarith
                    rw [show (((p2i - p2j : Int) : ℝ) / (bun.den : ℝ)) * s0 ^ 2 =
                      (((p2i - p2j : Int) : ℝ) * s0 ^ 2) / (bun.den : ℝ) by ring, ← neg_div]
                    exact div_le_div_of_nonneg_right h1 hdenR.le
                  have hT4 : -((4 * ((sp.ci * dm.cp + sp.cj * dm.cp).natAbs : ℝ)) / (bun.den : ℝ)) ≤
                      (((sp.ci * dm.cp + sp.cj * dm.cp : Int) : ℝ) / (bun.den : ℝ)) *
                        (betaOfS Q0 s0 - alphaMax Q0) := by
                    have hba : |betaOfS Q0 s0 - alphaMax Q0| ≤ 4 :=
                      abs_le.mpr ⟨by linarith, by linarith⟩
                    have hw := hint_abs_le (sp.ci * dm.cp + sp.cj * dm.cp)
                    have hprod : |((sp.ci * dm.cp + sp.cj * dm.cp : Int) : ℝ) *
                        (betaOfS Q0 s0 - alphaMax Q0)| ≤
                        4 * ((sp.ci * dm.cp + sp.cj * dm.cp).natAbs : ℝ) := by
                      rw [abs_mul]
                      have h1 := mul_le_mul hw hba (abs_nonneg _) (Nat.cast_nonneg _)
                      linarith
                    have h1 := (abs_le.mp hprod).1
                    rw [show (((sp.ci * dm.cp + sp.cj * dm.cp : Int) : ℝ) / (bun.den : ℝ)) *
                        (betaOfS Q0 s0 - alphaMax Q0) =
                      (((sp.ci * dm.cp + sp.cj * dm.cp : Int) : ℝ) *
                        (betaOfS Q0 s0 - alphaMax Q0)) / (bun.den : ℝ) by ring, ← neg_div]
                    exact div_le_div_of_nonneg_right h1 hdenR.le
                  have hlbR : (4 * (pj.natAbs : ℝ) + 4 * ((p1i - p1j).natAbs : ℝ) +
                      16 * ((p2i - p2j).natAbs : ℝ) +
                      4 * ((sp.ci * dm.cp + sp.cj * dm.cp).natAbs : ℝ)) ≤
                      (-bndFloorInt : ℝ) * (bun.den : ℝ) := by
                    have h1 : ((Int.ofNat (4 * pj.natAbs + 4 * (p1i - p1j).natAbs +
                        16 * (p2i - p2j).natAbs +
                        4 * (sp.ci * dm.cp + sp.cj * dm.cp).natAbs) : Int) : ℝ) ≤
                        ((-bndFloorInt * bun.den : Int) : ℝ) := Int.cast_le.mpr hfloor'
                    rw [Int.ofNat_eq_natCast, Int.cast_natCast] at h1
                    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.cast_mul, Int.cast_neg] at h1
                    exact h1
                  have hdiv : (bndFloorInt : ℝ) ≤ (val : ℝ) / (S : ℝ) := by
                    have hsum : -((4 * (pj.natAbs : ℝ) + 4 * ((p1i - p1j).natAbs : ℝ) +
                        16 * ((p2i - p2j).natAbs : ℝ) +
                        4 * ((sp.ci * dm.cp + sp.cj * dm.cp).natAbs : ℝ)) / (bun.den : ℝ)) ≤
                        (val : ℝ) / (S : ℝ) := by
                      have : -((4 * (pj.natAbs : ℝ) + 4 * ((p1i - p1j).natAbs : ℝ) +
                          16 * ((p2i - p2j).natAbs : ℝ) +
                          4 * ((sp.ci * dm.cp + sp.cj * dm.cp).natAbs : ℝ)) / (bun.den : ℝ)) =
                        -((4 * (pj.natAbs : ℝ)) / (bun.den : ℝ)) +
                        -((4 * ((p1i - p1j).natAbs : ℝ)) / (bun.den : ℝ)) +
                        -((16 * ((p2i - p2j).natAbs : ℝ)) / (bun.den : ℝ)) +
                        -((4 * ((sp.ci * dm.cp + sp.cj * dm.cp).natAbs : ℝ)) / (bun.den : ℝ)) := by ring
                      linarith
                    have hfl : (bndFloorInt : ℝ) ≤
                        -((4 * (pj.natAbs : ℝ) + 4 * ((p1i - p1j).natAbs : ℝ) +
                        16 * ((p2i - p2j).natAbs : ℝ) +
                        4 * ((sp.ci * dm.cp + sp.cj * dm.cp).natAbs : ℝ)) / (bun.den : ℝ)) := by
                      rw [le_neg, div_le_iff₀ hdenR]; linarith
                    linarith
                  have hS_pos : (0 : ℝ) < (S : ℝ) := S_pos_real
                  have hmul : (bndFloorInt : ℝ) * (S : ℝ) ≤ (val : ℝ) :=
                    (le_div_iff₀ hS_pos).mp hdiv
                  exact_mod_cast hmul

/-- `bsBase` of `buildEar2Shape` depends on `s1, s2` only through `s1.gbStd, s2.gbStd`. -/
theorem buildEar2Shape_bsBase_eq_gb (p : AutoParams) (s1 s2 : DPState) (kindTag gT gM : Nat) :
    (buildEar2Shape p s1 s2 kindTag gT gM).bsBase =
      (buildEar2Shape p ⟨false, 0, s1.gbStd, 0, 0⟩ ⟨false, 0, s2.gbStd, 0, 0⟩ kindTag gT gM).bsBase := by
  unfold buildEar2Shape
  have hgb1 : (⟨false, 0, s1.gbStd, 0, 0⟩ : DPState).gbStd = s1.gbStd := by
    simp [DPState.gbStd]
  have hgb2 : (⟨false, 0, s2.gbStd, 0, 0⟩ : DPState).gbStd = s2.gbStd := by
    simp [DPState.gbStd]
  simp only [hgb1, hgb2]
  split_ifs <;> rfl

/-! ## Section 4: Pure Forward-DP Completeness (`evalK4Fc6OutMax > halfNeg`) -/

private theorem fc6RelaxInitList_spec (halfNeg floorVal : Int) (hfl : halfNeg < floorVal)
    (edges : List (Nat × Int)) (init : Array Int)
    (hAll : ∀ e ∈ edges, e.1 < init.size ∧ floorVal ≤ e.2)
    (hinv0 : ∀ s < init.size, init.getD s (halfNeg * 2) ≤ halfNeg ∨ floorVal ≤ init.getD s (halfNeg * 2)) :
    let out := fc6RelaxInitList halfNeg edges init
    out.size = init.size ∧
    (∀ s < init.size, out.getD s (halfNeg * 2) ≤ halfNeg ∨ floorVal ≤ out.getD s (halfNeg * 2)) ∧
    (∀ s < init.size, halfNeg < init.getD s (halfNeg * 2) →
      halfNeg < out.getD s (halfNeg * 2) ∧ init.getD s (halfNeg * 2) ≤ out.getD s (halfNeg * 2)) ∧
    (∀ e ∈ edges, halfNeg < out.getD e.1 (halfNeg * 2) ∧ e.2 ≤ out.getD e.1 (halfNeg * 2)) := by
  induction edges generalizing init with
  | nil =>
    exact ⟨rfl, hinv0, fun _ _ hp => ⟨hp, le_rfl⟩, fun _ hm => nomatch hm⟩
  | cons hd tl ih =>
    simp only [fc6RelaxInitList, List.foldl_cons]
    have hhd := hAll hd (by simp)
    have hsp := fc6RelaxMax_spec init hhd.1 hfl hhd.2 hinv0
    have hsz1 : (fc6RelaxMax init hd.1 halfNeg hd.2).size = init.size :=
      fc6RelaxMax_size init hd.1 halfNeg hd.2
    have hih := ih (fc6RelaxMax init hd.1 halfNeg hd.2)
      (fun e he => by rw [hsz1]; exact hAll e (List.mem_cons_of_mem hd he))
      (fun s hs => by rw [hsz1] at hs; exact hsp.1 s hs)
    refine ⟨hih.1.trans hsz1,
      fun s hs => hih.2.1 s (by rw [hsz1]; exact hs),
      fun s hs hp => ?_,
      fun e he => ?_⟩
    · have hp1 := hsp.2.1 s hs hp
      have hp2 := hih.2.2.1 s (by rw [hsz1]; exact hs) hp1.1
      exact ⟨hp2.1, hp1.2.trans hp2.2⟩
    · rcases List.mem_cons.mp he with heq | htl
      · subst heq
        have hp2 := hih.2.2.1 e.1 (by rw [hsz1]; exact hhd.1) hsp.2.2.1
        exact ⟨hp2.1, hsp.2.2.2.trans hp2.2⟩
      · exact hih.2.2.2 e htl

private theorem fc6RelaxStepList_spec (halfNeg floorVal : Int) (hfl : halfNeg < floorVal)
    (prev : Array Int) (edges : List (Nat × Nat × Int)) (init : Array Int)
    (hAll : ∀ e ∈ edges, e.2.1 < init.size ∧ (halfNeg < prev.getD e.1 (halfNeg * 2) → floorVal ≤ prev.getD e.1 (halfNeg * 2) + e.2.2))
    (hinv0 : ∀ s < init.size, init.getD s (halfNeg * 2) ≤ halfNeg ∨ floorVal ≤ init.getD s (halfNeg * 2)) :
    let out := fc6RelaxStepList halfNeg prev edges init
    out.size = init.size ∧
    (∀ s < init.size, out.getD s (halfNeg * 2) ≤ halfNeg ∨ floorVal ≤ out.getD s (halfNeg * 2)) ∧
    (∀ s < init.size, halfNeg < init.getD s (halfNeg * 2) →
      halfNeg < out.getD s (halfNeg * 2) ∧ init.getD s (halfNeg * 2) ≤ out.getD s (halfNeg * 2)) ∧
    (∀ e ∈ edges, halfNeg < prev.getD e.1 (halfNeg * 2) →
      halfNeg < out.getD e.2.1 (halfNeg * 2) ∧
      prev.getD e.1 (halfNeg * 2) + e.2.2 ≤ out.getD e.2.1 (halfNeg * 2)) := by
  induction edges generalizing init with
  | nil =>
    exact ⟨rfl, hinv0, fun _ _ hp => ⟨hp, le_rfl⟩, fun _ hm => nomatch hm⟩
  | cons hd tl ih =>
    simp only [fc6RelaxStepList, List.foldl_cons]
    have hhd := hAll hd (by simp)
    set pv := prev.getD hd.1 (halfNeg * 2)
    by_cases hp : halfNeg < pv
    · simp only [hp, ↓reduceIte]
      have hsp := fc6RelaxMax_spec init hhd.1 hfl (hhd.2 hp) hinv0
      have hsz1 : (fc6RelaxMax init hd.2.1 halfNeg (pv + hd.2.2)).size = init.size :=
        fc6RelaxMax_size init hd.2.1 halfNeg (pv + hd.2.2)
      have hih := ih (fc6RelaxMax init hd.2.1 halfNeg (pv + hd.2.2))
        (fun e he => by rw [hsz1]; exact hAll e (List.mem_cons_of_mem hd he))
        (fun s hs => by rw [hsz1] at hs; exact hsp.1 s hs)
      refine ⟨hih.1.trans hsz1,
        fun s hs => hih.2.1 s (by rw [hsz1]; exact hs),
        fun s hs hp0 => ?_,
        fun e he hpe => ?_⟩
      · have hp1 := hsp.2.1 s hs hp0
        have hp2 := hih.2.2.1 s (by rw [hsz1]; exact hs) hp1.1
        exact ⟨hp2.1, hp1.2.trans hp2.2⟩
      · rcases List.mem_cons.mp he with heq | htl
        · subst heq
          have hp2 := hih.2.2.1 e.2.1 (by rw [hsz1]; exact hhd.1) hsp.2.2.1
          exact ⟨hp2.1, hsp.2.2.2.trans hp2.2⟩
        · exact hih.2.2.2 e htl hpe
    · simp only [hp, ↓reduceIte]
      have hih := ih init (fun e he => hAll e (List.mem_cons_of_mem hd he)) hinv0
      refine ⟨hih.1, hih.2.1, hih.2.2.1, fun e he hpe => ?_⟩
      rcases List.mem_cons.mp he with rfl | htl
      · exact absurd hpe hp
      · exact hih.2.2.2 e htl hpe

private theorem fc6BuildLayersAux_size (g e1Max e2Flag C1 C2 dpSz bPrev : Nat)
    (singleMode : Bool) (halfNeg : Int) (edgeW : Array (Array (Array (Array Int))))
    (i : Nat) (cur : Array Int) (acc : Array (Array Int)) (hi : i ≤ g) (hacc : acc.size = i) :
    (fc6BuildLayersAux g e1Max e2Flag C1 C2 dpSz bPrev singleMode halfNeg edgeW i cur acc).size = g := by
  unfold fc6BuildLayersAux
  by_cases hlt : i < g
  · simp only [hlt, ↓reduceIte]
    exact fc6BuildLayersAux_size g e1Max e2Flag C1 C2 dpSz bPrev singleMode halfNeg edgeW
      (i + 1) _ _ (by omega) (by simp [hacc])
  · simp only [hlt, ↓reduceIte]; omega
termination_by g - i

private theorem list_count_take_le {α : Type} [BEq α] (l : List α) (k : Nat) (x : α) :
    (l.take k).count x ≤ l.count x := by
  have h := l.take_append_drop k
  calc (l.take k).count x
      ≤ (l.take k).count x + (l.drop k).count x := Nat.le_add_right _ _
    _ = (l.take k ++ l.drop k).count x := List.count_append.symm
    _ = l.count x := by rw [h]

private theorem bool_count_add_getD_le {w : List Bool} {i j : Nat}
    (hi : i < w.length) (hj : j < w.length) (hne : i ≠ j) :
    (if w.getD i false then 1 else 0) + (if w.getD j false then 1 else 0) ≤ w.count true := by
  have hpair : ∀ (xs : List Bool) (a b : Nat), a < xs.length → b < xs.length → a < b →
      (if xs.getD a false then 1 else 0) + (if xs.getD b false then 1 else 0) ≤ xs.count true := by
    intro xs
    induction xs with
    | nil => intro a _ ha; cases ha
    | cons x rest ih =>
      intro a b ha hb hab
      cases a with
      | zero =>
        cases b with
        | zero => omega
        | succ b' =>
          have hb' : b' < rest.length := by simpa using hb
          have hget : rest.getD b' false = rest[b']'hb' := by
            simp [List.getD_eq_getElem?_getD, hb']
          have h1 : (if rest.getD b' false then 1 else 0) ≤ rest.count true := by
            rw [hget]
            cases hr : rest[b']'hb' with
            | false => simp
            | true =>
              simp only [↓reduceIte]
              exact List.count_pos_iff.mpr (by rw [← hr]; exact List.getElem_mem hb')
          cases x <;> simp [List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true)] at h1 ⊢ <;> omega
      | succ a' =>
        cases b with
        | zero => omega
        | succ b' =>
          have h := ih a' b' (by simpa using ha) (by simpa using hb) (by omega)
          cases x <;> simp [List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true)] at h ⊢ <;> omega
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hpair w i j hi hj hlt
  · rw [Nat.add_comm]; exact hpair w j i hj hi hgt

private theorem bool_count_take_succ {w : List Bool} {k : Nat} (hk : k < w.length) :
    (w.take (k + 1)).count true = (w.take k).count true + (if w.getD k false then 1 else 0) := by
  rw [List.take_succ_eq_append_getElem hk, List.count_append]
  have hget : w.getD k false = w[k]'hk := by simp [List.getD_eq_getElem?_getD, hk]
  rw [hget]
  cases w[k]'hk <;> simp

private theorem bool_count_drop1_take_eq {w : List Bool} {k : Nat} (hk : k + 1 ≤ w.length) :
    (w.take (k + 1)).count true = (if w.getD 0 false then 1 else 0) + ((w.drop 1).take k).count true := by
  cases w with
  | nil => cases hk
  | cons x rest =>
    cases x <;> simp [List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true), Nat.add_comm]

private theorem bool_count_disjoint_tail {w : List Bool} {m idx : Nat}
    (hm : m ≤ idx) (hidx : idx < w.length) :
    (w.take m).count true + (if w.getD idx false then 1 else 0) ≤ w.count true := by
  have hsplit := w.take_append_drop m
  have hsub : idx - m < (w.drop m).length := by simp; omega
  have hget : w.getD idx false = (w.drop m)[idx - m]'hsub := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some,
      List.getElem_drop]
    congr 1; omega
  have htail : (if w.getD idx false then 1 else 0) ≤ (w.drop m).count true := by
    rw [hget]
    cases hd : (w.drop m)[idx - m]'hsub with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      exact List.count_pos_iff.mpr (by rw [← hd]; exact List.getElem_mem hsub)
  calc (w.take m).count true + (if w.getD idx false then 1 else 0)
      ≤ (w.take m).count true + (w.drop m).count true := Nat.add_le_add_left htail _
    _ = (w.take m ++ w.drop m).count true := List.count_append.symm
    _ = w.count true := by rw [hsplit]

/-- **Pure DP lower-bound theorem**: for `g ≥ 1`, `e2Flag = 0`, `fc6EdgeWNoUnderflow = true`,
any valid cut word `w` (`w.length = g + 2`, `w.count true ≤ e1Max`) whose every step weight
exceeds `halfNeg` forces `halfNeg < matGet (evalK4Fc6OutMax g e1Max 0 halfNeg edgeW) pL pR (halfNeg * 2)`. -/
theorem evalK4Fc6OutMax_gt_halfNeg_of_word
    {g e1Max : Nat} {halfNeg : Int} {edgeW : Array (Array (Array (Array Int)))}
    {w : List Bool}
    (hg : 1 ≤ g)
    (hNoUf : fc6EdgeWNoUnderflow g halfNeg edgeW = true)
    (hwLen : w.length = g + 2)
    (hwCnt : w.count true ≤ e1Max)
    (hWts : ∀ t < g,
      halfNeg < fc6GetW edgeW t
        (if w.getD (t + 1) false then 1 else 0)
        (if w.getD t false then 1 else 0)
        (if w.getD (t + 2) false then 1 else 0)
        (halfNeg * 2)) :
    let pL := (if w.getD 0 false then 1 else 0) * 2 + (if w.getD 1 false then 1 else 0)
    let pR := (if w.getD g false then 1 else 0) * 2 + (if w.getD (g + 1) false then 1 else 0)
    halfNeg < matGet (evalK4Fc6OutMax g e1Max 0 halfNeg edgeW) pL pR (halfNeg * 2) := by
  unfold fc6EdgeWNoUnderflow at hNoUf
  simp only [Bool.and_eq_true, decide_eq_true_eq, allIdx_iff] at hNoUf
  obtain ⟨hneg, hEdgeFl⟩ := hNoUf
  set wMin := fc6StepFloor g halfNeg
  obtain ⟨hwMin_np, hwMin_gt⟩ := fc6StepFloor_mul_gt hg hneg
  set floorVal : Int := (g : Int) * wMin
  have hwGe : ∀ t < g,
      wMin ≤ fc6GetW edgeW t
        (if w.getD (t + 1) false then 1 else 0)
        (if w.getD t false then 1 else 0)
        (if w.getD (t + 2) false then 1 else 0)
        (halfNeg * 2) := by
    intro t ht
    have h1 := hEdgeFl t ht
      (if w.getD (t + 1) false then 1 else 0) (by cases h : w.getD (t + 1) false <;> simp)
      (if w.getD t false then 1 else 0) (by cases h : w.getD t false <;> simp)
      (if w.getD (t + 2) false then 1 else 0) (by cases h : w.getD (t + 2) false <;> simp)
    rcases Bool.or_eq_true_iff.mp h1 with hle | hge
    · exfalso; have := of_decide_eq_true hle; have := hWts t ht; omega
    · exact of_decide_eq_true hge
  set C1 := e1Max + 1
  set C2 := 1
  set dpSz := 4 * C1 * C2
  set singleMode := e1Max + 0 == 1
  let bit (k : Nat) : Nat := if w.getD k false then 1 else 0
  let c1At (k : Nat) : Nat := ((w.drop 1).take (k + 1)).count true
  have hc1_le : ∀ k, c1At k ≤ e1Max := fun k => by
    have h1 := list_count_take_le (w.drop 1) (k + 1) true
    have h2 : (w.drop 1).count true ≤ w.count true := by
      cases w with
      | nil => simp
      | cons x rest =>
        cases x <;> simp [List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true)]
    exact (h1.trans h2).trans hwCnt
  have hc1_step : ∀ k, k < g → c1At (k + 1) = c1At k + bit (k + 2) := fun k hk => by
    dsimp only [c1At, bit]
    have hlt : k + 1 < (w.drop 1).length := by simp [hwLen]; omega
    rw [bool_count_take_succ hlt]
    have : (w.drop 1).getD (k + 1) false = w.getD (k + 2) false := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
      congr 2; omega
    rw [this]
  have hb0_c1 : ∀ k, k < g → bit 0 + c1At k ≤ w.count true := fun k hk => by
    dsimp only [bit, c1At]
    rw [← bool_count_drop1_take_eq (by omega)]
    exact list_count_take_le w (k + 2) true
  have hc1_bn : ∀ k, k < g → bit 0 + c1At k + bit (k + 2) ≤ w.count true := fun k hk => by
    dsimp only [bit, c1At]
    rw [← bool_count_drop1_take_eq (by omega)]
    exact bool_count_disjoint_tail le_rfl (by omega)
  have hbit_le1 : ∀ k, bit k ≤ 1 := fun k => by dsimp only [bit]; cases w.getD k false <;> simp
  have hsum_le_e1 : ∀ {i j : Nat}, i < g + 2 → j < g + 2 → i ≠ j → bit i + bit j ≤ e1Max :=
    fun hi hj hne => (bool_count_add_getD_le (by omega) (by omega) hne).trans hwCnt
  have hnotBadPL : ¬(singleMode = true ∧ bit 0 = 1 ∧ bit 1 = 1) := by
    intro ⟨hsm, h0, h1⟩
    have he1 : e1Max = 1 := by simp only [singleMode, Nat.add_zero, beq_iff_eq] at hsm; exact hsm
    have := hsum_le_e1 (i := 0) (j := 1) (by omega) (by omega) (by omega); omega
  have hnotBadPR : ¬(singleMode = true ∧ bit g = 1 ∧ bit (g + 1) = 1) := by
    intro ⟨hsm, h0, h1⟩
    have he1 : e1Max = 1 := by simp only [singleMode, Nat.add_zero, beq_iff_eq] at hsm; exact hsm
    have := hsum_le_e1 (i := g) (j := g + 1) (by omega) (by omega) (by omega); omega
  have hbit01 : ∀ k, (if 0 < bit k then 1 else 0) = bit k ∧
      (if bit k == 1 then 1 else 0) = bit k ∧ (if bit k == 2 then 1 else 0) = 0 := fun k => by
    dsimp only [bit]
    by_cases h : w[k]?.getD false = true <;> simp [h]
  have hInitEdge : (fc6Idx C1 C2 (bit 1) (bit 2) (c1At 0) 0,
      fc6GetW edgeW 0 (bit 1) (bit 0) (bit 2) (halfNeg * 2)) ∈
      fc6InitEdges g e1Max 0 C1 C2 (bit 0) (bit 1) singleMode halfNeg edgeW := by
    unfold fc6InitEdges
    refine List.mem_flatMap.mpr ⟨bit 1, List.mem_range.mpr (by have := hbit_le1 1; omega), ?_⟩
    have hc10 : c1At 0 = bit 1 := by
      dsimp only [c1At, bit]
      have h0 : 0 < (w.drop 1).length := by simp [hwLen]
      have : (w.drop 1).take 1 = [(w.drop 1)[0]'h0] := by
        rw [List.take_succ_eq_append_getElem h0]; simp
      rw [this]
      have hg1 : (w.drop 1)[0]'h0 = w.getD 1 false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
          List.getElem_drop]
      rw [hg1]; cases w.getD 1 false <;> simp
    have hsk1 : fc6SkipKd e1Max 0 (bit 0) (bit 1) 0 0 (bit 1) singleMode = false := by
      unfold fc6SkipKd
      rw [(hbit01 1).1, (hbit01 1).2.1, (hbit01 1).2.2, Nat.zero_add, Nat.zero_add]
      have hle1 : bit 1 ≤ e1Max := by rw [← hc10]; exact hc1_le 0
      have hns : (singleMode && bit 0 == 1 && decide (1 ≤ bit 1)) = false := by
        cases hsm : singleMode with
        | false => simp
        | true =>
          simp only [Bool.true_and, Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
          by_cases h0 : bit 0 = 1
          · exact Or.inr (fun h1 => hnotBadPL ⟨hsm, h0, by have := hbit_le1 1; omega⟩)
          · exact Or.inl h0
      simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_false_iff,
        decide_eq_false_iff_not, not_lt]
      exact ⟨⟨hle1, Nat.zero_le 0⟩, hns⟩
    have hsk2 : fc6SkipInitBn g (bit 0) (bit 1) (bit 1) (bit 2) singleMode = false := by
      unfold fc6SkipInitBn
      rw [(hbit01 1).2.1, (hbit01 1).2.2]
      cases hsm : singleMode with
      | false => simp
      | true =>
        have he1 : e1Max = 1 := by simp only [singleMode, Nat.add_zero, beq_iff_eq] at hsm; exact hsm
        have h12 : ¬(bit 1 = 1 ∧ bit 2 = 1) := fun ⟨a, b⟩ => by
          have := hsum_le_e1 (i := 1) (j := 2) (by omega) (by omega) (by omega); omega
        have h02 : ¬(bit 0 = 1 ∧ bit 2 = 1) := fun ⟨a, b⟩ => by
          have := hsum_le_e1 (i := 0) (j := 2) (by omega) (by omega) (by omega); omega
        have hg12 : ¬(g = 1 ∧ bit 2 = 1 ∧ 1 ≤ bit 1) := fun ⟨_, a, b⟩ => by
          have := hsum_le_e1 (i := 1) (j := 2) (by omega) (by omega) (by omega); omega
        simp only [Bool.true_and, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
          beq_eq_false_iff_ne, decide_eq_false_iff_not]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · by_cases ha : bit 1 = 1; exact Or.inr (fun hb => h12 ⟨ha, hb⟩); exact Or.inl ha
        · by_cases ha : bit 0 = 1; exact Or.inr (fun hb => h02 ⟨ha, hb⟩); exact Or.inl ha
        · by_cases hg1 : g = 1
          · by_cases h2 : bit 2 = 1
            · exact Or.inr (fun hc => hg12 ⟨hg1, h2, hc⟩)
            · exact Or.inl (Or.inr h2)
          · exact Or.inl (Or.inl (Or.inl hg1))
    simp only [hsk1, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap, List.mem_range]
    refine ⟨bit 2, by have := hbit_le1 2; omega, ?_⟩
    simp only [hsk2, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_left (by simpa [bit, C2] using hWts 0 hg)]
    rw [(hbit01 1).2.1, (hbit01 1).2.2, hc10]
  have hInitAll : ∀ e ∈ fc6InitEdges g e1Max 0 C1 C2 (bit 0) (bit 1) singleMode halfNeg edgeW,
      e.1 < dpSz ∧ floorVal ≤ e.2 := by
    intro e he
    unfold fc6InitEdges at he
    obtain ⟨kd0, hkd0, he⟩ := List.mem_flatMap.mp he
    have hk3 : kd0 < 3 := List.mem_range.mp hkd0
    by_cases hsk1 : fc6SkipKd e1Max 0 (bit 0) (bit 1) 0 0 kd0 singleMode = true
    · simp [hsk1] at he
    · simp only [hsk1, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap, List.mem_range] at he
      obtain ⟨bn, hbn, he⟩ := he
      by_cases hsk2 : fc6SkipInitBn g (bit 0) (bit 1) kd0 bn singleMode = true
      · simp [hsk2] at he
      · simp only [hsk2, Bool.false_eq_true, ↓reduceIte] at he
        set w0 := fc6GetW edgeW 0 kd0 (bit 0) bn (halfNeg * 2)
        by_cases hw0 : halfNeg < w0
        · simp only [hw0, ↓reduceIte, Option.some.injEq] at he
          subst he
          unfold fc6SkipKd at hsk1
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not,
            Bool.not_eq_true] at hsk1
          have hnc1 : (if kd0 == 1 then 1 else 0) ≤ e1Max := by
            have := hsk1.1.1.2; omega
          have hnc2 : (if kd0 == 2 then 1 else 0) ≤ 0 := by
            have := hsk1.1.2; omega
          have hf1 := hEdgeFl 0 hg kd0 hk3 (bit 0) (by have := hbit_le1 0; omega) bn hbn
          have hw0Min : wMin ≤ w0 := by
            rcases Bool.or_eq_true_iff.mp hf1 with hle | hge
            · exfalso; have := of_decide_eq_true hle; omega
            · exact of_decide_eq_true hge
          have hflLe : floorVal ≤ w0 := by
            have h1 : (g : Int) * wMin ≤ 1 * wMin :=
              Int.mul_le_mul_of_nonpos_right (by exact_mod_cast hg) hwMin_np
            linarith
          exact ⟨fc6Idx_lt (by have := hbit_le1 1; omega) hbn (by omega) (by omega), hflLe⟩
        · simp [hw0] at he
  set cur0 := fc6RelaxInitList halfNeg
    (fc6InitEdges g e1Max 0 C1 C2 (bit 0) (bit 1) singleMode halfNeg edgeW)
    (Array.replicate dpSz (halfNeg * 2))
  have hcur0_sp := fc6RelaxInitList_spec halfNeg floorVal hwMin_gt _ (Array.replicate dpSz (halfNeg * 2))
    (fun e he => by simpa using hInitAll e he)
    (fun s hs => by
      left
      simp only [Array.getD_eq_getD_getElem?, Array.size_replicate] at hs ⊢
      rw [Array.getElem?_eq_getElem (by simpa using hs), Option.getD_some, Array.getElem_replicate]
      omega)
  have hcur0_sz : cur0.size = dpSz := by simpa using hcur0_sp.1
  have hcur0_inv : ∀ s < dpSz, cur0.getD s (halfNeg * 2) ≤ halfNeg ∨ floorVal ≤ cur0.getD s (halfNeg * 2) :=
    fun s hs => hcur0_sp.2.1 s (by simpa using hs)
  have hcur0_at : (1 : Int) * wMin ≤ cur0.getD (fc6Idx C1 C2 (bit 1) (bit 2) (c1At 0) 0) (halfNeg * 2) := by
    have h1 := (hcur0_sp.2.2.2 _ hInitEdge).2
    have h2 := hwGe 0 hg
    rw [one_mul]; exact h2.trans h1
  have hcur0_pos : halfNeg < cur0.getD (fc6Idx C1 C2 (bit 1) (bit 2) (c1At 0) 0) (halfNeg * 2) :=
    (hcur0_sp.2.2.2 _ hInitEdge).1
  have hLayer : ∀ (k i : Nat) (cur : Array Int) (acc : Array (Array Int)),
      i ≤ g → g - i = k → 1 ≤ i → acc.size = i → cur.size = dpSz →
      (∀ s < dpSz, cur.getD s (halfNeg * 2) ≤ halfNeg ∨ (i : Int) * wMin ≤ cur.getD s (halfNeg * 2)) →
      halfNeg < cur.getD (fc6Idx C1 C2 (bit i) (bit (i + 1)) (c1At (i - 1)) 0) (halfNeg * 2) →
      (acc.getD (acc.size - 1) cur = cur) →
      let layers := fc6BuildLayersAux g e1Max 0 C1 C2 dpSz (bit 0) singleMode halfNeg edgeW i cur acc
      halfNeg < (layers.getD (layers.size - 1) cur).getD
        (fc6Idx C1 C2 (bit g) (bit (g + 1)) (c1At (g - 1)) 0) (halfNeg * 2) := by
    intro k
    induction k with
    | zero =>
      intro i cur acc hle hk _ _ _ _ hpos hlast
      have heq : i = g := by omega
      subst heq
      unfold fc6BuildLayersAux
      simp only [lt_irrefl, ↓reduceIte, hlast]
      exact hpos
    | succ k ih =>
      intro i cur acc hle hk hi1 haccSz hcurSz hinv hpos _
      have hlt : i < g := by omega
      set edges := fc6StepEdges e1Max 0 C1 C2 (bit 0) i singleMode (i == g - 1) halfNeg edgeW
      set nxt := fc6RelaxStepList halfNeg cur edges (Array.replicate dpSz (halfNeg * 2))
      have hflNext : halfNeg < ((i + 1 : Nat) : Int) * wMin := by
        have h1 : (g : Int) * wMin ≤ ((i + 1 : Nat) : Int) * wMin :=
          Int.mul_le_mul_of_nonpos_right (by exact_mod_cast (show i + 1 ≤ g by omega)) hwMin_np
        linarith
      have hStAll : ∀ e ∈ edges, e.2.1 < dpSz ∧
          (halfNeg < cur.getD e.1 (halfNeg * 2) →
            ((i + 1 : Nat) : Int) * wMin ≤ cur.getD e.1 (halfNeg * 2) + e.2.2) := by
        intro e he
        unfold edges fc6StepEdges at he
        obtain ⟨bp, hbp, he⟩ := List.mem_flatMap.mp he
        obtain ⟨bc, hbc, he⟩ := List.mem_flatMap.mp he
        obtain ⟨c1, hc1, he⟩ := List.mem_flatMap.mp he
        obtain ⟨c2, hc2, he⟩ := List.mem_flatMap.mp he
        obtain ⟨kd, hkd, he⟩ := List.mem_flatMap.mp he
        have hbp2 : bp < 2 := List.mem_range.mp hbp
        have hbc2 : bc < 2 := List.mem_range.mp hbc
        have hc1Lt : c1 < C1 := List.mem_range.mp hc1
        have hc2Lt : c2 < C2 := List.mem_range.mp hc2
        have hkd3 : kd < 3 := List.mem_range.mp hkd
        by_cases hsk1 : fc6SkipKd e1Max 0 (bit 0) bc c1 c2 kd singleMode = true
        · simp [hsk1] at he
        · simp only [hsk1, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap, List.mem_range] at he
          obtain ⟨bn, hbn, he⟩ := he
          by_cases hsk2 : fc6SkipStepBn (bit 0) bc c1 c2 kd bn singleMode (i == g - 1) = true
          · simp [hsk2] at he
          · simp only [hsk2, Bool.false_eq_true, ↓reduceIte] at he
            set wi := fc6GetW edgeW i kd bp bn (halfNeg * 2)
            by_cases hwi : halfNeg < wi
            · simp only [hwi, ↓reduceIte, Option.some.injEq] at he
              subst he
              unfold fc6SkipKd at hsk1
              simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not,
                Bool.not_eq_true] at hsk1
              have hnc1 : c1 + (if kd == 1 then 1 else 0) < C1 := by
                have h := hsk1.1.1.2
                dsimp only [C1] at h ⊢
                by_cases hk1 : kd = 1 <;> simp [hk1] at h ⊢ <;> omega
              have hnc2 : c2 + (if kd == 2 then 1 else 0) < C2 := by
                have h := hsk1.1.2
                dsimp only [C2] at h ⊢
                by_cases hk2 : kd = 2 <;> simp [hk2] at h ⊢ ; omega
              have hfi := hEdgeFl i hlt kd hkd3 bp hbp2 bn hbn
              have hwiMin : wMin ≤ wi := by
                rcases Bool.or_eq_true_iff.mp hfi with hle0 | hge0
                · exfalso; have := of_decide_eq_true hle0; omega
                · exact of_decide_eq_true hge0
              refine ⟨fc6Idx_lt hbc2 hbn hnc1 hnc2, fun hpu => ?_⟩
              have huLt : fc6Idx C1 C2 bp bc c1 c2 < dpSz := fc6Idx_lt hbp2 hbc2 hc1Lt hc2Lt
              have hcu : (i : Int) * wMin ≤ cur.getD (fc6Idx C1 C2 bp bc c1 c2) (halfNeg * 2) := by
                rcases hinv _ huLt with hle0 | hge0
                · exact absurd hpu (not_lt.mpr hle0)
                · exact hge0
              push_cast; linarith
            · simp [hwi] at he
      have hStEdge : (fc6Idx C1 C2 (bit i) (bit (i + 1)) (c1At (i - 1)) 0,
          fc6Idx C1 C2 (bit (i + 1)) (bit (i + 2)) (c1At i) 0,
          fc6GetW edgeW i (bit (i + 1)) (bit i) (bit (i + 2)) (halfNeg * 2)) ∈ edges := by
        unfold edges fc6StepEdges
        refine List.mem_flatMap.mpr ⟨bit i, List.mem_range.mpr (by have := hbit_le1 i; omega), ?_⟩
        refine List.mem_flatMap.mpr ⟨bit (i + 1), List.mem_range.mpr (by have := hbit_le1 (i + 1); omega), ?_⟩
        refine List.mem_flatMap.mpr ⟨c1At (i - 1), List.mem_range.mpr (by have := hc1_le (i - 1); omega), ?_⟩
        refine List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by omega), ?_⟩
        refine List.mem_flatMap.mpr ⟨bit (i + 1), List.mem_range.mpr (by have := hbit_le1 (i + 1); omega), ?_⟩
        have hc1StepEq : c1At (i - 1) + bit (i + 1) = c1At i := by
          have h := hc1_step (i - 1) (by omega)
          rw [show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega] at h
          exact h.symm
        have hsk1 : fc6SkipKd e1Max 0 (bit 0) (bit (i + 1)) (c1At (i - 1)) 0 (bit (i + 1)) singleMode = false := by
          unfold fc6SkipKd
          rw [(hbit01 (i + 1)).1, (hbit01 (i + 1)).2.1, (hbit01 (i + 1)).2.2, Nat.zero_add, hc1StepEq]
          have hle1 : c1At i ≤ e1Max := hc1_le i
          have hns : (singleMode && bit 0 == 1 && decide (1 ≤ c1At i)) = false := by
            cases hsm : singleMode with
            | false => simp
            | true =>
              have he1 : e1Max = 1 := by simp only [singleMode, Nat.add_zero, beq_iff_eq] at hsm; exact hsm
              have hb := hb0_c1 i hlt
              simp only [Bool.true_and, Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
              by_contra hc; push Not at hc; omega
          simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_false_iff,
            decide_eq_false_iff_not, not_lt]
          exact ⟨⟨hle1, Nat.zero_le 0⟩, hns⟩
        have hsk2 : fc6SkipStepBn (bit 0) (bit (i + 1)) (c1At (i - 1)) 0 (bit (i + 1)) (bit (i + 2))
            singleMode (i == g - 1) = false := by
          unfold fc6SkipStepBn
          rw [(hbit01 (i + 1)).2.1, (hbit01 (i + 1)).2.2, Nat.zero_add, hc1StepEq]
          cases hsm : singleMode with
          | false => simp
          | true =>
            have he1 : e1Max = 1 := by simp only [singleMode, Nat.add_zero, beq_iff_eq] at hsm; exact hsm
            have h12 : ¬(bit (i + 1) = 1 ∧ bit (i + 2) = 1) := fun ⟨a, b⟩ => by
              have := hsum_le_e1 (i := i + 1) (j := i + 2) (by omega) (by omega) (by omega); omega
            have h02 : ¬(bit (i + 2) = 1 ∧ bit 0 = 1) := fun ⟨a, b⟩ => by
              have := hsum_le_e1 (i := i + 2) (j := 0) (by omega) (by omega) (by omega); omega
            have hc2 : ¬(bit (i + 2) = 1 ∧ 1 ≤ c1At i) := fun ⟨a, b⟩ => by
              have := hc1_bn i hlt; omega
            simp only [Bool.true_and, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
              beq_eq_false_iff_ne, decide_eq_false_iff_not]
            refine ⟨?_, ?_⟩
            · by_cases ha : bit (i + 1) = 1; exact Or.inr (fun hb => h12 ⟨ha, hb⟩); exact Or.inl ha
            · by_cases hg1 : i = g - 1
              · by_cases h2 : bit (i + 2) = 1
                · refine Or.inr ⟨fun h0 => h02 ⟨h2, h0⟩, fun hc => hc2 ⟨h2, hc⟩⟩
                · exact Or.inl (Or.inr h2)
              · exact Or.inl (Or.inl (Or.inl hg1))
        simp only [hsk1, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap, List.mem_range]
        refine ⟨bit (i + 2), by have := hbit_le1 (i + 2); omega, ?_⟩
        simp only [hsk2, Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_left (by simpa [bit, C2] using hWts i hlt)]
        rw [(hbit01 (i + 1)).2.1, (hbit01 (i + 1)).2.2, Nat.zero_add, hc1StepEq]
      have hnxt_sp := fc6RelaxStepList_spec halfNeg (((i + 1 : Nat) : Int) * wMin) hflNext cur edges
        (Array.replicate dpSz (halfNeg * 2))
        (fun e he => by simpa using hStAll e he)
        (fun s hs => by
          left
          simp only [Array.getD_eq_getD_getElem?, Array.size_replicate] at hs ⊢
          rw [Array.getElem?_eq_getElem (by simpa using hs), Option.getD_some, Array.getElem_replicate]
          omega)
      have hnxt_pos : halfNeg < nxt.getD (fc6Idx C1 C2 (bit (i + 1)) (bit (i + 2)) (c1At i) 0) (halfNeg * 2) :=
        (hnxt_sp.2.2.2 _ hStEdge hpos).1
      have hpushLast : (acc.push nxt).getD ((acc.push nxt).size - 1) nxt = nxt := by
        rw [Array.size_push, show acc.size + 1 - 1 = acc.size by omega,
          Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp), Option.getD_some,
          Array.getElem_push_eq]
      unfold fc6BuildLayersAux
      simp only [hlt, ↓reduceIte]
      have hrec := ih (i + 1) nxt (acc.push nxt) (by omega) (by omega) (by omega)
        (by simp [haccSz]) (by simpa using hnxt_sp.1)
        (fun s hs => hnxt_sp.2.1 s (by simpa using hs))
        (by simpa [Nat.add_sub_cancel] using hnxt_pos) hpushLast
      have hszL : (fc6BuildLayersAux g e1Max 0 C1 C2 dpSz (bit 0) singleMode halfNeg edgeW
          (i + 1) nxt (acc.push nxt)).size = g :=
        fc6BuildLayersAux_size g e1Max 0 C1 C2 dpSz (bit 0) singleMode halfNeg edgeW
          (i + 1) nxt (acc.push nxt) (by omega) (by simp [haccSz])
      have hlastEq :
          (fc6BuildLayersAux g e1Max 0 C1 C2 dpSz (bit 0) singleMode halfNeg edgeW
            (i + 1) nxt (acc.push nxt)).getD
            ((fc6BuildLayersAux g e1Max 0 C1 C2 dpSz (bit 0) singleMode halfNeg edgeW
              (i + 1) nxt (acc.push nxt)).size - 1) cur =
          (fc6BuildLayersAux g e1Max 0 C1 C2 dpSz (bit 0) singleMode halfNeg edgeW
            (i + 1) nxt (acc.push nxt)).getD
            ((fc6BuildLayersAux g e1Max 0 C1 C2 dpSz (bit 0) singleMode halfNeg edgeW
              (i + 1) nxt (acc.push nxt)).size - 1) nxt := by
        simp [Array.getD_eq_getD_getElem?, hszL, show g - 1 < g by omega]
      rw [hlastEq]; exact hrec
  have hcurF_pos :
      let layers := fc6BuildLayersAux g e1Max 0 C1 C2 dpSz (bit 0) singleMode halfNeg edgeW 1 cur0 #[cur0]
      halfNeg < (layers.getD (layers.size - 1) cur0).getD
        (fc6Idx C1 C2 (bit g) (bit (g + 1)) (c1At (g - 1)) 0) (halfNeg * 2) := by
    have hfl1 : halfNeg < (1 : Int) * wMin := by
      have h1 : (g : Int) * wMin ≤ 1 * wMin :=
        Int.mul_le_mul_of_nonpos_right (by exact_mod_cast hg) hwMin_np
      linarith
    have hinv1 : ∀ s < dpSz, cur0.getD s (halfNeg * 2) ≤ halfNeg ∨ (1 : Int) * wMin ≤ cur0.getD s (halfNeg * 2) := by
      intro s hs
      have hsp := fc6RelaxInitList_spec halfNeg ((1 : Int) * wMin) hfl1
        (fc6InitEdges g e1Max 0 C1 C2 (bit 0) (bit 1) singleMode halfNeg edgeW)
        (Array.replicate dpSz (halfNeg * 2))
        (fun e he => by
          rw [Array.size_replicate]
          refine ⟨(hInitAll e he).1, ?_⟩
          have hf1 := hInitAll e he
          unfold fc6InitEdges at he
          obtain ⟨kd0, hkd0, he⟩ := List.mem_flatMap.mp he
          have hk3 : kd0 < 3 := List.mem_range.mp hkd0
          by_cases hsk1 : fc6SkipKd e1Max 0 (bit 0) (bit 1) 0 0 kd0 singleMode = true
          · simp [hsk1] at he
          · simp only [hsk1, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap, List.mem_range] at he
            obtain ⟨bn, hbn, he⟩ := he
            by_cases hsk2 : fc6SkipInitBn g (bit 0) (bit 1) kd0 bn singleMode = true
            · simp [hsk2] at he
            · simp only [hsk2, Bool.false_eq_true, ↓reduceIte] at he
              set w0 := fc6GetW edgeW 0 kd0 (bit 0) bn (halfNeg * 2)
              by_cases hw0 : halfNeg < w0
              · simp only [hw0, ↓reduceIte, Option.some.injEq] at he
                subst he
                have hfe := hEdgeFl 0 hg kd0 hk3 (bit 0) (by have := hbit_le1 0; omega) bn hbn
                rcases Bool.or_eq_true_iff.mp hfe with hle0 | hge0
                · exfalso; have := of_decide_eq_true hle0; omega
                · have := of_decide_eq_true hge0; linarith
              · simp [hw0] at he)
        (fun t ht => by
          left
          simp only [Array.getD_eq_getD_getElem?, Array.size_replicate] at ht ⊢
          rw [Array.getElem?_eq_getElem (by simpa using ht), Option.getD_some, Array.getElem_replicate]
          omega)
      exact hsp.2.1 s (by simpa using hs)
    exact hLayer (g - 1) 1 cur0 #[cur0] hg rfl le_rfl rfl hcur0_sz hinv1 hcur0_pos rfl
  set pL := bit 0 * 2 + bit 1
  set pR := bit g * 2 + bit (g + 1)
  have hPLLt : pL < (if singleMode then 3 else 4) := by
    cases hsm : singleMode with
    | false => dsimp [pL]; have := hbit_le1 0; have := hbit_le1 1; omega
    | true =>
      have : ¬(bit 0 = 1 ∧ bit 1 = 1) := fun ⟨a, b⟩ => hnotBadPL ⟨hsm, a, b⟩
      dsimp [pL]; have := hbit_le1 0; have := hbit_le1 1; omega
  have hPRLt : pR < (if singleMode then 3 else 4) := by
    cases hsm : singleMode with
    | false => dsimp [pR]; have := hbit_le1 g; have := hbit_le1 (g + 1); omega
    | true =>
      have : ¬(bit g = 1 ∧ bit (g + 1) = 1) := fun ⟨a, b⟩ => hnotBadPR ⟨hsm, a, b⟩
      dsimp [pR]; have := hbit_le1 g; have := hbit_le1 (g + 1); omega
  have hPLdiv : pL / 2 = bit 0 := by dsimp [pL]; have := hbit_le1 1; omega
  have hPLmod : pL % 2 = bit 1 := by dsimp [pL]; have := hbit_le1 1; omega
  have hPRdiv : pR / 2 = bit g := by dsimp [pR]; have := hbit_le1 (g + 1); omega
  have hPRmod : pR % 2 = bit (g + 1) := by dsimp [pR]; have := hbit_le1 (g + 1); omega
  have hExtract : ∀ (cur : Array Int),
      halfNeg < cur.getD (fc6Idx C1 C2 (bit g) (bit (g + 1)) (c1At (g - 1)) 0) (halfNeg * 2) →
      halfNeg < fc6ExtractMax C1 C2 (bit 0) (bit g) (bit (g + 1)) singleMode halfNeg cur := by
    intro cur hpos
    unfold fc6ExtractMax
    have hnsR : (singleMode && bit g == 1 && bit (g + 1) == 1) = false := by
      cases hsm : singleMode with
      | false => simp
      | true =>
        simp only [Bool.true_and, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_contra hc; push Not at hc; exact hnotBadPR ⟨hsm, hc.1, hc.2⟩
    simp only [hnsR, Bool.false_eq_true, ↓reduceIte]
    have hFoldMax : ∀ (l : List Nat) (init : Int) (f : Nat → Int),
        (∀ x ∈ l, init ≤ f x ∨ init = init) →
        init ≤ l.foldl (fun b c => if b < f c then f c else b) init ∧
        (∀ x ∈ l, f x ≤ l.foldl (fun b c => if b < f c then f c else b) init) := by
      intro l
      induction l with
      | nil => intro init _ _; exact ⟨le_rfl, fun _ hm => nomatch hm⟩
      | cons hd tl ih =>
        intro init f _
        simp only [List.foldl_cons]
        set nxt := if init < f hd then f hd else init
        have hih := ih nxt f (fun _ _ => Or.inr rfl)
        refine ⟨(show init ≤ nxt by dsimp [nxt]; split_ifs <;> omega).trans hih.1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with heq | htl
        · subst heq; exact (show f x ≤ nxt by dsimp [nxt]; split_ifs <;> omega).trans hih.1
        · exact hih.2 x htl
    have hnsC1 : ¬(singleMode = true ∧ bit 0 = 1 ∧ 1 ≤ c1At (g - 1)) := by
      intro ⟨hsm, h0, hc⟩
      have he1 : e1Max = 1 := by simp only [singleMode, Nat.add_zero, beq_iff_eq] at hsm; exact hsm
      have := hb0_c1 (g - 1) (by omega); omega
    have hnsC2 : ¬(singleMode = true ∧ bit (g + 1) = 1 ∧ (bit 0 = 1 ∨ 1 ≤ c1At (g - 1))) := by
      intro ⟨hsm, hbn, hor⟩
      have he1 : e1Max = 1 := by simp only [singleMode, Nat.add_zero, beq_iff_eq] at hsm; exact hsm
      rcases hor with h0 | hc
      · have := hsum_le_e1 (i := g + 1) (j := 0) (by omega) (by omega) (by omega); omega
      · have := hc1_bn (g - 1) (by omega); rw [show g - 1 + 2 = g + 1 by omega] at this; omega
    have h1 := hFoldMax (List.range C1) (halfNeg * 2) (fun c1 =>
      let skip := (singleMode && bit 0 == 1 && decide (1 ≤ c1 + 0)) ||
                  (singleMode && bit (g + 1) == 1 && (bit 0 == 1 || decide (1 ≤ c1 + 0)))
      if skip then halfNeg * 2 else cur.getD (fc6Idx C1 C2 (bit g) (bit (g + 1)) c1 0) (halfNeg * 2))
      (fun _ _ => Or.inr rfl)
    have hEqFold :
        (List.range C1).foldl (init := halfNeg * 2) (fun b1 c1 =>
          (List.range C2).foldl (init := b1) fun best c2 =>
            let skip := (singleMode && bit 0 == 1 && decide (1 ≤ c1 + c2)) ||
                        (singleMode && bit (g + 1) == 1 && (bit 0 == 1 || decide (1 ≤ c1 + c2)))
            if skip then best
            else
              let v := cur.getD (fc6Idx C1 C2 (bit g) (bit (g + 1)) c1 c2) (halfNeg * 2)
              if best < v then v else best) =
        (List.range C1).foldl (init := halfNeg * 2) (fun b c1 =>
          let fv := if (singleMode && bit 0 == 1 && decide (1 ≤ c1 + 0)) ||
                       (singleMode && bit (g + 1) == 1 && (bit 0 == 1 || decide (1 ≤ c1 + 0)))
                    then halfNeg * 2
                    else cur.getD (fc6Idx C1 C2 (bit g) (bit (g + 1)) c1 0) (halfNeg * 2)
          if b < fv then fv else b) := by
      have hmono : ∀ (l : List Nat) (a : Int), halfNeg * 2 ≤ a →
          l.foldl (init := a) (fun b1 c1 =>
            (List.range C2).foldl (init := b1) fun best c2 =>
              let skip := (singleMode && bit 0 == 1 && decide (1 ≤ c1 + c2)) ||
                          (singleMode && bit (g + 1) == 1 && (bit 0 == 1 || decide (1 ≤ c1 + c2)))
              if skip then best
              else
                let v := cur.getD (fc6Idx C1 C2 (bit g) (bit (g + 1)) c1 c2) (halfNeg * 2)
                if best < v then v else best) =
          l.foldl (init := a) (fun b c1 =>
            let fv := if (singleMode && bit 0 == 1 && decide (1 ≤ c1 + 0)) ||
                         (singleMode && bit (g + 1) == 1 && (bit 0 == 1 || decide (1 ≤ c1 + 0)))
                      then halfNeg * 2
                      else cur.getD (fc6Idx C1 C2 (bit g) (bit (g + 1)) c1 0) (halfNeg * 2)
            if b < fv then fv else b) := by
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons c1 tl ih =>
          intro a ha
          simp only [List.foldl_cons, C2, List.range_one, List.foldl_nil]
          set skip := (singleMode && bit 0 == 1 && decide (1 ≤ c1 + 0)) ||
                      (singleMode && bit (g + 1) == 1 && (bit 0 == 1 || decide (1 ≤ c1 + 0)))
          have hstep : (if skip then a else
              let v := cur.getD (fc6Idx C1 1 (bit g) (bit (g + 1)) c1 0) (halfNeg * 2)
              if a < v then v else a) =
            (let fv := if skip then halfNeg * 2
                       else cur.getD (fc6Idx C1 1 (bit g) (bit (g + 1)) c1 0) (halfNeg * 2)
             if a < fv then fv else a) := by
            cases skip <;> dsimp only
            · rfl
            · split_ifs <;> omega
          rw [hstep]
          exact ih _ (by dsimp only; split_ifs <;> omega)
      exact hmono (List.range C1) (halfNeg * 2) le_rfl
    rw [hEqFold]
    have hmem := h1.2 (c1At (g - 1)) (List.mem_range.mpr (by have := hc1_le (g - 1); omega))
    have hskipF : ((singleMode && bit 0 == 1 && decide (1 ≤ c1At (g - 1) + 0)) ||
                   (singleMode && bit (g + 1) == 1 && (bit 0 == 1 || decide (1 ≤ c1At (g - 1) + 0)))) = false := by
      cases hsm : singleMode with
      | false => simp
      | true =>
        simp only [Bool.true_and, Nat.add_zero, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
          beq_eq_false_iff_ne, decide_eq_false_iff_not, Bool.or_eq_false_iff]
        refine ⟨?_, ?_⟩
        · by_contra hc; push Not at hc; exact hnsC1 ⟨hsm, hc.1, hc.2⟩
        · by_cases h0 : bit 0 = 1
          · exact Or.inl (fun hbn => hnsC2 ⟨hsm, hbn, Or.inl h0⟩)
          · by_cases hc : 1 ≤ c1At (g - 1)
            · exact Or.inl (fun hbn => hnsC2 ⟨hsm, hbn, Or.inr hc⟩)
            · exact Or.inr ⟨h0, hc⟩
    simp only [hskipF, Bool.false_eq_true, ↓reduceIte] at hmem
    linarith
  have hgNe0 : (g == 0) = false := beq_false_of_ne (by omega)
  have hnotSkipPL : (singleMode && bit 0 == 1 && bit 1 == 1) = false := by
    cases hsm : singleMode with
    | false => simp
    | true =>
      simp only [Bool.true_and, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_contra hc; push Not at hc; exact hnotBadPL ⟨hsm, hc.1, hc.2⟩
  have hgetD_ofFn : ∀ {α : Type} {n : Nat} (f : Fin n → α) (i : Nat) (d : α) (hi : i < n),
      (Array.ofFn f).getD i d = f ⟨i, hi⟩ := fun f i d hi => by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact hi),
      Option.getD_some, Array.getElem_ofFn]
  unfold matGet evalK4Fc6OutMax
  simp only [hgNe0, Bool.false_eq_true, ↓reduceIte]
  rw [hgetD_ofFn _ pL _ hPLLt]
  dsimp only
  rw [hPLdiv, hPLmod, hnotSkipPL]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hgetD_ofFn _ pR _ hPRLt]
  dsimp only
  rw [hPRdiv, hPRmod]
  exact hExtract _ hcurF_pos

/-! ## Section 5: `buildFc6Entries` Retention & Exact `fc6_weights_ok` Closure -/

private theorem buildFc6Entries_mem_of_dvm_gt {env : SliceEnv} {entries : List Fc6PortEntry}
    (hbuild : buildFc6Entries env = some entries)
    (hMaxC2 : env.c.maxC2 = true) (hFac : env.p.factoredC6 = 1)
    {s1 s2 : DPState} {orient : K4Ear2Orient} {gT gM pLi pRi : Nat}
    (hMem : (s1, s2, orient, gT, gM) ∈ ear2DomainItems env)
    (hpLi : pLi < env.c.nP) (hpRi : pRi < env.c.nP)
    (hNotSkip : !((env.c.e1 + env.c.e2 == 1) && pLi / 2 == 1 && pLi % 2 == 1) = true)
    (hDvm : env.c.halfNeg < matGet (evalK4Fc6OutMax (gT + gM) env.c.e1 env.c.e2 env.c.halfNeg
      (buildFc6EdgeW env (buildEar2Shape env.p s1 s2 (orientTag orient) gT gM).bsBase))
      pLi pRi env.c.negInf) :
    ∃ (idx : Nat) (hidx : idx < entries.length),
      let ent := entries[idx]'hidx
      ent.s1 = s1 ∧ ent.s2 = s2 ∧ ent.orient = orient ∧ ent.gT = gT ∧ ent.gM = gM ∧
      ent.pLi = pLi ∧ ent.pRi = pRi ∧
      ent.edgeW = buildFc6EdgeW env (buildEar2Shape env.p s1 s2 (orientTag orient) gT gM).bsBase := by
  unfold buildFc6Entries at hbuild
  have hactF : (!(env.c.maxC2 && env.p.factoredC6 == 1)) = false := by simp [hMaxC2, hFac]
  simp only [hactF, Bool.false_eq_true, ↓reduceIte] at hbuild
  set singleMode := env.c.e1 + env.c.e2 == 1
  set nPExp := if singleMode then 3 else 4
  by_cases hnp : nPExp < env.c.nP
  · simp only [hnp, ↓reduceIte] at hbuild; cases hbuild
  · simp only [hnp, ↓reduceIte] at hbuild
    let stepFn := fun (acc' : List Fc6PortEntry) (x : DPState × DPState × K4Ear2Orient × Nat × Nat) =>
      match x with
      | (s1', s2', orient', gT', gM') => do
        let sh := buildEar2Shape env.p s1' s2' (orientTag orient') gT' gM'
        let psvT ← env.dm.pMap.getOpt sh.svT
        let psvM ← env.dm.pMap.getOpt sh.svM
        let (fBaseIdxs, pBaseIdxs, fBaseSum) ← DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveFaceList env sh.fsBase.toList
        if !pBaseIdxs.isEmpty then none
        let gCnt := gT' + gM'
        if gCnt == 0 then none
        let edgeW := buildFc6EdgeW env sh.bsBase
        if !fc6EdgeWNoUnderflow gCnt env.c.halfNeg edgeW then none
        let dpM := evalK4Fc6OutMax gCnt env.c.e1 env.c.e2 env.c.halfNeg edgeW
        let added := (List.range env.c.nP).flatMap fun pLi' =>
          (List.range env.c.nP).filterMap fun pRi' =>
            let dvm := matGet dpM pLi' pRi' env.c.negInf
            if env.c.halfNeg < dvm && !(singleMode && pLi' / 2 == 1 && pLi' % 2 == 1) then
              some ({ s1 := s1', s2 := s2', orient := orient', gT := gT', gM := gM',
                      pLi := pLi', pRi := pRi', sh, psvT, psvM, fBaseIdxs, fBaseSum,
                      edgeW, dvm } : Fc6PortEntry)
            else none
        some (acc' ++ added)
    have hfoldMono : ∀ (l : List (DPState × DPState × K4Ear2Orient × Nat × Nat))
        (acc out : List Fc6PortEntry),
        l.foldlM (init := acc) stepFn = some out →
        ∀ e ∈ acc, e ∈ out := by
      intro l
      induction l with
      | nil => intro acc out hf; simp at hf; subst hf; exact fun _ h => h
      | cons hd tl ih =>
        intro acc out hf
        simp only [List.foldlM_cons, Option.bind_eq_bind] at hf
        cases hs : stepFn acc hd with
        | none => rw [hs] at hf; cases hf
        | some acc' =>
          rw [hs] at hf; simp only [Option.bind] at hf
          have hsub : ∀ e ∈ acc, e ∈ acc' := by
            intro e he
            dsimp only [stepFn] at hs
            rcases hd with ⟨a1, a2, ao, agT, agM⟩
            dsimp only [Bind.bind, Option.bind] at hs
            cases h1 : env.dm.pMap.getOpt (buildEar2Shape env.p a1 a2 (orientTag ao) agT agM).svT with
            | none => rw [h1] at hs; cases hs
            | some psvT =>
              rw [h1] at hs; dsimp only at hs
              cases h2 : env.dm.pMap.getOpt (buildEar2Shape env.p a1 a2 (orientTag ao) agT agM).svM with
              | none => rw [h2] at hs; cases hs
              | some psvM =>
                rw [h2] at hs; dsimp only at hs
                cases h3 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveFaceList env (buildEar2Shape env.p a1 a2 (orientTag ao) agT agM).fsBase.toList with
                | none => rw [h3] at hs; cases hs
                | some rf =>
                  rcases rf with ⟨fB, pB, fS⟩
                  rw [h3] at hs; dsimp only at hs
                  by_cases hp1 : (!pB.isEmpty) = true
                  · simp only [hp1, ↓reduceIte] at hs; cases hs
                  · simp only [hp1, Bool.false_eq_true, ↓reduceIte] at hs
                    by_cases hg1 : (agT + agM == 0) = true
                    · simp only [hg1, ↓reduceIte] at hs; cases hs
                    · simp only [hg1, Bool.false_eq_true, ↓reduceIte] at hs
                      by_cases hu1 : (!fc6EdgeWNoUnderflow (agT + agM) env.c.halfNeg
                          (buildFc6EdgeW env (buildEar2Shape env.p a1 a2 (orientTag ao) agT agM).bsBase)) = true
                      · simp only [hu1, ↓reduceIte] at hs; cases hs
                      · simp only [hu1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs
                        subst hs; exact List.mem_append_left _ he
          exact fun e he => ih acc' out hf e (hsub e he)
    have hfoldFind : ∀ (l : List (DPState × DPState × K4Ear2Orient × Nat × Nat))
        (acc out : List Fc6PortEntry),
        (s1, s2, orient, gT, gM) ∈ l →
        l.foldlM (init := acc) stepFn = some out →
        ∃ ent ∈ out,
          ent.s1 = s1 ∧ ent.s2 = s2 ∧ ent.orient = orient ∧ ent.gT = gT ∧ ent.gM = gM ∧
          ent.pLi = pLi ∧ ent.pRi = pRi ∧
          ent.edgeW = buildFc6EdgeW env (buildEar2Shape env.p s1 s2 (orientTag orient) gT gM).bsBase := by
      intro l
      induction l with
      | nil => intro _ _ hm; cases hm
      | cons hd tl ih =>
        intro acc out hm hf
        simp only [List.foldlM_cons, Option.bind_eq_bind] at hf
        cases hs : stepFn acc hd with
        | none => rw [hs] at hf; cases hf
        | some acc' =>
          rw [hs] at hf; simp only [Option.bind] at hf
          rcases List.mem_cons.mp hm with rfl | htl
          · dsimp only [stepFn, Bind.bind, Option.bind] at hs
            cases h1 : env.dm.pMap.getOpt (buildEar2Shape env.p s1 s2 (orientTag orient) gT gM).svT with
            | none => rw [h1] at hs; cases hs
            | some psvT =>
              rw [h1] at hs; dsimp only at hs
              cases h2 : env.dm.pMap.getOpt (buildEar2Shape env.p s1 s2 (orientTag orient) gT gM).svM with
              | none => rw [h2] at hs; cases hs
              | some psvM =>
                rw [h2] at hs; dsimp only at hs
                cases h3 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveFaceList env (buildEar2Shape env.p s1 s2 (orientTag orient) gT gM).fsBase.toList with
                | none => rw [h3] at hs; cases hs
                | some rf =>
                  rcases rf with ⟨fB, pB, fS⟩
                  rw [h3] at hs; dsimp only at hs
                  by_cases hp1 : (!pB.isEmpty) = true
                  · simp only [hp1, ↓reduceIte] at hs; cases hs
                  · simp only [hp1, Bool.false_eq_true, ↓reduceIte] at hs
                    by_cases hg1 : (gT + gM == 0) = true
                    · simp only [hg1, ↓reduceIte] at hs; cases hs
                    · simp only [hg1, Bool.false_eq_true, ↓reduceIte] at hs
                      by_cases hu1 : (!fc6EdgeWNoUnderflow (gT + gM) env.c.halfNeg
                          (buildFc6EdgeW env (buildEar2Shape env.p s1 s2 (orientTag orient) gT gM).bsBase)) = true
                      · simp only [hu1, ↓reduceIte] at hs; cases hs
                      · simp only [hu1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs
                        subst hs
                        set sh0 := buildEar2Shape env.p s1 s2 (orientTag orient) gT gM
                        set ew0 := buildFc6EdgeW env sh0.bsBase
                        set dp0 := evalK4Fc6OutMax (gT + gM) env.c.e1 env.c.e2 env.c.halfNeg ew0
                        set dvm0 := matGet dp0 pLi pRi env.c.negInf
                        have hmemAdded :
                            Fc6PortEntry.mk s1 s2 orient gT gM pLi pRi sh0 psvT psvM fB fS ew0 dvm0 ∈
                            (List.range env.c.nP).flatMap fun pLi' =>
                              (List.range env.c.nP).filterMap fun pRi' =>
                                let dvm := matGet dp0 pLi' pRi' env.c.negInf
                                if env.c.halfNeg < dvm && !(singleMode && pLi' / 2 == 1 && pLi' % 2 == 1) then
                                  some (Fc6PortEntry.mk s1 s2 orient gT gM pLi' pRi' sh0 psvT psvM fB fS ew0 dvm)
                                else none := by
                          have hns' : !(singleMode && pLi / 2 == 1 && pLi % 2 == 1) = true := by
                            simpa [singleMode] using hNotSkip
                          refine List.mem_flatMap.mpr ⟨pLi, List.mem_range.mpr hpLi,
                            List.mem_filterMap.mpr ⟨pRi, List.mem_range.mpr hpRi, ?_⟩⟩
                          dsimp only
                          rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hDvm, hns'⟩)]
                        exact ⟨Fc6PortEntry.mk s1 s2 orient gT gM pLi pRi sh0 psvT psvM fB fS ew0 dvm0,
                          hfoldMono tl _ out hf _ (List.mem_append_right _ hmemAdded),
                          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · exact ih acc' out htl hf
    have hbuild' : (ear2DomainItems env).foldlM (init := []) stepFn = some entries := by
      simpa only [stepFn] using hbuild
    obtain ⟨ent, hEntMem, hProps⟩ := hfoldFind (ear2DomainItems env) [] entries hMem hbuild'
    obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp hEntMem
    exact ⟨idx, hidx, by simpa [hEq] using hProps⟩

private theorem buildFc6Entries_noUf {env : SliceEnv} {entries : List Fc6PortEntry}
    (hbuild : buildFc6Entries env = some entries)
    (hMaxC2 : env.c.maxC2 = true) (hFac : env.p.factoredC6 = 1)
    {s1 s2 : DPState} {orient : K4Ear2Orient} {gT gM : Nat}
    (hMem : (s1, s2, orient, gT, gM) ∈ ear2DomainItems env) :
    1 ≤ gT + gM ∧
    fc6EdgeWNoUnderflow (gT + gM) env.c.halfNeg
      (buildFc6EdgeW env (buildEar2Shape env.p s1 s2 (orientTag orient) gT gM).bsBase) = true := by
  unfold buildFc6Entries at hbuild
  have hactF : (!(env.c.maxC2 && env.p.factoredC6 == 1)) = false := by simp [hMaxC2, hFac]
  simp only [hactF, Bool.false_eq_true, ↓reduceIte] at hbuild
  set singleMode := env.c.e1 + env.c.e2 == 1
  set nPExp := if singleMode then 3 else 4
  by_cases hnp : nPExp < env.c.nP
  · simp only [hnp, ↓reduceIte] at hbuild; cases hbuild
  · simp only [hnp, ↓reduceIte] at hbuild
    have hgo : ∀ (l : List (DPState × DPState × K4Ear2Orient × Nat × Nat))
        (acc out : List Fc6PortEntry),
        (s1, s2, orient, gT, gM) ∈ l →
        l.foldlM (init := acc) (fun acc' x =>
          match x with
          | (s1', s2', orient', gT', gM') => do
            let sh := buildEar2Shape env.p s1' s2' (orientTag orient') gT' gM'
            let psvT ← env.dm.pMap.getOpt sh.svT
            let psvM ← env.dm.pMap.getOpt sh.svM
            let (fBaseIdxs, pBaseIdxs, fBaseSum) ← DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveFaceList env sh.fsBase.toList
            if !pBaseIdxs.isEmpty then none
            let gCnt := gT' + gM'
            if gCnt == 0 then none
            let edgeW := buildFc6EdgeW env sh.bsBase
            if !fc6EdgeWNoUnderflow gCnt env.c.halfNeg edgeW then none
            let dpM := evalK4Fc6OutMax gCnt env.c.e1 env.c.e2 env.c.halfNeg edgeW
            let added := (List.range env.c.nP).flatMap fun pLi' =>
              (List.range env.c.nP).filterMap fun pRi' =>
                let dvm := matGet dpM pLi' pRi' env.c.negInf
                if env.c.halfNeg < dvm && !(singleMode && pLi' / 2 == 1 && pLi' % 2 == 1) then
                  some ({ s1 := s1', s2 := s2', orient := orient', gT := gT', gM := gM',
                          pLi := pLi', pRi := pRi', sh, psvT, psvM, fBaseIdxs, fBaseSum,
                          edgeW, dvm } : Fc6PortEntry)
                else none
            some (acc' ++ added)) = some out →
        1 ≤ gT + gM ∧
        fc6EdgeWNoUnderflow (gT + gM) env.c.halfNeg
          (buildFc6EdgeW env (buildEar2Shape env.p s1 s2 (orientTag orient) gT gM).bsBase) = true := by
      intro l
      induction l with
      | nil => intro _ _ hm; cases hm
      | cons hd tl ih =>
        intro acc out hm hf
        simp only [List.foldlM_cons, Option.bind_eq_bind] at hf
        rcases hd with ⟨a1, a2, ao, agT, agM⟩
        dsimp only [Bind.bind, Option.bind] at hf
        cases h1 : env.dm.pMap.getOpt (buildEar2Shape env.p a1 a2 (orientTag ao) agT agM).svT with
        | none => rw [h1] at hf; cases hf
        | some psvT =>
          rw [h1] at hf; dsimp only at hf
          cases h2 : env.dm.pMap.getOpt (buildEar2Shape env.p a1 a2 (orientTag ao) agT agM).svM with
          | none => rw [h2] at hf; cases hf
          | some psvM =>
            rw [h2] at hf; dsimp only at hf
            cases h3 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveFaceList env (buildEar2Shape env.p a1 a2 (orientTag ao) agT agM).fsBase.toList with
            | none => rw [h3] at hf; cases hf
            | some rf =>
              rcases rf with ⟨fB, pB, fS⟩
              rw [h3] at hf; dsimp only at hf
              by_cases hpb : (!pB.isEmpty) = true
              · simp [hpb] at hf
              · simp only [hpb, Bool.false_eq_true, ↓reduceIte] at hf
                by_cases hgz : (agT + agM == 0) = true
                · simp [hgz] at hf
                · simp only [hgz, Bool.false_eq_true, ↓reduceIte] at hf
                  by_cases huf : (!fc6EdgeWNoUnderflow (agT + agM) env.c.halfNeg
                      (buildFc6EdgeW env (buildEar2Shape env.p a1 a2 (orientTag ao) agT agM).bsBase)) = true
                  · simp [huf] at hf
                  · simp only [huf, Bool.false_eq_true, ↓reduceIte] at hf
                    rcases List.mem_cons.mp hm with hEq | htl
                    · simp only [Prod.mk.injEq] at hEq
                      rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl⟩
                      have hg1 : 1 ≤ gT + gM := by
                        have : gT + gM ≠ 0 := by intro h0; simp [h0] at hgz
                        omega
                      have hufT : fc6EdgeWNoUnderflow (gT + gM) env.c.halfNeg
                          (buildFc6EdgeW env (buildEar2Shape env.p s1 s2 (orientTag orient) gT gM).bsBase) = true := by
                        cases hu : fc6EdgeWNoUnderflow (gT + gM) env.c.halfNeg
                          (buildFc6EdgeW env (buildEar2Shape env.p s1 s2 (orientTag orient) gT gM).bsBase) <;>
                          simp [hu] at huf ⊢
                      exact ⟨hg1, hufT⟩
                    · exact ih _ out htl hf
    exact hgo (ear2DomainItems env) [] entries hMem hbuild

private theorem materializeFc6Certs_getD_halfNeg_fc6 (env : SliceEnv) (entries : List Fc6PortEntry)
    {idx : Nat} (hidx : idx < entries.length) :
    ((materializeFc6Certs env entries).getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg = env.c.halfNeg := by
  unfold materializeFc6Certs
  have hlt : idx < (entries.map fun ent =>
      materializeFc6Cert (ent.gT + ent.gM) env.c.e1 env.c.e2 env.c.halfNeg ent.edgeW ent.pLi ent.pRi).toArray.size := by
    simp [hidx]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
  simp [materializeFc6Cert]

private theorem opt_ite_eq_some {α : Type _} {c : Bool} {t e : Option α} {x : α}
    (h : (if c = true then t else e) = some x) :
    (c = true ∧ t = some x) ∨ (c = false ∧ e = some x) := by
  cases c <;> simp_all

private theorem maxNatAbs_ge_of_lt (a : Array Int) {i : Nat} (hi : i < a.size) :
    (a.getD i 0).natAbs ≤ maxNatAbs a := by
  have hfold : ∀ (l : List Int) (init : Nat),
      init ≤ l.foldl (fun acc x => max acc x.natAbs) init ∧
      ∀ x ∈ l, x.natAbs ≤ l.foldl (fun acc x => max acc x.natAbs) init := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => nomatch h⟩
    | cons hd tl ih =>
      intro init
      obtain ⟨h1, h2⟩ := ih (max init hd.natAbs)
      refine ⟨le_trans (Nat.le_max_left _ _) h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | htl
      · exact le_trans (Nat.le_max_right _ _) h1
      · exact h2 x htl
  have hmem : a.getD i 0 ∈ a.toList := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    exact Array.getElem_mem_toList hi
  unfold maxNatAbs
  rw [← Array.foldl_toList]
  exact (hfold a.toList 0).2 _ hmem

private theorem buildSortedMap_abs_le {K : Type} [BEq K] [LawfulBEq K] [Hashable K] [Inhabited K]
    {ks : Array K} {vs : Array Int} {m : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap K}
    (hcap : vs.size < 2 ^ 65)
    (hb : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSortedMap ks vs = some m)
    {k : K} {v : Int} (hg : m.getOpt k = some v) :
    v.natAbs ≤ maxNatAbs vs := by
  have hsz : ks.size = vs.size := by
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSortedMap at hb
    by_cases hne : (ks.size != vs.size) = true
    · simp [hne] at hb
    · exact beq_iff_eq.mp (by simpa [bne] using Bool.eq_false_iff.mpr hne)
  exact DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSortedMap_getOpt_sound
    (P := fun _ x => x.natAbs ≤ maxNatAbs vs)
    (hsz ▸ hcap)
    (fun i hi => maxNatAbs_ge_of_lt vs (hsz ▸ hi))
    hb hg

private theorem buildDonorMaps_abs_bounds {bun : K4RawBundle}
    {ds : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.K4DonorSpec} {dm : DonorMaps}
    (hdm : buildDonorMaps ds = some dm)
    (hszP : ds.pArr.size < 2 ^ 65)
    (hszP1 : ds.p1Arr.size < 2 ^ 65)
    (hszP2 : ds.p2Arr.size < 2 ^ 65)
    (hlb : Int.ofNat (4 * maxNatAbs ds.pArr + 8 * maxNatAbs ds.p1Arr +
        32 * maxNatAbs ds.p2Arr + 8 * ds.cp.natAbs) ≤ (-bndFloorInt) * bun.den)
    {sp : BSpec} (hci : sp.ci.natAbs ≤ 1) (hcj : sp.cj.natAbs ≤ 1) :
    bndSpecFloorOk bun dm sp = true := by
  unfold buildDonorMaps at hdm
  simp only [Bind.bind, Option.bind] at hdm
  cases hpM : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSortedMap (_ : Array DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.VKey) ds.pArr with
  | none => rw [hpM] at hdm; cases hdm
  | some pM =>
    rw [hpM] at hdm; dsimp only at hdm
    cases hlxM : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSortedMap (_ : Array DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.EKey) ds.lxArr with
    | none => rw [hlxM] at hdm; cases hdm
    | some lxM =>
      rw [hlxM] at hdm; dsimp only at hdm
      cases hleM : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSortedMap (_ : Array DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.EKey) ds.leArr with
      | none => rw [hleM] at hdm; cases hdm
      | some leM =>
        rw [hleM] at hdm; dsimp only at hdm
        cases hp1M : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSortedMap (_ : Array DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.VKey) ds.p1Arr with
        | none => rw [hp1M] at hdm; cases hdm
        | some p1M =>
          rw [hp1M] at hdm; dsimp only at hdm
          cases hp2M : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSortedMap (_ : Array DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.VKey) ds.p2Arr with
          | none => rw [hp2M] at hdm; cases hdm
          | some p2M =>
            rw [hp2M] at hdm; dsimp only at hdm
            cases hdm
            unfold bndSpecFloorOk
            split_ifs
            · rfl
            · cases dm_u : pM.getOpt sp.bs.ou with
              | none => rfl
              | some _ =>
                cases dm_v : pM.getOpt sp.bs.ov with
                | none => rfl
                | some pj =>
                  cases dm_p1u : p1M.getOpt sp.bs.ou with
                  | none => rfl
                  | some p1i =>
                    cases dm_p1v : p1M.getOpt sp.bs.ov with
                    | none => rfl
                    | some p1j =>
                      cases dm_p2u : p2M.getOpt sp.bs.ou with
                      | none => rfl
                      | some p2i =>
                        cases dm_p2v : p2M.getOpt sp.bs.ov with
                        | none => rfl
                        | some p2j =>
                          have h1 := buildSortedMap_abs_le hszP hpM dm_v
                          have h2 := buildSortedMap_abs_le hszP1 hp1M dm_p1u
                          have h3 := buildSortedMap_abs_le hszP1 hp1M dm_p1v
                          have h4 := buildSortedMap_abs_le hszP2 hp2M dm_p2u
                          have h5 := buildSortedMap_abs_le hszP2 hp2M dm_p2v
                          have hw : (sp.ci * ds.cp + sp.cj * ds.cp).natAbs ≤ 2 * ds.cp.natAbs := by
                            have h1' : (sp.ci * ds.cp).natAbs ≤ ds.cp.natAbs := by
                              rw [Int.natAbs_mul]; exact le_trans (Nat.mul_le_mul_right _ hci) (Nat.one_mul _).le
                            have h2' : (sp.cj * ds.cp).natAbs ≤ ds.cp.natAbs := by
                              rw [Int.natAbs_mul]; exact le_trans (Nat.mul_le_mul_right _ hcj) (Nat.one_mul _).le
                            omega
                          have hd1 : (p1i - p1j).natAbs ≤ 2 * maxNatAbs ds.p1Arr := by omega
                          have hd2 : (p2i - p2j).natAbs ≤ 2 * maxNatAbs ds.p2Arr := by omega
                          have hnat : 4 * pj.natAbs + 4 * (p1i - p1j).natAbs +
                              16 * (p2i - p2j).natAbs + 4 * (sp.ci * ds.cp + sp.cj * ds.cp).natAbs ≤
                              4 * maxNatAbs ds.pArr + 8 * maxNatAbs ds.p1Arr +
                              32 * maxNatAbs ds.p2Arr + 8 * ds.cp.natAbs := by omega
                          simp only [decide_eq_true_eq]
                          exact le_trans (Int.ofNat_le.mpr hnat) hlb

private theorem initSlicePrep_fields {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {pr : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.SlicePrep}
    (hpr : initSlicePrep bun sl pot bFullOverride = some pr) :
    ∃ ds dm,
      bun.donors[sl.pid]? = some ds ∧
      buildDonorMaps ds = some dm ∧
      pr.dm = dm ∧
      pr.p = sliceAutoParams bun sl ∧
      pr.c.M = scaleFla sl.M bun.denF ∧
      pr.c.halfNeg = k4HalfNeg ∧
      pr.c.e1 = sl.e1 ∧
      pr.c.e2 = sl.e2 ∧
      pr.bun = bun := by
  unfold initSlicePrep at hpr
  by_cases hbr : (sl.brGuard != 0 || sl.nu != 0 || !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkU30Scale bun.uNum bun.uDen) = true
  · simp only [hbr, ↓reduceIte] at hpr; cases hpr
  · simp only [Bool.eq_false_iff.mpr hbr, Bool.false_eq_true, ↓reduceIte] at hpr
    by_cases hex : (bun.kind != 102 && !sl.exclCore.isEmpty) = true
    · simp only [hex, ↓reduceIte] at hpr; cases hpr
    · simp only [Bool.eq_false_iff.mpr hex, Bool.false_eq_true, ↓reduceIte] at hpr
      cases hknd : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat bun.kind with
      | none => rw [hknd] at hpr; cases hpr
      | some knd =>
        cases hds : bun.donors[sl.pid]? with
        | none => rw [hknd, hds] at hpr; cases hpr
        | some ds =>
          rw [hknd, hds] at hpr; dsimp only at hpr
          cases hdm : buildDonorMaps ds with
          | none => rw [hdm] at hpr; cases hpr
          | some dm =>
            rw [hdm] at hpr; dsimp only at hpr
            rcases opt_ite_eq_some hpr with ⟨_, hnone⟩ | ⟨_, hpr2⟩
            · cases hnone
            · rcases opt_ite_eq_some hpr2 with ⟨_, hnone⟩ | ⟨_, hsome⟩
              · cases hnone
              · cases hsome; exact ⟨ds, dm, rfl, hdm, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem initSliceTables_bnd_fields {cache : K2VerifiedCache} {pr : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.SlicePrep}
    {tb : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.SliceTables}
    (htb : initSliceTables cache pr = some tb) :
    tb.bndKeys = (collectUsedSets pr.p).2.toSorted cmpBSpec ∧
    buildIndexMap tb.bndKeys = some tb.bndIdxMap := by
  unfold initSliceTables at htb; dsimp only at htb
  cases hFB : (((collectUsedSets pr.p).1.toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFKey).filter
      (fun f => f.tag != DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD)).mapM
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.lookupFaceVerified cache pr.dm pr.bun.den) with
  | none => rw [hFB] at htb; cases htb
  | some fB =>
    cases hPB : (((collectUsedSets pr.p).1.toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFKey).filter
        (fun f => f.tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD)).mapM
        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.lookupFaceVerified cache pr.dm pr.bun.den) with
    | none => rw [hFB, hPB] at htb; cases htb
    | some pB =>
      cases hBB : ((collectUsedSets pr.p).2.toSorted cmpBSpec).mapM
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.lookupBndVerified cache pr.bun pr.dm) with
      | none => rw [hFB, hPB, hBB] at htb; cases htb
      | some bB =>
        cases hFM : buildIndexMap (((collectUsedSets pr.p).1.toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFKey).filter
            (fun f => f.tag != DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD)) with
        | none => rw [hFB, hPB, hBB, hFM] at htb; cases htb
        | some fM =>
          cases hPM : buildIndexMap (((collectUsedSets pr.p).1.toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFKey).filter
              (fun f => f.tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD)) with
          | none => rw [hFB, hPB, hBB, hFM, hPM] at htb; cases htb
          | some pM =>
            cases hBM : buildIndexMap ((collectUsedSets pr.p).2.toSorted cmpBSpec) with
            | none => rw [hFB, hPB, hBB, hFM, hPM, hBM] at htb; cases htb
            | some bM =>
              cases hTM : buildIndexMap pr.tauAll with
              | none => rw [hFB, hPB, hBB, hFM, hPM, hBM, hTM] at htb; cases htb
              | some tM =>
                cases hQM : buildIndexMap pr.keptQBs with
                | none => rw [hFB, hPB, hBB, hFM, hPM, hBM, hTM, hQM] at htb; cases htb
                | some qM =>
                  cases hPi : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandK4Pi02 pr.pot with
                  | none => rw [hFB, hPB, hBB, hFM, hPM, hBM, hTM, hQM, hPi] at htb; cases htb
                  | some piPair =>
                    rcases piPair with ⟨pi0, pi2⟩
                    rw [hFB, hPB, hBB, hFM, hPM, hBM, hTM, hQM, hPi] at htb
                    cases htb; exact ⟨rfl, hBM⟩

private theorem initSliceEnv_bnd_fields {cache : K2VerifiedCache} {bun : K4RawBundle}
    {sl : K4RawSlice} {pot : K4PotSlice} {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env) :
    ∃ ds dm,
      bun.donors[sl.pid]? = some ds ∧
      buildDonorMaps ds = some dm ∧
      env.dm = dm ∧
      env.p = sliceAutoParams bun sl ∧
      env.c.M = scaleFla sl.M bun.denF ∧
      env.c.halfNeg = k4HalfNeg ∧
      env.c.e1 = sl.e1 ∧
      env.c.e2 = sl.e2 ∧
      env.bndKeys = (collectUsedSets (sliceAutoParams bun sl)).2.toSorted cmpBSpec ∧
      buildIndexMap env.bndKeys = some env.bndIdxMap := by
  unfold initSliceEnv at hinit
  cases hpr : initSlicePrep bun sl pot bFullOverride with
  | none => rw [hpr] at hinit; cases hinit
  | some pr =>
    rw [hpr] at hinit; dsimp only at hinit
    obtain ⟨ds, dm, hdsOpt, hdmOpt, hprDm, hprP, hprM, hprH, hprE1, hprE2, _⟩ := initSlicePrep_fields hpr
    cases htb : initSliceTables cache pr with
    | none => rw [htb] at hinit; cases hinit
    | some tb =>
      rw [htb] at hinit; dsimp only at hinit
      obtain ⟨htbK, htbM⟩ := initSliceTables_bnd_fields htb
      rcases opt_ite_eq_some hinit with ⟨_, hnone⟩ | ⟨_, hinit2⟩
      · cases hnone
      · cases hSK : buildIndexMap (_ : Array DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.VKey) with
        | none => rw [hSK] at hinit2; cases hinit2
        | some skMap =>
          cases hPsi : Array.mapM (m := Option)
              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCheckedPsiBlock _ _ _ _ _ _ _ _)
              (List.range _).toArray with
          | none => rw [hSK, hPsi] at hinit2; cases hinit2
          | some psiBlks =>
            rw [hSK, hPsi] at hinit2; cases hinit2
            exact ⟨ds, dm, hdsOpt, hdmOpt, hprDm, hprP, hprM, hprH, hprE1, hprE2, hprP ▸ htbK, htbM⟩

/-- Extract exact `env.bndSlotOpt` lookup + `K2BoundaryCert` floor from `initSliceEnv = some env`
and `checkFc6SliceOpt bun sl = true`. -/
theorem fc6_edgeW_gt_halfNeg_of_check
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hOpt : checkFc6SliceOpt bun sl = true)
    (hFac : env.p.factoredC6 = 1)
    {s1 s2 : DPState} {orient : K4Ear2Orient} {gT gM t kd bp bn : Nat}
    (hMem : (s1, s2, orient, gT, gM) ∈ ear2DomainItems env)
    (ht : t < gT + gM)
    (hkd : kd < 2) (hbp : bp < 2) (hbn : bn < 2)
    (hE10 : env.c.e1 = 0 → kd = 0 ∧ bp = 0 ∧ bn = 0)
    (hE11 : env.c.e1 = 1 → kd + bp + bn ≤ 1) :
    env.c.halfNeg < fc6GetW (buildFc6EdgeW env (buildEar2Shape env.p s1 s2 (orientTag orient) gT gM).bsBase)
      t kd bp bn (env.c.halfNeg * 2) := by
  have hwf := initSliceEnv_wf hcache hinit
  have hfacSl : sl.factoredC6 = 1 := (congrArg (·.factoredC6) hwf.2.2.2.2.1).symm.trans hFac
  obtain ⟨ds, dm, hdsOpt, hdmOpt, hdmEq, hpEqW, hMEq, hHalfEq, hE1Eq, hE2Eq, hBndKeysEq, hBMEq⟩ :=
    initSliceEnv_bnd_fields hinit
  unfold checkFc6SliceOpt at hOpt
  have hne : (sl.factoredC6 != 1) = false := by rw [hfacSl]; rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hOpt
  by_cases hbad : (sl.a != 0 || sl.e2 != 0 || sl.maxC2 != 1 || decide (3 < sl.e1) || decide (bun.den ≤ 0)) = true
  · simp only [gt_iff_lt, hbad, ↓reduceIte] at hOpt; cases hOpt
  · have hbadF : (sl.a != 0 || sl.e2 != 0 || sl.maxC2 != 1 || decide (3 < sl.e1) || decide (bun.den ≤ 0)) = false :=
      Bool.eq_false_iff.mpr hbad
    simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at hOpt
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not] at hbadF
    have hdenPos : 0 < bun.den := by have := hbadF.2; omega
    set mPen := scaleFla sl.M bun.denF
    set baseLb : Int := bndFloorInt * (S : Int)
    by_cases hlbBad : (!(decide (k4HalfNeg < baseLb) && decide (k4HalfNeg < baseLb - mPen))) = true
    · simp only [hlbBad, ↓reduceIte] at hOpt; cases hOpt
    · have hlbF : (!(decide (k4HalfNeg < baseLb) && decide (k4HalfNeg < baseLb - mPen))) = false :=
        Bool.eq_false_iff.mpr hlbBad
      simp only [hlbF, Bool.false_eq_true, ↓reduceIte] at hOpt
      simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at hlbF
      have hMemBnd : ∃ dgT gM', gT = 1 + dgT ∧ gM = gM' ∧
          dgT < env.p.gMax ∧
          gM' < min env.p.gMax (if 1 + dgT ≤ (if env.p.maxMp > 0 then env.p.maxMp else 2 * env.p.gMax)
            then (if env.p.maxMp > 0 then env.p.maxMp else 2 * env.p.gMax) - (1 + dgT) else 0) + 1 := by
        unfold ear2DomainItems at hMem
        by_cases hmc : (!env.c.maxC2) = true
        · simp [hmc] at hMem
        · simp only [hmc, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap] at hMem
          obtain ⟨s1', _, hMem⟩ := hMem
          by_cases h1p : (env.isD1Prune && s1'.xb != 0) = true
          · simp [h1p] at hMem
          · simp only [h1p, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap] at hMem
            obtain ⟨s2', _, hMem⟩ := hMem
            by_cases h2p : (env.isD1Prune && s2'.xb != 0) = true
            · simp [h2p] at hMem
            · simp only [h2p, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
                List.mem_range, List.mem_map, Prod.mk.injEq] at hMem
              obtain ⟨or', _, dgT, hdgT, gM', hgM', hEq⟩ := hMem
              exact ⟨dgT, gM', hEq.2.2.2.1.symm, hEq.2.2.2.2.symm, hdgT, hgM'⟩
      obtain ⟨dgT, gM', rfl, rfl, hdgT, hgM'⟩ := hMemBnd
      rw [hpEqW] at hdgT hgM'
      simp only [hdsOpt] at hOpt
      by_cases hszBad : (!(decide (ds.pArr.size < 2 ^ 65) && decide (ds.p1Arr.size < 2 ^ 65) &&
          decide (ds.p2Arr.size < 2 ^ 65))) = true
      · simp only [hszBad, ↓reduceIte] at hOpt; cases hOpt
      · have hszF : (!(decide (ds.pArr.size < 2 ^ 65) && decide (ds.p1Arr.size < 2 ^ 65) &&
            decide (ds.p2Arr.size < 2 ^ 65))) = false := Bool.eq_false_iff.mpr hszBad
        simp only [hszF, Bool.false_eq_true, ↓reduceIte] at hOpt
        simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at hszF
        set lb : Nat := 4 * maxNatAbs ds.pArr + 8 * maxNatAbs ds.p1Arr +
                        32 * maxNatAbs ds.p2Arr + 8 * ds.cp.natAbs
        by_cases hlb2Bad : (!(decide (Int.ofNat lb ≤ (-bndFloorInt) * bun.den))) = true
        · simp only [hlb2Bad, ↓reduceIte] at hOpt; cases hOpt
        · have hlb2F : (!(decide (Int.ofNat lb ≤ (-bndFloorInt) * bun.den))) = false :=
            Bool.eq_false_iff.mpr hlb2Bad
          simp only [hlb2F, Bool.false_eq_true, ↓reduceIte, ← hBndKeysEq, hBMEq] at hOpt
          simp only [Bool.not_eq_false', decide_eq_true_eq] at hlb2F
          have hgb1 : s1.gbStd ∈ ([0, 1, 2] : List Nat) := by
            simp only [DPState.gbStd, List.mem_cons, List.not_mem_nil, or_false]; omega
          have hgb2 : s2.gbStd ∈ ([0, 1, 2] : List Nat) := by
            simp only [DPState.gbStd, List.mem_cons, List.not_mem_nil, or_false]; omega
          simp only [List.all_eq_true] at hOpt
          have hor' : orient ∈ [K4Ear2Orient.left2L, K4Ear2Orient.right2R] := by
            cases orient <;> simp
          have h1 := hOpt s1.gbStd hgb1 s2.gbStd hgb2 orient hor' dgT
            (List.mem_range.mpr hdgT) gM (List.mem_range.mpr hgM')
          simp only [allIdx_iff] at h1
          have h2 := h1 t ht kd hkd
          have hkdE1 : ((kd == 1) && (sl.e1 == 0)) = false := by
            cases hkd1 : kd == 1 with
            | false => simp
            | true =>
              have : kd = 1 := beq_iff_eq.mp hkd1
              have : sl.e1 ≠ 0 := fun h0 => by have := (hE10 (hE1Eq.trans h0)).1; omega
              simp [this]
          simp only [hkdE1, Bool.false_eq_true, ↓reduceIte, allIdx_iff] at h2
          have h3 := h2 bp hbp bn hbn
          have hsk0 : ((sl.e1 == 0) && (kd != 0 || bp != 0 || bn != 0)) = false := by
            cases h0 : sl.e1 == 0 with
            | false => simp
            | true =>
              obtain ⟨a, b, c⟩ := hE10 (hE1Eq.trans (beq_iff_eq.mp h0))
              simp [a, b, c]
          have hsk1 : ((sl.e1 == 1) && decide (1 < kd + bp + bn)) = false := by
            cases h1e : sl.e1 == 1 with
            | false => simp
            | true =>
              have := hE11 (hE1Eq.trans (beq_iff_eq.mp h1e))
              simp [show ¬(1 < kd + bp + bn) by omega]
          simp only [hsk0, hsk1, Bool.false_eq_true, ↓reduceIte, gt_iff_lt] at h3
          set be : Int := if kd == 1 then 1 else 0
          set shG := buildEar2Shape (sliceAutoParams bun sl) ⟨false, 0, s1.gbStd, 0, 0⟩
            ⟨false, 0, s2.gbStd, 0, 0⟩ (orientTag orient) (1 + dgT) gM
          set sp : BSpec := ⟨shG.bsBase.getD t default, kd, be - (bp : Int), be - (bn : Int)⟩
          cases hidx : env.bndIdxMap.getOpt sp with
          | none => simp [hidx] at h3
          | some idx =>
            simp only [hidx, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h3
            obtain ⟨⟨hidxNN, hidxLt⟩, hkeyEq⟩ := h3
            have hbsEq : (buildEar2Shape env.p s1 s2 (orientTag orient) (1 + dgT) gM).bsBase =
                shG.bsBase := by
              rw [hpEqW]; exact buildEar2Shape_bsBase_eq_gb _ s1 s2 _ _ _
            have hslot : env.bndSlotOpt sp = some (idx.toNat, env.bndBounds.getD idx.toNat 0) := by
              unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.SliceEnv.bndSlotOpt
              rw [hidx]; dsimp only [Bind.bind, Option.bind]
              simp only [hidxNN, decide_true, Bool.true_and,
                show idx.toNat < env.bndBounds.size by rw [hwf.1.bnd_sz]; exact hidxLt,
                ↓reduceIte]
            obtain ⟨bsp, hbsp, hcert⟩ := hwf.1.bnd_cert idx.toNat
              (by rw [hwf.1.bnd_sz]; exact hidxLt)
            rw [hwf.2.1, hdmEq, hkeyEq] at hbsp
            have hciLe : sp.ci.natAbs ≤ 1 := by dsimp [sp, be]; by_cases hk1 : kd = 1 <;> simp [hk1] <;> omega
            have hcjLe : sp.cj.natAbs ≤ 1 := by dsimp [sp, be]; by_cases hk1 : kd = 1 <;> simp [hk1] <;> omega
            have hflSp : bndSpecFloorOk bun dm sp = true :=
              buildDonorMaps_abs_bounds hdmOpt hszF.1.1 hszF.1.2 hszF.2 hlb2F hciLe hcjLe
            have hvalGe : bndFloorInt * (S : Int) ≤ env.bndBounds.getD idx.toNat 0 :=
              bsp_val_ge_floor hdenPos hbsp hcert hflSp (by dsimp [sp]; omega)
            have hW_eq : fc6GetW (buildFc6EdgeW env
                (buildEar2Shape env.p s1 s2 (orientTag orient) (1 + dgT) gM).bsBase)
                t kd bp bn (env.c.halfNeg * 2) =
                env.bndBounds.getD idx.toNat 0 - (if kd == 1 then mPen else 0) := by
              have hsooSz : ∀ (sv : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.VKey) (s : DPState) (gL gR : Nat)
                  (eL eR : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.EKey) (inF : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.VKey → DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.EKey),
                  (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sooFanStd sv s gL gR eL eR inF).2.size = s.g := fun sv s gL gR eL eR inF => by
                unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sooFanStd; dsimp only
                by_cases hg : s.g == 0
                · simp [beq_iff_eq.mp hg]
                · simp [hg]
              have htbSz : t < shG.bsBase.size := by
                dsimp only [shG, buildEar2Shape]
                split_ifs <;> simp only [Array.size_append, hsooSz] <;> omega
              unfold fc6GetW buildFc6EdgeW
              rw [hbsEq]
              have hbeEq : (if 0 < kd then (1 : Int) else 0) = be := by
                dsimp [be]; by_cases hk1 : kd = 1 <;> simp [hk1]; omega
              have hspEq : (⟨shG.bsBase[t]'htbSz, kd, be - (bp : Int), be - (bn : Int)⟩ : BSpec) = sp := by
                dsimp [sp]; congr 1
                rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem htbSz, Option.getD_some]
              have hE2Zero : env.c.e2 = 0 := hE2Eq.trans hbadF.1.1.1.2
              have hbeEq' : (if 0 < (⟨kd, by omega⟩ : Fin 3) then (1 : Int) else 0) = be := by
                change (if 0 < kd then (1 : Int) else 0) = be; exact hbeEq
              simp only [Array.getD_eq_getD_getElem?]
              simp [htbSz, show kd < 3 by omega, hbp, hbn, hE2Zero, hbeEq', hMEq, mPen,
                hspEq, hslot]
              have hcond : ¬((((kd = 1 ∧ env.c.e1 = 0 ∨ kd = 2) ∨ (env.c.e1 = 1 ∧ ¬kd = 0) ∧ bp = 1) ∨
                  env.c.e1 = 1 ∧ (¬kd = 0 ∧ bn = 1 ∨ bp = 1 ∧ bn = 1)) ∨
                  env.c.e1 = 0 ∧ ((¬kd = 0 ∨ ¬bp = 0) ∨ ¬bn = 0)) := by
                rintro ((((⟨h1, he0⟩ | h2) | ⟨⟨he1, hk⟩, hb⟩) | ⟨he1, hc⟩) | ⟨he0, hc⟩)
                · obtain ⟨a, _, _⟩ := hE10 he0; omega
                · omega
                · have := hE11 he1; omega
                · have := hE11 he1; omega
                · obtain ⟨a, b, c⟩ := hE10 he0; omega
              simp only [hcond, ↓reduceIte]
              simp only [show kd ≠ 2 by omega, ↓reduceIte]
            rw [hW_eq, hHalfEq]
            by_cases hk1 : kd == 1
            · simp only [hk1, ↓reduceIte]; omega
            · simp only [hk1, Bool.false_eq_true, ↓reduceIte]; omega

/-- Exact `pairIdxOf` value on `getPairs e1 0 0`. -/
private theorem pairIdxOf_getPairs_eq {e1 : Nat} {a b : Bool}
    (hle : (if a then 1 else 0) + (if b then 1 else 0) ≤ e1) :
    pairIdxOf (getPairs e1 0 0) (cutPairToPair (a, b)) =
      (if a then 1 else 0) * 2 + (if b then 1 else 0) ∧
    (if a then 1 else 0) * 2 + (if b then 1 else 0) < (getPairs e1 0 0).size := by
  cases e1 with
  | zero =>
    cases a <;> cases b <;> simp at hle ⊢
    refine ⟨?_, ?_⟩
    · unfold pairIdxOf getPairs cutPairToPair pairIdxOfAux; simp
    · unfold getPairs; simp
  | succ e1' =>
    cases e1' with
    | zero =>
      cases a <;> cases b <;> simp at hle ⊢
      · refine ⟨?_, by unfold getPairs; simp⟩
        unfold pairIdxOf getPairs cutPairToPair pairIdxOfAux; simp
      · refine ⟨?_, by unfold getPairs; simp⟩
        unfold pairIdxOf getPairs cutPairToPair pairIdxOfAux; simp
        unfold pairIdxOfAux; simp
      · refine ⟨?_, by unfold getPairs; simp⟩
        unfold pairIdxOf getPairs cutPairToPair pairIdxOfAux; simp
        unfold pairIdxOfAux; simp
        unfold pairIdxOfAux; simp
    | succ e1'' =>
      cases a <;> cases b
      · refine ⟨?_, by unfold getPairs; simp⟩
        unfold pairIdxOf getPairs cutPairToPair pairIdxOfAux; simp
      · refine ⟨?_, by unfold getPairs; simp⟩
        unfold pairIdxOf getPairs cutPairToPair pairIdxOfAux; simp
        unfold pairIdxOfAux; simp
      · refine ⟨?_, by unfold getPairs; simp⟩
        unfold pairIdxOf getPairs cutPairToPair pairIdxOfAux; simp
        unfold pairIdxOfAux; simp
        unfold pairIdxOfAux; simp
      · refine ⟨?_, by unfold getPairs; simp⟩
        unfold pairIdxOf getPairs cutPairToPair pairIdxOfAux; simp
        unfold pairIdxOfAux; simp
        unfold pairIdxOfAux; simp
        unfold pairIdxOfAux; simp

private theorem finRotate_iterate_val_fc6 {n : Nat} (x : Fin n) :
    ∀ k : Nat, ((finRotate n)^[k] x).val = (x.val + k) % n := by
  intro k
  induction k generalizing x with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih,
      DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
      Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k]

private theorem finRotate_iterate_inj_fc6 {n : Nat} (x : Fin n) {a b : Nat}
    (ha : a < n) (hb : b < n)
    (heq : (finRotate n)^[a] x = (finRotate n)^[b] x) : a = b := by
  have hv := congrArg Fin.val heq
  rw [finRotate_iterate_val_fc6 x a, finRotate_iterate_val_fc6 x b] at hv
  have hx := x.isLt
  by_cases hxa : x.val + a < n <;> by_cases hxb : x.val + b < n
  · rw [Nat.mod_eq_of_lt hxa, Nat.mod_eq_of_lt hxb] at hv; omega
  · have hb' : (x.val + b) % n = x.val + b - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt hxa, hb'] at hv; omega
  · have ha' : (x.val + a) % n = x.val + a - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ha', Nat.mod_eq_of_lt hxb] at hv; omega
  · have ha' : (x.val + a) % n = x.val + a - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hb' : (x.val + b) % n = x.val + b - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ha', hb'] at hv; omega

/-- **Exact `K4SliceParamBoundsA0.fc6_weights_ok` closure from `checkFc6SliceOpt` + `buildFc6Entries`**
(works for all `65/65` `factoredC6 = 1, a = 0` slices and ANY `K2CacheVerified` cache, with zero
dependence on `k4HintPayload`, `evalK4Fc6OutMax`, or `entries.any` in `native_decide`). -/
theorem fc6_weights_ok_of_check_and_build
    {eval : K2EvaluatorSpec} {cache : K2VerifiedCache}
    (hcache : K2CacheVerified eval cache)
    {bun : K4RawBundle} {sl : K4RawSlice} {pot : K4PotSlice}
    {bFullOverride : Option Nat} {env : SliceEnv}
    (hinit : initSliceEnv cache bun sl pot bFullOverride = some env)
    (hOpt : checkFc6SliceOpt bun sl = true)
    {pi1 : Array Int} {entries : List Fc6PortEntry}
    (hbuild : buildFc6Entries env = some entries)
    {D : RadialStrictVoronoiCover 30 radius}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hDomMem : ∀ j : Fin CD.R, match CD.step j with
      | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ _ =>
          (DPState.ofShellSig (CD.core_sig j),
           DPState.ofShellSig (CD.core_sig (finRotate CD.R j)),
           orient, gT, gM) ∈ ear2DomainItems env ∧
          gT + gM + 2 ≤ (materializeK4SliceCert env pi1 entries).B0
      | _ => True) :
    env.p.factoredC6 = 1 → ∀ j : Fin CD.R,
      let cert := materializeK4SliceCert env pi1 entries
      match CD.step j with
      | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ fanB =>
          let s1 := DPState.ofShellSig (CD.core_sig j)
          let s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
          let ck := fanB.map fun i => blockCutKind (E.blocks i)
          let pL := cutPairAt E (CD.stepStartPos j)
          let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
          let cb := fanB.map fun i => decide (blockCutKind (E.blocks i) ≠ .ord)
          ∃ (idx : Nat) (hidx : idx < entries.length),
            let ent := entries[idx]'hidx
            ent.s1 = s1 ∧ ent.s2 = s2 ∧ ent.orient = orient ∧ ent.gT = gT ∧ ent.gM = gM ∧
            ent.pLi = pairIdxOf env.c.pairs (cutPairToPair pL) ∧
            ent.pRi = pairIdxOf env.c.pairs (cutPairToPair pR) ∧
            (∀ t < gT + gM,
              let bp := if t == 0 then (if pL.1 then 1 else 0)
                        else (if cb.getD (t - 1) false then 1 else 0)
              let bn := if t + 1 < gT + gM then (if cb.getD (t + 1) false then 1 else 0)
                        else (if pR.2 then 1 else 0)
              (cert.fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg <
                fc6GetW ent.edgeW t (ck.getD t .ord).toNat bp bn
                  ((cert.fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg * 2))
      | _ => True := by
  intro hFac j
  have hwf := initSliceEnv_wf hcache hinit
  have hfacSl : sl.factoredC6 = 1 := (congrArg (·.factoredC6) hwf.2.2.2.2.1).symm.trans hFac
  have hOpt' := hOpt
  unfold checkFc6SliceOpt at hOpt'
  have hne : (sl.factoredC6 != 1) = false := by rw [hfacSl]; rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hOpt'
  have hokFlags : ¬(sl.a != 0 || sl.e2 != 0 || sl.maxC2 != 1 || decide (3 < sl.e1) || decide (bun.den ≤ 0)) = true := by
    intro hb; simp only [gt_iff_lt, hb, ↓reduceIte] at hOpt'; cases hOpt'
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not,
    Bool.not_eq_true] at hokFlags
  have haZ : env.c.a = 0 := hwf.2.2.2.2.2.2.2.2.2.2.1.trans hokFlags.1.1.1.1
  have he2Z : env.c.e2 = 0 := hwf.2.2.2.2.2.2.2.2.2.2.2.1.trans hokFlags.1.1.1.2
  have hMaxC2 : env.c.maxC2 = true := by
    rw [hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hokFlags.1.1.2]; rfl
  let cert := materializeK4SliceCert env pi1 entries
  have hcertE1 : cert.e1 = env.c.e1 := rfl
  have hcertE2 : cert.e2 = env.c.e2 := rfl
  have hcertA : cert.a = env.c.a := rfl
  have hNoQuad : ∀ i : Fin cert.B0, isQuadBlock (E.blocks i) = false := by
    intro i; cases hq : isQuadBlock (E.blocks i) with
    | false => rfl
    | true =>
      have hpos : 0 < (Finset.univ.filter fun b : Fin cert.B0 => isQuadBlock (E.blocks b) = true).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hq⟩⟩
      rw [CD.quad2_blocks_count.trans (hcertE2.trans he2Z)] at hpos; omega
  have hNoLeaf : ∀ i : Fin cert.B0, isLeafBlock (E.blocks i) = false := by
    intro i; cases hl : isLeafBlock (E.blocks i) with
    | false => rfl
    | true =>
      have hpos : 0 < (Finset.univ.filter fun b : Fin cert.B0 => isLeafBlock (E.blocks b) = true).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hl⟩⟩
      rw [CD.leaf_blocks_count.trans (hcertA.trans haZ)] at hpos; omega
  have hCutEqEar : ∀ i : Fin cert.B0, E.cutBit i = isSingleEarBlock (E.blocks i) := fun i => by
    have hq := hNoQuad i; have hl := hNoLeaf i
    unfold K4ExcisedComplex.cutBit
    cases hb : E.blocks i <;>
      simp [DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.K4ExcisionBlock.isCut, isSingleEarBlock, isQuadBlock, isLeafBlock, hb] at hq hl ⊢
  have hKindEq : ∀ i : Fin cert.B0, blockCutKind (E.blocks i) ≠ .ord ↔ E.cutBit i = true := fun i => by
    have hq := hNoQuad i; have hl := hNoLeaf i; rw [hCutEqEar i]
    cases hb : E.blocks i <;> simp [blockCutKind, isSingleEarBlock, isQuadBlock, isLeafBlock, hb] at hq hl ⊢
  have hKindToNat : ∀ i : Fin cert.B0,
      (blockCutKind (E.blocks i)).toNat = if E.cutBit i then 1 else 0 := fun i => by
    have hq := hNoQuad i; have hl := hNoLeaf i; rw [hCutEqEar i]
    cases hb : E.blocks i <;>
      simp [blockCutKind, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4CutKind.toNat, isSingleEarBlock, isQuadBlock, isLeafBlock, hb] at hq hl ⊢
  cases hst : CD.step j with
  | directSSO _ => simp
  | singlePocket _ _ _ _ _ _ _ _ => simp
  | doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB =>
    have hDom := hDomMem j; rw [hst] at hDom
    obtain ⟨hInDom, hgLeB0⟩ := hDom
    have hFanLen : fanB.length = gT + gM := by have hl := CD.step_len_ok j; rw [hst] at hl; exact hl
    have hB0Pos : 0 < cert.B0 := by change gT + gM + 2 ≤ cert.B0 at hgLeB0; omega
    have hFlatLen :
        ((List.finRange CD.R).flatMap fun j' => CD.coreFanBnds j' ++ (CD.step j').fanBnds).length =
        cert.B0 := by
      have h := congrArg List.length CD.bnds_cyclic
      simpa only [List.length_map, List.length_finRange] using h
    have hTotLen :
        ((List.finRange CD.R).map fun k =>
          (CD.coreFanBnds k).length + ((CD.step k).fanBnds).length).sum = cert.B0 := by
      calc ((List.finRange CD.R).map fun k =>
              (CD.coreFanBnds k).length + ((CD.step k).fanBnds).length).sum
          = ((List.finRange CD.R).map fun k =>
              (CD.coreFanBnds k ++ (CD.step k).fanBnds).length).sum := by
            congr 1; apply List.map_congr_left; intro k _; rw [List.length_append]
        _ = ((List.finRange CD.R).flatMap fun k =>
              CD.coreFanBnds k ++ (CD.step k).fanBnds).length := List.length_flatMap.symm
        _ = cert.B0 := hFlatLen
    have hFlatAt : ∀ (j' : Fin CD.R) (t : Nat) (ht : t < (CD.step j').fanBnds.length),
        ((CD.step j').fanBnds[t]'ht) =
          (finRotate cert.B0)^[CD.coreBndOffset j' + (CD.coreFanBnds j').length + t] CD.bnds_start := by
      intro j' t ht
      have htk : (List.finRange CD.R).take (j'.val + 1) =
          (List.finRange CD.R).take j'.val ++ [j'] := by
        rw [List.take_succ_eq_append_getElem (by simp [j'.isLt])]; simp [List.getElem_finRange]
      have hOff : CD.coreBndOffset j' + (CD.coreFanBnds j').length + t < cert.B0 := by
        have hsum :
            (((List.finRange CD.R).take j'.val).map fun k =>
              (CD.coreFanBnds k).length + ((CD.step k).fanBnds).length).sum +
            ((CD.coreFanBnds j').length + ((CD.step j').fanBnds).length) ≤
            ((List.finRange CD.R).map fun k =>
              (CD.coreFanBnds k).length + ((CD.step k).fanBnds).length).sum := by
          conv_rhs => rw [← List.take_append_drop (j'.val + 1) (List.finRange CD.R), htk]
          rw [List.map_append, List.map_append, List.sum_append, List.sum_append]; simp
        unfold K4CorridorDecomp.coreBndOffset; omega
      have hLhs :
          (((List.finRange CD.R).flatMap fun k => CD.coreFanBnds k ++ (CD.step k).fanBnds).getD
            (CD.coreBndOffset j' + (CD.coreFanBnds j').length + t) ⟨0, hB0Pos⟩) =
          (CD.step j').fanBnds[t]'ht := by
        have hdecomp : (List.finRange CD.R) =
            (List.finRange CD.R).take j'.val ++ [j'] ++ (List.finRange CD.R).drop (j'.val + 1) := by
          conv_lhs => rw [← List.take_append_drop (j'.val + 1) (List.finRange CD.R), htk]
        have hprefLen :
            (((List.finRange CD.R).take j'.val).flatMap fun k => CD.coreFanBnds k ++ (CD.step k).fanBnds).length =
            CD.coreBndOffset j' := by
          unfold K4CorridorDecomp.coreBndOffset; rw [List.length_flatMap]
          congr 1; apply List.map_congr_left; intro k _; rw [List.length_append]
        set pref := ((List.finRange CD.R).take j'.val).flatMap fun k => CD.coreFanBnds k ++ (CD.step k).fanBnds
        set suff := ((List.finRange CD.R).drop (j'.val + 1)).flatMap fun k => CD.coreFanBnds k ++ (CD.step k).fanBnds
        have hFlatEq : ((List.finRange CD.R).flatMap fun k => CD.coreFanBnds k ++ (CD.step k).fanBnds) =
            pref ++ (CD.coreFanBnds j' ++ (CD.step j').fanBnds) ++ suff := by
          conv_lhs => rw [hdecomp, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
        rw [hFlatEq, List.getD_eq_getElem _ _ (by
          rw [List.length_append, List.length_append, hprefLen, List.length_append]; omega)]
        rw [List.getElem_append_left (by rw [List.length_append, hprefLen, List.length_append]; omega)]
        rw [List.getElem_append_right (by rw [hprefLen]; omega)]
        have hidx1 : CD.coreBndOffset j' + (CD.coreFanBnds j').length + t - pref.length =
            (CD.coreFanBnds j').length + t := by rw [hprefLen]; omega
        simp only [hidx1]; rw [List.getElem_append_right (by omega)]; simp
      have hRhs :
          (((List.finRange CD.R).flatMap fun k => CD.coreFanBnds k ++ (CD.step k).fanBnds).getD
            (CD.coreBndOffset j' + (CD.coreFanBnds j').length + t) ⟨0, hB0Pos⟩) =
          (finRotate cert.B0)^[CD.coreBndOffset j' + (CD.coreFanBnds j').length + t] CD.bnds_start := by
        rw [CD.bnds_cyclic, List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_finRange]; exact hOff)]
        simp only [List.getElem_map, List.getElem_finRange]; rfl
      exact hLhs.symm.trans hRhs
    have hFanB_eq : ∀ (t : Nat) (ht : t < gT + gM),
        fanB[t]'(hFanLen.symm ▸ ht) = (finRotate cert.B0)^[t] (CD.stepStartPos j) := fun t ht => by
      have hstB : (CD.step j).fanBnds = fanB := by rw [hst]; rfl
      have h := hFlatAt j t (by rw [hstB]; exact hFanLen.symm ▸ ht)
      simp only [hstB] at h; rw [h]
      unfold K4CorridorDecomp.stepStartPos
      rw [← Function.iterate_add_apply, Nat.add_comm t]
    have hEndEq : (finRotate cert.B0)^[gT + gM] (CD.stepStartPos j) =
        CD.coreStartPos (finRotate CD.R j) := by
      unfold K4CorridorDecomp.stepStartPos K4CorridorDecomp.coreStartPos
      rw [← Function.iterate_add_apply,
        show gT + gM + (CD.coreBndOffset j + (CD.coreFanBnds j).length) =
          CD.coreBndOffset j + ((CD.coreFanBnds j).length + ((CD.step j).fanBnds).length) by
          have hstB : (CD.step j).fanBnds = fanB := by rw [hst]; rfl
          rw [hstB, hFanLen]; omega]
      by_cases hlast : j.val + 1 < CD.R
      · have hrotVal : (finRotate CD.R j).val = j.val + 1 := by
          rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
            Nat.mod_eq_of_lt hlast]
        have hOffNext : CD.coreBndOffset (finRotate CD.R j) =
            CD.coreBndOffset j + ((CD.coreFanBnds j).length + ((CD.step j).fanBnds).length) := by
          unfold K4CorridorDecomp.coreBndOffset
          rw [hrotVal, List.take_succ_eq_append_getElem (by simp [j.isLt])]; simp [List.getElem_finRange]
        rw [hOffNext]
      · have hlastEq : j.val + 1 = CD.R := by have := j.isLt; omega
        have hrot0 : (finRotate CD.R j).val = 0 := by
          rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, hlastEq, Nat.mod_self]
        have hOff0 : CD.coreBndOffset (finRotate CD.R j) = 0 := by
          unfold K4CorridorDecomp.coreBndOffset; rw [hrot0]; simp
        have hSumTot : CD.coreBndOffset j + ((CD.coreFanBnds j).length + ((CD.step j).fanBnds).length) =
            cert.B0 := by
          have htk : (List.finRange CD.R).take (j.val + 1) = List.finRange CD.R :=
            List.take_of_length_le (by simp [hlastEq])
          have htk2 : (List.finRange CD.R).take (j.val + 1) =
              (List.finRange CD.R).take j.val ++ [j] := by
            rw [List.take_succ_eq_append_getElem (by simp [j.isLt])]; simp [List.getElem_finRange]
          rw [htk2] at htk; unfold K4CorridorDecomp.coreBndOffset
          calc (((List.finRange CD.R).take j.val).map fun k =>
                  (CD.coreFanBnds k).length + ((CD.step k).fanBnds).length).sum +
                ((CD.coreFanBnds j).length + ((CD.step j).fanBnds).length)
              = (((List.finRange CD.R).take j.val ++ [j]).map fun k =>
                  (CD.coreFanBnds k).length + ((CD.step k).fanBnds).length).sum := by
                rw [List.map_append, List.sum_append]; simp
            _ = cert.B0 := by rw [htk]; exact hTotLen
        rw [hOff0, hSumTot]; apply Fin.ext
        rw [finRotate_iterate_val_fc6 CD.bnds_start cert.B0, Nat.add_mod_right,
          Nat.mod_eq_of_lt CD.bnds_start.isLt]; simp
    let basePos : Fin cert.B0 := (finRotate cert.B0).symm (CD.stepStartPos j)
    let posOf : Nat → Fin cert.B0 := fun r => (finRotate cert.B0)^[r] basePos
    have hpos_succ : ∀ r : Nat, posOf (r + 1) = (finRotate cert.B0)^[r] (CD.stepStartPos j) := fun r => by
      dsimp only [posOf, basePos]
      rw [Function.iterate_succ_apply, (finRotate cert.B0).apply_symm_apply]
    let w : List Bool := (List.range (gT + gM + 2)).map fun r => E.cutBit (posOf r)
    have hwLen : w.length = gT + gM + 2 := by simp [w]
    have hwCount : w.count true ≤ env.c.e1 := by
      have hposInj : Function.Injective (fun r : Fin (gT + gM + 2) => posOf r.val) := fun a b hab =>
        Fin.ext (finRotate_iterate_inj_fc6 basePos
          (by have := a.isLt; change gT + gM + 2 ≤ cert.B0 at hgLeB0; omega)
          (by have := b.isLt; change gT + gM + 2 ≤ cert.B0 at hgLeB0; omega) hab)
      let T : Finset (Fin (gT + gM + 2)) := Finset.univ.filter fun r => E.cutBit (posOf r.val) = true
      have hcntEq : w.count true = T.card := by
        have haux : w.count true = ((List.finRange (gT + gM + 2)).filter fun r => E.cutBit (posOf r.val)).length := by
          have hwEq : w = (List.finRange (gT + gM + 2)).map fun r => E.cutBit (posOf r.val) := by
            apply List.ext_getElem <;> simp [w]
          rw [hwEq, List.count_eq_length_filter, List.filter_map, List.length_map]; congr 1
        rw [haux, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
        congr 1; ext r; simp [T]
      have hsub : T.image (fun r => posOf r.val) ⊆
          Finset.univ.filter fun i : Fin cert.B0 => isSingleEarBlock (E.blocks i) = true := by
        intro i hi; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← hCutEqEar]; exact (Finset.mem_filter.mp hr).2⟩
      rw [hcntEq, ← Finset.card_image_of_injective T hposInj]
      exact (Finset.card_le_card hsub).trans (le_of_eq (CD.ear1_blocks_count.trans hcertE1))
    have hwAt : ∀ r (_hr : r < gT + gM + 2), w.getD r false = E.cutBit (posOf r) := fun r hr => by
      simp only [w, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr,
        Option.map_some, Option.getD_some]
    have hPL_eq : (w.getD 0 false, w.getD 1 false) = cutPairAt E (CD.stepStartPos j) := by
      unfold cutPairAt
      rw [hwAt 0 (by omega), hwAt 1 (by omega), show (1 : Nat) = 0 + 1 from rfl, hpos_succ]; rfl
    have hPR_eq : (w.getD (gT + gM) false, w.getD (gT + gM + 1) false) =
        cutPairAt E (CD.coreStartPos (finRotate CD.R j)) := by
      unfold cutPairAt
      rw [hwAt (gT + gM) (by omega), hwAt (gT + gM + 1) (by omega), hpos_succ, hEndEq]
      congr 1; dsimp only [posOf, basePos]
      refine congrArg E.cutBit ((finRotate cert.B0).injective ?_)
      rw [(finRotate cert.B0).apply_symm_apply, ← hEndEq]
      calc (finRotate cert.B0) ((finRotate cert.B0)^[gT + gM] ((finRotate cert.B0).symm (CD.stepStartPos j)))
          = (finRotate cert.B0)^[(gT + gM) + 1] ((finRotate cert.B0).symm (CD.stepStartPos j)) := by
            rw [Function.iterate_succ_apply']
        _ = (finRotate cert.B0)^[gT + gM] (CD.stepStartPos j) := by
            rw [Function.iterate_succ_apply, (finRotate cert.B0).apply_symm_apply]
    have hWts : ∀ t < gT + gM,
        env.c.halfNeg < fc6GetW
          (buildFc6EdgeW env (buildEar2Shape env.p (DPState.ofShellSig (CD.core_sig j))
            (DPState.ofShellSig (CD.core_sig (finRotate CD.R j))) (orientTag orient) gT gM).bsBase)
          t (if w.getD (t + 1) false then 1 else 0) (if w.getD t false then 1 else 0)
          (if w.getD (t + 2) false then 1 else 0) (env.c.halfNeg * 2) := by
      intro t ht
      have htriple : (if w.getD (t + 1) false then 1 else 0) +
          (if w.getD t false then 1 else 0) + (if w.getD (t + 2) false then 1 else 0) ≤ w.count true := by
        have hdrop := w.take_append_drop t
        have hsplit : (if w.getD t false then 1 else 0) +
            (if w.getD (t + 1) false then 1 else 0) + (if w.getD (t + 2) false then 1 else 0) ≤
            (w.drop t).count true := by
          have hdLen : 3 ≤ (w.drop t).length := by simp [hwLen]; omega
          have h0 : w.getD t false = (w.drop t).getD 0 false := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
          have h1 : w.getD (t + 1) false = (w.drop t).getD 1 false := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
          have h2 : w.getD (t + 2) false = (w.drop t).getD 2 false := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
          rw [h0, h1, h2]
          match hd : w.drop t with
          | a :: b :: c :: rest =>
            cases a <;> cases b <;> cases c <;>
              simp [List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true)]
          | [] => simp [hd] at hdLen
          | [_] => simp [hd] at hdLen
          | [_, _] => simp [hd] at hdLen
        have hleDrop : (w.drop t).count true ≤ w.count true := by
          calc (w.drop t).count true ≤ (w.take t).count true + (w.drop t).count true := Nat.le_add_left _ _
            _ = (w.take t ++ w.drop t).count true := List.count_append.symm
            _ = w.count true := by rw [hdrop]
        omega
      exact fc6_edgeW_gt_halfNeg_of_check hcache hinit hOpt hFac hInDom ht
        (by cases w.getD (t + 1) false <;> simp)
        (by cases w.getD t false <;> simp)
        (by cases w.getD (t + 2) false <;> simp)
        (fun h0 => by have := htriple.trans hwCount; omega)
        (fun h1 => by have := htriple.trans hwCount; omega)
    obtain ⟨hgPos, hNoUf⟩ := buildFc6Entries_noUf hbuild hMaxC2 hFac hInDom
    have hDvmRaw := evalK4Fc6OutMax_gt_halfNeg_of_word hgPos hNoUf hwLen hwCount hWts
    have hPairL := pairIdxOf_getPairs_eq (e1 := env.c.e1) (a := w.getD 0 false) (b := w.getD 1 false)
      ((bool_count_add_getD_le (by omega) (by omega) (by omega)).trans hwCount)
    have hPairR := pairIdxOf_getPairs_eq (e1 := env.c.e1) (a := w.getD (gT + gM) false) (b := w.getD (gT + gM + 1) false)
      ((bool_count_add_getD_le (by omega) (by omega) (by omega)).trans hwCount)
    set pLi := pairIdxOf env.c.pairs (cutPairToPair (cutPairAt E (CD.stepStartPos j)))
    set pRi := pairIdxOf env.c.pairs (cutPairToPair (cutPairAt E (CD.coreStartPos (finRotate CD.R j))))
    have hpLiEq : pLi = (if w.getD 0 false then 1 else 0) * 2 + (if w.getD 1 false then 1 else 0) := by
      dsimp [pLi]; rw [hwf.1.pairs_eq, he2Z, haZ, ← hPL_eq]; exact hPairL.1
    have hpRiEq : pRi = (if w.getD (gT + gM) false then 1 else 0) * 2 + (if w.getD (gT + gM + 1) false then 1 else 0) := by
      dsimp [pRi]; rw [hwf.1.pairs_eq, he2Z, haZ, ← hPR_eq]; exact hPairR.1
    have hpLiLt : pLi < env.c.nP := by
      rw [hpLiEq, hwf.1.nP_eq, hwf.1.pairs_eq, he2Z, haZ]; exact hPairL.2
    have hpRiLt : pRi < env.c.nP := by
      rw [hpRiEq, hwf.1.nP_eq, hwf.1.pairs_eq, he2Z, haZ]; exact hPairR.2
    have hNotSkipPL : !((env.c.e1 + env.c.e2 == 1) && pLi / 2 == 1 && pLi % 2 == 1) = true := by
      rw [he2Z, hpLiEq]
      cases hsm : env.c.e1 + 0 == 1 with
      | false => simp
      | true =>
        have he1 : env.c.e1 = 1 := by simp only [Nat.add_zero, beq_iff_eq] at hsm; exact hsm
        have hsum : (if w.getD 0 false then 1 else 0) + (if w.getD 1 false then 1 else 0) ≤ 1 := by
          have := bool_count_add_getD_le (w := w) (i := 0) (j := 1) (by omega) (by omega) (by omega)
          omega
        cases h0 : w.getD 0 false <;> cases h1 : w.getD 1 false
        · decide
        · decide
        · decide
        · rw [h0, h1] at hsum; norm_num at hsum
    have hDvm : env.c.halfNeg < matGet
        (evalK4Fc6OutMax (gT + gM) env.c.e1 env.c.e2 env.c.halfNeg
          (buildFc6EdgeW env (buildEar2Shape env.p (DPState.ofShellSig (CD.core_sig j))
            (DPState.ofShellSig (CD.core_sig (finRotate CD.R j))) (orientTag orient) gT gM).bsBase))
        pLi pRi env.c.negInf := by
      rw [he2Z, hpLiEq, hpRiEq, hwf.1.negInf_eq]
      exact hDvmRaw
    obtain ⟨idx, hidx, hs1, hs2, hor, hgT', hgM', hpL', hpR', hEW⟩ :=
      buildFc6Entries_mem_of_dvm_gt hbuild hMaxC2 hFac hInDom hpLiLt hpRiLt hNotSkipPL hDvm
    refine ⟨idx, hidx, hs1, hs2, hor, hgT', hgM', hpL', hpR', fun t ht => ?_⟩
    have hfcHalf : (cert.fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg = env.c.halfNeg := by
      change ((if env.c.maxC2 && env.p.factoredC6 == 1 then materializeFc6Certs env entries else #[]).getD idx
        ⟨0, -1, #[], #[], #[], 0⟩).halfNeg = env.c.halfNeg
      simp only [hMaxC2, hFac, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      exact materializeFc6Certs_getD_halfNeg_fc6 env entries hidx
    rw [hfcHalf, hEW]
    have hwMid : w.getD (t + 1) false = E.cutBit (fanB[t]'(hFanLen.symm ▸ ht)) := by
      rw [hwAt (t + 1) (by omega), hpos_succ, ← hFanB_eq t ht]
    have hwPrev : w.getD t false =
        if t == 0 then (cutPairAt E (CD.stepStartPos j)).1
        else (fanB.map fun i => decide (blockCutKind (E.blocks i) ≠ .ord)).getD (t - 1) false := by
      by_cases ht0 : t = 0
      · subst ht0; simp only [beq_self_eq_true, ↓reduceIte, cutPairAt]; exact hwAt 0 (by omega)
      · have htm : t - 1 < fanB.length := by rw [hFanLen]; omega
        rw [hwAt t (by omega), show t = (t - 1) + 1 by omega, hpos_succ, ← hFanB_eq (t - 1) (by omega),
          ite_eq_right (by simp)]
        simp only [Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_eq_getElem htm, Option.map_some, Option.getD_some]
        exact Bool.eq_iff_iff.mpr ⟨fun h => decide_eq_true ((hKindEq _).mpr h),
          fun h => (hKindEq _).mp (of_decide_eq_true h)⟩
    have hwNext : w.getD (t + 2) false =
        if t + 1 < gT + gM
        then (fanB.map fun i => decide (blockCutKind (E.blocks i) ≠ .ord)).getD (t + 1) false
        else (cutPairAt E (CD.coreStartPos (finRotate CD.R j))).2 := by
      by_cases htl : t + 1 < gT + gM
      · have htp : t + 1 < fanB.length := by rw [hFanLen]; exact htl
        rw [hwAt (t + 2) (by omega), hpos_succ, ← hFanB_eq (t + 1) htl]
        simp only [htl, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_eq_getElem htp, Option.map_some, Option.getD_some]
        exact Bool.eq_iff_iff.mpr ⟨fun h => decide_eq_true ((hKindEq _).mpr h),
          fun h => (hKindEq _).mp (of_decide_eq_true h)⟩
      · rw [hwAt (t + 2) (by omega), show t + 2 = (gT + gM) + 1 by omega, hpos_succ, hEndEq]
        simp only [htl, ↓reduceIte, cutPairAt]
    have hkdEq : ((fanB.map fun i => blockCutKind (E.blocks i)).getD t .ord).toNat =
        if w.getD (t + 1) false then 1 else 0 := by
      have htB : t < fanB.length := by rw [hFanLen]; exact ht
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem htB,
        Option.map_some, Option.getD_some, hwMid]
      exact hKindToNat _
    have hbpEq : (if w.getD t false then 1 else 0) =
        (if t == 0 then (if (cutPairAt E (CD.stepStartPos j)).1 then 1 else 0)
         else (if (fanB.map fun i => decide (blockCutKind (E.blocks i) ≠ .ord)).getD (t - 1) false then 1 else 0)) := by
      rw [hwPrev]; by_cases ht0 : t = 0 <;> simp [ht0]
    have hbnEq : (if w.getD (t + 2) false then 1 else 0) =
        (if t + 1 < gT + gM then (if (fanB.map fun i => decide (blockCutKind (E.blocks i) ≠ .ord)).getD (t + 1) false then 1 else 0)
         else (if (cutPairAt E (CD.coreStartPos (finRotate CD.R j))).2 then 1 else 0)) := by
      rw [hwNext]; by_cases htl : t + 1 < gT + gM <;> simp [htl]
    have hw0 := hWts t ht
    rw [← hkdEq, hbpEq, hbnEq] at hw0
    exact hw0

/-- **Zero-premise shard-indexed `fc6_weights_ok` closure across all `20/20` `FlowDuality` shards**
(covers all `65/65` `factoredC6 = 1` slices including `fd[149, 150, 174, 201]`). -/
theorem fc6_weights_ok_of_shard_opt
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
    (hbuild : buildFc6Entries env = some entries)
    {D : RadialStrictVoronoiCover 30 radius}
    (E : K4ExcisedComplex D (materializeK4SliceCert env pi1 entries).B0)
    (CD : K4CorridorDecomp D (materializeK4SliceCert env pi1 entries) E)
    (hDomMem : ∀ j : Fin CD.R, match CD.step j with
      | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ _ =>
          (DPState.ofShellSig (CD.core_sig j),
           DPState.ofShellSig (CD.core_sig (finRotate CD.R j)),
           orient, gT, gM) ∈ ear2DomainItems env ∧
          gT + gM + 2 ≤ (materializeK4SliceCert env pi1 entries).B0
      | _ => True) :
    env.p.factoredC6 = 1 → ∀ j : Fin CD.R,
      let cert := materializeK4SliceCert env pi1 entries
      match CD.step j with
      | .doublePocket orient _ _ gT gM _ _ _ _ _ _ _ fanB =>
          let s1 := DPState.ofShellSig (CD.core_sig j)
          let s2 := DPState.ofShellSig (CD.core_sig (finRotate CD.R j))
          let ck := fanB.map fun i => blockCutKind (E.blocks i)
          let pL := cutPairAt E (CD.stepStartPos j)
          let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
          let cb := fanB.map fun i => decide (blockCutKind (E.blocks i) ≠ .ord)
          ∃ (idx : Nat) (hidx : idx < entries.length),
            let ent := entries[idx]'hidx
            ent.s1 = s1 ∧ ent.s2 = s2 ∧ ent.orient = orient ∧ ent.gT = gT ∧ ent.gM = gM ∧
            ent.pLi = pairIdxOf env.c.pairs (cutPairToPair pL) ∧
            ent.pRi = pairIdxOf env.c.pairs (cutPairToPair pR) ∧
            (∀ t < gT + gM,
              let bp := if t == 0 then (if pL.1 then 1 else 0)
                        else (if cb.getD (t - 1) false then 1 else 0)
              let bn := if t + 1 < gT + gM then (if cb.getD (t + 1) false then 1 else 0)
                        else (if pR.2 then 1 else 0)
              (cert.fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg <
                fc6GetW ent.edgeW t (ck.getD t .ord).toNat bp bn
                  ((cert.fc6Certs.getD idx ⟨0, -1, #[], #[], #[], 0⟩).halfNeg * 2))
      | _ => True :=
  fc6_weights_ok_of_check_and_build hcache hinit (fc6SliceOpt_of_loc hbi hdB hB hsi) hbuild E CD hDomMem
end DiskCovering.N30.Lower.Residual.FlowDuality.FactoredC6Check
