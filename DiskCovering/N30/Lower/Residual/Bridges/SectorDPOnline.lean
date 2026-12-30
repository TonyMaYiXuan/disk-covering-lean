module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N30.Lower.Exact.FixedInterval
public import DiskCovering.N30.Lower.Exact.CoordinateMVT
public import DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
public import DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
public import DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier
public import DiskCovering.N30.Lower.Residual.FlowDuality.Realization
public import DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization
public import DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction
public import DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
public import DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
import Mathlib.Tactic

@[expose] public section

/-!
Kernel equivalence and soundness bridge for the online-K2 two-deep sector DP
verifier (`schema = 302`, `z_mode = 1`), parameterized universally over
`CompactStream.Payload` inputs and `Bridges.CyclicDPOnline.OnlineK2Oracle`:

1. **Rational K2 Helpers, `BndKeyRat`, `K2Memo302`, & Gauge-Shift Soundness**:
   Exact fixed-point ceiling division `ceilRatS64`, `normFaceRat302`,
   `BndKeyRat` memoization (`K2Memo302`), `S_3`-permutation and constant-angle
   gauge-shift soundness for rational face specs (`normFaceRat302_sound`) and
   boundary specs with radial-floor offsets (`bndRat_unshifted_constM_sound`).
2. **Array-Loop Equivalence & Unified-Bundle Index Shifting**:
   Bit-for-bit equivalence of the tail-recursive array loops (`vecEqArr`,
   `maxCutUpgradeArr`, `evalD2TransWeightArr`, `evalD2FanWeightArr`,
   `runD2SectorDPArr`, `checkD2SectorConservationArr`, `checkD2BucketDPArr`,
   `checkD2GamEntryArr`, `checkD2BundleArr`, `enumerateD2BucketsArr`) with
   `TwoDeepSectorDP.*` and `TwoDeep.ForwardRealization.enumerateD2Buckets`, together
   with index-shift invariance and dead-bucket (`joins.isEmpty`) padding.
3. **Exact Online-K2 `k302` Decoder, Universe Builder, & Online Verifier**:
   Exact mirror of the `k302` full payload decoder, `V302`/`E302`/`IE302`/
   `FSpecKey302`/`BSpecKey302`/`D2NdKey2` (carrying `stepT`) universe builder,
   `buildSooCost302`/`getC2_302`/`getC4_302`/`getC6_302`, layer-wise sector DAG
   generator with backward reachability pruning, live `usedFAll`/`usedBAll`
   role-key collection, per-`tid` online K2 evaluation, and
   `checkK302FullWithMemo` / `checkK302FullFromArray` / `checkK302OnlineFromPayload`.
4. **Online Automaton Completeness & Materialized Bundle Soundness**:
   Proves `buildOneSector302Exact_complete`, `buildOneBucket302_complete`, and
   `checkK302OnlineFromPayload_sound`, materializing a single unified
   `cert: TwoDeepSectorDP.D2BundleCert` satisfying `TwoDeepSectorDP.checkD2Bundle`,
   `TwoDeepSectorDP.checkD2BucketComplement`,
   `FlowAndDPRealization.checkD2FamilyComplement`, exact per-slot online-K2
   face/boundary/cut certification, `D2LayoutExtraction.D2GeneratedTransitionsContain`,
   and `D2LayoutExtraction.D2OracleMatchesPhysical` via
   `Oracles.OracleAdapter.d2_k2Oracle_of_cover`.
5. **Payload-Parameterized Adjacent Two-Deep Exclusion**:
   Exports `d2_adjacent_payload_excluded_of_cover` and
   `d2_adjacent_payload_family_excluded_of_cover` connecting directly to
   `D2LayoutExtraction.d2_adjacent_excluded_of_generated_complement_bundles`.
-/

namespace DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Residual.Interface (Q0 M0 ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount interior_degree_ge_four adjacent_of_face)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites actualDelaunayFaces incidentFaces siteDegree
   mem_BoundarySites_iff mem_ShellSites_iff ShellSites_subset_interior
   disjoint_boundary_shell disjoint_boundary_deep disjoint_shell_deep
   shell_union_deep_eq_interior site_trichotomy boundaryEdgeFace boundaryEdgeFace_val
   boundaryEdgeApex boundaryEdgeApex_spec oooBoundaryEdges shellBoundaryEdges fanDegree
   singlePocketSites doublePocketEdges singlePocketCount doublePocketCount
   pureShellSites deepShellSites RegimeD2)
open DiskCovering.N30.Lower.Exact.FixedInterval (S FixedIv)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Exact.CoordinateMVT (checkEq8Interval)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
  (BoundarySpec BoundaryDomain boundaryObj betaOfS)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (FaceSpec FaceDomain faceLinC faceQuadA faceQuadB faceObj)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (AtScaleU30 Q0_eq_u30_frac GlobalDualWeights dualFaceWeight dualBoundaryWeight
   boundaryEdgeWeight ownerStep ownerPrev)
open DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier
  (flagSecTag flagXySplit flagTieC6Ie flagKeepO3Gb validD2Flags
   hasSecTag hasXySplit hasTieC6Ie hasKeepO3Gb upperPiRat upperPiRat_ge
   applySparseDelta applySparseDelta_inherit D2TableEntry materializeD2Table
   D2Bucket D2Eq8Row checkD2Eq8Row D2GamEntry checkD2GamEntry
   D2BlockKind D2NodeFlux vecAdd vecZero vecEq D2CutOption D2SectorTrans
   D2EndpointFan D2JoinSpec D2BucketDP D2BundleCert sumIdxs maxCutUpgrade
   evalD2TransWeight evalD2FanWeight optMax relaxD2Trans runD2SectorDPAux
   runD2SectorDP blockEarDelta checkD2SectorConservation checkD2BucketDP
   checkD2Bundle checkD2BucketComplement checkD2BundlePartition D2OracleValid IsSubseq)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (finsetSupOr le_finsetSupOr finsetSupOr_le D2PhysicalOracleCert TwoDeepBridge
   checkD2FamilyComplement)
open DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization
  (TwoDeepSectorData enumerateD2Buckets enumerateD2Buckets_sound D2CutRegion
   PhysicalD2SectorLayout evalD2StepReal evalD2EndpointFanReal D2CutPlacement attachCutAt)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization (dualCutBoundaryWeight)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (CoreBlockCover extractCentralPatchData centralFaces ssoFaces sooFacesClean
   clean_face_partition)
open DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction
  (D2StepGeometry SingleEarCutData D2OuterBoundaryRegime D2PhysicalSectorTrace
   physicalD2SectorLayout_of_data extractD2PhysicalSectorTrace_of_data
   D2GeneratedTransitionsContain D2OracleMatchesPhysical
   d2OracleMatchesPhysical_of_partitioned_atoms
   d2_adjacent_excluded_of_generated_complement_bundles
   singlePocket_attaches_to_unique_step)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
  (K2FaceCert K2BoundaryCert K2Eq8Cert CutChordSpec
   FaceVertexAlignment BoundaryWeightAlignment D2CertifiedK2Oracle
   D2PhysicalEarCut d2_k2Oracle_of_cover d2_k2Oracle_of_cover_spec
   checkD2Bundle_eq8_gam_valid d2_gamEntry_midpoint_cut_nonneg)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
  (allIdx anyIdx allArray anyArray sumBoundIdxsArr
   readInt readNat readBool readNatPair readNatIntPair
   readArrayAux readArray readList readIntArray readNatArray
   allIdx_iff allIdx_eq_range_all allArray_iff allArray_eq_toList_all
   sumBoundIdxsArr_eq_sumBoundIdxs array_getD_eq_getElem
   mix64 hashInt64Mix K2Key LawfulK2Key K2Map K2Map.empty K2Map.find? K2Map.insert
   FaceKey faceSpecOfKey K2Stats OnlineK2Oracle
   K2MapEntrySound k2Map_empty_entrySound k2Map_find?_sound k2Map_insert_entrySound
   K2MapFullWF k2Map_empty_fullWF k2Map_find?_eq_some_iff k2Map_insert_fullWF
   sortFace3 mkUnshiftedFaceSpec faceKey_unshifted_le)

/-! ## Section 1: Stream Quantifiers, Rational K2 Helpers, `BndKeyRat`, & `K2Memo302` -/

private theorem anyIdxAux_iff (n i : Nat) (f : Nat → Bool) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.anyIdxAux n i f = true ↔ ∃ j, i ≤ j ∧ j < n ∧ f j = true := by
  induction hn : n - i generalizing i with
  | zero =>
    have hge : ¬(i < n) := by omega
    rw [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.anyIdxAux]
    simp only [hge, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j hij hjn _; omega
  | succ k ih =>
    have hlt : i < n := by omega
    rw [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.anyIdxAux]
    simp only [hlt, ↓reduceIte]
    cases hfi : f i with
    | true =>
      simp only [↓reduceIte, true_iff]
      exact ⟨i, le_rfl, hlt, hfi⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (i + 1) (by omega)]
      constructor
      · rintro ⟨j, hij, hjn, hfj⟩
        exact ⟨j, by omega, hjn, hfj⟩
      · rintro ⟨j, hij, hjn, hfj⟩
        have hne : j ≠ i := fun h => by subst h; rw [hfi] at hfj; cases hfj
        exact ⟨j, by omega, hjn, hfj⟩

theorem anyIdx_iff (n : Nat) (f : Nat → Bool) :
    anyIdx n f = true ↔ ∃ i < n, f i = true := by
  unfold anyIdx
  rw [anyIdxAux_iff]
  exact ⟨fun ⟨i, _, hi, hf⟩ => ⟨i, hi, hf⟩, fun ⟨i, hi, hf⟩ => ⟨i, Nat.zero_le i, hi, hf⟩⟩

private theorem anyArrayAux_iff {α : Type} (a : Array α) (i : Nat) (f : α → Bool) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.anyArrayAux a i f = true ↔
      ∃ (j : Nat) (hj : j < a.size), i ≤ j ∧ f a[j] = true := by
  induction hn : a.size - i generalizing i with
  | zero =>
    have hge : ¬(i < a.size) := by omega
    rw [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.anyArrayAux]
    simp only [hge, ↓reduceDIte, Bool.false_eq_true, false_iff, not_exists]
    intro j hj hij; omega
  | succ k ih =>
    have hlt : i < a.size := by omega
    rw [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.anyArrayAux]
    simp only [hlt, ↓reduceDIte]
    cases hfi : f a[i] with
    | true =>
      simp only [↓reduceIte, true_iff]
      exact ⟨i, hlt, le_rfl, hfi⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (i + 1) (by omega)]
      constructor
      · rintro ⟨j, hj, hij, hfj⟩
        exact ⟨j, hj, by omega, hfj⟩
      · rintro ⟨j, hj, hij, hfj⟩
        have hne : j ≠ i := fun h => by subst h; rw [hfi] at hfj; cases hfj
        exact ⟨j, hj, by omega, hfj⟩

theorem anyArray_eq_toList_any {α : Type} (a : Array α) (f : α → Bool) :
    anyArray a f = a.toList.any f := by
  apply Bool.eq_iff_iff.mpr
  unfold anyArray
  rw [anyArrayAux_iff, List.any_eq_true]
  constructor
  · rintro ⟨j, hj, _, hfj⟩
    exact ⟨a[j], Array.mem_toList_iff.mpr (Array.getElem_mem hj), hfj⟩
  · rintro ⟨x, hx, hfx⟩
    rw [Array.mem_toList_iff] at hx
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
    exact ⟨j, hj, Nat.zero_le j, hfx⟩

/-- Exact ceiling division `⌈a / d⌉` for `d > 0`. -/
@[inline] def cdivPos (a d : Int) : Int := -((-a) / d)

/-- Ceiling-rounded fixed-point representation of rational `q` at scale `S = 2^64`. -/
@[inline] def ceilRatS64 (q : Rat) : Int :=
  cdivPos (q.num * S) (Int.ofNat q.den)

/-- Exact rational comparison `a ≤ b` without `Ord` overhead. -/
@[inline] def ratLe (a b : Rat) : Bool :=
  a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

/-- Exact rational minimum. -/
@[inline] def ratMin (a b : Rat) : Rat :=
  if ratLe a b then a else b

/-- Exact rational division matching the pure-`Init` kernel. -/
@[inline] def ratDiv (a b : Rat) : Rat :=
  if 0 < b.num then mkRat (a.num * Int.ofNat b.den) (a.den * b.num.toNat)
  else if b.num < 0 then mkRat (-(a.num * Int.ofNat b.den)) (a.den * (-b.num).toNat)
  else mkRat 0 1

/-- Exact hash mixer for rationals. -/
@[inline] def hashRatMix (h : UInt64) (q : Rat) : UInt64 :=
  hashInt64Mix (hashInt64Mix h q.num) (Int.ofNat q.den)

/-- Exact least common multiple of natural numbers. -/
@[inline] def lcmNat (a b : Nat) : Nat :=
  if a == 0 || b == 0 then 0 else (a / Nat.gcd a b) * b

theorem cdivPos_ge {a d : Int} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ (cdivPos a d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hdR]
  have hmod : 0 ≤ (-a) % d := Int.emod_nonneg (-a) (ne_of_gt hd)
  have hdiv : d * ((-a) / d) + (-a) % d = -a := Int.mul_ediv_add_emod (-a) d
  have hineq : a ≤ cdivPos a d * d := by
    unfold cdivPos
    nlinarith
  exact_mod_cast hineq

theorem ceilRatS64_ge (q : Rat) :
    (q : ℝ) ≤ (ceilRatS64 q : ℝ) / (S : ℝ) := by
  have hdPos : (0 : Int) < Int.ofNat q.den := by
    rw [Int.ofNat_eq_natCast]; exact_mod_cast q.den_pos
  have hc := cdivPos_ge (a := q.num * S) (d := Int.ofNat q.den) hdPos
  have hSpos : (0 : ℝ) < (S : ℝ) := S_pos_real
  have hqCast : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    have h := q.num_div_den
    exact_mod_cast h.symm
  rw [hqCast, le_div_iff₀ hSpos]
  calc (q.num : ℝ) / (q.den : ℝ) * (S : ℝ)
      = ((q.num * S : Int) : ℝ) / ((Int.ofNat q.den : Int) : ℝ) := by
        rw [Int.ofNat_eq_natCast]; push_cast; ring
    _ ≤ (cdivPos (q.num * S) (Int.ofNat q.den) : ℝ) := hc

theorem ratDiv_cast_real (a b : Rat) (hb : b ≠ 0) :
    ((ratDiv a b : Rat) : ℝ) = (a : ℝ) / (b : ℝ) := by
  have hbNum : b.num ≠ 0 := fun h => hb (Rat.ext (by simpa using h) (by
    have hred := b.reduced
    rw [h, Int.natAbs_zero] at hred
    have hd1 : b.den = 1 := by simpa [Nat.Coprime] using hred
    simpa using hd1))
  have haDen : (a.den : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt a.den_pos)
  have hbDen : (b.den : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt b.den_pos)
  have haCast : (a : ℝ) = (a.num : ℝ) / (a.den : ℝ) := by exact_mod_cast a.num_div_den.symm
  have hbCast : (b : ℝ) = (b.num : ℝ) / (b.den : ℝ) := by exact_mod_cast b.num_div_den.symm
  unfold ratDiv
  rcases lt_or_gt_of_ne hbNum with hneg | hpos
  · have hnotpos : ¬(0 < b.num) := not_lt.mpr hneg.le
    simp only [hnotpos, hneg, ↓reduceIte]
    have htoNat : ((-b.num).toNat : Int) = -b.num := Int.toNat_of_nonneg (by omega)
    have htoNatR : (((-b.num).toNat : Nat) : ℝ) = -(b.num : ℝ) := by exact_mod_cast htoNat
    have hmk : (mkRat (-(a.num * Int.ofNat b.den)) (a.den * (-b.num).toNat) : Rat) =
        ((-(a.num * Int.ofNat b.den) : Int) : Rat) / ((a.den * (-b.num).toNat : Nat) : Rat) :=
      Rat.mkRat_eq_div _ _
    rw [hmk, Rat.cast_div, haCast, hbCast, Int.ofNat_eq_natCast]
    push_cast
    rw [htoNatR]
    have hbNumR : (b.num : ℝ) ≠ 0 := by exact_mod_cast hbNum
    field_simp [haDen, hbDen, hbNumR]
  · simp only [hpos, ↓reduceIte]
    have htoNat : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg hpos.le
    have htoNatR : ((b.num.toNat : Nat) : ℝ) = (b.num : ℝ) := by exact_mod_cast htoNat
    have hmk : (mkRat (a.num * Int.ofNat b.den) (a.den * b.num.toNat) : Rat) =
        ((a.num * Int.ofNat b.den : Int) : Rat) / ((a.den * b.num.toNat : Nat) : Rat) :=
      Rat.mkRat_eq_div _ _
    rw [hmk, Rat.cast_div, haCast, hbCast, Int.ofNat_eq_natCast]
    push_cast
    rw [htoNatR]
    have hbNumR : (b.num : ℝ) ≠ 0 := by exact_mod_cast hbNum
    field_simp [haDen, hbDen, hbNumR]

theorem lcmNat_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < lcmNat a b := by
  unfold lcmNat
  have h1 : (a == 0 || b == 0) = false := by simp [Nat.ne_of_gt ha, Nat.ne_of_gt hb]
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  have hgcd : Nat.gcd a b ≤ a := Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)
  have hgcdPos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hq : 0 < a / Nat.gcd a b := Nat.div_pos hgcd hgcdPos
  exact Nat.mul_pos hq hb

theorem lcmNat_dvd_left (a b : Nat) : a ∣ lcmNat a b := by
  unfold lcmNat
  by_cases h0 : a == 0 || b == 0
  · simp only [h0, ↓reduceIte]; exact dvd_zero a
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    rcases Nat.gcd_dvd_right a b with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc a / Nat.gcd a b * b
        = a / Nat.gcd a b * (Nat.gcd a b * k) := by rw [← hk]
      _ = a / Nat.gcd a b * Nat.gcd a b * k := by rw [Nat.mul_assoc]
      _ = a * k := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left a b)]

theorem lcmNat_dvd_right (a b : Nat) : b ∣ lcmNat a b := by
  unfold lcmNat
  by_cases h0 : a == 0 || b == 0
  · simp only [h0, ↓reduceIte]; exact dvd_zero b
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    exact dvd_mul_left b _

/-- Rational boundary cache key used by online two-sector DP (`schema = 302`). -/
structure BndKeyRat where
  L : Rat
  pi : Rat
  pj : Rat
  lx : Rat
  le : Rat
  p1i : Rat
  p1j : Rat
  p2i : Rat
  p2j : Rat
  isCut : Bool
  deriving DecidableEq, Inhabited

instance : K2Key BndKeyRat where
  hashK k :=
    let h := hashRatMix 14695981039346656037 k.L
    let h := hashRatMix (hashRatMix (hashRatMix h k.pi) k.pj) k.lx
    let h := hashRatMix (hashRatMix (hashRatMix h k.le) k.p1i) k.p1j
    let h := hashRatMix (hashRatMix h k.p2i) k.p2j
    mix64 (h ^^^ (if k.isCut then 1 else 0))
  beqK a b :=
    a.isCut == b.isCut &&
    a.L.num == b.L.num && a.L.den == b.L.den &&
    a.pi.num == b.pi.num && a.pi.den == b.pi.den &&
    a.pj.num == b.pj.num && a.pj.den == b.pj.den &&
    a.lx.num == b.lx.num && a.lx.den == b.lx.den &&
    a.le.num == b.le.num && a.le.den == b.le.den &&
    a.p1i.num == b.p1i.num && a.p1i.den == b.p1i.den &&
    a.p1j.num == b.p1j.num && a.p1j.den == b.p1j.den &&
    a.p2i.num == b.p2i.num && a.p2i.den == b.p2i.den &&
    a.p2j.num == b.p2j.num && a.p2j.den == b.p2j.den

instance : LawfulK2Key BndKeyRat where
  beqK_iff a b := by
    cases a; cases b
    simp only [K2Key.beqK, Bool.and_eq_true, beq_iff_eq, BndKeyRat.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hCut, hLn⟩, hLd⟩, hpin⟩, hpid⟩, hpjn⟩, hpjd⟩, hlxn⟩, hlxd⟩, hlen⟩, hled⟩,
        hp1in⟩, hp1id⟩, hp1jn⟩, hp1jd⟩, hp2in⟩, hp2id⟩, hp2jn⟩, hp2jd⟩
      exact ⟨Rat.ext hLn hLd, Rat.ext hpin hpid, Rat.ext hpjn hpjd, Rat.ext hlxn hlxd,
        Rat.ext hlen hled, Rat.ext hp1in hp1id, Rat.ext hp1jn hp1jd, Rat.ext hp2in hp2id,
        Rat.ext hp2jn hp2jd, hCut⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp

@[inline] def bndSpecOfRatKey (uNum uDen : Int) (k : BndKeyRat) : BoundarySpec :=
  { qNum := uDen, qDen := uNum
    L := k.L, pi := k.pi, pj := k.pj, lx := k.lx, le := k.le
    p1i := k.p1i, p1j := k.p1j, p2i := k.p2i, p2j := k.p2j
    wi := mkRat 0 1, wj := mkRat 0 1
    enforceLo := !k.isCut
    cutMult := if k.isCut then 2 else 0
    lMaxSq := mkRat 4 1 }

/-- Memo table for online two-sector DP (`FaceKey` and `BndKeyRat` caches). -/
structure K2Memo302 where
  faces : K2Map FaceKey Int
  bndsRat : K2Map BndKeyRat Int
  stats : K2Stats
  deriving Inhabited

def K2Memo302.empty (fCap : Nat := 8192) (bCap : Nat := 4096) : K2Memo302 :=
  ⟨K2Map.empty fCap, K2Map.empty bCap, {}⟩

def K2Memo302.getOrEvalFace (oracle : OnlineK2Oracle) (memo : K2Memo302) (k : FaceKey)
    (tolRaw : Int) : Option (Int × K2Memo302) :=
  let st0 := { memo.stats with faceTot := memo.stats.faceTot + 1 }
  match memo.faces.find? k with
  | some v => some (v, { memo with stats := st0 })
  | none =>
    match oracle.evalFaceUpper (faceSpecOfKey k) tolRaw with
    | none => none
    | some (v, fb) =>
      let st1 := { st0 with
        faceMiss := st0.faceMiss + 1,
        s64Fallbacks := st0.s64Fallbacks + (if fb then 1 else 0) }
      some (v, { memo with faces := memo.faces.insert k v, stats := st1 })

def K2Memo302.getOrEvalBndRat (oracle : OnlineK2Oracle) (memo : K2Memo302) (uNum uDen : Int)
    (k : BndKeyRat) (tolOrd tolCut : Int) : Option (Int × K2Memo302) :=
  let st0 :=
    if k.isCut then { memo.stats with cutTot := memo.stats.cutTot + 1 }
    else { memo.stats with ordTot := memo.stats.ordTot + 1 }
  match memo.bndsRat.find? k with
  | some v => some (v, { memo with stats := st0 })
  | none =>
    let tol := if k.isCut then tolCut else tolOrd
    match oracle.evalBndUpper (bndSpecOfRatKey uNum uDen k) tol with
    | none => none
    | some (v, fb) =>
      let st1 :=
        if k.isCut then { st0 with cutMiss := st0.cutMiss + 1, s64Fallbacks := st0.s64Fallbacks + (if fb then 1 else 0) }
        else { st0 with ordMiss := st0.ordMiss + 1, s64Fallbacks := st0.s64Fallbacks + (if fb then 1 else 0) }
      some (v, { memo with bndsRat := memo.bndsRat.insert k v, stats := st1 })

/-- Soundness invariant for `K2Memo302`. -/
structure K2Memo302Sound (uNum uDen : Int) (memo : K2Memo302) : Prop where
  faces_sound : K2MapEntrySound (fun fk v => K2FaceCert (faceSpecOfKey fk) v) memo.faces.buckets
  bnds_sound : K2MapEntrySound
    (fun bk v => K2BoundaryCert (bndSpecOfRatKey uNum uDen bk) v) memo.bndsRat.buckets

theorem k2Memo302_empty_sound (uNum uDen : Int) (fCap bCap : Nat) :
    K2Memo302Sound uNum uDen (K2Memo302.empty fCap bCap) where
  faces_sound := k2Map_empty_entrySound _ fCap
  bnds_sound := k2Map_empty_entrySound _ bCap

theorem atScaleU30_bndSpecOfRatKey {uNum uDen : Int}
    (hNum : uNum = 218039432) (hDen : uDen = 1000000000) (bk : BndKeyRat) :
    AtScaleU30 (bndSpecOfRatKey uNum uDen bk) := by
  unfold AtScaleU30 bndSpecOfRatKey
  dsimp only
  rw [hNum, hDen]
  simpa using Q0_eq_u30_frac.symm

theorem getOrEvalFace302_sound {oracle : OnlineK2Oracle} {uNum uDen : Int}
    {memo memo' : K2Memo302} {fk : FaceKey} {tolRaw v : Int}
    (hm : K2Memo302Sound uNum uDen memo)
    (heval : memo.getOrEvalFace oracle fk tolRaw = some (v, memo')) :
    K2FaceCert (faceSpecOfKey fk) v ∧ K2Memo302Sound uNum uDen memo' := by
  unfold K2Memo302.getOrEvalFace at heval
  dsimp only at heval
  cases hf : memo.faces.find? fk with
  | some v0 =>
    rw [hf] at heval
    simp only [Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl⟩
    exact ⟨k2Map_find?_sound hm.faces_sound hf, ⟨hm.faces_sound, hm.bnds_sound⟩⟩
  | none =>
    rw [hf] at heval
    cases ho : oracle.evalFaceUpper (faceSpecOfKey fk) tolRaw with
    | none => rw [ho] at heval; cases heval
    | some p =>
      rcases p with ⟨v0, fb⟩
      rw [ho] at heval
      simp only [Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl⟩
      have hcert : K2FaceCert (faceSpecOfKey fk) v0 :=
        ⟨Or.inl rfl, fun hdom => oracle.face_sound _ _ _ _ ho hdom⟩
      exact ⟨hcert, ⟨k2Map_insert_entrySound hm.faces_sound hcert, hm.bnds_sound⟩⟩

theorem getOrEvalBndRat302_sound {oracle : OnlineK2Oracle} {uNum uDen : Int}
    (hNum : uNum = 218039432) (hDen : uDen = 1000000000)
    {memo memo' : K2Memo302} {bk : BndKeyRat} {tolOrd tolCut v : Int}
    (hm : K2Memo302Sound uNum uDen memo)
    (heval : memo.getOrEvalBndRat oracle uNum uDen bk tolOrd tolCut = some (v, memo')) :
    K2BoundaryCert (bndSpecOfRatKey uNum uDen bk) v ∧ K2Memo302Sound uNum uDen memo' := by
  unfold K2Memo302.getOrEvalBndRat at heval
  dsimp only at heval
  cases hf : memo.bndsRat.find? bk with
  | some v0 =>
    rw [hf] at heval
    simp only [Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl⟩
    exact ⟨k2Map_find?_sound hm.bnds_sound hf, ⟨hm.faces_sound, hm.bnds_sound⟩⟩
  | none =>
    rw [hf] at heval
    cases ho : oracle.evalBndUpper (bndSpecOfRatKey uNum uDen bk)
        (if bk.isCut then tolCut else tolOrd) with
    | none => rw [ho] at heval; cases heval
    | some p =>
      rcases p with ⟨v0, fb⟩
      rw [ho] at heval
      simp only [Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl⟩
      have hQ := atScaleU30_bndSpecOfRatKey hNum hDen bk
      have hcert : K2BoundaryCert (bndSpecOfRatKey uNum uDen bk) v0 :=
        ⟨hQ, fun hdom => oracle.bnd_sound _ _ _ _ hQ ho hdom⟩
      exact ⟨hcert, ⟨hm.faces_sound, k2Map_insert_entrySound hm.bnds_sound hcert⟩⟩

/-- Exact common-denominator rational face normalizer matching the online kernel. -/
def normFaceRat302 (p0 lx0 le0 p1 lx1 le1 p2 lx2 le2 : Rat) : FaceKey × Rat :=
  let d0 := lcmNat (lcmNat p0.den lx0.den) le0.den
  let d1 := lcmNat (lcmNat p1.den lx1.den) le1.den
  let d2 := lcmNat (lcmNat p2.den lx2.den) le2.den
  let denC := lcmNat (lcmNat d0 d1) d2
  let scale (q : Rat) : Int := q.num * Int.ofNat (denC / q.den)
  let p0i := scale p0; let p1i := scale p1; let p2i := scale p2
  let ci := min p0i (min p1i p2i)
  let (a0, a1, a2, b0, b1, b2, c0, c1, c2) :=
    sortFace3 (p0i - ci, scale lx0, scale le0) (p1i - ci, scale lx1, scale le1)
      (p2i - ci, scale lx2, scale le2)
  (⟨Int.ofNat denC, a0, a1, a2, b0, b1, b2, c0, c1, c2⟩, mkRat ci denC)

private theorem scale_div_eq_rat (q : Rat) {denC : Nat} (hdPos : 0 < denC) (hdvd : q.den ∣ denC) :
    mkRat (q.num * Int.ofNat (denC / q.den)) denC = q := by
  have h1 : mkRat (q.num * Int.ofNat (denC / q.den)) denC =
      ((q.num * Int.ofNat (denC / q.den) : Int) : Rat) / (denC : Rat) :=
    Rat.mkRat_eq_div _ _
  rw [h1, Int.ofNat_eq_natCast]
  have hmul : (denC / q.den) * q.den = denC := Nat.div_mul_cancel hdvd
  have hdenNe : (denC : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hdPos
  have hqdenNe : (q.den : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt q.den_pos
  have hmulQ : ((denC / q.den : Nat) : Rat) * (q.den : Rat) = (denC : Rat) := by
    exact_mod_cast hmul
  rw [div_eq_iff hdenNe]
  conv_rhs => rw [← q.num_div_den]
  rw [Int.cast_mul, Int.cast_natCast]
  field_simp [hqdenNe]
  rw [mul_assoc, hmulQ]

/-- Exact soundness of `normFaceRat302` + `upperPiRat`: if `K2FaceCert (faceSpecOfKey fk) hVal`,
then the original unshifted rational `FaceSpec` is certified by `hVal + upperPiRat cRat.num cRat.den`. -/
theorem normFaceRat302_sound {p0 lx0 le0 p1 lx1 le1 p2 lx2 le2 : Rat}
    {fk : FaceKey} {cRat : Rat} {hVal : Int}
    (hNorm : normFaceRat302 p0 lx0 le0 p1 lx1 le1 p2 lx2 le2 = (fk, cRat))
    (hCert : K2FaceCert (faceSpecOfKey fk) hVal) :
    K2FaceCert ⟨p0, p1, p2, lx0, lx1, lx2, le0, le1, le2, false⟩
      (hVal + upperPiRat cRat.num (Int.ofNat cRat.den)) := by
  unfold normFaceRat302 at hNorm
  set d0 := lcmNat (lcmNat p0.den lx0.den) le0.den
  set d1 := lcmNat (lcmNat p1.den lx1.den) le1.den
  set d2 := lcmNat (lcmNat p2.den lx2.den) le2.den
  set denC := lcmNat (lcmNat d0 d1) d2
  have hd0Pos : 0 < d0 := lcmNat_pos (lcmNat_pos p0.den_pos lx0.den_pos) le0.den_pos
  have hd1Pos : 0 < d1 := lcmNat_pos (lcmNat_pos p1.den_pos lx1.den_pos) le1.den_pos
  have hd2Pos : 0 < d2 := lcmNat_pos (lcmNat_pos p2.den_pos lx2.den_pos) le2.den_pos
  have hdenCPos : 0 < denC := lcmNat_pos (lcmNat_pos hd0Pos hd1Pos) hd2Pos
  have hdenCI : (0 : Int) < Int.ofNat denC := by
    rw [Int.ofNat_eq_natCast]; exact_mod_cast hdenCPos
  have hd0_dvd : d0 ∣ denC := dvd_trans (lcmNat_dvd_left d0 d1) (lcmNat_dvd_left _ d2)
  have hd1_dvd : d1 ∣ denC := dvd_trans (lcmNat_dvd_right d0 d1) (lcmNat_dvd_left _ d2)
  have hd2_dvd : d2 ∣ denC := lcmNat_dvd_right _ d2
  have hp0_dvd : p0.den ∣ denC := dvd_trans (dvd_trans (lcmNat_dvd_left _ _) (lcmNat_dvd_left _ _)) hd0_dvd
  have hlx0_dvd : lx0.den ∣ denC := dvd_trans (dvd_trans (lcmNat_dvd_right _ _) (lcmNat_dvd_left _ _)) hd0_dvd
  have hle0_dvd : le0.den ∣ denC := dvd_trans (lcmNat_dvd_right _ _) hd0_dvd
  have hp1_dvd : p1.den ∣ denC := dvd_trans (dvd_trans (lcmNat_dvd_left _ _) (lcmNat_dvd_left _ _)) hd1_dvd
  have hlx1_dvd : lx1.den ∣ denC := dvd_trans (dvd_trans (lcmNat_dvd_right _ _) (lcmNat_dvd_left _ _)) hd1_dvd
  have hle1_dvd : le1.den ∣ denC := dvd_trans (lcmNat_dvd_right _ _) hd1_dvd
  have hp2_dvd : p2.den ∣ denC := dvd_trans (dvd_trans (lcmNat_dvd_left _ _) (lcmNat_dvd_left _ _)) hd2_dvd
  have hlx2_dvd : lx2.den ∣ denC := dvd_trans (dvd_trans (lcmNat_dvd_right _ _) (lcmNat_dvd_left _ _)) hd2_dvd
  have hle2_dvd : le2.den ∣ denC := dvd_trans (lcmNat_dvd_right _ _) hd2_dvd
  let scale (q : Rat) : Int := q.num * Int.ofNat (denC / q.den)
  let p0i := scale p0; let p1i := scale p1; let p2i := scale p2
  let ci := min p0i (min p1i p2i)
  simp only [Prod.mk.injEq] at hNorm
  rcases hNorm with ⟨hfkEq, hcRatEq⟩
  have hSpecEq : (⟨p0, p1, p2, lx0, lx1, lx2, le0, le1, le2, false⟩ : FaceSpec) =
      mkUnshiftedFaceSpec (Int.ofNat denC) p0i (scale lx0) (scale le0)
        p1i (scale lx1) (scale le1) p2i (scale lx2) (scale le2) := by
    unfold mkUnshiftedFaceSpec
    dsimp only [p0i, p1i, p2i, scale]
    have hto : (Int.ofNat denC).toNat = denC := rfl
    rw [hto, scale_div_eq_rat p0 hdenCPos hp0_dvd, scale_div_eq_rat p1 hdenCPos hp1_dvd,
      scale_div_eq_rat p2 hdenCPos hp2_dvd, scale_div_eq_rat lx0 hdenCPos hlx0_dvd,
      scale_div_eq_rat lx1 hdenCPos hlx1_dvd, scale_div_eq_rat lx2 hdenCPos hlx2_dvd,
      scale_div_eq_rat le0 hdenCPos hle0_dvd, scale_div_eq_rat le1 hdenCPos hle1_dvd,
      scale_div_eq_rat le2 hdenCPos hle2_dvd]
  refine ⟨Or.inl rfl, fun {ρ t0 t1 t2} hdom => ?_⟩
  rw [hSpecEq]
  have hUnsh := faceKey_unshifted_le (den := Int.ofNat denC)
    (p0 := p0i) (l0 := scale lx0) (m0 := scale le0)
    (p1 := p1i) (l1 := scale lx1) (m1 := scale le1)
    (p2 := p2i) (l2 := scale lx2) (m2 := scale le2)
    (c := ci) (raw := hVal) hdenCI (by simpa only [← hfkEq] using hCert) hdom
  have hcEq : ((ci : ℝ) / ((Int.ofNat denC : Int) : ℝ)) =
      (cRat.num : ℝ) / ((Int.ofNat cRat.den : Int) : ℝ) := by
    have h1 : (cRat : ℝ) = (cRat.num : ℝ) / (cRat.den : ℝ) := by exact_mod_cast cRat.num_div_den.symm
    have h2 : (mkRat ci denC : ℝ) = (ci : ℝ) / (denC : ℝ) := by
      rw [Rat.mkRat_eq_div]; push_cast; rfl
    have h3 : (mkRat ci denC : Rat) = cRat := hcRatEq
    rw [h3] at h2
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
    push_cast
    exact h2.symm.trans h1
  have hpiGe : ((cRat.num : ℝ) / ((Int.ofNat cRat.den : Int) : ℝ)) * Real.pi ≤
      (upperPiRat cRat.num (Int.ofNat cRat.den) : ℝ) / (S : ℝ) :=
    upperPiRat_ge (by rw [Int.ofNat_eq_natCast]; exact_mod_cast Nat.ne_of_gt cRat.den_pos)
  rw [hcEq] at hUnsh
  push_cast
  rw [add_div]
  linarith

/-- Soundness predicate for a rational boundary bound with optional constant
radial-floor offset `constM` (exact for both `gam = 0` where `constM = 0` and
`gam > 0` where `constM = (sj - si) * M0`). -/
structure BndRatBoundSound (sp : BoundarySpec) (constM : Rat) (boundRaw : Int) : Prop where
  hQ : AtScaleU30 sp
  hlmax : (4 : ℝ) ≤ (sp.lMaxSq : ℝ)
  hsound : ∀ {si sj d etaI : ℝ},
    BoundaryDomain sp si sj d etaI →
    boundaryObj sp si sj (betaOfS Q0 si) (betaOfS Q0 sj) d etaI + (constM : ℝ) ≤
      (boundRaw : ℝ) / (S : ℝ)

theorem BndRatBoundSound.toK2BoundaryCert {sp : BoundarySpec} {boundRaw : Int}
    (h : BndRatBoundSound sp (mkRat 0 1) boundRaw) :
    K2BoundaryCert sp boundRaw :=
  ⟨h.hQ, fun hdom => by
    have h0 := h.hsound hdom
    have hz : ((mkRat 0 1 : Rat) : ℝ) = 0 := by norm_num
    linarith⟩

/-- Exact constant-angle gauge-shift + `constM` ceiling-rounding soundness for `BndKeyRat`. -/
theorem bndRat_unshifted_constM_sound {uNum uDen : Int}
    (hNum : uNum = 218039432) (hDen : uDen = 1000000000)
    {L_eff piF pjF lxF leF f1i f1j f2i f2j constM : Rat} {isCut : Bool} {bVal : Int}
    (hCert :
      let cb := ratMin piF pjF
      K2BoundaryCert
        (bndSpecOfRatKey uNum uDen
          ⟨L_eff + cb, piF - cb, pjF - cb, lxF, leF, f1i, f1j, f2i, f2j, isCut⟩)
        bVal) :
    let cb := ratMin piF pjF
    let val := bVal + upperPiRat (-cb.num) (Int.ofNat cb.den) + ceilRatS64 constM
    BndRatBoundSound
      (bndSpecOfRatKey uNum uDen ⟨L_eff, piF, pjF, lxF, leF, f1i, f1j, f2i, f2j, isCut⟩)
      constM val := by
  intro cb val
  let sp0 := bndSpecOfRatKey uNum uDen ⟨L_eff, piF, pjF, lxF, leF, f1i, f1j, f2i, f2j, isCut⟩
  let sp1 := bndSpecOfRatKey uNum uDen
    ⟨L_eff + cb, piF - cb, pjF - cb, lxF, leF, f1i, f1j, f2i, f2j, isCut⟩
  refine ⟨atScaleU30_bndSpecOfRatKey hNum hDen _, by
    simp only [bndSpecOfRatKey]; norm_num, ?_⟩
  intro si sj d etaI hdom
  have hdom1 : BoundaryDomain sp1 si sj d etaI := hdom
  have hShift :
      boundaryObj sp0 si sj (betaOfS Q0 si) (betaOfS Q0 sj) d etaI =
      boundaryObj sp1 si sj (betaOfS Q0 si) (betaOfS Q0 sj) d etaI +
        (-(cb : ℝ)) * Real.pi := by
    unfold boundaryObj sp0 sp1 bndSpecOfRatKey
    dsimp only
    push_cast
    ring
  have hB1 : boundaryObj sp1 si sj (betaOfS Q0 si) (betaOfS Q0 sj) d etaI ≤
      (bVal : ℝ) / (S : ℝ) := hCert.hsound hdom1
  have hCbCast : (-(cb : ℝ)) = ((-cb.num : Int) : ℝ) / ((Int.ofNat cb.den : Int) : ℝ) := by
    have h1 : (cb : ℝ) = (cb.num : ℝ) / (cb.den : ℝ) := by exact_mod_cast cb.num_div_den.symm
    rw [h1, Int.ofNat_eq_natCast]; push_cast; ring
  have hPiGe : (((-cb.num : Int) : ℝ) / ((Int.ofNat cb.den : Int) : ℝ)) * Real.pi ≤
      (upperPiRat (-cb.num) (Int.ofNat cb.den) : ℝ) / (S : ℝ) :=
    upperPiRat_ge (by rw [Int.ofNat_eq_natCast]; exact_mod_cast Nat.ne_of_gt cb.den_pos)
  have hConstGe : (constM : ℝ) ≤ (ceilRatS64 constM : ℝ) / (S : ℝ) := ceilRatS64_ge constM
  dsimp only [val]
  rw [hShift, hCbCast]
  push_cast at hPiGe ⊢
  rw [add_div, add_div]
  linarith

/-! ## Section 2: Exact Array-Loop Equivalence with `TwoDeepSectorDP` & `enumerateD2Buckets` -/

def vecEqArr (a b : Array Int) : Bool :=
  a.size == b.size && allIdx a.size fun i => a.getD i 0 == b.getD i 0

theorem vecEqArr_eq (a b : Array Int) : vecEqArr a b = vecEq a b := by
  unfold vecEqArr vecEq
  rw [allIdx_eq_range_all]

def maxCutUpgradeAuxArr (faceBounds bndOrdBounds bndCutBounds : Array Int)
    (opts : Array D2CutOption) (i : Nat) (best : Int) : Option Int :=
  if h : i < opts.size then
    let c := opts[i]
    if faceBounds.size ≤ c.ordFaceIdx || bndOrdBounds.size ≤ c.ordBndIdx ||
       faceBounds.size ≤ c.cutFaceIdx || bndCutBounds.size ≤ c.cutBndIdx then none
    else
      let delta := (faceBounds.getD c.cutFaceIdx 0 + bndCutBounds.getD c.cutBndIdx 0) -
                   (faceBounds.getD c.ordFaceIdx 0 + bndOrdBounds.getD c.ordBndIdx 0)
      maxCutUpgradeAuxArr faceBounds bndOrdBounds bndCutBounds opts (i + 1) (max best delta)
  else some best
termination_by opts.size - i

def maxCutUpgradeArr (faceBounds bndOrdBounds bndCutBounds : Array Int)
    (opts : Array D2CutOption) : Option Int :=
  if h : 0 < opts.size then
    let c := opts[0]
    if faceBounds.size ≤ c.ordFaceIdx || bndOrdBounds.size ≤ c.ordBndIdx ||
       faceBounds.size ≤ c.cutFaceIdx || bndCutBounds.size ≤ c.cutBndIdx then none
    else
      let delta := (faceBounds.getD c.cutFaceIdx 0 + bndCutBounds.getD c.cutBndIdx 0) -
                   (faceBounds.getD c.ordFaceIdx 0 + bndOrdBounds.getD c.ordBndIdx 0)
      maxCutUpgradeAuxArr faceBounds bndOrdBounds bndCutBounds opts 1 delta
  else none

private theorem maxCutUpgradeAuxArr_eq (faceBounds bndOrdBounds bndCutBounds : Array Int)
    (opts : Array D2CutOption) (i : Nat) (best : Int) :
    maxCutUpgradeAuxArr faceBounds bndOrdBounds bndCutBounds opts i best =
      match opts.toList.drop i with
      | [] => some best
      | rest => (maxCutUpgrade faceBounds bndOrdBounds bndCutBounds rest).map (max best) := by
  induction hn : opts.size - i generalizing i best with
  | zero =>
    have hge : ¬(i < opts.size) := by omega
    rw [maxCutUpgradeAuxArr]
    simp only [hge, ↓reduceDIte]
    have hdrop : opts.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hge)
    rw [hdrop]
  | succ k ih =>
    have hlt : i < opts.size := by omega
    rw [maxCutUpgradeAuxArr]
    simp only [hlt, ↓reduceDIte]
    have hdrop : opts.toList.drop i = opts[i] :: opts.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]
      simp
    rw [hdrop]
    dsimp only
    let c := opts[i]
    by_cases hbad : faceBounds.size ≤ c.ordFaceIdx || bndOrdBounds.size ≤ c.ordBndIdx ||
        faceBounds.size ≤ c.cutFaceIdx || bndCutBounds.size ≤ c.cutBndIdx
    · dsimp only [c] at hbad
      simp only [hbad, ↓reduceIte, maxCutUpgrade, Option.map_none]
    · dsimp only [c] at hbad
      simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      rw [ih (i + 1) _ (by omega)]
      cases hnext : opts.toList.drop (i + 1) with
      | nil =>
        simp [maxCutUpgrade, hbad]
      | cons hd tl =>
        conv_rhs => rw [maxCutUpgrade]
        simp only [hbad, Bool.false_eq_true, ↓reduceIte]
        cases hm : maxCutUpgrade faceBounds bndOrdBounds bndCutBounds (hd :: tl) with
        | none => rfl
        | some v =>
          simp only [Option.map_some, Option.some.injEq]
          exact max_assoc best _ v

theorem maxCutUpgradeArr_eq (faceBounds bndOrdBounds bndCutBounds : Array Int)
    (opts : Array D2CutOption) :
    maxCutUpgradeArr faceBounds bndOrdBounds bndCutBounds opts =
      maxCutUpgrade faceBounds bndOrdBounds bndCutBounds opts.toList := by
  unfold maxCutUpgradeArr
  by_cases hpos : 0 < opts.size
  · simp only [hpos, ↓reduceDIte]
    have hlist : opts.toList = opts[0] :: opts.toList.drop 1 := by
      have h0 := List.drop_eq_getElem_cons (l := opts.toList) (i := 0) (by simpa using hpos)
      simpa using h0
    rw [hlist]
    let c := opts[0]
    by_cases hbad : faceBounds.size ≤ c.ordFaceIdx || bndOrdBounds.size ≤ c.ordBndIdx ||
        faceBounds.size ≤ c.cutFaceIdx || bndCutBounds.size ≤ c.cutBndIdx
    · dsimp only [c] at hbad
      simp [hbad, maxCutUpgrade]
    · dsimp only [c] at hbad
      simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      rw [maxCutUpgradeAuxArr_eq]
      cases htail : opts.toList.drop 1 with
      | nil => simp [maxCutUpgrade, hbad]
      | cons hd tl =>
        conv_rhs => rw [maxCutUpgrade]
        simp only [hbad, Bool.false_eq_true, ↓reduceIte]
        cases hm : maxCutUpgrade faceBounds bndOrdBounds bndCutBounds (hd :: tl) <;> rfl
  · simp only [hpos, ↓reduceDIte]
    have hnil : opts.toList = [] := by
      have h0 : opts.size = 0 := by omega
      exact List.eq_nil_of_length_eq_zero (by simpa using h0)
    rw [hnil]; rfl

def evalD2TransWeightArr (cert : D2BundleCert) (tr : D2SectorTrans) : Option (Int × Option Int) :=
  match sumBoundIdxsArr cert.faceBounds tr.faceIdxs,
        sumBoundIdxsArr cert.bndOrdBounds tr.bndIdxs with
  | some fSum, some bSum =>
    let ang : Int := if tr.piAngleNum == 0 then 0 else upperPiRat tr.piAngleNum cert.den
    let w0 := fSum + bSum + ang
    if cert.e1Flag && !tr.cutOpts.isEmpty then
      match maxCutUpgradeArr cert.faceBounds cert.bndOrdBounds cert.bndCutBounds tr.cutOpts with
      | none => none
      | some upg => some (w0, some (w0 + upg))
    else
      some (w0, none)
  | _, _ => none

theorem sumBoundIdxs_eq_sumIdxs (bounds : Array Int) (idxs : List Nat) :
    DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.sumBoundIdxs bounds idxs = DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.sumIdxs bounds idxs := by
  induction idxs with
  | nil => rfl
  | cons x xs ih =>
    unfold DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.sumBoundIdxs DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.sumIdxs
    rw [ih]
    rfl

theorem sumBoundIdxsArr_eq_sumIdxs (bounds : Array Int) (idxs : Array Nat) :
    sumBoundIdxsArr bounds idxs = DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.sumIdxs bounds idxs.toList := by
  rw [sumBoundIdxsArr_eq_sumBoundIdxs, sumBoundIdxs_eq_sumIdxs]

theorem evalD2TransWeightArr_eq (cert : D2BundleCert) (tr : D2SectorTrans) :
    evalD2TransWeightArr cert tr = evalD2TransWeight cert tr := by
  unfold evalD2TransWeightArr evalD2TransWeight
  rw [sumBoundIdxsArr_eq_sumIdxs, sumBoundIdxsArr_eq_sumIdxs, maxCutUpgradeArr_eq]
  rfl

def evalD2FanWeightArr (cert : D2BundleCert) (fan : D2EndpointFan) : Option (Int × Option Int) :=
  match sumBoundIdxsArr cert.faceBounds fan.faceIdxs,
        sumBoundIdxsArr cert.bndOrdBounds fan.bndIdxs with
  | some fSum, some bSum =>
    let v0 := fSum + bSum
    if cert.e1Flag && !fan.cutOpts.isEmpty then
      match maxCutUpgradeArr cert.faceBounds cert.bndOrdBounds cert.bndCutBounds fan.cutOpts with
      | none => none
      | some upg => some (v0, some (v0 + upg))
    else
      some (v0, none)
  | _, _ => none

theorem evalD2FanWeightArr_eq (cert : D2BundleCert) (fan : D2EndpointFan) :
    evalD2FanWeightArr cert fan = evalD2FanWeight cert fan := by
  unfold evalD2FanWeightArr evalD2FanWeight
  rw [sumBoundIdxsArr_eq_sumIdxs, sumBoundIdxsArr_eq_sumIdxs, maxCutUpgradeArr_eq]
  rfl

def relaxD2TransArr (cert : D2BundleCert) (st : Array (Option Int) × Array (Option Int))
    (tr : D2SectorTrans) : Option (Array (Option Int) × Array (Option Int)) :=
  let (dp0, dp1) := st
  if dp0.size ≤ tr.src || dp0.size ≤ tr.dst || tr.dst ≤ tr.src then none
  else
    match evalD2TransWeightArr cert tr with
    | none => none
    | some (w0, optW1) =>
      let dp0' :=
        match dp0.getD tr.src none with
        | none => dp0
        | some prev0 => dp0.set! tr.dst (optMax (dp0.getD tr.dst none) (prev0 + w0))
      let dp1a :=
        match dp1.getD tr.src none with
        | none => dp1
        | some prev1 => dp1.set! tr.dst (optMax (dp1.getD tr.dst none) (prev1 + w0))
      let dp1' :=
        match cert.e1Flag, optW1, dp0.getD tr.src none with
        | true, some w1, some prev0 =>
          dp1a.set! tr.dst (optMax (dp1a.getD tr.dst none) (prev0 + w1))
        | _, _, _ => dp1a
      some (dp0', dp1')

theorem relaxD2TransArr_eq (cert : D2BundleCert) (st : Array (Option Int) × Array (Option Int))
    (tr : D2SectorTrans) : relaxD2TransArr cert st tr = relaxD2Trans cert st tr := by
  unfold relaxD2TransArr relaxD2Trans
  rw [evalD2TransWeightArr_eq]
  rfl

def runD2SectorDPAuxArr (cert : D2BundleCert) (trans : Array D2SectorTrans) (i : Nat)
    (st : Array (Option Int) × Array (Option Int)) :
    Option (Array (Option Int) × Array (Option Int)) :=
  if h : i < trans.size then
    match relaxD2TransArr cert st trans[i] with
    | none => none
    | some st' => runD2SectorDPAuxArr cert trans (i + 1) st'
  else some st
termination_by trans.size - i

private theorem runD2SectorDPAuxArr_eq (cert : D2BundleCert) (trans : Array D2SectorTrans)
    (i : Nat) (st : Array (Option Int) × Array (Option Int)) :
    runD2SectorDPAuxArr cert trans i st = runD2SectorDPAux cert (trans.toList.drop i) st := by
  induction hn : trans.size - i generalizing i st with
  | zero =>
    have hge : ¬(i < trans.size) := by omega
    rw [runD2SectorDPAuxArr]
    simp only [hge, ↓reduceDIte]
    have hdrop : trans.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hge)
    rw [hdrop]; rfl
  | succ k ih =>
    have hlt : i < trans.size := by omega
    rw [runD2SectorDPAuxArr]
    simp only [hlt, ↓reduceDIte]
    have hdrop : trans.toList.drop i = trans[i] :: trans.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]
      simp
    rw [hdrop, runD2SectorDPAux, relaxD2TransArr_eq]
    cases relaxD2Trans cert st trans[i] with
    | none => rfl
    | some st' => exact ih (i + 1) st' (by omega)

def runD2SectorDPArr (cert : D2BundleCert) (nNodes : Nat) (trans : Array D2SectorTrans) :
    Option (Array (Option Int) × Array (Option Int)) :=
  if nNodes == 0 then none
  else
    let init0 := (Array.replicate nNodes none).set! 0 (some 0)
    let init1 := Array.replicate nNodes none
    runD2SectorDPAuxArr cert trans 0 (init0, init1)

theorem runD2SectorDPArr_eq (cert : D2BundleCert) (nNodes : Nat) (trans : Array D2SectorTrans) :
    runD2SectorDPArr cert nNodes trans = runD2SectorDP cert nNodes trans := by
  unfold runD2SectorDPArr runD2SectorDP
  split_ifs
  · rfl
  · rw [runD2SectorDPAuxArr_eq, List.drop_zero]

def checkD2SectorConservationArr (allowC4 allowC6 : Bool) (fluxDim : Nat)
    (nodes : Array D2NodeFlux) (trans : Array D2SectorTrans) : Bool :=
  0 < nodes.size &&
  vecEqArr (nodes.getD 0 ⟨0, false, #[]⟩).fluxVec (vecZero fluxDim) &&
  (nodes.getD 0 ⟨0, false, #[]⟩).eCur == 0 &&
  allArray nodes (fun nd => nd.fluxVec.size == fluxDim) &&
  allArray trans fun tr =>
    tr.src < tr.dst && tr.dst < nodes.size &&
    tr.fluxDelta.size == fluxDim &&
    (match tr.blockKind with
     | .c2 => true
     | .c4 => allowC4
     | .c6 _ => allowC6) &&
    (let nSrc := nodes.getD tr.src ⟨0, false, #[]⟩
     let nDst := nodes.getD tr.dst ⟨0, false, #[]⟩
     nDst.eCur == nSrc.eCur + blockEarDelta tr.blockKind &&
     vecEqArr (vecAdd nSrc.fluxVec tr.fluxDelta) nDst.fluxVec)

theorem checkD2SectorConservationArr_eq (allowC4 allowC6 : Bool) (fluxDim : Nat)
    (nodes : Array D2NodeFlux) (trans : Array D2SectorTrans) :
    checkD2SectorConservationArr allowC4 allowC6 fluxDim nodes trans =
      checkD2SectorConservation allowC4 allowC6 fluxDim nodes trans := by
  unfold checkD2SectorConservationArr checkD2SectorConservation
  simp only [vecEqArr_eq, allArray_eq_toList_all]
  rfl

def checkD2BucketDPArr (cert : D2BundleCert) (bktDP : D2BucketDP) : Bool :=
  let fluxDim := bktDP.baseFlux.size
  bktDP.tableEntryId < cert.tableEntries.size &&
  checkD2SectorConservationArr cert.allowC4 cert.allowC6 fluxDim bktDP.sec0Nodes bktDP.sec0Trans &&
  checkD2SectorConservationArr cert.allowC4 cert.allowC6 fluxDim bktDP.sec1Nodes bktDP.sec1Trans &&
  allArray bktDP.fansX (fun f => f.fluxDelta.size == fluxDim) &&
  allArray bktDP.fansY (fun f => f.fluxDelta.size == fluxDim) &&
  match sumBoundIdxsArr cert.faceBounds bktDP.baseFaceIdxs,
        runD2SectorDPArr cert bktDP.sec0Nodes.size bktDP.sec0Trans,
        runD2SectorDPArr cert bktDP.sec1Nodes.size bktDP.sec1Trans with
  | some baseF, some (dp0_0, dp0_1), some (dp1_0, dp1_1) =>
    let baseAng := if bktDP.basePiAngleNum == 0 then 0
                   else upperPiRat bktDP.basePiAngleNum cert.den
    let baseB := baseF + baseAng + bktDP.baseB0Raw
    let hasH3 := 3 ≤ cert.gMinMax
    allArray bktDP.joins fun jn =>
      jn.end0 < bktDP.sec0Nodes.size &&
      jn.end1 < bktDP.sec1Nodes.size &&
      jn.fanXIdx < bktDP.fansX.size &&
      jn.fanYIdx < bktDP.fansY.size &&
      (let n0 := bktDP.sec0Nodes.getD jn.end0 ⟨0, false, #[]⟩
       let n1 := bktDP.sec1Nodes.getD jn.end1 ⟨0, false, #[]⟩
       let fX := bktDP.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩
       let fY := bktDP.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩
       let totFlux := vecAdd (vecAdd (vecAdd (vecAdd bktDP.baseFlux n0.fluxVec) n1.fluxVec)
                        fX.fluxDelta) fY.fluxDelta
       let joinActive :=
         n0.eCur + n1.eCur == bktDP.eTot &&
         (!hasH3 || bktDP.portGe3 || n0.hasH3 || n1.hasH3)
       vecEqArr totFlux (vecZero fluxDim) &&
       if !joinActive then true
       else
         match evalD2FanWeightArr cert fX, evalD2FanWeightArr cert fY with
         | some (vx0, optVx1), some (vy0, optVy1) =>
           let checkOpt (ov0 ov1 : Option Int) (vx vy : Int) : Bool :=
             match ov0, ov1 with
             | some v0, some v1 => baseB + v0 + v1 + vx + vy < 0
             | _, _ => true
           if !cert.e1Flag then
             checkOpt (dp0_0.getD jn.end0 none) (dp1_0.getD jn.end1 none) vx0 vy0
           else
             checkOpt (dp0_1.getD jn.end0 none) (dp1_0.getD jn.end1 none) vx0 vy0 &&
             checkOpt (dp0_0.getD jn.end0 none) (dp1_1.getD jn.end1 none) vx0 vy0 &&
             (match optVx1 with
              | none => true
              | some vx1 => checkOpt (dp0_0.getD jn.end0 none) (dp1_0.getD jn.end1 none) vx1 vy0) &&
             (match optVy1 with
              | none => true
              | some vy1 => checkOpt (dp0_0.getD jn.end0 none) (dp1_0.getD jn.end1 none) vx0 vy1)
         | _, _ => false)
  | _, _, _ => false

theorem checkD2BucketDPArr_eq (cert : D2BundleCert) (bktDP : D2BucketDP) :
    checkD2BucketDPArr cert bktDP = checkD2BucketDP cert bktDP := by
  unfold checkD2BucketDPArr checkD2BucketDP
  simp only [checkD2SectorConservationArr_eq, allArray_eq_toList_all,
    sumBoundIdxsArr_eq_sumIdxs, runD2SectorDPArr_eq, vecEqArr_eq, evalD2FanWeightArr_eq]
  rfl

def checkD2GamEntryArr (bkts : Array D2Bucket) (eq8Rows : Array D2Eq8Row) (g : D2GamEntry) : Bool :=
  g.bktIdx < bkts.size &&
  0 ≤ g.gInt &&
  0 < g.wa100 && 0 < g.wb100 && 0 < g.wc100 && 0 < g.wd100 &&
  g.wa100 + g.wb100 + g.wc100 + g.wd100 == 100 &&
  (let b := bkts.getD g.bktIdx ⟨0, 0, 0, 0, 0, 0⟩
   let k0 := (b.gX - g.uX) + b.L0 + g.uY
   let k1 := g.uX + b.L1 + (b.gY - g.uY)
   g.uX ≤ b.gX && g.uY ≤ b.gY &&
   ((g.side == 0 && g.k == k0 && k0 ≤ k1) ||
    (g.side == 1 && g.k == k1 && k1 ≤ k0)) &&
   anyArray eq8Rows (fun r => r.k == g.k))

theorem checkD2GamEntryArr_eq (bkts : Array D2Bucket) (eq8Rows : Array D2Eq8Row) (g : D2GamEntry) :
    checkD2GamEntryArr bkts eq8Rows g = checkD2GamEntry bkts eq8Rows g := by
  unfold checkD2GamEntryArr checkD2GamEntry
  rw [anyArray_eq_toList_any]

def checkD2BundleArr (cert : D2BundleCert) : Bool :=
  0 < cert.den &&
  0 < cert.eqDen &&
  cert.B + cert.K + 2 == cert.nTarget &&
  validD2Flags cert.flags &&
  (let B0 := cert.B - (if cert.e1Flag then 1 else 0)
   let activeBkts := cert.bucketDPs.map (fun b => b.bucket)
   allArray cert.eq8Rows (checkD2Eq8Row B0 cert.eqDen) &&
   allArray cert.gamEntries (checkD2GamEntryArr activeBkts cert.eq8Rows) &&
   allArray cert.tableEntries (fun te => (materializeD2Table cert.motherTables te).isSome) &&
   allArray cert.bucketDPs (checkD2BucketDPArr cert))

theorem checkD2BundleArr_eq (cert : D2BundleCert) :
    checkD2BundleArr cert = checkD2Bundle cert := by
  unfold checkD2BundleArr checkD2Bundle
  have hgam : checkD2GamEntryArr (cert.bucketDPs.map (fun b => b.bucket)) cert.eq8Rows =
      checkD2GamEntry (cert.bucketDPs.map (fun b => b.bucket)) cert.eq8Rows :=
    funext (checkD2GamEntryArr_eq _ _)
  have hbkt : checkD2BucketDPArr cert = checkD2BucketDP cert :=
    funext (checkD2BucketDPArr_eq cert)
  simp only [allArray_eq_toList_all, hgam, hbkt]

/-! ### Exact Equivalence of `enumerateD2BucketsArr` with `TwoDeep.ForwardRealization.enumerateD2Buckets` -/

def eFeasibleOnSectorArr (e a : Nat) (allowC4 allowC6 : Bool) : Bool :=
  let maxN6 := if allowC6 then e / 2 else 0
  anyIdx (maxN6 + 1) fun n6 =>
    let rem := e - 2 * n6
    (rem == 0 || allowC4) && n6 + rem ≤ a

theorem eFeasibleOnSectorArr_eq (e a : Nat) (allowC4 allowC6 : Bool) :
    eFeasibleOnSectorArr e a allowC4 allowC6 =
      DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.eFeasibleOnSector e a allowC4 allowC6 := by
  apply Bool.eq_iff_iff.mpr
  unfold eFeasibleOnSectorArr DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.eFeasibleOnSector
  rw [anyIdx_iff, DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.anyIdx_iff]

def bucketFeasibleEArr (a0 a1 L0 L1 gX gY eTot gMaxCore gMaxTip gMinMax : Nat)
    (allowC4 allowC6 : Bool) : Bool :=
  anyIdx (eTot + 1) fun e0 =>
    let e1v := eTot - e0
    eFeasibleOnSectorArr e0 a0 allowC4 allowC6 &&
    eFeasibleOnSectorArr e1v a1 allowC4 allowC6 &&
    (let hi0 := (a0 - 1) * gMaxCore + e0 * gMaxTip
     let hi1 := (a1 - 1) * gMaxCore + e1v * gMaxTip
     L0 ≤ hi0 && L1 ≤ hi1 &&
     (gMinMax == 0 || gX ≥ gMinMax || gY ≥ gMinMax ||
      (a0 ≥ 2 && L0 ≥ gMinMax && gMaxCore ≥ gMinMax) ||
      (a1 ≥ 2 && L1 ≥ gMinMax && gMaxCore ≥ gMinMax) ||
      (e0 ≥ 1 && L0 ≥ gMinMax && gMaxTip ≥ gMinMax) ||
      (e1v ≥ 1 && L1 ≥ gMinMax && gMaxTip ≥ gMinMax)))

theorem bucketFeasibleEArr_eq (a0 a1 L0 L1 gX gY eTot gMaxCore gMaxTip gMinMax : Nat)
    (allowC4 allowC6 : Bool) :
    bucketFeasibleEArr a0 a1 L0 L1 gX gY eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 =
      DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.bucketFeasibleE a0 a1 L0 L1 gX gY eTot gMaxCore gMaxTip gMinMax
        allowC4 allowC6 := by
  apply Bool.eq_iff_iff.mpr
  unfold bucketFeasibleEArr DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.bucketFeasibleE
  rw [anyIdx_iff, DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.anyIdx_iff]
  simp only [eFeasibleOnSectorArr_eq]

def enumL0LoopArr (a0 a1 gX gY rem eTot gMaxCore gMaxTip gMinMax : Nat)
    (allowC4 allowC6 : Bool) (L0 : Nat) (acc : Array D2Bucket) : Array D2Bucket :=
  if L0 ≤ rem then
    let L1 := rem - L0
    let acc' :=
      if a0 == a1 && gX == gY && L0 > L1 then acc
      else if bucketFeasibleEArr a0 a1 L0 L1 gX gY eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 then
        acc.push ⟨a0, a1, L0, L1, gX, gY⟩
      else acc
    enumL0LoopArr a0 a1 gX gY rem eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 (L0 + 1) acc'
  else acc
termination_by rem + 1 - L0

def enumGYLoopArr (a0 a1 gX B0 eTot gMaxCore gMaxTip gMinMax : Nat)
    (allowC4 allowC6 : Bool) (gY : Nat) (acc : Array D2Bucket) : Array D2Bucket :=
  if gY ≤ gMaxCore then
    let acc' :=
      if (gX > gY && a0 == a1) || gX + gY > B0 then acc
      else enumL0LoopArr a0 a1 gX gY (B0 - gX - gY) eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 0 acc
    enumGYLoopArr a0 a1 gX B0 eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 (gY + 1) acc'
  else acc
termination_by gMaxCore + 1 - gY

def enumGXLoopArr (a0 a1 B0 eTot gMaxCore gMaxTip gMinMax : Nat)
    (allowC4 allowC6 : Bool) (gX : Nat) (acc : Array D2Bucket) : Array D2Bucket :=
  if gX ≤ gMaxCore then
    let acc' := enumGYLoopArr a0 a1 gX B0 eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 0 acc
    enumGXLoopArr a0 a1 B0 eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 (gX + 1) acc'
  else acc
termination_by gMaxCore + 1 - gX

def enumAPairsLoopArr (aPairs : Array (Nat × Nat)) (B0 kTot gMaxCore gMaxTip gMinMax : Nat)
    (allowC4 allowC6 : Bool) (i : Nat) (acc : Array D2Bucket) : Option (Array D2Bucket) :=
  if h : i < aPairs.size then
    let (a0, a1) := aPairs[i]
    if kTot < a0 + a1 then none
    else
      let acc' := enumGXLoopArr a0 a1 B0 (kTot - a0 - a1) gMaxCore gMaxTip gMinMax allowC4 allowC6 0 acc
      enumAPairsLoopArr aPairs B0 kTot gMaxCore gMaxTip gMinMax allowC4 allowC6 (i + 1) acc'
  else some acc
termination_by aPairs.size - i

def enumerateD2BucketsArr (aPairs : Array (Nat × Nat)) (N B : Nat)
    (gMaxCore gMaxTip gMinMax : Nat) (allowC4 allowC6 : Bool) (e1Flag zMode : Nat) :
    Option (Array D2Bucket) :=
  if zMode != 1 || e1Flag > 1 || B < e1Flag || N < B + 2 then none
  else enumAPairsLoopArr aPairs (B - e1Flag) (N - B - 2) gMaxCore gMaxTip gMinMax allowC4 allowC6 0 #[]

private theorem enumL0LoopArr_eq (a0 a1 gX gY rem eTot gMaxCore gMaxTip gMinMax : Nat)
    (allowC4 allowC6 : Bool) (L0 : Nat) (acc : Array D2Bucket) :
    enumL0LoopArr a0 a1 gX gY rem eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 L0 acc =
      DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.enumL0Loop a0 a1 gX gY rem eTot gMaxCore gMaxTip gMinMax allowC4 allowC6
        (rem + 1 - L0) L0 acc := by
  induction hn : rem + 1 - L0 generalizing L0 acc with
  | zero =>
    have hgt : ¬(L0 ≤ rem) := by omega
    rw [enumL0LoopArr]
    simp only [hgt, ↓reduceIte, DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.enumL0Loop]
  | succ k ih =>
    have hle : L0 ≤ rem := by omega
    rw [enumL0LoopArr]
    simp only [hle, ↓reduceIte, DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.enumL0Loop, bucketFeasibleEArr_eq]
    exact ih (L0 + 1) _ (by omega)

private theorem enumGYLoopArr_eq (a0 a1 gX B0 eTot gMaxCore gMaxTip gMinMax : Nat)
    (allowC4 allowC6 : Bool) (gY : Nat) (acc : Array D2Bucket) :
    enumGYLoopArr a0 a1 gX B0 eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 gY acc =
      DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.enumGYLoop a0 a1 gX B0 eTot gMaxCore gMaxTip gMinMax allowC4 allowC6
        (gMaxCore + 1 - gY) gY acc := by
  induction hn : gMaxCore + 1 - gY generalizing gY acc with
  | zero =>
    have hgt : ¬(gY ≤ gMaxCore) := by omega
    rw [enumGYLoopArr]
    simp only [hgt, ↓reduceIte, DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.enumGYLoop]
  | succ k ih =>
    have hle : gY ≤ gMaxCore := by omega
    rw [enumGYLoopArr]
    simp only [hle, ↓reduceIte, DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.enumGYLoop, enumL0LoopArr_eq, Nat.sub_zero]
    exact ih (gY + 1) _ (by omega)

private theorem enumGXLoopArr_eq (a0 a1 B0 eTot gMaxCore gMaxTip gMinMax : Nat)
    (allowC4 allowC6 : Bool) (gX : Nat) (acc : Array D2Bucket) :
    enumGXLoopArr a0 a1 B0 eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 gX acc =
      DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.enumGXLoop a0 a1 B0 eTot gMaxCore gMaxTip gMinMax allowC4 allowC6
        (gMaxCore + 1 - gX) gX acc := by
  induction hn : gMaxCore + 1 - gX generalizing gX acc with
  | zero =>
    have hgt : ¬(gX ≤ gMaxCore) := by omega
    rw [enumGXLoopArr]
    simp only [hgt, ↓reduceIte, DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.enumGXLoop]
  | succ k ih =>
    have hle : gX ≤ gMaxCore := by omega
    rw [enumGXLoopArr]
    simp only [hle, ↓reduceIte, DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.enumGXLoop, enumGYLoopArr_eq, Nat.sub_zero]
    exact ih (gX + 1) _ (by omega)

private theorem enumAPairsLoopArr_eq (aPairs : Array (Nat × Nat))
    (B0 kTot gMaxCore gMaxTip gMinMax : Nat) (allowC4 allowC6 : Bool)
    (i : Nat) (acc : Array D2Bucket) :
    enumAPairsLoopArr aPairs B0 kTot gMaxCore gMaxTip gMinMax allowC4 allowC6 i acc =
      DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.enumAPairsLoop aPairs B0 kTot gMaxCore gMaxTip gMinMax allowC4 allowC6
        (aPairs.size - i) i acc := by
  induction hn : aPairs.size - i generalizing i acc with
  | zero =>
    have hge : ¬(i < aPairs.size) := by omega
    rw [enumAPairsLoopArr]
    simp only [hge, ↓reduceDIte, DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.enumAPairsLoop]
  | succ k ih =>
    have hlt : i < aPairs.size := by omega
    rw [enumAPairsLoopArr]
    simp only [hlt, ↓reduceDIte, DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization.enumAPairsLoop]
    split_ifs
    · rfl
    · rw [enumGXLoopArr_eq, Nat.sub_zero]
      exact ih (i + 1) _ (by omega)

theorem enumerateD2BucketsArr_eq (aPairs : Array (Nat × Nat)) (N B : Nat)
    (gMaxCore gMaxTip gMinMax : Nat) (allowC4 allowC6 : Bool) (e1Flag zMode : Nat) :
    enumerateD2BucketsArr aPairs N B gMaxCore gMaxTip gMinMax allowC4 allowC6 e1Flag zMode =
      enumerateD2Buckets aPairs N B gMaxCore gMaxTip gMinMax allowC4 allowC6 e1Flag zMode := by
  unfold enumerateD2BucketsArr enumerateD2Buckets
  split_ifs
  · rfl
  · rw [enumAPairsLoopArr_eq, Nat.sub_zero]

/-! ### Index-Shift Invariance & Dead-Bucket Padding for Unified `D2BundleCert` -/

def shiftCutOption (fOff boOff bcOff : Nat) (c : D2CutOption) : D2CutOption :=
  { ordFaceIdx := fOff + c.ordFaceIdx
    ordBndIdx := boOff + c.ordBndIdx
    cutFaceIdx := fOff + c.cutFaceIdx
    cutBndIdx := bcOff + c.cutBndIdx }

def shiftSectorTrans (fOff boOff bcOff : Nat) (tr : D2SectorTrans) : D2SectorTrans :=
  { tr with
    faceIdxs := tr.faceIdxs.map (fOff + ·)
    bndIdxs := tr.bndIdxs.map (boOff + ·)
    cutOpts := tr.cutOpts.map (shiftCutOption fOff boOff bcOff) }

def shiftEndpointFan (fOff boOff bcOff : Nat) (fan : D2EndpointFan) : D2EndpointFan :=
  { fan with
    faceIdxs := fan.faceIdxs.map (fOff + ·)
    bndIdxs := fan.bndIdxs.map (boOff + ·)
    cutOpts := fan.cutOpts.map (shiftCutOption fOff boOff bcOff) }

def shiftBucketDP (fOff boOff bcOff : Nat) (bktDP : D2BucketDP) : D2BucketDP :=
  { bktDP with
    baseFaceIdxs := bktDP.baseFaceIdxs.map (fOff + ·)
    sec0Trans := bktDP.sec0Trans.map (shiftSectorTrans fOff boOff bcOff)
    sec1Trans := bktDP.sec1Trans.map (shiftSectorTrans fOff boOff bcOff)
    fansX := bktDP.fansX.map (shiftEndpointFan fOff boOff bcOff)
    fansY := bktDP.fansY.map (shiftEndpointFan fOff boOff bcOff) }

/-- Trivially-conserved empty-join bucket DP placeholder for dead buckets (`joins = #[]`). -/
def mkDeadBucketDP (bkt : D2Bucket) (eTot : Nat) (portGe3 : Bool) : D2BucketDP :=
  { bucket := bkt, eTot := eTot, portGe3 := portGe3, tableEntryId := 0
    baseFaceIdxs := #[], basePiAngleNum := 0, baseB0Raw := 0, baseFlux := #[0]
    sec0Nodes := #[⟨0, false, #[0]⟩], sec0Trans := #[]
    sec1Nodes := #[⟨0, false, #[0]⟩], sec1Trans := #[]
    fansX := #[], fansY := #[], joins := #[] }

theorem checkD2BucketDP_mkDeadBucketDP (cert : D2BundleCert) (hTe : 0 < cert.tableEntries.size)
    (bkt : D2Bucket) (eTot : Nat) (portGe3 : Bool) :
    checkD2BucketDP cert (mkDeadBucketDP bkt eTot portGe3) = true := by
  unfold checkD2BucketDP mkDeadBucketDP
  have hcons : checkD2SectorConservation cert.allowC4 cert.allowC6 1
      #[⟨0, false, #[0]⟩] #[] = true := by
    unfold checkD2SectorConservation vecEq vecZero
    simp
  have hrun : runD2SectorDP cert 1 #[] = some (#[some 0], #[none]) := by
    unfold runD2SectorDP runD2SectorDPAux
    rfl
  simp [hTe, hcons, sumIdxs, hrun]

private theorem sumIdxs_shift {big small : Array Int} {off : Nat}
    (hLen : off + small.size ≤ big.size)
    (hSlice : ∀ i < small.size, big.getD (off + i) 0 = small.getD i 0)
    (idxs : List Nat) (acc : Int) (hsum : sumIdxs small idxs = some acc) :
    sumIdxs big (idxs.map (off + ·)) = some acc := by
  induction idxs generalizing acc with
  | nil => simpa [sumIdxs] using hsum
  | cons idx rest ih =>
    simp only [sumIdxs] at hsum
    by_cases hlt : small.size ≤ idx
    · simp [hlt] at hsum
    · have hIdxLt : idx < small.size := Nat.lt_of_not_ge hlt
      have hOffLt : off + idx < big.size := by omega
      simp only [hlt, ↓reduceIte] at hsum
      cases hrec : sumIdxs small rest with
      | none => simp [hrec] at hsum
      | some sub =>
        simp only [hrec, Option.some.injEq] at hsum
        subst hsum
        simp only [List.map_cons, sumIdxs, Nat.not_le.mpr hOffLt, ↓reduceIte,
          ih sub hrec, hSlice idx hIdxLt]

private theorem maxCutUpgrade_shift {bigF smallF bigBO smallBO bigBC smallBC : Array Int}
    {fOff boOff bcOff : Nat}
    (hLenF : fOff + smallF.size ≤ bigF.size)
    (hSliceF : ∀ i < smallF.size, bigF.getD (fOff + i) 0 = smallF.getD i 0)
    (hLenBO : boOff + smallBO.size ≤ bigBO.size)
    (hSliceBO : ∀ i < smallBO.size, bigBO.getD (boOff + i) 0 = smallBO.getD i 0)
    (hLenBC : bcOff + smallBC.size ≤ bigBC.size)
    (hSliceBC : ∀ i < smallBC.size, bigBC.getD (bcOff + i) 0 = smallBC.getD i 0)
    (opts : List D2CutOption) (upg : Int)
    (hm : maxCutUpgrade smallF smallBO smallBC opts = some upg) :
    maxCutUpgrade bigF bigBO bigBC (opts.map (shiftCutOption fOff boOff bcOff)) = some upg := by
  induction opts generalizing upg with
  | nil => simp [maxCutUpgrade] at hm
  | cons hd rest ih =>
    simp only [maxCutUpgrade] at hm
    cases hbad : (smallF.size ≤ hd.ordFaceIdx || smallBO.size ≤ hd.ordBndIdx ||
        smallF.size ≤ hd.cutFaceIdx || smallBC.size ≤ hd.cutBndIdx) with
    | true => simp [hbad] at hm
    | false =>
      simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hm
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at hbad
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hbad
      have hbadBig : (bigF.size ≤ fOff + hd.ordFaceIdx || bigBO.size ≤ boOff + hd.ordBndIdx ||
          bigF.size ≤ fOff + hd.cutFaceIdx || bigBC.size ≤ bcOff + hd.cutBndIdx) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le]
        omega
      have hdelEq :
          (bigF.getD (fOff + hd.cutFaceIdx) 0 + bigBC.getD (bcOff + hd.cutBndIdx) 0) -
          (bigF.getD (fOff + hd.ordFaceIdx) 0 + bigBO.getD (boOff + hd.ordBndIdx) 0) =
          (smallF.getD hd.cutFaceIdx 0 + smallBC.getD hd.cutBndIdx 0) -
          (smallF.getD hd.ordFaceIdx 0 + smallBO.getD hd.ordBndIdx 0) := by
        rw [hSliceF _ h3, hSliceBC _ h4, hSliceF _ h1, hSliceBO _ h2]
      cases hrest : rest with
      | nil =>
        simp only [hrest, Option.some.injEq] at hm
        subst hm
        simp only [List.map_cons, List.map_nil, maxCutUpgrade, shiftCutOption, hbadBig,
          Bool.false_eq_true, ↓reduceIte, hdelEq]
      | cons rhd rtl =>
        rw [hrest] at hm
        cases hrec : maxCutUpgrade smallF smallBO smallBC (rhd :: rtl) with
        | none => simp [hrec] at hm
        | some bestRest =>
          simp only [hrec, Option.some.injEq] at hm
          subst hm
          have ih' := ih bestRest (by simpa [hrest] using hrec)
          rw [hrest, List.map_cons] at ih'
          rw [List.map_cons, List.map_cons, maxCutUpgrade, ih']
          have hbadSh : (bigF.size ≤ (shiftCutOption fOff boOff bcOff hd).ordFaceIdx ||
              bigBO.size ≤ (shiftCutOption fOff boOff bcOff hd).ordBndIdx ||
              bigF.size ≤ (shiftCutOption fOff boOff bcOff hd).cutFaceIdx ||
              bigBC.size ≤ (shiftCutOption fOff boOff bcOff hd).cutBndIdx) = false := hbadBig
          rw [hbadSh]
          simp only [Bool.false_eq_true, ↓reduceIte, shiftCutOption, hdelEq]

/-- Index-shift invariance of `TwoDeepSectorDP.checkD2BucketDP`: lifting a checked per-`tid`
bucket DP into a unified bundle whose bound arrays contain `tid`'s arrays as slices at
offsets `(fOff, boOff, bcOff)` preserves `checkD2BucketDP = true`. -/
theorem checkD2BucketDP_shift {smallCert bigCert : D2BundleCert} {bktDP : D2BucketDP}
    {fOff boOff bcOff : Nat}
    (hDen : bigCert.den = smallCert.den)
    (hGmm : bigCert.gMinMax = smallCert.gMinMax)
    (hAc4 : bigCert.allowC4 = smallCert.allowC4)
    (hAc6 : bigCert.allowC6 = smallCert.allowC6)
    (hE1 : bigCert.e1Flag = smallCert.e1Flag)
    (hTe : bktDP.tableEntryId < bigCert.tableEntries.size)
    (hLenF : fOff + smallCert.faceBounds.size ≤ bigCert.faceBounds.size)
    (hSliceF : ∀ i < smallCert.faceBounds.size,
      bigCert.faceBounds.getD (fOff + i) 0 = smallCert.faceBounds.getD i 0)
    (hLenBO : boOff + smallCert.bndOrdBounds.size ≤ bigCert.bndOrdBounds.size)
    (hSliceBO : ∀ i < smallCert.bndOrdBounds.size,
      bigCert.bndOrdBounds.getD (boOff + i) 0 = smallCert.bndOrdBounds.getD i 0)
    (hLenBC : bcOff + smallCert.bndCutBounds.size ≤ bigCert.bndCutBounds.size)
    (hSliceBC : ∀ i < smallCert.bndCutBounds.size,
      bigCert.bndCutBounds.getD (bcOff + i) 0 = smallCert.bndCutBounds.getD i 0)
    (hOk : checkD2BucketDP smallCert bktDP = true) :
    checkD2BucketDP bigCert (shiftBucketDP fOff boOff bcOff bktDP) = true := by
  have hevalTr : ∀ tr w, evalD2TransWeight smallCert tr = some w →
      evalD2TransWeight bigCert (shiftSectorTrans fOff boOff bcOff tr) = some w := by
    intro tr w hw
    unfold evalD2TransWeight at hw ⊢
    cases hf : sumIdxs smallCert.faceBounds tr.faceIdxs.toList with
    | none => simp [hf] at hw
    | some fSum =>
      cases hb : sumIdxs smallCert.bndOrdBounds tr.bndIdxs.toList with
      | none => simp [hf, hb] at hw
      | some bSum =>
        simp only [hf, hb] at hw
        have hf' : sumIdxs bigCert.faceBounds (tr.faceIdxs.map (fOff + ·)).toList = some fSum := by
          simpa [Array.toList_map] using sumIdxs_shift hLenF hSliceF tr.faceIdxs.toList fSum hf
        have hb' : sumIdxs bigCert.bndOrdBounds (tr.bndIdxs.map (boOff + ·)).toList = some bSum := by
          simpa [Array.toList_map] using sumIdxs_shift hLenBO hSliceBO tr.bndIdxs.toList bSum hb
        have he : (tr.cutOpts.map (shiftCutOption fOff boOff bcOff)).isEmpty = tr.cutOpts.isEmpty := by
          simp [Array.isEmpty]
        dsimp only [shiftSectorTrans]
        simp only [hf', hb', hDen, hE1, he]
        by_cases hcond : smallCert.e1Flag && !tr.cutOpts.isEmpty
        · simp only [hcond, ↓reduceIte] at hw ⊢
          cases hm : maxCutUpgrade smallCert.faceBounds smallCert.bndOrdBounds smallCert.bndCutBounds tr.cutOpts.toList with
          | none => simp [hm] at hw
          | some upg =>
            simp only [hm] at hw
            have hm' : maxCutUpgrade bigCert.faceBounds bigCert.bndOrdBounds bigCert.bndCutBounds
                (tr.cutOpts.map (shiftCutOption fOff boOff bcOff)).toList = some upg := by
              simpa [Array.toList_map] using
                maxCutUpgrade_shift hLenF hSliceF hLenBO hSliceBO hLenBC hSliceBC tr.cutOpts.toList upg hm
            rw [hm']
            exact hw
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hw ⊢
          exact hw
  have hevalFan : ∀ fan w, evalD2FanWeight smallCert fan = some w →
      evalD2FanWeight bigCert (shiftEndpointFan fOff boOff bcOff fan) = some w := by
    intro fan w hw
    unfold evalD2FanWeight at hw ⊢
    cases hf : sumIdxs smallCert.faceBounds fan.faceIdxs.toList with
    | none => simp [hf] at hw
    | some fSum =>
      cases hb : sumIdxs smallCert.bndOrdBounds fan.bndIdxs.toList with
      | none => simp [hf, hb] at hw
      | some bSum =>
        simp only [hf, hb] at hw
        have hf' : sumIdxs bigCert.faceBounds (fan.faceIdxs.map (fOff + ·)).toList = some fSum := by
          simpa [Array.toList_map] using sumIdxs_shift hLenF hSliceF fan.faceIdxs.toList fSum hf
        have hb' : sumIdxs bigCert.bndOrdBounds (fan.bndIdxs.map (boOff + ·)).toList = some bSum := by
          simpa [Array.toList_map] using sumIdxs_shift hLenBO hSliceBO fan.bndIdxs.toList bSum hb
        have he : (fan.cutOpts.map (shiftCutOption fOff boOff bcOff)).isEmpty = fan.cutOpts.isEmpty := by
          simp [Array.isEmpty]
        dsimp only [shiftEndpointFan]
        simp only [hf', hb', hE1, he]
        by_cases hcond : smallCert.e1Flag && !fan.cutOpts.isEmpty
        · simp only [hcond, ↓reduceIte] at hw ⊢
          cases hm : maxCutUpgrade smallCert.faceBounds smallCert.bndOrdBounds smallCert.bndCutBounds fan.cutOpts.toList with
          | none => simp [hm] at hw
          | some upg =>
            simp only [hm] at hw
            have hm' : maxCutUpgrade bigCert.faceBounds bigCert.bndOrdBounds bigCert.bndCutBounds
                (fan.cutOpts.map (shiftCutOption fOff boOff bcOff)).toList = some upg := by
              simpa [Array.toList_map] using
                maxCutUpgrade_shift hLenF hSliceF hLenBO hSliceBO hLenBC hSliceBC fan.cutOpts.toList upg hm
            rw [hm']
            exact hw
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hw ⊢
          exact hw
  have hrunAux : ∀ (trs : List D2SectorTrans) st st',
      runD2SectorDPAux smallCert trs st = some st' →
      runD2SectorDPAux bigCert (trs.map (shiftSectorTrans fOff boOff bcOff)) st = some st' := by
    intro trs
    induction trs with
    | nil => intro st st' h; simpa [runD2SectorDPAux] using h
    | cons tr rest ih =>
      intro st st' h
      simp only [runD2SectorDPAux] at h
      cases hr : relaxD2Trans smallCert st tr with
      | none => simp [hr] at h
      | some st1 =>
        simp only [hr] at h
        have hr' : relaxD2Trans bigCert st (shiftSectorTrans fOff boOff bcOff tr) = some st1 := by
          rcases st with ⟨dp0, dp1⟩
          unfold relaxD2Trans at hr ⊢
          have h1 : (shiftSectorTrans fOff boOff bcOff tr).src = tr.src := rfl
          have h2 : (shiftSectorTrans fOff boOff bcOff tr).dst = tr.dst := rfl
          rw [h1, h2, hE1]
          cases hbad : (dp0.size ≤ tr.src || dp0.size ≤ tr.dst || tr.dst ≤ tr.src) with
          | true =>
            simp only [hbad, ↓reduceIte] at hr
            cases hr
          | false =>
            simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hr ⊢
            cases hew : evalD2TransWeight smallCert tr with
            | none => simp only [hew] at hr; cases hr
            | some w =>
              simp only [hew] at hr
              rw [hevalTr tr w hew]
              exact hr
        simp only [List.map_cons, runD2SectorDPAux, hr']
        exact ih st1 st' h
  have hconsShift : ∀ (nodes : Array D2NodeFlux) (trans : Array D2SectorTrans),
      checkD2SectorConservation smallCert.allowC4 smallCert.allowC6 bktDP.baseFlux.size nodes trans = true →
      checkD2SectorConservation bigCert.allowC4 bigCert.allowC6 bktDP.baseFlux.size nodes
        (trans.map (shiftSectorTrans fOff boOff bcOff)) = true := by
    intro nodes trans hc
    unfold checkD2SectorConservation at hc ⊢
    rw [hAc4, hAc6, Array.toList_map, List.all_map]
    exact hc
  unfold checkD2BucketDP at hOk ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk ⊢
  obtain ⟨⟨⟨⟨⟨_, hc0⟩, hc1⟩, hfx⟩, hfy⟩, hmatch⟩ := hOk
  refine ⟨⟨⟨⟨⟨hTe, hconsShift _ _ hc0⟩, hconsShift _ _ hc1⟩, ?_⟩, ?_⟩, ?_⟩
  · simpa [shiftBucketDP, shiftEndpointFan, Array.toList_map, List.all_map, Function.comp_def] using hfx
  · simpa [shiftBucketDP, shiftEndpointFan, Array.toList_map, List.all_map, Function.comp_def] using hfy
  · cases hbf : sumIdxs smallCert.faceBounds bktDP.baseFaceIdxs.toList with
    | none => simp [hbf] at hmatch
    | some baseF =>
      cases hdp0 : runD2SectorDP smallCert bktDP.sec0Nodes.size bktDP.sec0Trans with
      | none => simp [hbf, hdp0] at hmatch
      | some p0 =>
        cases hdp1 : runD2SectorDP smallCert bktDP.sec1Nodes.size bktDP.sec1Trans with
        | none => simp [hbf, hdp0, hdp1] at hmatch
        | some p1 =>
          simp only [hbf, hdp0, hdp1] at hmatch
          have hbf' : sumIdxs bigCert.faceBounds (bktDP.baseFaceIdxs.map (fOff + ·)).toList = some baseF := by
            simpa [Array.toList_map] using sumIdxs_shift hLenF hSliceF bktDP.baseFaceIdxs.toList baseF hbf
          have hdp0' : runD2SectorDP bigCert bktDP.sec0Nodes.size
              (bktDP.sec0Trans.map (shiftSectorTrans fOff boOff bcOff)) = some p0 := by
            unfold runD2SectorDP at hdp0 ⊢
            split_ifs at hdp0 ⊢
            simpa [Array.toList_map] using hrunAux bktDP.sec0Trans.toList _ p0 hdp0
          have hdp1' : runD2SectorDP bigCert bktDP.sec1Nodes.size
              (bktDP.sec1Trans.map (shiftSectorTrans fOff boOff bcOff)) = some p1 := by
            unfold runD2SectorDP at hdp1 ⊢
            split_ifs at hdp1 ⊢
            simpa [Array.toList_map] using hrunAux bktDP.sec1Trans.toList _ p1 hdp1
          simp only [shiftBucketDP, hbf', hdp0', hdp1', hDen, hGmm, hE1]
          rw [List.all_eq_true] at hmatch ⊢
          intro jn hjn
          have hj := hmatch jn hjn
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
          obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, ⟨hflux, hact⟩⟩ := hj
          have hfxGet : (bktDP.fansX.map (shiftEndpointFan fOff boOff bcOff)).getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩ =
              shiftEndpointFan fOff boOff bcOff (bktDP.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩) := by
            rw [array_getD_eq_getElem _ (by simpa using h2), array_getD_eq_getElem _ h2, Array.getElem_map]
          have hfyGet : (bktDP.fansY.map (shiftEndpointFan fOff boOff bcOff)).getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩ =
              shiftEndpointFan fOff boOff bcOff (bktDP.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩) := by
            rw [array_getD_eq_getElem _ (by simpa using h3), array_getD_eq_getElem _ h3, Array.getElem_map]
          refine ⟨⟨⟨⟨decide_eq_true h0, decide_eq_true h1⟩, decide_eq_true (by simpa using h2)⟩,
            decide_eq_true (by simpa using h3)⟩, ?_, ?_⟩
          · simpa [hfxGet, hfyGet, shiftEndpointFan] using hflux
          · cases hskip :
                (!((bktDP.sec0Nodes.getD jn.end0 ⟨0, false, #[]⟩).eCur +
                    (bktDP.sec1Nodes.getD jn.end1 ⟨0, false, #[]⟩).eCur == bktDP.eTot &&
                  (!decide (3 ≤ smallCert.gMinMax) || bktDP.portGe3 ||
                    (bktDP.sec0Nodes.getD jn.end0 ⟨0, false, #[]⟩).hasH3 ||
                    (bktDP.sec1Nodes.getD jn.end1 ⟨0, false, #[]⟩).hasH3))) with
            | true => simp only [↓reduceIte]
            | false =>
              simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hact ⊢
              cases hwx : evalD2FanWeight smallCert (bktDP.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩) with
              | none => simp only [hwx] at hact; cases hact
              | some wx =>
                cases hwy : evalD2FanWeight smallCert (bktDP.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩) with
                | none => simp only [hwx, hwy] at hact; cases hact
                | some wy =>
                  simp only [hwx, hwy] at hact
                  rw [hfxGet, hfyGet, hevalFan _ wx hwx, hevalFan _ wy hwy]
                  exact hact

/-! ## Section 3: Exact Online-K2 `k302` Decoder, Universe Builder, & Online Verifier -/

def cmpIntList : List Int → List Int → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match compare x y with
    | .eq => cmpIntList xs ys
    | o => o

def mergeOrdAux {α : Type} [Ord α] : Nat → List α → List α → List α → List α
  | 0, xs, ys, acc => acc.reverse ++ xs ++ ys
  | _ + 1, [], ys, acc => acc.reverse ++ ys
  | _ + 1, xs, [], acc => acc.reverse ++ xs
  | f + 1, x :: xs, y :: ys, acc =>
    match compare x y with
    | .lt => mergeOrdAux f xs (y :: ys) (x :: acc)
    | .gt => mergeOrdAux f (x :: xs) ys (y :: acc)
    | .eq => mergeOrdAux f xs ys (x :: acc)

def sortDedupAux {α : Type} [Ord α] : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | f + 1, xs =>
    let half := xs.length / 2
    let l := sortDedupAux f (xs.take half)
    let r := sortDedupAux f (xs.drop half)
    mergeOrdAux (l.length + r.length + 1) l r []

def sortDedupOrd {α : Type} [Ord α] (xs : List α) : Array α :=
  (sortDedupAux (xs.length + 1) xs).toArray

def collectKeys302 {α : Type} (m : K2Map α Unit) : List α :=
  m.buckets.foldl (fun acc ent =>
    match ent with
    | some (k, _) => k :: acc
    | none => acc) []

/-- Flat role-key matching exact canonical tuple sort order for two-sector DP. -/
structure V302 where
  tag : Nat
  a : List Int
  deriving DecidableEq, Inhabited

def V302.cmp (u v : V302) : Ordering :=
  match compare u.tag v.tag with
  | .eq => cmpIntList u.a v.a
  | o => o

instance : Ord V302 := ⟨V302.cmp⟩

def hashV302 (h : UInt64) (v : V302) : UInt64 :=
  v.a.foldl hashInt64Mix (hashInt64Mix h (Int.ofNat v.tag))

instance : K2Key V302 where
  hashK v := hashV302 14695981039346656037 v
  beqK a b := a == b

instance : LawfulK2Key V302 where
  beqK_iff a b := by simp [K2Key.beqK]

/-- Edge role-key matching exact canonical tuple sort order for two-sector DP. -/
structure E302 where
  tag : Nat
  sub : Nat
  v0 : V302
  v1 : V302
  deriving DecidableEq, Inhabited

def E302.cmp (x y : E302) : Ordering :=
  match compare x.tag y.tag with
  | .eq =>
    match compare x.sub y.sub, V302.cmp x.v0 y.v0 with
    | .eq, .eq => V302.cmp x.v1 y.v1
    | .eq, o => o
    | o, _ => o
  | o => o

instance : Ord E302 := ⟨E302.cmp⟩

instance : K2Key E302 where
  hashK e :=
    let h := hashInt64Mix (hashInt64Mix 14695981039346656037 (Int.ofNat e.tag)) (Int.ofNat e.sub)
    hashV302 (hashV302 h e.v0) e.v1
  beqK a b := a == b

instance : LawfulK2Key E302 where
  beqK_iff a b := by simp [K2Key.beqK]

/-- Internal-edge role-key matching exact canonical tuple sort order for two-sector DP. -/
structure IE302 where
  tag : Nat
  isSec : Bool
  sjt : Int
  vs : List V302
  gs : List Int
  diag : Int
  suf : Nat
  deriving DecidableEq, Inhabited

def cmpV302List : List V302 → List V302 → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match V302.cmp x y with
    | .eq => cmpV302List xs ys
    | o => o

def IE302.cmp (x y : IE302) : Ordering :=
  match compare x.tag y.tag with
  | .eq =>
    if x.isSec then
      match compare x.sjt y.sjt, cmpV302List x.vs y.vs with
      | .eq, .eq =>
        match compare x.diag y.diag with
        | .eq => compare x.suf y.suf
        | o => o
      | .eq, o => o
      | o, _ => o
    else
      match cmpIntList x.gs y.gs with
      | .eq =>
        match compare x.diag y.diag with
        | .eq => compare x.suf y.suf
        | o => o
      | o => o
  | o => o

instance : Ord IE302 := ⟨IE302.cmp⟩

instance : K2Key IE302 where
  hashK k :=
    let h := hashInt64Mix (hashInt64Mix 14695981039346656037 (Int.ofNat k.tag)) (if k.isSec then 1 else 0)
    let h := hashInt64Mix h k.sjt
    let h := k.vs.foldl hashV302 h
    let h := k.gs.foldl hashInt64Mix h
    hashInt64Mix (hashInt64Mix h k.diag) (Int.ofNat k.suf)
  beqK a b := a == b

instance : LawfulK2Key IE302 where
  beqK_iff a b := by simp [K2Key.beqK]

structure Corner302 where
  v : V302
  ek : Option E302
  sgn : Int
  ie : Option Nat
  ies : Int
  deriving DecidableEq, Inhabited

def cmpOptE302 : Option E302 → Option E302 → Ordering
  | none, none => .eq
  | none, some _ => .lt
  | some _, none => .gt
  | some a, some b => E302.cmp a b

def Corner302.cmp (a b : Corner302) : Ordering :=
  match V302.cmp a.v b.v, cmpOptE302 a.ek b.ek, compare a.sgn b.sgn with
  | .eq, .eq, .eq =>
    let ai : Int := match a.ie with | none => -1 | some k => Int.ofNat k
    let bi : Int := match b.ie with | none => -1 | some k => Int.ofNat k
    match compare ai bi with
    | .eq => compare a.ies b.ies
    | o => o
  | .eq, .eq, o => o
  | .eq, o, _ => o
  | o, _, _ => o

structure FSpecKey302 where
  ft : Nat
  c0 : Corner302
  c1 : Corner302
  c2 : Corner302
  gl : Array (Nat × Nat × Rat)
  deriving DecidableEq, Inhabited

def hashCorner302 (h : UInt64) (c : Corner302) : UInt64 :=
  let h := hashV302 h c.v
  let h := match c.ek with
    | none => mix64 h
    | some e => hashInt64Mix (hashV302 (hashV302 (hashInt64Mix h (Int.ofNat e.tag)) e.v0) e.v1) (Int.ofNat e.sub)
  let ieI : Int := match c.ie with | none => -1 | some k => Int.ofNat k
  hashInt64Mix (hashInt64Mix (hashInt64Mix h c.sgn) ieI) c.ies

instance : K2Key FSpecKey302 where
  hashK f :=
    let h := hashCorner302 (hashCorner302 (hashCorner302 (hashInt64Mix 14695981039346656037 (Int.ofNat f.ft)) f.c0) f.c1) f.c2
    f.gl.foldl (fun a (sl, gi, cf) => hashRatMix (hashInt64Mix (hashInt64Mix a (Int.ofNat sl)) (Int.ofNat gi)) cf) h
  beqK a b := a == b

instance : LawfulK2Key FSpecKey302 where
  beqK_iff a b := by simp [K2Key.beqK]

structure BSpecKey302 where
  ou : V302
  ov : V302
  ekOO : E302
  gL : Array (Nat × Rat)
  gf1i : Array (Nat × Rat)
  gf1j : Array (Nat × Rat)
  isCut : Bool
  deriving DecidableEq, Inhabited

instance : K2Key BSpecKey302 where
  hashK b :=
    let h := hashV302 (hashV302 14695981039346656037 b.ou) b.ov
    let h := hashInt64Mix (hashV302 (hashV302 (hashInt64Mix h (Int.ofNat b.ekOO.tag)) b.ekOO.v0) b.ekOO.v1) (Int.ofNat b.ekOO.sub)
    let h := b.gL.foldl (fun a (gi, cf) => hashRatMix (hashInt64Mix a (Int.ofNat gi)) cf) h
    let h := b.gf1i.foldl (fun a (gi, cf) => hashRatMix (hashInt64Mix a (Int.ofNat gi)) cf) h
    let h := b.gf1j.foldl (fun a (gi, cf) => hashRatMix (hashInt64Mix a (Int.ofNat gi)) cf) h
    mix64 (h ^^^ (if b.isCut then 1 else 0))
  beqK a b := a == b

instance : LawfulK2Key BSpecKey302 where
  beqK_iff a b := by simp [K2Key.beqK]

/-! ### Full Lossless `k302` Payload Structures & Decoders -/

def decodeD2Bucket (data : Array Int) (pos : Nat) : Option (D2Bucket × Nat) := do
  let (a0, p) ← readNat data pos
  let (a1, p) ← readNat data p
  let (L0, p) ← readNat data p
  let (L1, p) ← readNat data p
  let (gX, p) ← readNat data p
  let (gY, p) ← readNat data p
  some ({ a0, a1, L0, L1, gX, gY }, p)

def decodeD2Eq8Row (data : Array Int) (pos : Nat) : Option (D2Eq8Row × Nat) := do
  let (k, p) ← readNat data pos
  let (aNum, p) ← readInt data p
  let (b0Num, p) ← readInt data p
  let (cNum, p) ← readInt data p
  let (dLoRaw, p) ← readInt data p
  let (dHiRaw, p) ← readInt data p
  let (depth, p) ← readNat data p
  some ({ k, aNum, b0Num, cNum, dLoRaw, dHiRaw, depth }, p)

def decodeD2GamEntry (data : Array Int) (pos : Nat) : Option (D2GamEntry × Nat) := do
  let (bktIdx, p) ← readNat data pos
  let (uX, p) ← readNat data p
  let (uY, p) ← readNat data p
  let (side, p) ← readNat data p
  let (k, p) ← readNat data p
  let (wa100, p) ← readNat data p
  let (wb100, p) ← readNat data p
  let (wc100, p) ← readNat data p
  let (wd100, p) ← readNat data p
  let (gInt, p) ← readInt data p
  some ({ bktIdx, uX, uY, side, k, wa100, wb100, wc100, wd100, gInt }, p)

structure K302FullMother where
  L : Int
  p : Array Int
  lx : Array Int
  le : Array Int
  f1 : Array Int
  f2 : Array Int
  ilx : Array Int
  ile : Array Int
  ilam : Array Int
  deriving Inhabited

structure K302FullTE where
  mid : Nat
  dL : Int
  dp : List (Nat × Int)
  dlx : List (Nat × Int)
  dle : List (Nat × Int)
  df1 : List (Nat × Int)
  df2 : List (Nat × Int)
  dilx : List (Nat × Int)
  dile : List (Nat × Int)
  dilam : List (Nat × Int)
  deriving Inhabited

structure K302FullHdr where
  tag : Nat
  nTarget : Nat
  B : Nat
  K : Nat
  d : Nat
  uNum : Int
  uDen : Int
  den : Int
  eqDen : Int
  gmc : Nat
  gmt : Nat
  gmm : Nat
  ac4 : Bool
  ac6 : Bool
  e1f : Nat
  zm : Nat
  fc200 : Bool
  flags : Nat
  deriving Inhabited

structure K302FullCert where
  hd : K302FullHdr
  aPairs : Array (Nat × Nat)
  activeBkts : Array D2Bucket
  exclBkts : List D2Bucket
  eq8Rows : Array D2Eq8Row
  gamEntries : Array D2GamEntry
  mothers : Array K302FullMother
  tEnts : Array K302FullTE
  bktTid : Array Nat
  deriving Inhabited

def decodeK302FullHdr (data : Array Int) : Option (K302FullHdr × Nat) := do
  let (tag, p) ← readNat data 0
  let (nTarget, p) ← readNat data p
  let (B, p) ← readNat data p
  let (K, p) ← readNat data p
  let (d, p) ← readNat data p
  let (uNum, p) ← readInt data p
  let (uDen, p) ← readInt data p
  let (den, p) ← readInt data p
  let (eqDen, p) ← readInt data p
  let (gmc, p) ← readNat data p
  let (gmt, p) ← readNat data p
  let (gmm, p) ← readNat data p
  let (ac4, p) ← readBool data p
  let (ac6, p) ← readBool data p
  let (e1f, p) ← readNat data p
  let (zm, p) ← readNat data p
  let (fc200, p) ← readBool data p
  let (flags, p) ← readNat data p
  some ({ tag, nTarget, B, K, d, uNum, uDen, den, eqDen, gmc, gmt, gmm, ac4, ac6, e1f, zm, fc200, flags }, p)

def decodeK302FullMother (data : Array Int) (pos : Nat) : Option (K302FullMother × Nat) := do
  let (L, p) ← readInt data pos
  let (pv, p) ← readIntArray data p
  let (lx, p) ← readIntArray data p
  let (le, p) ← readIntArray data p
  let (f1, p) ← readIntArray data p
  let (f2, p) ← readIntArray data p
  let (ilx, p) ← readIntArray data p
  let (ile, p) ← readIntArray data p
  let (ilam, p) ← readIntArray data p
  some ({ L, p := pv, lx, le, f1, f2, ilx, ile, ilam }, p)

def decodeK302FullTE (data : Array Int) (pos : Nat) : Option (K302FullTE × Nat) := do
  let (mid, p) ← readNat data pos
  let (dL, p) ← readInt data p
  let (dp, p) ← readList readNatIntPair data p
  let (dlx, p) ← readList readNatIntPair data p
  let (dle, p) ← readList readNatIntPair data p
  let (df1, p) ← readList readNatIntPair data p
  let (df2, p) ← readList readNatIntPair data p
  let (dilx, p) ← readList readNatIntPair data p
  let (dile, p) ← readList readNatIntPair data p
  let (dilam, p) ← readList readNatIntPair data p
  some ({ mid, dL, dp, dlx, dle, df1, df2, dilx, dile, dilam }, p)

def decodeK302FullCert (data : Array Int) : Option K302FullCert := do
  let (hd, p) ← decodeK302FullHdr data
  if hd.tag != 302 then none
  else
    let (aPairs, p) ← readArray readNatPair data p
    let (activeBkts, p) ← readArray decodeD2Bucket data p
    let (exclBkts, p) ← readList decodeD2Bucket data p
    let (eq8Rows, p) ← readArray decodeD2Eq8Row data p
    let (gamEntries, p) ← readArray decodeD2GamEntry data p
    let (mothers, p) ← readArray decodeK302FullMother data p
    let (tEnts, p) ← readArray decodeK302FullTE data p
    let (bktTid, p) ← readNatArray data p
    if p == data.size then
      some { hd, aPairs, activeBkts, exclBkts, eq8Rows, gamEntries, mothers, tEnts, bktTid }
    else none

/-! ### Exact Integer-Interned Two-Sector DP Universe Builder -/

structure GamMeta302 where
  bi : Nat
  uX : Nat
  uY : Nat
  side : Nat
  k : Nat
  Ak : Rat
  B0k : Rat
  ck : Rat
  wa : Rat
  wb : Rat
  wc : Rat
  wd : Rat
  gInt : Int
  deriving Inhabited

structure Sig302 where
  xb : Nat
  g : Nat
  tp : Nat
  sjt : Nat
  pt : Nat
  deriving DecidableEq, Inhabited

/-- Interned sector DP node key carrying `stepT` so distinct layers never collide. -/
structure D2NdKey2 where
  stepT : Nat
  kind : Nat
  lCur : Nat
  eCur : Nat
  sig : Sig302
  prevOId : Nat
  prevG : Nat
  foG : Nat
  foT : Nat
  oLeftG : Nat
  oLeftT : Nat
  h3 : Bool
  deriving DecidableEq, Inhabited

instance : K2Key D2NdKey2 where
  hashK k :=
    let h := hashInt64Mix (hashInt64Mix (hashInt64Mix 14695981039346656037 (Int.ofNat k.stepT)) (Int.ofNat k.kind)) (Int.ofNat k.lCur)
    let h := hashInt64Mix (hashInt64Mix (hashInt64Mix h (Int.ofNat k.eCur)) (Int.ofNat k.sig.xb)) (Int.ofNat k.sig.g)
    let h := hashInt64Mix (hashInt64Mix (hashInt64Mix h (Int.ofNat k.sig.tp)) (Int.ofNat k.sig.sjt)) (Int.ofNat k.sig.pt)
    let h := hashInt64Mix (hashInt64Mix (hashInt64Mix h (Int.ofNat k.prevOId)) (Int.ofNat k.prevG)) (Int.ofNat k.foG)
    mix64 (hashInt64Mix (hashInt64Mix (hashInt64Mix h (Int.ofNat k.foT)) (Int.ofNat k.oLeftG)) (Int.ofNat k.oLeftT) ^^^ (if k.h3 then 1 else 0))
  beqK a b := a == b

instance : LawfulK2Key D2NdKey2 where
  beqK_iff a b := by simp [K2Key.beqK]

structure D2RawTrans where
  src : Nat
  dst : Nat
  bk : D2BlockKind
  fs : Array Nat
  bs : Array Nat
  cs : Array D2CutOption
  ies : Array Nat
  svsP : Array V302
  de : Nat

instance : Inhabited D2RawTrans := ⟨⟨0, 0, .c2, #[], #[], #[], #[], #[], 0⟩⟩

structure D2RawFan where
  fs : Array Nat
  bs : Array Nat
  cs : Array D2CutOption
  deriving Inhabited

structure D2BuiltBkt where
  bi : Nat
  bkt : D2Bucket
  eTot : Nat
  portGe3 : Bool
  d0 : V302
  d1 : V302
  svX : V302
  svY : V302
  fSddX : Nat
  fSddY : Nat
  sec0Nodes : Array D2NdKey2
  sec0Trans : Array D2RawTrans
  sec1Nodes : Array D2NdKey2
  sec1Trans : Array D2RawTrans
  sec0Ends : Array Nat
  sec1Ends : Array Nat
  fansX : Array D2RawFan
  fansY : Array D2RawFan
  joins : Array D2JoinSpec

instance : Inhabited D2BuiltBkt :=
  ⟨⟨0, ⟨0, 0, 0, 0, 0, 0⟩, 0, false, default, default, default, default,
    0, 0, #[], #[], #[], #[], #[], #[], #[], #[], #[]⟩⟩

structure D2BuilderState where
  ieMap : K2Map IE302 Nat
  ieList : Array IE302
  fMap : K2Map FSpecKey302 Nat
  fList : Array FSpecKey302
  bMap : K2Map BSpecKey302 Nat
  bList : Array BSpecKey302
  secTag : Bool
  xySplitReq : Bool
  tieC6Ie : Bool
  keepO3Gb : Bool
  hasH3 : Bool
  e1Flag : Bool
  forbidC200 : Bool
  mFrac : Rat
  deriving Inhabited

@[inline] def D2BuilderState.getIE (st : D2BuilderState) (k : IE302) : Nat × D2BuilderState :=
  match st.ieMap.find? k with
  | some id => (id, st)
  | none =>
    let id := st.ieList.size
    (id, { st with ieMap := st.ieMap.insert k id, ieList := st.ieList.push k })

def sortCorners3 (c0 c1 c2 : Corner302) : Corner302 × Corner302 × Corner302 × Nat × Nat × Nat :=
  let (a0, i0, a1, i1) := if Corner302.cmp c0 c1 != .gt then (c0, 0, c1, 1) else (c1, 1, c0, 0)
  let (a1, i1, a2, i2) := if Corner302.cmp a1 c2 != .gt then (a1, i1, c2, 2) else (c2, 2, a1, i1)
  let (a0, i0, a1, i1) := if Corner302.cmp a0 a1 != .gt then (a0, i0, a1, i1) else (a1, i1, a0, i0)
  (a0, a1, a2, i0, i1, i2)

def D2BuilderState.regFace (st : D2BuilderState) (ft : Nat) (c0 c1 c2 : Corner302)
    (gl0 : List (Nat × Nat × Rat) := []) : Nat × D2BuilderState :=
  let (s0, s1, s2, i0, i1, _) := sortCorners3 c0 c1 c2
  let gl : Array (Nat × Nat × Rat) :=
    if gl0.isEmpty then #[]
    else
      let remap (oi : Nat) : Nat := if oi == i0 then 0 else if oi == i1 then 1 else 2
      let mapped := gl0.filterMap fun (oi, gi, cf) =>
        if cf.num == 0 then none else some (remap oi, gi, cf)
      let ins (x : Nat × Nat × Rat) (acc : List (Nat × Nat × Rat)) : List (Nat × Nat × Rat) :=
        let le (a b : Nat × Nat × Rat) := a.1 < b.1 || (a.1 == b.1 && a.2.1 ≤ b.2.1)
        let rec go : List (Nat × Nat × Rat) → List (Nat × Nat × Rat)
          | [] => [x]
          | y :: ys => if le x y then x :: y :: ys else y :: go ys
        go acc
      (mapped.foldl (fun acc x => ins x acc) []).toArray
  let key : FSpecKey302 := ⟨ft, s0, s1, s2, gl⟩
  match st.fMap.find? key with
  | some id => (id, st)
  | none =>
    let id := st.fList.size
    (id, { st with fMap := st.fMap.insert key id, fList := st.fList.push key })

def sortRatPairs (xs : List (Nat × Rat)) : Array (Nat × Rat) :=
  let ins (x : Nat × Rat) (acc : List (Nat × Rat)) : List (Nat × Rat) :=
    let rec go : List (Nat × Rat) → List (Nat × Rat)
      | [] => [x]
      | y :: ys => if x.1 ≤ y.1 then x :: y :: ys else y :: go ys
    go acc
  (xs.foldl (fun acc x => ins x acc) []).toArray

def D2BuilderState.regBnd (st : D2BuilderState) (ou ov : V302) (ekOO : E302)
    (gL gf1i gf1j : List (Nat × Rat)) (isCut : Bool) : Nat × D2BuilderState :=
  let key : BSpecKey302 := ⟨ou, ov, ekOO, sortRatPairs gL, sortRatPairs gf1i, sortRatPairs gf1j, isCut⟩
  match st.bMap.find? key with
  | some id => (id, st)
  | none =>
    let id := st.bList.size
    (id, { st with bMap := st.bMap.insert key id, bList := st.bList.push key })

def svOf302 (secTag xyOn : Bool) (s : Sig302) : V302 :=
  if xyOn && s.xb == 11 then ⟨11, [Int.ofNat s.g]⟩
  else if xyOn && s.xb == 12 then ⟨12, [Int.ofNat s.g]⟩
  else if s.tp != 0 then
    if secTag then ⟨13, [Int.ofNat s.sjt, Int.ofNat s.pt, Int.ofNat s.g]⟩
    else ⟨13, [0, Int.ofNat s.g]⟩
  else if s.xb == 1 || s.xb == 11 || s.xb == 12 then ⟨10, [1, Int.ofNat s.g]⟩
  else if secTag then ⟨10, [Int.ofNat s.sjt, Int.ofNat s.pt, Int.ofNat s.g]⟩
  else ⟨10, [0, Int.ofNat s.g]⟩

def oBetween302 (secTag xyOn : Bool) (s1 s2 : Sig302) (sj lOff Lj gX gY : Nat) : V302 :=
  if xyOn && sj == 0 && lOff == 0 then if gX == 0 then ⟨4, []⟩ else ⟨6, []⟩
  else if xyOn && sj == 1 && lOff == Lj then if gX == 0 then ⟨4, []⟩ else ⟨5, []⟩
  else if xyOn && sj == 0 && lOff == Lj then if gY == 0 then ⟨7, []⟩ else ⟨8, []⟩
  else if xyOn && sj == 1 && lOff == 0 then if gY == 0 then ⟨7, []⟩ else ⟨9, []⟩
  else
    let sjt : Int := if secTag then Int.ofNat sj else 0
    if s1.g == 0 || s2.g == 0 then
      if !xyOn && (lOff == 0 || lOff == Lj) then ⟨3, [0]⟩ else ⟨3, [sjt]⟩
    else if secTag then
      let atEnd := (lOff == 0 && ((sj == 0 && gX > 0) || (sj == 1 && gY > 0))) ||
                   (lOff == Lj && ((sj == 0 && gY > 0) || (sj == 1 && gX > 0)))
      if !xyOn && atEnd then
        ⟨2, [Int.ofNat (min s1.g 2), Int.ofNat (min s2.g 2), Int.ofNat s1.tp, Int.ofNat s2.tp]⟩
      else
        ⟨2, [sjt, Int.ofNat (min s1.g 2), Int.ofNat (min s2.g 2), Int.ofNat s1.tp, Int.ofNat s2.tp]⟩
    else
      ⟨2, [Int.ofNat (min s1.g 2), Int.ofNat (min s2.g 2), Int.ofNat s1.tp, Int.ofNat s2.tp]⟩

def o3Label302 (secTag keepO3Gb : Bool) (g pos tp gbp gbn sjt pt : Nat) : V302 :=
  let (gb0, gb1) := if keepO3Gb then (Int.ofNat gbp, Int.ofNat gbn) else (0, 0)
  if secTag then ⟨1, [Int.ofNat sjt, Int.ofNat pt, Int.ofNat tp, Int.ofNat g, Int.ofNat pos, gb0, gb1]⟩
  else ⟨1, [Int.ofNat tp, Int.ofNat g, Int.ofNat pos, gb0, gb1]⟩

@[inline] def soKey302 (sub : Nat) (sv o : V302) (gVal : Nat) : E302 :=
  if gVal == 0 then ⟨4, 0, sv, o⟩ else ⟨3, sub, sv, o⟩

@[inline] def sdKey302 (sub : Nat) (tau : V302) : E302 :=
  ⟨2, sub, tau, ⟨0, []⟩⟩

def buildSooCost302Step (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (sv : V302) (g : Nat) (oSeq : List V302) (mFrac m2 : Rat) (gLC : List (Nat × Rat))
    (endRole : Option Nat) (firstRadGf1i : List (Nat × Rat))
    (acc : List Nat × List Nat × List D2CutOption × D2BuilderState) (ai : Nat) :
    List Nat × List Nat × List D2CutOption × D2BuilderState :=
  let (fAcc, bAcc, cAcc, s) := acc
  let oa := oSeq.getD ai default
  let ob := oSeq.getD (ai + 1) default
  let ekOO : E302 := ⟨0, 0, oa, ob⟩
  let eka := soKey302 (if ai == 0 then 0 else 2) sv oa g
  let ekb := soKey302 (if ai == g - 1 then 1 else 2) sv ob g
  let glL : List (Nat × Nat × Rat) :=
    match endRole with
    | none => []
    | some role =>
      bktGams.foldl (fun acc gi =>
        let gm := gamMeta.getD gi default
        let uHere := if role == 0 then gm.uX else gm.uY
        let cw := ratDiv (mkRat 4 1) (if role == 0 then gm.wa else gm.wd)
        if uHere < g && ai == uHere then (2, gi, cw) :: acc
        else if uHere == g && ai == g - 1 then (1, gi, cw) :: acc
        else acc) []
  let (fi, s1) := s.regFace 2 ⟨sv, some ekOO, 1, none, 0⟩ ⟨oa, some ekb, -1, none, 0⟩ ⟨ob, some eka, 1, none, 0⟩ glL
  let (gLB, gf1iB, gf1jB) :=
    match endRole with
    | none => (gLC, if ai == 0 then firstRadGf1i else [], [])
    | some role =>
      bktGams.foldl (fun (glA, giA, gjA) gi =>
        let gm := gamMeta.getD gi default
        let uHere := if role == 0 then gm.uX else gm.uY
        let inArc :=
          if role == 0 then (if gm.side == 0 then ai ≥ uHere else ai < uHere)
          else (if gm.side == 0 then ai < uHere else ai ≥ uHere)
        let glA' := if inArc && gm.Ak.num != 0 then (gi, (mkRat (-4) 1) * m2 * gm.Ak) :: glA else glA
        if gm.ck.num == 0 then (glA', giA, gjA)
        else
          let giA1 := if uHere < g && ai == uHere then (gi, (mkRat (-4) 1) * mFrac * gm.ck) :: giA else giA
          let gjA1 := if uHere == g && ai == g - 1 then (gi, (mkRat 4 1) * mFrac * gm.ck) :: gjA else gjA
          let giA2 := if bkt.gX == 0 && bkt.L0 == 0 && role == 1 && ai == 0 then
            (gi, (mkRat (-4) 1) * mFrac * gm.ck) :: giA1 else giA1
          let giA3 := if bkt.gY == 0 && bkt.L1 == 0 && role == 0 && ai == 0 then
            (gi, (mkRat (-4) 1) * mFrac * gm.ck) :: giA2 else giA2
          (glA', giA3, gjA1)) ([], [], [])
  let (biO, s2) := s1.regBnd oa ob ekOO gLB gf1iB gf1jB false
  if !s2.e1Flag then (fAcc ++ [fi], bAcc ++ [biO], cAcc, s2)
  else
    let ekCut : E302 := ⟨1, 0, oa, ob⟩
    let (fiC, s3) := s2.regFace 2 ⟨sv, some ekCut, 1, none, 0⟩ ⟨oa, some ekb, -1, none, 0⟩ ⟨ob, some eka, 1, none, 0⟩ glL
    let (biC, s4) := s3.regBnd oa ob ekCut gLB gf1iB gf1jB true
    (fAcc ++ [fi], bAcc ++ [biO], cAcc ++ [⟨fi, biO, fiC, biC⟩], s4)

def buildSooCost302 (st0 : D2BuilderState) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bkt : D2Bucket) (sig : Sig302) (oL oR : V302) (gbp gbn : Nat) (xyOn : Bool)
    (gLC : List (Nat × Rat)) (endRole : Option Nat) (firstRadGf1i : List (Nat × Rat)) :
    V302 × List Nat × List Nat × List D2CutOption × D2BuilderState :=
  let sv := svOf302 st0.secTag xyOn sig
  if sig.g == 0 then (sv, [], [], [], st0)
  else
    let g := sig.g
    let oSeq := (oL :: (List.range (g - 1)).map (fun p => o3Label302 st0.secTag st0.keepO3Gb g p sig.tp gbp gbn sig.sjt sig.pt)) ++ [oR]
    let m2 := st0.mFrac * st0.mFrac
    let (fs, bs, cs, stF) := (List.range g).foldl
      (buildSooCost302Step gamMeta bktGams bkt sv g oSeq st0.mFrac m2 gLC endRole firstRadGf1i)
      ([], [], [], st0)
    (sv, fs, bs, cs, stF)

def getC2_302 (st0 : D2BuilderState) (s1 s2 : Sig302) (oR tau : V302) (sj : Nat) (xyOn : Bool)
    (glSo1 glSo2 : List (Nat × Rat)) : List Nat × List Nat × D2BuilderState :=
  let sv1 := svOf302 st0.secTag xyOn s1
  let sv2 := svOf302 st0.secTag xyOn s2
  let ekSd1 := sdKey302 (if s1.xb == 0 then 0 else 2) tau
  let ekSd2 := sdKey302 (if s2.xb == 0 then 0 else 1) tau
  let ieKey : IE302 :=
    if st0.secTag || xyOn then ⟨0, true, if st0.secTag then Int.ofNat sj else 0, [sv1, sv2], [], 0, 0⟩
    else ⟨0, false, 0, [], [sv1.a.getD 1 0, sv2.a.getD 1 0], 0, 0⟩
  let (eid, st1) := st0.getIE ieKey
  let (f1, st2) := st1.regFace 0 ⟨sv1, some ekSd2, 1, none, 0⟩ ⟨sv2, some ekSd1, -1, none, 0⟩ ⟨tau, none, 0, some eid, 1⟩
  let glF2 := glSo1.map (fun (gi, cf) => (2, gi, cf)) ++ glSo2.map (fun (gi, cf) => (0, gi, cf))
  let (f2, st3) := st2.regFace 3 ⟨sv1, some (soKey302 0 sv2 oR s2.g), -1, none, 0⟩
    ⟨oR, none, 0, some eid, -1⟩ ⟨sv2, some (soKey302 1 sv1 oR s1.g), 1, none, 0⟩ glF2
  ([f1, f2], [eid], st3)

def getC4_302 (st0 : D2BuilderState) (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (s1 s2 : Sig302) (gT : Nat) (oL oR tau : V302) (sj : Nat) (xyOn : Bool)
    (gLC glSo1 glSo2 firstRad : List (Nat × Rat)) :
    List Nat × List Nat × List D2CutOption × List Nat × List V302 × D2BuilderState :=
  let sjt := if st0.secTag then sj else 0
  let sT : Sig302 := ⟨0, gT, 1, sjt, 0⟩
  let sv1 := svOf302 st0.secTag xyOn s1
  let sv2 := svOf302 st0.secTag xyOn s2
  let svT := svOf302 st0.secTag xyOn sT
  let ekSd1 := sdKey302 (if s1.xb == 0 then 0 else 2) tau
  let ekSd2 := sdKey302 (if s2.xb == 0 then 0 else 1) tau
  let mkIE (tg : Nat) : IE302 :=
    if st0.secTag || xyOn then ⟨tg, true, Int.ofNat sjt, [sv1, sv2, svT], [], 0, 0⟩
    else ⟨tg, false, 0, [], [sv1.a.getD 1 0, sv2.a.getD 1 0, svT.a.getD 1 0], 0, 0⟩
  let (eR, st1) := st0.getIE (mkIE 3)
  let (eL, st2) := st1.getIE (mkIE 2)
  let (e2, st3) := st2.getIE (mkIE 1)
  let (fDss, st4) := st3.regFace 0 ⟨sv1, some ekSd2, 1, none, 0⟩ ⟨sv2, some ekSd1, -1, none, 0⟩ ⟨tau, none, 0, some eR, 1⟩
  let (fSss, st5) := st4.regFace 4 ⟨sv1, none, 0, some e2, 1⟩ ⟨svT, none, 0, some eR, -1⟩ ⟨sv2, none, 0, some eL, 1⟩
  let (fOL, st6) := st5.regFace 3 ⟨sv1, some (soKey302 0 svT oL gT), -1, none, 0⟩
    ⟨oL, none, 0, some eL, -1⟩ ⟨svT, some (soKey302 1 sv1 oL s1.g), 1, none, 0⟩
    (glSo1.map fun (gi, cf) => (2, gi, cf))
  let (fOR, st7) := st6.regFace 3 ⟨svT, some (soKey302 0 sv2 oR s2.g), -1, none, 0⟩
    ⟨oR, none, 0, some e2, -1⟩ ⟨sv2, some (soKey302 1 svT oR gT), 1, none, 0⟩
    (glSo2.map fun (gi, cf) => (0, gi, cf))
  let (_, fSoo, bSoo, cSoo, st8) := buildSooCost302 st7 gamMeta bktGams bkt sT oL oR
    (max 1 (min s1.g 2)) (max 1 (min s2.g 2)) xyOn gLC none firstRad
  ([fDss, fSss, fOL, fOR] ++ fSoo, bSoo, cSoo, [eR, eL, e2], [svT], st8)

def getC6_302_ies (st0 : D2BuilderState) (sjt diag : Nat) (xyOn : Bool)
    (sv1 sv2 svA svB : V302) : Nat × Nat × Nat × Nat × Nat × D2BuilderState :=
  if st0.tieC6Ie then
    let useSec := st0.secTag || xyOn
    let mk (tg : Nat) (u v : V302) : IE302 :=
      ⟨tg, true, if useSec then Int.ofNat sjt else 0, [u, v], [], 0, 0⟩
    let (a, s1_) := st0.getIE (mk 5 sv1 sv2)
    let (b, s2_) := s1_.getIE (mk 6 sv1 svA)
    let (c, s3_) := s2_.getIE (mk 7 svA svB)
    let (d, s4_) := s3_.getIE (mk 8 svB sv2)
    let (e, s5_) := s4_.getIE (if diag == 0 then mk 9 sv1 svB else mk 10 svA sv2)
    (a, b, c, d, e, s5_)
  else
    let useSec := st0.secTag || xyOn
    let mk (suf : Nat) : IE302 :=
      if useSec then ⟨4, true, Int.ofNat sjt, [sv1, sv2, svA, svB], [], Int.ofNat diag, suf⟩
      else ⟨4, false, 0, [], [sv1.a.getD 1 0, sv2.a.getD 1 0, svA.a.getD 1 0, svB.a.getD 1 0], Int.ofNat diag, suf⟩
    let (a, s1_) := st0.getIE (mk 0)
    let (b, s2_) := s1_.getIE (mk 1)
    let (c, s3_) := s2_.getIE (mk 2)
    let (d, s4_) := s3_.getIE (mk 3)
    let (e, s5_) := s4_.getIE (mk 4)
    (a, b, c, d, e, s5_)

def getC6_302_diag (st6 : D2BuilderState) (diag : Nat)
    (sv1 sv2 svA svB : V302) (e12 e1A eAB eB2 eDg : Nat) : Nat × Nat × D2BuilderState :=
  if diag == 0 then
    let (fa, s7) := st6.regFace 4 ⟨sv1, none, 0, some eB2, 1⟩ ⟨svB, none, 0, some e12, -1⟩ ⟨sv2, none, 0, some eDg, 1⟩
    let (fb, s8) := s7.regFace 4 ⟨sv1, none, 0, some eAB, 1⟩ ⟨svA, none, 0, some eDg, -1⟩ ⟨svB, none, 0, some e1A, 1⟩
    (fa, fb, s8)
  else
    let (fa, s7) := st6.regFace 4 ⟨sv1, none, 0, some eDg, 1⟩ ⟨svA, none, 0, some e12, -1⟩ ⟨sv2, none, 0, some e1A, 1⟩
    let (fb, s8) := s7.regFace 4 ⟨svA, none, 0, some eB2, 1⟩ ⟨svB, none, 0, some eDg, -1⟩ ⟨sv2, none, 0, some eAB, 1⟩
    (fa, fb, s8)

def getC6_302 (st0 : D2BuilderState) (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (s1 s2 : Sig302) (gA gB diag : Nat) (oL oM oR tau : V302) (sj : Nat) (xyOn : Bool)
    (gLC glSo1 glSo2 firstRad : List (Nat × Rat)) :
    List Nat × List Nat × List D2CutOption × List Nat × List V302 × D2BuilderState :=
  let sjt := if st0.secTag then sj else 0
  let sA : Sig302 := ⟨0, gA, 1, sjt, if st0.secTag then 1 else 0⟩
  let sB : Sig302 := ⟨0, gB, 1, sjt, if st0.secTag then 2 else 0⟩
  let sv1 := svOf302 st0.secTag xyOn s1
  let sv2 := svOf302 st0.secTag xyOn s2
  let svA := svOf302 st0.secTag xyOn sA
  let svB := svOf302 st0.secTag xyOn sB
  let ekSd1 := sdKey302 (if s1.xb == 0 then 0 else 2) tau
  let ekSd2 := sdKey302 (if s2.xb == 0 then 0 else 1) tau
  let (e12, e1A, eAB, eB2, eDg, st5) := getC6_302_ies st0 sjt diag xyOn sv1 sv2 svA svB
  let (fDss, st6) := st5.regFace 0 ⟨sv1, some ekSd2, 1, none, 0⟩ ⟨sv2, some ekSd1, -1, none, 0⟩ ⟨tau, none, 0, some e12, 1⟩
  let (fS1, fS2, st8) := getC6_302_diag st6 diag sv1 sv2 svA svB e12 e1A eAB eB2 eDg
  let (fOL, st9) := st8.regFace 3 ⟨sv1, some (soKey302 0 svA oL gA), -1, none, 0⟩
    ⟨oL, none, 0, some e1A, -1⟩ ⟨svA, some (soKey302 1 sv1 oL s1.g), 1, none, 0⟩
    (glSo1.map fun (gi, cf) => (2, gi, cf))
  let (fOM, st10) := st9.regFace 3 ⟨svA, some (soKey302 0 svB oM gB), -1, none, 0⟩
    ⟨oM, none, 0, some eAB, -1⟩ ⟨svB, some (soKey302 1 svA oM gA), 1, none, 0⟩
  let (fOR, st11) := st10.regFace 3 ⟨svB, some (soKey302 0 sv2 oR s2.g), -1, none, 0⟩
    ⟨oR, none, 0, some eB2, -1⟩ ⟨sv2, some (soKey302 1 svB oR gB), 1, none, 0⟩
    (glSo2.map fun (gi, cf) => (0, gi, cf))
  let radA := if gA ≥ 1 then firstRad else []
  let radB := if gA == 0 && gB ≥ 1 then firstRad else []
  let (_, fA, bA, cA, st12) := buildSooCost302 st11 gamMeta bktGams bkt sA oL oM (max 1 (min s1.g 2)) (max 1 (min gB 2)) xyOn gLC none radA
  let (_, fB, bB, cB, st13) := buildSooCost302 st12 gamMeta bktGams bkt sB oM oR (max 1 (min gA 2)) (max 1 (min s2.g 2)) xyOn gLC none radB
  ([fDss, fS1, fS2, fOL, fOM, fOR] ++ fA ++ fB, bA ++ bB, cA ++ cB, [e12, e1A, eAB, eB2, eDg], [svA, svB], st13)

def cmpD2Nd2 (nds : Array D2NdKey2) (vlist : Array V302) (a b : Nat) : Bool :=
  let na := nds.getD a default
  let nb := nds.getD b default
  let cmpNat (x y : Nat) : Ordering := compare x y
  let ord :=
    match cmpNat na.lCur nb.lCur with
    | .eq =>
      match cmpNat na.eCur nb.eCur with
      | .eq =>
        match cmpNat na.sig.xb nb.sig.xb, cmpNat na.sig.g nb.sig.g, cmpNat na.sig.tp nb.sig.tp,
              cmpNat na.sig.sjt nb.sig.sjt, cmpNat na.sig.pt nb.sig.pt with
        | .eq, .eq, .eq, .eq, .eq =>
          match V302.cmp (vlist.getD na.prevOId default) (vlist.getD nb.prevOId default) with
          | .eq =>
            match cmpNat na.prevG nb.prevG, cmpNat na.foG nb.foG, cmpNat na.foT nb.foT with
            | .eq, .eq, .eq => compare (if na.h3 then 1 else 0) (if nb.h3 then 1 else 0)
            | .eq, .eq, o => o
            | .eq, o, _ => o
            | o, _, _ => o
          | o => o
        | .eq, .eq, .eq, .eq, o => o
        | .eq, .eq, .eq, o, _ => o
        | .eq, .eq, o, _, _ => o
        | .eq, o, _, _, _ => o
        | o, _, _, _, _ => o
      | o => o
    | o => o
  ord == .lt

/-- Backward reachability pruning of a sector DAG (exact functional form of
the `canEnd` reverse sweep + node compaction). -/
def pruneSector302 (ndsRaw : Array D2NdKey2) (trsRaw : Array D2RawTrans)
    (endIdsRaw : Array Nat) : Array D2NdKey2 × Array D2RawTrans × Array Nat :=
  let canEnd0 := endIdsRaw.foldl (fun ce eid => ce.set! eid true) (Array.replicate ndsRaw.size false)
  let canEnd := trsRaw.toList.reverse.foldl (fun ce tr =>
    if ce.getD tr.dst false then ce.set! tr.src true else ce) canEnd0
  let (oldToNew, keepNds) := (List.range ndsRaw.size).foldl (fun (o2n, knds) i =>
    if canEnd.getD i false then
      (o2n.set! i knds.size, knds.push (ndsRaw.getD i default))
    else (o2n, knds)) (Array.replicate ndsRaw.size 0, #[])
  let keepTrs := trsRaw.foldl (fun acc tr =>
    if canEnd.getD tr.src false && canEnd.getD tr.dst false then
      acc.push { tr with src := oldToNew.getD tr.src 0, dst := oldToNew.getD tr.dst 0 }
    else acc) #[]
  let keepEnds := endIdsRaw.foldl (fun acc eid =>
    if canEnd.getD eid false then acc.push (oldToNew.getD eid 0) else acc) #[]
  (keepNds, keepTrs, keepEnds)

/-- Intern helpers used inside `buildOneSector302Exact`. -/
@[inline] def internV302 (vm : K2Map V302 Nat) (vl : Array V302) (v : V302) :
    Nat × K2Map V302 Nat × Array V302 :=
  match vm.find? v with
  | some id => (id, vm, vl)
  | none => let id := vl.size; (id, vm.insert v id, vl.push v)

@[inline] def internN302 (mp : K2Map D2NdKey2 Nat) (nds : Array D2NdKey2) (k : D2NdKey2) :
    Nat × Bool × K2Map D2NdKey2 Nat × Array D2NdKey2 :=
  match mp.find? k with
  | some id => (id, false, mp, nds)
  | none => let id := nds.size; (id, true, mp.insert k id, nds.push k)

/-- Combined mutable-free accumulator for one layer sweep of `buildOneSector302Exact`. -/
abbrev SectorBuildAcc :=
  Array D2NdKey2 × Array D2RawTrans × K2Map D2NdKey2 Nat × K2Map V302 Nat ×
    Array V302 × Array Nat × D2BuilderState

/-- Emit one candidate sector transition inside `buildOneSector302Exact`. -/
def emitCand302 (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (aj t srcId lCur eCur : Nat) (nd : D2NdKey2) (sCur sNxt : Sig302) (prevOV : V302)
    (xyOn : Bool) (gLC radScur : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool)
    (acc : SectorBuildAcc)
    (bk : D2BlockKind) (de dl : Nat) (oBlkL oBlkR : V302)
    (oRG oRT oLG oLT : Nat) (fb bb : List Nat) (cb : List D2CutOption)
    (ieb : List Nat) (svb : List V302) (h3B : Bool) : SectorBuildAcc :=
  let (nX, tX, mX, vmX, vlX, nxX, stX) := acc
  let lN := lCur + gAddV + dl
  let eN := eCur + de
  let h3N := nd.h3 || h3V || h3B
  let (svsP, fsAll, bsAll, csAll, stY) :=
    if t > 0 then
      let (_, fsC, bsC, csC, stC) := buildSooCost302 stX gamMeta bktGams bkt sCur prevOV oBlkL
        (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur
      (svb ++ [svOf302 stX.secTag xyOn sCur], fb ++ fsC, bb ++ bsC, cb ++ csC, stC)
    else (svb, fb, bb, cb, stX)
  let foG := if t == 0 then oRG else nd.foG
  let foT := if t == 0 then oRT else nd.foT
  if t == aj - 1 then
    let endK : D2NdKey2 := ⟨aj, 2, 0, eN, ⟨0, 0, 0, 0, 0⟩, 0, 0, foG, foT, oLG, oLT, stX.hasH3 && h3N⟩
    let (dstId, isNew, mY, nY) := internN302 mX nX endK
    let tr : D2RawTrans := ⟨srcId, dstId, bk, fsAll.toArray, bsAll.toArray, csAll.toArray, ieb.toArray, svsP.toArray, de⟩
    (nY, tX.push tr, mY, vmX, vlX, if isNew then nxX.push dstId else nxX, stY)
  else
    let (oid, vmY, vlY) := internV302 vmX vlX oBlkR
    let midK : D2NdKey2 := ⟨t + 1, 1, lN, eN, sNxt, oid, oLG, foG, foT, 0, 0, h3N⟩
    let (dstId, isNew, mY, nY) := internN302 mX nX midK
    let tr : D2RawTrans := ⟨srcId, dstId, bk, fsAll.toArray, bsAll.toArray, csAll.toArray, ieb.toArray, svsP.toArray, de⟩
    (nY, tX.push tr, mY, vmY, vlY, if isNew then nxX.push dstId else nxX, stY)

/-- C2 candidate step inside `buildOneSector302Exact`. -/
def sectorStepC2_302 (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bkt : D2Bucket) (eTot sj aj Lj sMaxEff t remVerts remEdges srcId lCur eCur : Nat)
    (tau : V302) (nd : D2NdKey2) (sCur sNxt : Sig302) (prevOV : V302) (xyOn : Bool)
    (gLC glSo1 glSo2 radScur : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool)
    (accB : SectorBuildAcc) : SectorBuildAcc :=
  if accB.2.2.2.2.2.2.forbidC200 && sCur.xb == 0 && sNxt.xb == 0 && sCur.g == 0 && sNxt.g == 0 then
    accB
  else
    let lN := lCur + gAddV
    let maxERem := min (eTot - eCur) (remEdges * sMaxEff)
    let okL := if t < aj - 1 then lN ≤ Lj && Lj - lN ≤ remVerts * cert.hd.gmc + maxERem * cert.hd.gmt else lN == Lj
    if !okL then accB
    else
      let oR := oBetween302 accB.2.2.2.2.2.2.secTag xyOn sCur sNxt sj lCur Lj bkt.gX bkt.gY
      let (f2, ie2, s2) := getC2_302 accB.2.2.2.2.2.2 sCur sNxt oR tau sj xyOn glSo1 glSo2
      emitCand302 gamMeta bktGams bkt aj t srcId lCur eCur nd sCur sNxt prevOV xyOn gLC radScur gAddV h3V
        (accB.1, accB.2.1, accB.2.2.1, accB.2.2.2.1, accB.2.2.2.2.1, accB.2.2.2.2.2.1, s2)
        .c2 0 0 oR oR (min sNxt.g 2) sNxt.tp (min sCur.g 2) sCur.tp f2 [] [] ie2 [] false

/-- Single-`gT0` body of the C4 candidate loop inside `buildOneSector302Exact`. -/
def sectorStepC4Body_302 (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bkt : D2Bucket) (eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur : Nat)
    (tau : V302) (nd : D2NdKey2) (sCur sNxt : Sig302) (prevOV : V302) (xyOn : Bool)
    (gLC glSo1 glSo2 radScur radBlk : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool)
    (accX : SectorBuildAcc) (gT0 : Nat) : SectorBuildAcc :=
  let gT := gT0 + 1
  let lN := lCur + gAddV + gT
  let maxERem := min (eTot - (eCur + 1)) (remEdges * sMaxEff)
  let okL := if t < aj - 1 then lN ≤ Lj && Lj - lN ≤ remVerts * cert.hd.gmc + maxERem * cert.hd.gmt else lN == Lj
  if !okL then accX
  else
    let sT : Sig302 := ⟨0, gT, 1, sjt, 0⟩
    let oL := oBetween302 accX.2.2.2.2.2.2.secTag xyOn sCur sT sj lCur Lj bkt.gX bkt.gY
    let oR := oBetween302 accX.2.2.2.2.2.2.secTag xyOn sT sNxt sj (lCur + gT) Lj bkt.gX bkt.gY
    let (f4, b4, c4, ie4, sv4, sx') :=
      getC4_302 accX.2.2.2.2.2.2 gamMeta bktGams bkt sCur sNxt gT oL oR tau sj xyOn gLC glSo1 glSo2 radBlk
    emitCand302 gamMeta bktGams bkt aj t srcId lCur eCur nd sCur sNxt prevOV xyOn gLC radScur gAddV h3V
      (accX.1, accX.2.1, accX.2.2.1, accX.2.2.2.1, accX.2.2.2.2.1, accX.2.2.2.2.2.1, sx')
      .c4 1 gT oL oR (min gT 2) 1 (min gT 2) 1 f4 b4 c4 ie4 sv4 (sx'.hasH3 && gT ≥ cert.hd.gmm)

/-- C4 candidate loop inside `buildOneSector302Exact`. -/
def sectorStepC4_302 (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bkt : D2Bucket) (eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur : Nat)
    (tau : V302) (nd : D2NdKey2) (sCur sNxt : Sig302) (prevOV : V302) (xyOn : Bool)
    (gLC glSo1 glSo2 radScur radBlk : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool)
    (accC : SectorBuildAcc) : SectorBuildAcc :=
  if !cert.hd.ac4 || eCur + 1 > eTot then accC
  else
    (List.range cert.hd.gmt).foldl
      (sectorStepC4Body_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t remVerts remEdges
        srcId lCur eCur tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur radBlk gAddV h3V)
      accC

/-- Single-diagonal body of the C6 candidate loop inside `buildOneSector302Exact`. -/
def sectorStepC6Dg_302 (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bkt : D2Bucket) (sj aj t srcId lCur eCur : Nat)
    (tau : V302) (nd : D2NdKey2) (sCur sNxt : Sig302) (prevOV : V302) (xyOn : Bool)
    (gLC glSo1 glSo2 radScur radBlk : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool)
    (gA gB : Nat) (oL oM oR : V302) (h3C6 : Bool)
    (accY : SectorBuildAcc) (dg : Nat) : SectorBuildAcc :=
  let (f6, b6, c6, ie6, sv6, sy') :=
    getC6_302 accY.2.2.2.2.2.2 gamMeta bktGams bkt sCur sNxt gA gB dg oL oM oR tau sj xyOn gLC glSo1 glSo2 radBlk
  emitCand302 gamMeta bktGams bkt aj t srcId lCur eCur nd sCur sNxt prevOV xyOn gLC radScur gAddV h3V
    (accY.1, accY.2.1, accY.2.2.1, accY.2.2.2.1, accY.2.2.2.2.1, accY.2.2.2.2.2.1, sy')
    (.c6 (dg != 0)) 2 (gA + gB) oL oR
    (min gA 2) (if gA == 0 then 0 else 1) (min gB 2) (if gB == 0 then 0 else 1) f6 b6 c6 ie6 sv6 h3C6

/-- Single-`gB` body of the C6 candidate loop inside `buildOneSector302Exact`. -/
def sectorStepC6B_302 (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bkt : D2Bucket) (eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur : Nat)
    (tau : V302) (nd : D2NdKey2) (sCur sNxt : Sig302) (prevOV : V302) (xyOn : Bool)
    (gLC glSo1 glSo2 radScur radBlk : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool)
    (gA : Nat) (accX : SectorBuildAcc) (gB : Nat) : SectorBuildAcc :=
  let lN := lCur + gAddV + gA + gB
  let maxERem := min (eTot - (eCur + 2)) (remEdges * sMaxEff)
  let okL := if t < aj - 1 then lN ≤ Lj && Lj - lN ≤ remVerts * cert.hd.gmc + maxERem * cert.hd.gmt else lN == Lj
  if !okL then accX
  else
    let sA : Sig302 := ⟨0, gA, 1, sjt, if accX.2.2.2.2.2.2.secTag then 1 else 0⟩
    let sB : Sig302 := ⟨0, gB, 1, sjt, if accX.2.2.2.2.2.2.secTag then 2 else 0⟩
    let oL := oBetween302 accX.2.2.2.2.2.2.secTag xyOn sCur sA sj lCur Lj bkt.gX bkt.gY
    let oM := oBetween302 accX.2.2.2.2.2.2.secTag xyOn sA sB sj (lCur + gA) Lj bkt.gX bkt.gY
    let oR := oBetween302 accX.2.2.2.2.2.2.secTag xyOn sB sNxt sj (lCur + gA + gB) Lj bkt.gX bkt.gY
    let h3C6 := accX.2.2.2.2.2.2.hasH3 && (gA ≥ cert.hd.gmm || gB ≥ cert.hd.gmm)
    [0, 1].foldl
      (sectorStepC6Dg_302 gamMeta bktGams bkt sj aj t srcId lCur eCur tau nd sCur sNxt prevOV
        xyOn gLC glSo1 glSo2 radScur radBlk gAddV h3V gA gB oL oM oR h3C6)
      accX

/-- C6 candidate loop inside `buildOneSector302Exact`. -/
def sectorStepC6_302 (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bkt : D2Bucket) (eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur : Nat)
    (tau : V302) (nd : D2NdKey2) (sCur sNxt : Sig302) (prevOV : V302) (xyOn : Bool)
    (gLC glSo1 glSo2 radScur radBlk : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool)
    (accD : SectorBuildAcc) : SectorBuildAcc :=
  if !cert.hd.ac6 || eCur + 2 > eTot then accD
  else
    (List.range (cert.hd.gmt + 1)).foldl (fun accA gA =>
      (List.range (cert.hd.gmt + 1)).foldl
        (sectorStepC6B_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t remVerts remEdges
          srcId lCur eCur tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur radBlk gAddV h3V gA)
        accA) accD

/-- Single-`sNxt` candidate step inside `buildOneSector302Exact`. -/
def sectorStepSNxt_302 (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bkt : D2Bucket) (eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur : Nat)
    (tau : V302) (nd : D2NdKey2) (sCur : Sig302) (prevOV : V302) (xyOn : Bool)
    (gLC glSo1 glSo2 radScur radBlk : List (Nat × Rat))
    (accB : SectorBuildAcc) (sNxt : Sig302) : SectorBuildAcc :=
  let gAddV := if t < aj - 1 then sNxt.g else 0
  let h3V := accB.2.2.2.2.2.2.hasH3 && t < aj - 1 && sNxt.g ≥ cert.hd.gmm
  let accC := sectorStepC2_302 cert gamMeta bktGams bkt eTot sj aj Lj sMaxEff t remVerts remEdges
    srcId lCur eCur tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur gAddV h3V accB
  let accD := sectorStepC4_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t remVerts remEdges
    srcId lCur eCur tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur radBlk gAddV h3V accC
  sectorStepC6_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t remVerts remEdges
    srcId lCur eCur tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur radBlk gAddV h3V accD

/-- Single-`srcId` expansion step inside `buildOneSector302Exact`. -/
def sectorStepSrc_302 (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bkt : D2Bucket) (eTot sj aj Lj sjt sMaxEff t remVerts remEdges : Nat)
    (tau : V302) (sStart : Sig302) (xyOn : Bool)
    (gLC glSo1 glSo2 radX radY : List (Nat × Rat)) (nxtOpts : List Sig302)
    (accA : SectorBuildAcc) (srcId : Nat) : SectorBuildAcc :=
  let nd := accA.1.getD srcId default
  let sCur : Sig302 := if t == 0 then sStart else nd.sig
  let lCur := if t == 0 then 0 else nd.lCur
  let eCur := if t == 0 then 0 else nd.eCur
  let lBefore := if t > 0 then lCur - sCur.g else 0
  let needRad := if sj == 0 && lBefore == 0 then radX else if sj == 1 && lBefore == 0 then radY else []
  let radScur := if t > 0 && sCur.g > 0 then needRad else []
  let radBlk := if t > 0 && sCur.g > 0 then [] else needRad
  let prevOV : V302 := if t == 0 then default else accA.2.2.2.2.1.getD nd.prevOId default
  nxtOpts.foldl
    (sectorStepSNxt_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t remVerts remEdges
      srcId lCur eCur tau nd sCur prevOV xyOn gLC glSo1 glSo2 radScur radBlk)
    accA

/-- Single layer-`t` sweep of `buildOneSector302Exact`. -/
def sectorLayer302 (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bkt : D2Bucket) (eTot sj aj Lj sjt sMaxEff : Nat)
    (tau : V302) (sStart sEnd : Sig302) (xyOn : Bool)
    (gLC gx0Gl gy0Gl radX radY : List (Nat × Rat))
    (acc : SectorBuildAcc) (t : Nat) : SectorBuildAcc :=
  let (nds, trs, mp, vmp, vlist, curIds, s) := acc
  let remVerts := if aj ≥ t + 2 then aj - 2 - t else 0
  let remEdges := aj - 1 - t
  let glSo1 := if sj == 0 && t == 0 then gx0Gl else []
  let glSo2 := if sj == 0 && t == aj - 1 then gy0Gl else []
  let nxtOpts : List Sig302 :=
    if t == aj - 1 then [sEnd]
    else (List.range (cert.hd.gmc + 1)).map (fun g => ⟨0, g, 0, sjt, 0⟩)
  let sortedCurIds := if t == 0 || curIds.size ≤ 1 then curIds else curIds.mergeSort (cmpD2Nd2 nds vlist)
  sortedCurIds.foldl
    (sectorStepSrc_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t remVerts remEdges
      tau sStart xyOn gLC glSo1 glSo2 radX radY nxtOpts)
    (nds, trs, mp, vmp, vlist, #[], s)

/-- Exact two-sector DAG builder (uses `Array.mergeSort` for layer sorting, matching
`cmpD2Nd2` strict total order on distinct node keys with kernel-provable permutation). -/
def buildOneSector302Exact (st0 : D2BuilderState) (cert : K302FullCert) (gamMeta : Array GamMeta302)
    (bktGams : List Nat) (bkt : D2Bucket) (eTot sj aj Lj : Nat) (tau : V302)
    (sStart sEnd : Sig302) (xyOn : Bool) (gLC gx0Gl gy0Gl radX radY : List (Nat × Rat)) :
    Array D2NdKey2 × Array D2RawTrans × Array Nat × D2BuilderState :=
  let sMaxEff := if cert.hd.ac6 then 2 else if cert.hd.ac4 then 1 else 0
  let sjt := if st0.secTag then sj else 0
  let rootKey : D2NdKey2 := ⟨0, 0, 0, 0, ⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, false⟩
  let stepRes := (List.range aj).foldl
    (sectorLayer302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff tau sStart sEnd xyOn
      gLC gx0Gl gy0Gl radX radY)
    (#[rootKey], #[], (K2Map.empty 64).insert rootKey 0, K2Map.empty 32, #[], #[0], st0)
  let (ndsRaw, trsRaw, _, _, _, endIdsRaw, stF) := stepRes
  let (keepNds, keepTrs, keepEnds) := pruneSector302 ndsRaw trsRaw endIdsRaw
  (keepNds, keepTrs, keepEnds, stF)

abbrev JoinAcc302 :=
  K2Map (Array Int) Nat × K2Map (Array Int) Nat × Array D2RawFan × Array D2RawFan ×
    Array D2JoinSpec × D2BuilderState

def joinInnerStep302 (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (eTot : Nat) (portGe3 xyOn : Bool) (sX sY : Sig302)
    (s0N s1N : Array D2NdKey2) (e0Id : Nat) (acc : JoinAcc302) (e1Id : Nat) : JoinAcc302 :=
  let (fxM, fyM, fXs, fYs, jns, sC) := acc
  let e0 := s0N.getD e0Id default
  let e1 := s1N.getD e1Id default
  if !(e0.eCur + e1.eCur == eTot && (!sC.hasH3 || portGe3 || e0.h3 || e1.h3)) then
    (fxM, fyM, fXs, fYs, jns, sC)
  else
    let kx : Array Int := #[Int.ofNat e1.oLeftG, Int.ofNat e1.oLeftT, Int.ofNat e0.foG, Int.ofNat e0.foT]
    let ky : Array Int := #[Int.ofNat e0.oLeftG, Int.ofNat e0.oLeftT, Int.ofNat e1.foG, Int.ofNat e1.foT]
    let (fxId, fxM', fXs', sC1) :=
      match fxM.find? kx with
      | some id => (id, fxM, fXs, sC)
      | none =>
        let oXL : V302 :=
          if xyOn && bkt.gX ≥ 1 then ⟨5, []⟩
          else if e1.oLeftG == 0 || bkt.gX == 0 then ⟨3, [0]⟩
          else ⟨2, [Int.ofNat e1.oLeftG, Int.ofNat (min bkt.gX 2), Int.ofNat e1.oLeftT, 0]⟩
        let oXR : V302 :=
          if xyOn && bkt.gX ≥ 1 then ⟨6, []⟩
          else if e0.foG == 0 || bkt.gX == 0 then ⟨3, [0]⟩
          else ⟨2, [Int.ofNat (min bkt.gX 2), Int.ofNat e0.foG, 0, Int.ofNat e0.foT]⟩
        let (_, fs, bs, cs, st') := buildSooCost302 sC gamMeta bktGams bkt sX oXL oXR
          (max 1 e1.oLeftG) (max 1 e0.foG) xyOn [] (some 0) []
        let id := fXs.size
        (id, fxM.insert kx id, fXs.push ⟨fs.toArray, bs.toArray, cs.toArray⟩, st')
    let (fyId, fyM', fYs', sC2) :=
      match fyM.find? ky with
      | some id => (id, fyM, fYs, sC1)
      | none =>
        let oYL : V302 :=
          if xyOn && bkt.gY ≥ 1 then ⟨8, []⟩
          else if e0.oLeftG == 0 || bkt.gY == 0 then ⟨3, [0]⟩
          else ⟨2, [Int.ofNat e0.oLeftG, Int.ofNat (min bkt.gY 2), Int.ofNat e0.oLeftT, 0]⟩
        let oYR : V302 :=
          if xyOn && bkt.gY ≥ 1 then ⟨9, []⟩
          else if e1.foG == 0 || bkt.gY == 0 then ⟨3, [0]⟩
          else ⟨2, [Int.ofNat (min bkt.gY 2), Int.ofNat e1.foG, 0, Int.ofNat e1.foT]⟩
        let (_, fs, bs, cs, st') := buildSooCost302 sC1 gamMeta bktGams bkt sY oYL oYR
          (max 1 e0.oLeftG) (max 1 e1.foG) xyOn [] (some 1) []
        let id := fYs.size
        (id, fyM.insert ky id, fYs.push ⟨fs.toArray, bs.toArray, cs.toArray⟩, st')
    (fxM', fyM', fXs', fYs', jns.push ⟨e0Id, e1Id, fxId, fyId⟩, sC2)

def buildOneBucket302 (st0 : D2BuilderState) (cert : K302FullCert) (gamMeta : Array GamMeta302)
    (bktGams : List Nat) (bi : Nat) (bkt : D2Bucket) : D2BuiltBkt × D2BuilderState :=
  let xyOn := st0.xySplitReq && bkt.L0 ≥ 1 && bkt.L1 ≥ 1
  let d0 : V302 := ⟨0, [Int.ofNat (bkt.a0 + 2)]⟩
  let d1 : V302 := ⟨0, [Int.ofNat (bkt.a1 + 2)]⟩
  let eTot := cert.hd.nTarget - cert.hd.B - 2 - bkt.a0 - bkt.a1
  let sX : Sig302 := ⟨if xyOn then 11 else 1, bkt.gX, 0, 0, 0⟩
  let sY : Sig302 := ⟨if xyOn then 12 else 1, bkt.gY, 0, 0, 0⟩
  let svX := svOf302 st0.secTag xyOn sX
  let svY := svOf302 st0.secTag xyOn sY
  let (glX, glY) := bktGams.foldl (fun (gx, gy) gi =>
    let gm := gamMeta.getD gi default
    let m1wb := ratDiv (mkRat (-1) 1) gm.wb
    let p2wb := ratDiv (mkRat 2 1) gm.wb
    let m1wc := ratDiv (mkRat (-1) 1) gm.wc
    let p2wc := ratDiv (mkRat 2 1) gm.wc
    ((0, gi, m1wb) :: (1, gi, p2wb) :: (2, gi, p2wb) :: gx,
     (0, gi, m1wc) :: (1, gi, p2wc) :: (2, gi, p2wc) :: gy)) ([], [])
  let (fSddX, st1) := st0.regFace 1 ⟨svX, none, 0, none, 0⟩ ⟨d0, some (sdKey302 1 d1), -1, none, 0⟩ ⟨d1, some (sdKey302 2 d0), 1, none, 0⟩ glX
  let (fSddY, st2) := st1.regFace 1 ⟨svY, none, 0, none, 0⟩ ⟨d1, some (sdKey302 1 d0), -1, none, 0⟩ ⟨d0, some (sdKey302 2 d1), 1, none, 0⟩ glY
  let m2 := st2.mFrac * st2.mFrac
  let gL0 := bktGams.filterMap fun gi =>
    let gm := gamMeta.getD gi default
    if gm.side == 0 && gm.Ak.num != 0 then some (gi, (mkRat (-4) 1) * m2 * gm.Ak) else none
  let gL1 := bktGams.filterMap fun gi =>
    let gm := gamMeta.getD gi default
    if gm.side == 1 && gm.Ak.num != 0 then some (gi, (mkRat (-4) 1) * m2 * gm.Ak) else none
  let gx0Gl := if bkt.gX == 0 then bktGams.map fun gi => (gi, ratDiv (mkRat 4 1) (gamMeta.getD gi default).wa) else []
  let gy0Gl := if bkt.gY == 0 then bktGams.map fun gi => (gi, ratDiv (mkRat 4 1) (gamMeta.getD gi default).wd) else []
  let radX := if bkt.gX == 0 && bkt.L0 ≥ 1 then
    bktGams.filterMap fun gi => let gm := gamMeta.getD gi default; if gm.ck.num != 0 then some (gi, (mkRat (-4) 1) * st2.mFrac * gm.ck) else none
  else []
  let radY := if bkt.gY == 0 && bkt.L1 ≥ 1 then
    bktGams.filterMap fun gi => let gm := gamMeta.getD gi default; if gm.ck.num != 0 then some (gi, (mkRat (-4) 1) * st2.mFrac * gm.ck) else none
  else []
  let portGe3 := bkt.gX ≥ cert.hd.gmm || bkt.gY ≥ cert.hd.gmm
  let (s0N, s0T, s0E, st3) := buildOneSector302Exact st2 cert gamMeta bktGams bkt eTot 0 bkt.a0 bkt.L0 d0 sX sY xyOn gL0 gx0Gl gy0Gl radX radY
  let (s1N, s1T, s1E, st4) := buildOneSector302Exact st3 cert gamMeta bktGams bkt eTot 1 bkt.a1 bkt.L1 d1 sY sX xyOn gL1 [] [] radX radY
  let initJoin : JoinAcc302 :=
    (K2Map.empty 32, K2Map.empty 32, #[], #[], #[], st4)
  let (_, _, fansX, fansY, joins, stC) := s0E.foldl (fun acc0 e0Id =>
    s1E.foldl (joinInnerStep302 gamMeta bktGams bkt eTot portGe3 xyOn sX sY s0N s1N e0Id) acc0) initJoin
  let res : D2BuiltBkt := {
    bi, bkt, eTot, portGe3, d0, d1, svX, svY, fSddX, fSddY,
    sec0Nodes := s0N, sec0Trans := s0T, sec1Nodes := s1N, sec1Trans := s1T,
    sec0Ends := s0E, sec1Ends := s1E, fansX, fansY, joins
  }
  (res, stC)

def auditBucketCons302 (st : D2BuilderState) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bb : D2BuiltBkt) : Bool :=
  match bb.joins[0]? with
  | none => true
  | some jn =>
    let tracePath (nds : Array D2NdKey2) (trs : Array D2RawTrans) (target : Nat) : List D2RawTrans :=
      let byDst := trs.foldl (fun (acc : Array (Option D2RawTrans)) tr =>
        match acc.getD tr.dst none with
        | none => acc.set! tr.dst (some tr)
        | some _ => acc) (Array.replicate nds.size none)
      let rec go : Nat → Nat → List D2RawTrans → List D2RawTrans
        | 0, _, acc => acc
        | f + 1, cur, acc =>
          if cur == 0 then acc
          else match byDst.getD cur none with
            | none => acc
            | some tr => go f tr.src (tr :: acc)
      go nds.size target []
    let p0 := tracePath bb.sec0Nodes bb.sec0Trans jn.end0
    let p1 := tracePath bb.sec1Nodes bb.sec1Trans jn.end1
    let fX := bb.fansX.getD jn.fanXIdx ⟨#[], #[], #[]⟩
    let fY := bb.fansY.getD jn.fanYIdx ⟨#[], #[], #[]⟩
    let allFs : List Nat := [bb.fSddX, bb.fSddY] ++
      (p0.flatMap fun tr => tr.fs.toList) ++ (p1.flatMap fun tr => tr.fs.toList) ++
      fX.fs.toList ++ fY.fs.toList
    let allBs : List Nat :=
      (p0.flatMap fun tr => tr.bs.toList) ++ (p1.flatMap fun tr => tr.bs.toList) ++
      fX.bs.toList ++ fY.bs.toList
    let allIes : List Nat :=
      (p0.flatMap fun tr => tr.ies.toList) ++ (p1.flatMap fun tr => tr.ies.toList)
    let ekBal : K2Map E302 Int := K2Map.empty 64
    let phiBal : K2Map V302 Int := K2Map.empty 64
    let ieSgn : K2Map (Array Int) Int := K2Map.empty 32
    let ieDeg : K2Map (Array Int) Int := K2Map.empty 32
    let addM {α : Type} [K2Key α] (m : K2Map α Int) (k : α) (dv : Int) : K2Map α Int :=
      m.insert k ((m.find? k).getD 0 + dv)
    let (ek1, is1, id1) := allFs.foldl (fun (em, sm, dm) fi =>
      let fsp := st.fList.getD fi default
      [fsp.c0, fsp.c1, fsp.c2].foldl (fun (eA, sA, dA) cn =>
        let eA' := match cn.ek with | some ek => if cn.sgn != 0 then addM eA ek cn.sgn else eA | none => eA
        let (sA', dA') := match cn.ie with
          | some ei => (addM sA #[Int.ofNat ei] cn.ies, addM dA #[Int.ofNat ei] 1)
          | none => (sA, dA)
        (eA', sA', dA')) (em, sm, dm)) (ekBal, ieSgn, ieDeg)
    let (ek2, pb2) := allBs.foldl (fun (em, pm) bId =>
      let bsp := st.bList.getD bId default
      (addM em bsp.ekOO (-1), addM (addM pm bsp.ou 1) bsp.ov (-1))) (ek1, phiBal)
    let iePi := allIes.foldl (fun pm ei => addM pm #[Int.ofNat ei] 1) (K2Map.empty 32)
    let allZero {α : Type} [K2Key α] (m : K2Map α Int) : Bool :=
      m.buckets.all fun ent => match ent with | none => true | some (_, v) => v == 0
    let okDel :=
      id1.buckets.all (fun ent => match ent with | none => true | some (k, v) => v == 2 * (iePi.find? k).getD 0) &&
      iePi.buckets.all (fun ent => match ent with | none => true | some (k, v) => (id1.find? k).getD 0 == 2 * v)
    if !(allZero ek2 && allZero pb2 && allZero is1 && okDel) then false
    else
      let m2 := st.mFrac * st.mFrac
      bktGams.all fun gi =>
        let gm := gamMeta.getD gi default
        let soSum (fl : Array Nat) : Rat :=
          fl.foldl (fun acc fi =>
            let fsp := st.fList.getD fi default
            fsp.gl.foldl (fun a2 (sl, gi_, cf) =>
              if gi_ != gi then a2
              else
                let cn := if sl == 0 then fsp.c0 else if sl == 1 then fsp.c1 else fsp.c2
                match cn.ek with
                | some ek => if ek.tag == 3 || ek.tag == 4 then a2 + cf else a2
                | none => a2) acc) (mkRat 0 1)
        let soX0 := soSum fX.fs
        let soY0 := soSum fY.fs
        let (soX, soY, okInt) := p0.zipIdx.foldl (fun (sx, sy, ok) (tr, idx) =>
          let sv := soSum tr.fs
          if idx == 0 then (sx + sv, sy, ok)
          else if idx == bb.bkt.a0 - 1 then (sx, sy + sv, ok)
          else (sx, sy, ok && sv.num == 0)) (soX0, soY0, true)
        let okS1 := p1.all fun tr => (soSum tr.fs).num == 0
        let (glS, rdS) := allBs.foldl (fun (ga, ra) bId =>
          let bsp := st.bList.getD bId default
          let ga' := bsp.gL.foldl (fun a (g_, cf) => if g_ == gi then a + cf else a) ga
          let ra1 := bsp.gf1i.foldl (fun a (g_, cf) => if g_ == gi then a + cf else a) ra
          let ra2 := bsp.gf1j.foldl (fun a (g_, cf) => if g_ == gi then a - cf else a) ra1
          (ga', ra2)) (mkRat 0 1, mkRat 0 1)
        let expGl := (mkRat (-4) 1) * m2 * gm.Ak * mkRat (Int.ofNat gm.k) 1
        let expRd := (mkRat (-8) 1) * st.mFrac * gm.ck
        let expSoX := ratDiv (mkRat 4 1) gm.wa
        let expSoY := ratDiv (mkRat 4 1) gm.wd
        okInt && okS1 && glS == expGl && rdS == expRd && soX == expSoX && soY == expSoY

@[inline] def bucketKey302 (b : D2Bucket) : Array Int :=
  #[Int.ofNat b.a0, Int.ofNat b.a1, Int.ofNat b.L0, Int.ofNat b.L1, Int.ofNat b.gX, Int.ofNat b.gY]

def allUniqueBuckets (bkts : List D2Bucket) : Bool :=
  let rec go (mp : K2Map (Array Int) Unit) : List D2Bucket → Bool
    | [] => true
    | b :: bs =>
      let k := bucketKey302 b
      match mp.find? k with
      | some _ => false
      | none => go (mp.insert k ()) bs
  go (K2Map.empty (max 64 (bkts.length * 2))) bkts

def buildAllBucketsByBi302 (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : Array (List Nat))
    (bi : Nat) (ba : Array D2BuiltBkt) (sx : D2BuilderState)
    (bktRangeByTid : Array (List Nat)) :
    Option (Array D2BuiltBkt × D2BuilderState × Array (List Nat)) :=
  if bi < cert.activeBkts.size then
    let (bb, sx') := buildOneBucket302 sx cert gamMeta (bktGams.getD bi []) bi
      (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩)
    if !auditBucketCons302 sx' gamMeta (bktGams.getD bi []) bb then none
    else
      let tid := cert.bktTid.getD bi 0
      let br' := bktRangeByTid.set! tid (ba.size :: bktRangeByTid.getD tid [])
      buildAllBucketsByBi302 cert gamMeta bktGams (bi + 1) (ba.push bb) sx' br'
  else some (ba, sx, bktRangeByTid)
termination_by cert.activeBkts.size - bi

/-! ### Per-`tid` Online Evaluation & Verification Helpers -/

/-- Resolved numeric price table for one `tid` in a `k302` bundle. -/
structure ResolvedTid302 where
  L_t : Int
  pA : Array Int
  lxA : Array Int
  leA : Array Int
  f1A : Array Int
  f2A : Array Int
  ilxA : Array Int
  ileA : Array Int
  ilamA : Array Int
  deriving Inhabited

/-- Role-index maps mapping canonical `V302`/`E302`/port/IE keys to table offsets. -/
structure RoleIdxMaps302 where
  vIdxMap : K2Map V302 Nat
  eIdxMap : K2Map E302 Nat
  pIdxMap : K2Map V302 Nat
  ieIdxMap : K2Map Nat Nat
  deriving Inhabited

/-- Evaluate one symbolic face corner under resolved table `rtb`. -/
def evalCorner302 (maps : RoleIdxMaps302) (rtb : ResolvedTid302) (denN : Nat)
    (cn : Corner302) : Rat × Rat × Rat :=
  let p0 := mkRat (rtb.pA.getD ((maps.vIdxMap.find? cn.v).getD 0) 0) denN
  let (lx0, le0) := match cn.ek with
    | some ek => if cn.sgn != 0 then
        let ei := (maps.eIdxMap.find? ek).getD 0
        (mkRat (cn.sgn * rtb.lxA.getD ei 0) denN, mkRat (cn.sgn * rtb.leA.getD ei 0) denN)
      else (mkRat 0 1, mkRat 0 1)
    | none => (mkRat 0 1, mkRat 0 1)
  match cn.ie with
  | some ieOld =>
    let ii := (maps.ieIdxMap.find? ieOld).getD 0
    let p1 := p0 - mkRat (rtb.ilamA.getD ii 0) denN
    if cn.ies != 0 then
      (p1, lx0 + mkRat (cn.ies * rtb.ilxA.getD ii 0) denN, le0 + mkRat (cn.ies * rtb.ileA.getD ii 0) denN)
    else (p1, lx0, le0)
  | none => (p0, lx0, le0)

/-- Exact unshifted rational `FaceSpec` induced by `fsp: FSpecKey302` under `rtb`. -/
def evalFaceSpec302 (maps : RoleIdxMaps302) (rtb : ResolvedTid302)
    (gamMeta : Array GamMeta302) (denN : Nat) (fsp : FSpecKey302) : FaceSpec :=
  let (p0, lx0, le0) := evalCorner302 maps rtb denN fsp.c0
  let (p1, lx1, le1) := evalCorner302 maps rtb denN fsp.c1
  let (p2, lx2, le2) := evalCorner302 maps rtb denN fsp.c2
  let (lx0', lx1', lx2') := fsp.gl.foldl (fun (a, b, c) (sl, gi, cf) =>
    let gq := mkRat (gamMeta.getD gi default).gInt denN
    let d := cf * gq
    if sl == 0 then (a + d, b, c) else if sl == 1 then (a, b + d, c) else (a, b, c + d)) (lx0, lx1, lx2)
  ⟨p0, p1, p2, lx0', lx1', lx2', le0, le1, le2, false⟩

/-- Exact unshifted rational `BoundarySpec` and radial-floor constant `constM` induced
by `bsp: BSpecKey302` under `rtb`. -/
def evalBndSpecAndConstM302 (maps : RoleIdxMaps302) (rtb : ResolvedTid302)
    (gamMeta : Array GamMeta302) (uNum uDen : Int) (denN : Nat) (mFrac : Rat)
    (bsp : BSpecKey302) : BoundarySpec × Rat :=
  let L_f := mkRat rtb.L_t denN
  let sumG (xs : Array (Nat × Rat)) : Rat :=
    xs.foldl (fun a (gi, cf) => a + cf * mkRat (gamMeta.getD gi default).gInt denN) (mkRat 0 1)
  let sL := sumG bsp.gL
  let si := sumG bsp.gf1i
  let sj := sumG bsp.gf1j
  let L_eff := L_f + sL
  let f1i := mkRat (rtb.f1A.getD ((maps.pIdxMap.find? bsp.ou).getD 0) 0) denN + si
  let f1j := mkRat (rtb.f1A.getD ((maps.pIdxMap.find? bsp.ov).getD 0) 0) denN + sj
  let constM := (sj - si) * mFrac
  let piF := mkRat (rtb.pA.getD ((maps.vIdxMap.find? bsp.ou).getD 0) 0) denN
  let pjF := mkRat (rtb.pA.getD ((maps.vIdxMap.find? bsp.ov).getD 0) 0) denN
  let ei := (maps.eIdxMap.find? bsp.ekOO).getD 0
  let lxF := mkRat (rtb.lxA.getD ei 0) denN
  let leF := mkRat (rtb.leA.getD ei 0) denN
  let f2i := mkRat (rtb.f2A.getD ((maps.pIdxMap.find? bsp.ou).getD 0) 0) denN
  let f2j := mkRat (rtb.f2A.getD ((maps.pIdxMap.find? bsp.ov).getD 0) 0) denN
  (bndSpecOfRatKey uNum uDen ⟨L_eff, piF, pjF, lxF, leF, f1i, f1j, f2i, f2j, bsp.isCut⟩, constM)

def collectUsedTid302 (builtAll : Array D2BuiltBkt) (locIds : List Nat) :
    K2Map Nat Unit × K2Map Nat Unit :=
  locIds.foldl (fun (usedF0, usedB0) lid =>
    let bb := builtAll.getD lid default
    let uF1 := usedF0.insert bb.fSddX () |>.insert bb.fSddY ()
    let addTr (a : K2Map Nat Unit × K2Map Nat Unit) (tr : D2RawTrans) :=
      let uf := tr.fs.foldl (fun m fi => m.insert fi ()) a.1
      let ub := tr.bs.foldl (fun m bi => m.insert bi ()) a.2
      tr.cs.foldl (fun (mx, my) co => (mx.insert co.cutFaceIdx (), my.insert co.cutBndIdx ())) (uf, ub)
    let addFan (a : K2Map Nat Unit × K2Map Nat Unit) (fx : D2RawFan) :=
      let uf := fx.fs.foldl (fun m fi => m.insert fi ()) a.1
      let ub := fx.bs.foldl (fun m bi => m.insert bi ()) a.2
      fx.cs.foldl (fun (mx, my) co => (mx.insert co.cutFaceIdx (), my.insert co.cutBndIdx ())) (uf, ub)
    let a1 := bb.sec0Trans.foldl addTr (uF1, usedB0)
    let a2 := bb.sec1Trans.foldl addTr a1
    let a3 := bb.fansX.foldl addFan a2
    bb.fansY.foldl addFan a3) (K2Map.empty 512, K2Map.empty 256)

def evalUsedFaces302 (oracle : OnlineK2Oracle) (st : D2BuilderState) (maps : RoleIdxMaps302)
    (rtb : ResolvedTid302) (gamMeta : Array GamMeta302) (denN : Nat) (tolOrd : Int)
    (usedF : K2Map Nat Unit) (memo0 : K2Memo302) :
    Option (K2Map Nat Nat × Array Int × K2Memo302) :=
  usedF.buckets.foldlM (fun (fRemap, faceBounds, memo) ent =>
    match ent with
    | none => some (fRemap, faceBounds, memo)
    | some (fi, _) => do
      let fsp := st.fList.getD fi default
      let sp := evalFaceSpec302 maps rtb gamMeta denN fsp
      let (fk, cRat) := normFaceRat302 sp.p0 sp.l0 sp.m0 sp.p1 sp.l1 sp.m1 sp.p2 sp.l2 sp.m2
      let (hVal, memo') ← memo.getOrEvalFace oracle fk tolOrd
      let shiftPi := upperPiRat cRat.num (Int.ofNat cRat.den)
      some (fRemap.insert fi faceBounds.size, faceBounds.push (hVal + shiftPi), memo'))
    (K2Map.empty 512, #[], memo0)

def evalUsedBnds302 (oracle : OnlineK2Oracle) (st : D2BuilderState) (maps : RoleIdxMaps302)
    (rtb : ResolvedTid302) (gamMeta : Array GamMeta302) (uNum uDen : Int) (denN : Nat)
    (mFrac : Rat) (tolOrd tolCut : Int) (usedB : K2Map Nat Unit) (memo0 : K2Memo302) :
    Option (K2Map Nat Nat × K2Map Nat Nat × Array Int × Array Int × K2Memo302) :=
  usedB.buckets.foldlM (fun (bOrdRemap, bCutRemap, bndOrdBounds, bndCutBounds, memo) ent =>
    match ent with
    | none => some (bOrdRemap, bCutRemap, bndOrdBounds, bndCutBounds, memo)
    | some (bId, _) => do
      let bsp := st.bList.getD bId default
      let (sp0, constM) := evalBndSpecAndConstM302 maps rtb gamMeta uNum uDen denN mFrac bsp
      let cb := ratMin sp0.pi sp0.pj
      let bk : BndKeyRat :=
        ⟨sp0.L + cb, sp0.pi - cb, sp0.pj - cb, sp0.lx, sp0.le,
         sp0.p1i, sp0.p1j, sp0.p2i, sp0.p2j, bsp.isCut⟩
      let (bVal, memo') ← memo.getOrEvalBndRat oracle uNum uDen bk tolOrd tolCut
      let val := bVal + upperPiRat (-cb.num) (Int.ofNat cb.den) + ceilRatS64 constM
      if bsp.isCut then
        some (bOrdRemap, bCutRemap.insert bId bndCutBounds.size, bndOrdBounds, bndCutBounds.push val, memo')
      else
        some (bOrdRemap.insert bId bndOrdBounds.size, bCutRemap, bndOrdBounds.push val, bndCutBounds, memo'))
    (K2Map.empty 256, K2Map.empty 64, #[], #[], memo0)

/-- Build the concrete `D2BucketDP` record checked for bucket `bb` inside `tid`. -/
def mkCheckedBucketDP302 (maps : RoleIdxMaps302) (rtb : ResolvedTid302)
    (gamMeta : Array GamMeta302) (bktGams : Array (List Nat)) (denN : Nat) (m2 : Rat)
    (fRemap bOrdRemap bCutRemap : K2Map Nat Nat) (bb : D2BuiltBkt) : D2BucketDP :=
  let rmF (fi : Nat) := (fRemap.find? fi).getD 0
  let rmBO (bi : Nat) := (bOrdRemap.find? bi).getD 0
  let rmBC (bi : Nat) := (bCutRemap.find? bi).getD 0
  let basePSum := -2 * (rtb.pA.getD ((maps.vIdxMap.find? bb.svX).getD 0) 0 +
                        rtb.pA.getD ((maps.vIdxMap.find? bb.svY).getD 0) 0 +
                        rtb.pA.getD ((maps.vIdxMap.find? bb.d0).getD 0) 0 +
                        rtb.pA.getD ((maps.vIdxMap.find? bb.d1).getD 0) 0 + rtb.L_t)
  let b0Sum := (bktGams.getD bb.bi []).foldl (fun a gi =>
    let gm := gamMeta.getD gi default
    a + (mkRat (-4) 1) * m2 * gm.B0k * mkRat gm.gInt denN) (mkRat 0 1)
  let zeroNodes (nds : Array D2NdKey2) : Array D2NodeFlux :=
    nds.map fun nd => ⟨nd.eCur, nd.h3, #[0]⟩
  let zeroTrans (trs : Array D2RawTrans) : Array D2SectorTrans :=
    trs.map fun tr =>
      let lamS := tr.ies.foldl (fun a ei => a + rtb.ilamA.getD ((maps.ieIdxMap.find? ei).getD 0) 0) 0
      let pvS := tr.svsP.foldl (fun a sv => a - 2 * rtb.pA.getD ((maps.vIdxMap.find? sv).getD 0) 0) 0
      { src := tr.src, dst := tr.dst, blockKind := tr.bk
        faceIdxs := tr.fs.map rmF, bndIdxs := tr.bs.map rmBO
        cutOpts := tr.cs.map fun c => ⟨rmF c.ordFaceIdx, rmBO c.ordBndIdx, rmF c.cutFaceIdx, rmBC c.cutBndIdx⟩
        piAngleNum := lamS + pvS, fluxDelta := #[0] }
  let fansX : Array D2EndpointFan :=
    if bb.joins.isEmpty then #[]
    else bb.fansX.map fun fx =>
      { faceIdxs := fx.fs.map rmF, bndIdxs := fx.bs.map rmBO
        cutOpts := fx.cs.map fun c => ⟨rmF c.ordFaceIdx, rmBO c.ordBndIdx, rmF c.cutFaceIdx, rmBC c.cutBndIdx⟩
        fluxDelta := #[0] }
  let fansY : Array D2EndpointFan :=
    if bb.joins.isEmpty then #[]
    else bb.fansY.map fun fy =>
      { faceIdxs := fy.fs.map rmF, bndIdxs := fy.bs.map rmBO
        cutOpts := fy.cs.map fun c => ⟨rmF c.ordFaceIdx, rmBO c.ordBndIdx, rmF c.cutFaceIdx, rmBC c.cutBndIdx⟩
        fluxDelta := #[0] }
  { bucket := bb.bkt, eTot := bb.eTot, portGe3 := bb.portGe3, tableEntryId := 0
    baseFaceIdxs := #[rmF bb.fSddX, rmF bb.fSddY]
    basePiAngleNum := basePSum, baseB0Raw := ceilRatS64 b0Sum, baseFlux := #[0]
    sec0Nodes := zeroNodes bb.sec0Nodes, sec0Trans := zeroTrans bb.sec0Trans
    sec1Nodes := zeroNodes bb.sec1Nodes, sec1Trans := zeroTrans bb.sec1Trans
    fansX, fansY, joins := bb.joins }

/-- Construct the per-`tid` `D2BundleCert` skeleton used by `checkD2BucketDPArr`. -/
def mkTidD2Cert302 (cert : K302FullCert) (mt : K302FullMother)
    (faceBounds bndOrdBounds bndCutBounds : Array Int) : D2BundleCert :=
  let hd := cert.hd
  { nTarget := hd.nTarget, B := hd.B, K := hd.K, den := hd.den, eqDen := hd.eqDen
    gMaxCore := hd.gmc, gMaxTip := hd.gmt, gMinMax := hd.gmm
    allowC4 := hd.ac4, allowC6 := hd.ac6, e1Flag := hd.e1f != 0, flags := hd.flags
    exclBkts := cert.exclBkts, eq8Rows := cert.eq8Rows, gamEntries := cert.gamEntries
    motherTables := #[mt.p], tableEntries := #[⟨0, []⟩]
    faceBounds, bndOrdBounds, bndCutBounds, bucketDPs := #[] }

/-- Materialized data produced for one non-empty `tid` in `checkK302FullWithMemo`. -/
structure TidChecked302 where
  rtb : ResolvedTid302
  usedF : K2Map Nat Unit
  usedB : K2Map Nat Unit
  fRemap : K2Map Nat Nat
  bOrdRemap : K2Map Nat Nat
  bCutRemap : K2Map Nat Nat
  faceBounds : Array Int
  bndOrdBounds : Array Int
  bndCutBounds : Array Int
  d2Cert : D2BundleCert

instance : Inhabited TidChecked302 :=
  ⟨⟨default, default, default, default, default, default, #[], #[], #[],
    ⟨0, 0, 0, 1, 1, 0, 0, 0, false, false, false, 0, [], #[], #[], #[], #[], #[], #[], #[], #[]⟩⟩⟩

/-- Process one `tid`: resolve sparse deltas, evaluate all live faces and boundaries online,
and run `checkD2BucketDPArr` on every active bucket in `locIds`. -/
def checkK302ProcessTid (oracle : OnlineK2Oracle) (cert : K302FullCert)
    (builtAll : Array D2BuiltBkt) (st : D2BuilderState) (maps : RoleIdxMaps302)
    (gamMeta : Array GamMeta302) (bktGams : Array (List Nat)) (mFrac : Rat)
    (tolOrd tolCut : Int) (locIds : List Nat) (te : K302FullTE) (memo0 : K2Memo302) :
    Option (Option TidChecked302 × K2Memo302) := do
  if locIds.isEmpty then some (none, memo0)
  else
    let hd := cert.hd
    let denN := hd.den.toNat
    let mt := cert.mothers.getD te.mid default
    let L_t := mt.L + te.dL
    let pA ← applySparseDelta mt.p te.dp
    let lxA ← applySparseDelta mt.lx te.dlx
    let leA ← applySparseDelta mt.le te.dle
    let f1A ← applySparseDelta mt.f1 te.df1
    let f2A ← applySparseDelta mt.f2 te.df2
    let ilxA ← applySparseDelta mt.ilx te.dilx
    let ileA ← applySparseDelta mt.ile te.dile
    let ilamA ← applySparseDelta mt.ilam te.dilam
    if !allArray ilamA (0 ≤ ·) then none
    else
      let rtb : ResolvedTid302 := ⟨L_t, pA, lxA, leA, f1A, f2A, ilxA, ileA, ilamA⟩
      let (usedF, usedB) := collectUsedTid302 builtAll locIds
      let (fRemap, faceBounds, memo1) ←
        evalUsedFaces302 oracle st maps rtb gamMeta denN tolOrd usedF memo0
      let (bOrdRemap, bCutRemap, bndOrdBounds, bndCutBounds, memo2) ←
        evalUsedBnds302 oracle st maps rtb gamMeta hd.uNum hd.uDen denN mFrac tolOrd tolCut usedB memo1
      let d2Cert := mkTidD2Cert302 cert mt faceBounds bndOrdBounds bndCutBounds
      let m2 := mFrac * mFrac
      let okBkts := locIds.all fun lid =>
        let bb := builtAll.getD lid default
        if bb.joins.isEmpty then true
        else
          let bktDP := mkCheckedBucketDP302 maps rtb gamMeta bktGams denN m2 fRemap bOrdRemap bCutRemap bb
          checkD2BucketDPArr d2Cert bktDP
      if !okBkts then none
      else
        some (some ⟨rtb, usedF, usedB, fRemap, bOrdRemap, bCutRemap, faceBounds, bndOrdBounds, bndCutBounds, d2Cert⟩,
              memo2)

/-- Build `gamMeta` and `bktGams` across all `gamEntries`. -/
def buildGamMetaLoop302 (cert : K302FullCert) (gi : Nat)
    (gamMeta : Array GamMeta302) (bktGams : Array (List Nat)) :
    Option (Array GamMeta302 × Array (List Nat)) :=
  if h : gi < cert.gamEntries.size then
    let g := cert.gamEntries[gi]
    match cert.eq8Rows.find? (fun r => r.k == g.k) with
    | none => none
    | some row =>
      let eqD := cert.hd.eqDen.toNat
      let gm : GamMeta302 := {
        bi := g.bktIdx, uX := g.uX, uY := g.uY, side := g.side, k := g.k
        Ak := mkRat row.aNum eqD, B0k := mkRat row.b0Num eqD, ck := mkRat row.cNum eqD
        wa := mkRat (Int.ofNat g.wa100) 100, wb := mkRat (Int.ofNat g.wb100) 100
        wc := mkRat (Int.ofNat g.wc100) 100, wd := mkRat (Int.ofNat g.wd100) 100
        gInt := g.gInt
      }
      buildGamMetaLoop302 cert (gi + 1) (gamMeta.push gm) (bktGams.set! g.bktIdx (gi :: bktGams.getD g.bktIdx []))
  else some (gamMeta, bktGams)
termination_by cert.gamEntries.size - gi

/-- Collect live `usedFAll`, `usedBAll`, `usedIeIds` and canonical sorted role-index maps. -/
def buildRoleIdxMaps302 (cert : K302FullCert) (builtAll : Array D2BuiltBkt) (st : D2BuilderState) :
    Option RoleIdxMaps302 :=
  let (usedFAll, usedBAll, usedIeBase) := builtAll.foldl (fun (acc : K2Map Nat Unit × K2Map Nat Unit × K2Map Nat Unit) bb =>
    let (mf0, mb0, mi0) := acc
    let mf1 := mf0.insert bb.fSddX () |>.insert bb.fSddY ()
    let stepTr (a : K2Map Nat Unit × K2Map Nat Unit × K2Map Nat Unit) (tr : D2RawTrans) :=
      let (mf, mb, mi) := a
      let mf' := tr.fs.foldl (fun m fi => m.insert fi ()) mf
      let mb' := tr.bs.foldl (fun m bi => m.insert bi ()) mb
      let (mf'', mb'') := tr.cs.foldl (fun (mx, my) co => (mx.insert co.cutFaceIdx (), my.insert co.cutBndIdx ())) (mf', mb')
      let mi' := tr.ies.foldl (fun m ei => m.insert ei ()) mi
      (mf'', mb'', mi')
    let stepFan (a : K2Map Nat Unit × K2Map Nat Unit × K2Map Nat Unit) (fx : D2RawFan) :=
      let (mf, mb, mi) := a
      let mf' := fx.fs.foldl (fun m fi => m.insert fi ()) mf
      let mb' := fx.bs.foldl (fun m bi => m.insert bi ()) mb
      let (mf'', mb'') := fx.cs.foldl (fun (mx, my) co => (mx.insert co.cutFaceIdx (), my.insert co.cutBndIdx ())) (mf', mb')
      (mf'', mb'', mi)
    let a2 := bb.sec0Trans.foldl stepTr (mf1, mb0, mi0)
    let a3 := bb.sec1Trans.foldl stepTr a2
    let a4 := bb.fansX.foldl stepFan a3
    bb.fansY.foldl stepFan a4)
    (K2Map.empty (max 64 (st.fList.size * 2)), K2Map.empty (max 32 (st.bList.size * 2)), K2Map.empty (max 32 (st.ieList.size * 2)))
  let addFaceIes (m : K2Map Nat Unit) (fi : Nat) : K2Map Nat Unit :=
    let f := st.fList.getD fi default
    [f.c0, f.c1, f.c2].foldl (fun m2 cn =>
      match cn.ie with | some ei => m2.insert ei () | none => m2) m
  let usedIeSet := usedFAll.buckets.foldl (fun (m : K2Map Nat Unit) ent =>
    match ent with | some (fi, _) => addFaceIes m fi | none => m) usedIeBase
  let usedIeIds := ((List.range st.ieList.size).foldl (fun (acc : List Nat) ei =>
    if (usedIeSet.find? ei).isSome then ei :: acc else acc) []).reverse
  let vMap0 := builtAll.foldl (fun (m : K2Map V302 Unit) bb =>
    m.insert bb.d0 () |>.insert bb.d1 () |>.insert bb.svX () |>.insert bb.svY ()) (K2Map.empty 256)
  let vMap1 := usedFAll.buckets.foldl (fun (m : K2Map V302 Unit) ent =>
    match ent with
    | some (fi, _) =>
      let f := st.fList.getD fi default
      m.insert f.c0.v () |>.insert f.c1.v () |>.insert f.c2.v ()
    | none => m) vMap0
  let vMap2 := usedBAll.buckets.foldl (fun (m : K2Map V302 Unit) ent =>
    match ent with
    | some (bId, _) =>
      let b := st.bList.getD bId default
      m.insert b.ou () |>.insert b.ov ()
    | none => m) vMap1
  let vListSorted := sortDedupOrd (collectKeys302 vMap2)
  let eMap0 := usedFAll.buckets.foldl (fun (m : K2Map E302 Unit) ent =>
    match ent with
    | some (fi, _) =>
      let f := st.fList.getD fi default
      [f.c0, f.c1, f.c2].foldl (fun m2 cn =>
        match cn.ek with | some ek => if cn.sgn != 0 then m2.insert ek () else m2 | none => m2) m
    | none => m) (K2Map.empty 512)
  let eMap1 := usedBAll.buckets.foldl (fun (m : K2Map E302 Unit) ent =>
    match ent with
    | some (bId, _) => m.insert (st.bList.getD bId default).ekOO ()
    | none => m) eMap0
  let eListSorted := sortDedupOrd (collectKeys302 eMap1)
  let pListSorted := sortDedupOrd (collectKeys302 (usedBAll.buckets.foldl (fun (m : K2Map V302 Unit) ent =>
    match ent with
    | some (bId, _) =>
      let b := st.bList.getD bId default
      m.insert b.ou () |>.insert b.ov ()
    | none => m) (K2Map.empty 128)))
  let okMother1 :=
    if cert.mothers.size == 1 then
      let mt0 := cert.mothers.getD 0 default
      mt0.p.size == vListSorted.size && mt0.lx.size == eListSorted.size && mt0.le.size == eListSorted.size &&
      mt0.f1.size == pListSorted.size && mt0.f2.size == pListSorted.size &&
      mt0.ilx.size == usedIeIds.length && mt0.ile.size == usedIeIds.length && mt0.ilam.size == usedIeIds.length
    else true
  if !okMother1 then none
  else
    let vIdxMap := (List.range vListSorted.size).foldl (fun (m : K2Map V302 Nat) i => m.insert (vListSorted.getD i default) i)
      (K2Map.empty (max 32 (vListSorted.size * 2)))
    let eIdxMap := (List.range eListSorted.size).foldl (fun (m : K2Map E302 Nat) i => m.insert (eListSorted.getD i default) i)
      (K2Map.empty (max 32 (eListSorted.size * 2)))
    let pIdxMap := (List.range pListSorted.size).foldl (fun (m : K2Map V302 Nat) i => m.insert (pListSorted.getD i default) i)
      (K2Map.empty (max 32 (pListSorted.size * 2)))
    let ieIdxMap := usedIeIds.zipIdx.foldl (fun (m : K2Map Nat Nat) (oldEi, pos) => m.insert oldEi pos)
      (K2Map.empty (max 32 (usedIeIds.length * 2)))
    some ⟨vIdxMap, eIdxMap, pIdxMap, ieIdxMap⟩

/-- Loop over all `tid ∈ [0, cert.tEnts.size)` running `checkK302ProcessTid`. -/
def checkK302TidLoop (oracle : OnlineK2Oracle) (cert : K302FullCert)
    (builtAll : Array D2BuiltBkt) (st : D2BuilderState) (maps : RoleIdxMaps302)
    (gamMeta : Array GamMeta302) (bktGams : Array (List Nat)) (bktRangeByTid : Array (List Nat))
    (mFrac : Rat) (tolOrd tolCut : Int) (tid : Nat)
    (acc : Array (Option TidChecked302)) (memo : K2Memo302) :
    Option (Array (Option TidChecked302) × K2Memo302) :=
  if h : tid < cert.tEnts.size then do
    let (resOpt, memo') ← checkK302ProcessTid oracle cert builtAll st maps gamMeta bktGams mFrac
      tolOrd tolCut (bktRangeByTid.getD tid []) cert.tEnts[tid] memo
    checkK302TidLoop oracle cert builtAll st maps gamMeta bktGams bktRangeByTid mFrac tolOrd tolCut
      (tid + 1) (acc.push resOpt) memo'
  else some (acc, memo)
termination_by cert.tEnts.size - tid

/-- Complete online-K2 two-sector DP verifier (`schema = 302`, `z_mode = 1`),
exact mirror of `VoronoiK3B.checkK302FullWithMemo` over an abstract sound `OnlineK2Oracle`. -/
def checkK302FullWithMemo (oracle : OnlineK2Oracle) (data : Array Int) (memo0 : K2Memo302)
    (tolOrd : Int := S / 50000) (tolCut : Int := S / 1000) :
    Option (Nat × Nat × Nat × Nat × Nat × K2Memo302) := do
  let cert ← decodeK302FullCert data
  let hd := cert.hd
  if hd.tag != 302 || hd.d != 2 || hd.B + hd.K + hd.d != hd.nTarget || hd.zm != 1 then none
  else if hd.uNum != 218039432 || hd.uDen != 1000000000 || hd.den ≤ 0 || hd.eqDen ≤ 0 then none
  else if hd.gmc == 0 || hd.gmc > 4 || hd.gmt == 0 || hd.gmt > 4 then none
  else if hd.gmm != 0 && hd.gmm != 3 then none
  else if !validD2Flags hd.flags then none
  else if hd.fc200 && (hd.e1f != 0 || !((!hd.ac4 && !hd.ac6) || (2 * hd.K ≤ hd.B + 2 && hd.gmc ≤ 2 && hd.gmt ≤ 2))) then none
  else if cert.bktTid.size != cert.activeBkts.size || cert.tEnts.isEmpty || cert.mothers.isEmpty then none
  else
    let B0 := hd.B - hd.e1f
    let enumB ← enumerateD2BucketsArr cert.aPairs hd.nTarget hd.B hd.gmc hd.gmt hd.gmm hd.ac4 hd.ac6 hd.e1f hd.zm
    let actList := cert.activeBkts.toList
    if !allUniqueBuckets actList || !allUniqueBuckets cert.exclBkts then none
    else if actList.length + cert.exclBkts.length != enumB.size then none
    else
      let actSet := cert.activeBkts.foldl (fun m b => m.insert (bucketKey302 b) ())
        (K2Map.empty (max 64 (cert.activeBkts.size * 2)))
      let excSet := cert.exclBkts.foldl (fun m b => m.insert (bucketKey302 b) ())
        (K2Map.empty (max 64 (cert.exclBkts.length * 2)))
      if !allArray enumB (fun b => (actSet.find? (bucketKey302 b)).isSome != (excSet.find? (bucketKey302 b)).isSome) then none
      else if !allArray cert.eq8Rows (checkD2Eq8Row B0 hd.eqDen) then none
      else if !allArray cert.gamEntries (checkD2GamEntryArr cert.activeBkts cert.eq8Rows) then none
      else if !allArray cert.bktTid (fun tid => tid < cert.tEnts.size) then none
      else if !allArray cert.tEnts (fun te => te.mid < cert.mothers.size) then none
      else
        let (gamMeta, bktGams) ← buildGamMetaLoop302 cert 0
          (Array.emptyWithCapacity cert.gamEntries.size) (Array.replicate cert.activeBkts.size [])
        let mFrac : Rat := mkRat (hd.uDen - hd.uNum) hd.uNum.toNat
        let initSt : D2BuilderState := {
          ieMap := K2Map.empty 512, ieList := #[]
          fMap := K2Map.empty 4096, fList := #[]
          bMap := K2Map.empty 2048, bList := #[]
          secTag := hasSecTag hd.flags, xySplitReq := hasXySplit hd.flags
          tieC6Ie := hasTieC6Ie hd.flags, keepO3Gb := hasKeepO3Gb hd.flags
          hasH3 := 3 ≤ hd.gmm, e1Flag := hd.e1f != 0, forbidC200 := hd.fc200, mFrac
        }
        let (builtAll, st, bktRangeByTidRev) ←
          buildAllBucketsByBi302 cert gamMeta bktGams 0 (Array.emptyWithCapacity cert.activeBkts.size) initSt
            (Array.replicate cert.tEnts.size [])
        let bktRangeByTid := bktRangeByTidRev.map List.reverse
        let maps ← buildRoleIdxMaps302 cert builtAll st
        let (_, memoFin) ← checkK302TidLoop oracle cert builtAll st maps gamMeta bktGams bktRangeByTid
          mFrac tolOrd tolCut 0 (Array.emptyWithCapacity cert.tEnts.size) memo0
        some (enumB.size, cert.activeBkts.size, cert.eq8Rows.size, cert.gamEntries.size, cert.tEnts.size, memoFin)

/-- Decoded-array entry point for online-K2 two-sector DP verification. -/
def checkK302FullFromArray (oracle : OnlineK2Oracle) (data : Array Int) : Bool :=
  (checkK302FullWithMemo oracle data (K2Memo302.empty 8192 4096)).isSome

/-- `CompactStream.Payload`-parameterized entry point for online-K2 two-sector DP verification. -/
def checkK302OnlineFromPayload (oracle : OnlineK2Oracle) (payload : Payload) : Bool :=
  match payload.decode with
  | none => false
  | some data => checkK302FullFromArray oracle data

/-! ## Section 4: `D2BuilderState` Monotonicity & Online Automaton Completeness -/

section AutomatonCompleteness

private theorem array_getD_push_lt {α : Type _} [Inhabited α] (a : Array α) (x : α)
    {i : Nat} (hi : i < a.size) (d : α) :
    (a.push x).getD i d = a.getD i d := by
  have hi' : i < (a.push x).size := by simp; omega
  rw [array_getD_eq_getElem _ hi', array_getD_eq_getElem _ hi, Array.getElem_push_lt hi]

private theorem array_getD_push_eq {α : Type _} [Inhabited α] (a : Array α) (x : α) (d : α) :
    (a.push x).getD a.size d = x := by
  have hlt : a.size < (a.push x).size := by simp
  rw [array_getD_eq_getElem _ hlt, Array.getElem_push_eq]

private theorem array_getD_set!_eq {α : Type _} [Inhabited α] (a : Array α) {i : Nat}
    (hi : i < a.size) (x d : α) :
    (a.set! i x).getD i d = x := by
  have hi' : i < (a.set! i x).size := by simpa [Array.set!] using hi
  rw [array_getD_eq_getElem _ hi']
  simp [Array.set!]

private theorem array_getD_set!_ne {α : Type _} [Inhabited α] (a : Array α) {i j : Nat}
    (hne : i ≠ j) (x d : α) :
    (a.set! i x).getD j d = a.getD j d := by
  by_cases hj : j < a.size
  · have hj' : j < (a.set! i x).size := by simpa [Array.set!] using hj
    rw [array_getD_eq_getElem _ hj', array_getD_eq_getElem _ hj]
    simp only [Array.set!, Array.setIfInBounds]
    split_ifs with hi
    · rw [Array.getElem_set_ne hi hj hne]
    · rfl
  · simp [Array.getD, hj]

private theorem k2Map_empty_find? {α β : Type} [K2Key α] [LawfulK2Key α] (cap : Nat) (k : α) :
    (K2Map.empty cap : K2Map α β).find? k = none := by
  cases h : (K2Map.empty cap : K2Map α β).find? k with
  | none => rfl
  | some v =>
    rcases (k2Map_find?_eq_some_iff (k2Map_empty_fullWF cap) k v).mp h with ⟨i, hi, hg⟩
    have hnone : (K2Map.empty cap : K2Map α β).buckets[i]'hi = none := by simp [K2Map.empty]
    rw [hnone] at hg; cases hg

private theorem k2Map_insert_find? {α β : Type} [K2Key α] [LawfulK2Key α] [DecidableEq α]
    {m : K2Map α β} (hwf : K2MapFullWF m) (k : α) (v : β) (k' : α) :
    (m.insert k v).find? k' = if k' = k then some v else m.find? k' := by
  obtain ⟨_, hself, hne⟩ := k2Map_insert_fullWF hwf k v
  by_cases hk : k' = k
  · subst hk; simp [hself]
  · simp [hk, hne k' hk]

private theorem isSubseq_nil {α : Type _} (ys : List α) : IsSubseq [] ys :=
  IsSubseq.nil ys

private theorem isSubseq_refl {α : Type _} (xs : List α) : IsSubseq xs xs := by
  induction xs with
  | nil => exact .nil []
  | cons x xs ih => exact .cons ih

private theorem isSubseq_cons_right {α : Type _} {xs ys : List α} (y : α)
    (h : IsSubseq xs ys) : IsSubseq xs (y :: ys) :=
  .skip h

private theorem isSubseq_append_right {α : Type _} {xs ys : List α} (zs : List α)
    (h : IsSubseq xs ys) : IsSubseq xs (ys ++ zs) := by
  induction h with
  | nil l => exact .nil (l ++ zs)
  | skip _ ih => exact .skip ih
  | cons _ ih => exact .cons ih

private theorem isSubseq_append_left {α : Type _} {xs ys : List α} (zs : List α)
    (h : IsSubseq xs ys) : IsSubseq xs (zs ++ ys) := by
  induction zs with
  | nil => simpa using h
  | cons z zt ih => exact .skip ih

private theorem isSubseq_append {α : Type _} {a b c d : List α}
    (h1 : IsSubseq a c) (h2 : IsSubseq b d) : IsSubseq (a ++ b) (c ++ d) := by
  induction h1 with
  | nil l => simpa using isSubseq_append_left l h2
  | skip _ ih => exact .skip ih
  | cons _ ih => exact .cons ih

private theorem isSubseq_trans {α : Type _} {xs ys zs : List α}
    (h1 : IsSubseq xs ys) (h2 : IsSubseq ys zs) : IsSubseq xs zs := by
  induction h2 generalizing xs with
  | nil l =>
    cases h1
    exact .nil l
  | skip _ ih => exact .skip (ih h1)
  | cons _ ih =>
    cases h1 with
    | nil => exact .nil _
    | skip h1' => exact .skip (ih h1')
    | cons h1' => exact .cons (ih h1')

private theorem isSubseq_map {α β : Type _} (f : α → β) {xs ys : List α}
    (h : IsSubseq xs ys) : IsSubseq (xs.map f) (ys.map f) := by
  induction h with
  | nil l => exact .nil (l.map f)
  | skip _ ih => exact .skip ih
  | cons _ ih => exact .cons ih

private theorem isSubseq_mem {α : Type _} {xs ys : List α} (h : IsSubseq xs ys)
    {x : α} (hx : x ∈ xs) : x ∈ ys := by
  induction h with
  | nil _ => cases hx
  | skip _ ih => exact List.mem_cons_of_mem _ (ih hx)
  | cons _ ih =>
    rcases List.mem_cons.mp hx with rfl | htl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih htl)

private theorem isSubseq_reverse {α : Type _} {xs ys : List α}
    (h : IsSubseq xs ys) : IsSubseq xs.reverse ys.reverse := by
  induction h with
  | nil l => exact .nil l.reverse
  | skip _ ih =>
    simp only [List.reverse_cons]
    exact isSubseq_append_right _ ih
  | cons _ ih =>
    simp only [List.reverse_cons]
    exact isSubseq_append ih (isSubseq_refl _)

private theorem isSubseq_push_append {α : Type _} {xs : List α} {a : Array α} (x : α)
    (h : IsSubseq xs a.toList) : IsSubseq (xs ++ [x]) (a.push x).toList := by
  rw [Array.toList_push]
  exact isSubseq_append h (isSubseq_refl [x])

/-- Well-formedness invariant on `D2BuilderState`: every hash map is full-WF and
every mapped id indexes the exact key in the corresponding append-only array. -/
structure D2BuilderStateWF (st : D2BuilderState) : Prop where
  ieMap_wf : K2MapFullWF st.ieMap
  ieMap_val : ∀ k id, st.ieMap.find? k = some id →
    id < st.ieList.size ∧ st.ieList.getD id default = k
  fMap_wf : K2MapFullWF st.fMap
  fMap_val : ∀ k id, st.fMap.find? k = some id →
    id < st.fList.size ∧ st.fList.getD id default = k
  bMap_wf : K2MapFullWF st.bMap
  bMap_val : ∀ k id, st.bMap.find? k = some id →
    id < st.bList.size ∧ st.bList.getD id default = k

/-- Monotonicity extension relation on `D2BuilderState`: append-only on `ieList/fList/bList`
and constant on all configuration flags. -/
structure D2BuilderStateExt (st1 st2 : D2BuilderState) : Prop where
  ie_le : st1.ieList.size ≤ st2.ieList.size
  ie_eq : ∀ i < st1.ieList.size, st2.ieList.getD i default = st1.ieList.getD i default
  f_le : st1.fList.size ≤ st2.fList.size
  f_eq : ∀ i < st1.fList.size, st2.fList.getD i default = st1.fList.getD i default
  b_le : st1.bList.size ≤ st2.bList.size
  b_eq : ∀ i < st1.bList.size, st2.bList.getD i default = st1.bList.getD i default
  secTag_eq : st2.secTag = st1.secTag
  xySplitReq_eq : st2.xySplitReq = st1.xySplitReq
  tieC6Ie_eq : st2.tieC6Ie = st1.tieC6Ie
  keepO3Gb_eq : st2.keepO3Gb = st1.keepO3Gb
  hasH3_eq : st2.hasH3 = st1.hasH3
  e1Flag_eq : st2.e1Flag = st1.e1Flag
  forbidC200_eq : st2.forbidC200 = st1.forbidC200
  mFrac_eq : st2.mFrac = st1.mFrac

theorem d2BuilderStateExt_refl (st : D2BuilderState) : D2BuilderStateExt st st :=
  ⟨le_rfl, fun _ _ => rfl, le_rfl, fun _ _ => rfl, le_rfl, fun _ _ => rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem d2BuilderStateExt_trans {st1 st2 st3 : D2BuilderState}
    (h12 : D2BuilderStateExt st1 st2) (h23 : D2BuilderStateExt st2 st3) :
    D2BuilderStateExt st1 st3 where
  ie_le := h12.ie_le.trans h23.ie_le
  ie_eq i hi := (h23.ie_eq i (lt_of_lt_of_le hi h12.ie_le)).trans (h12.ie_eq i hi)
  f_le := h12.f_le.trans h23.f_le
  f_eq i hi := (h23.f_eq i (lt_of_lt_of_le hi h12.f_le)).trans (h12.f_eq i hi)
  b_le := h12.b_le.trans h23.b_le
  b_eq i hi := (h23.b_eq i (lt_of_lt_of_le hi h12.b_le)).trans (h12.b_eq i hi)
  secTag_eq := h23.secTag_eq.trans h12.secTag_eq
  xySplitReq_eq := h23.xySplitReq_eq.trans h12.xySplitReq_eq
  tieC6Ie_eq := h23.tieC6Ie_eq.trans h12.tieC6Ie_eq
  keepO3Gb_eq := h23.keepO3Gb_eq.trans h12.keepO3Gb_eq
  hasH3_eq := h23.hasH3_eq.trans h12.hasH3_eq
  e1Flag_eq := h23.e1Flag_eq.trans h12.e1Flag_eq
  forbidC200_eq := h23.forbidC200_eq.trans h12.forbidC200_eq
  mFrac_eq := h23.mFrac_eq.trans h12.mFrac_eq

theorem initBuilderState_wf (secTag xySplitReq tieC6Ie keepO3Gb hasH3 e1Flag forbidC200 : Bool)
    (mFrac : Rat) :
    D2BuilderStateWF
      { ieMap := K2Map.empty 512, ieList := #[]
        fMap := K2Map.empty 4096, fList := #[]
        bMap := K2Map.empty 2048, bList := #[]
        secTag, xySplitReq, tieC6Ie, keepO3Gb, hasH3, e1Flag, forbidC200, mFrac } where
  ieMap_wf := k2Map_empty_fullWF 512
  ieMap_val k id h := by
    exfalso
    have := (k2Map_find?_eq_some_iff (k2Map_empty_fullWF 512) k id).mp h
    rcases this with ⟨i, hi, hget⟩
    have : (K2Map.empty 512 : K2Map IE302 Nat).buckets[i]'hi = none := by
      simp [K2Map.empty]
    rw [this] at hget; cases hget
  fMap_wf := k2Map_empty_fullWF 4096
  fMap_val k id h := by
    exfalso
    have := (k2Map_find?_eq_some_iff (k2Map_empty_fullWF 4096) k id).mp h
    rcases this with ⟨i, hi, hget⟩
    have : (K2Map.empty 4096 : K2Map FSpecKey302 Nat).buckets[i]'hi = none := by
      simp [K2Map.empty]
    rw [this] at hget; cases hget
  bMap_wf := k2Map_empty_fullWF 2048
  bMap_val k id h := by
    exfalso
    have := (k2Map_find?_eq_some_iff (k2Map_empty_fullWF 2048) k id).mp h
    rcases this with ⟨i, hi, hget⟩
    have : (K2Map.empty 2048 : K2Map BSpecKey302 Nat).buckets[i]'hi = none := by
      simp [K2Map.empty]
    rw [this] at hget; cases hget

theorem D2BuilderState.getIE_spec {st : D2BuilderState} (hwf : D2BuilderStateWF st) (k : IE302) :
    let res := st.getIE k
    D2BuilderStateWF res.2 ∧ D2BuilderStateExt st res.2 ∧
    res.1 < res.2.ieList.size ∧ res.2.ieList.getD res.1 default = k := by
  unfold D2BuilderState.getIE
  cases hf : st.ieMap.find? k with
  | some id =>
    have hv := hwf.ieMap_val k id hf
    exact ⟨hwf, d2BuilderStateExt_refl st, hv.1, hv.2⟩
  | none =>
    refine ⟨?_, ?_, by simp, array_getD_push_eq st.ieList k default⟩
    · refine ⟨(k2Map_insert_fullWF hwf.ieMap_wf k st.ieList.size).1, ?_,
        hwf.fMap_wf, hwf.fMap_val, hwf.bMap_wf, hwf.bMap_val⟩
      intro k' id' hfind
      rw [k2Map_insert_find? hwf.ieMap_wf] at hfind
      by_cases hkeq : k' = k
      · subst hkeq
        simp only [↓reduceIte, Option.some.injEq] at hfind
        subst hfind
        exact ⟨by simp, array_getD_push_eq st.ieList k' default⟩
      · simp only [hkeq, ↓reduceIte] at hfind
        have hv := hwf.ieMap_val k' id' hfind
        exact ⟨by simp; omega, by rw [array_getD_push_lt _ _ hv.1, hv.2]⟩
    · exact ⟨by simp, fun i hi => array_getD_push_lt _ _ hi default,
        le_rfl, fun _ _ => rfl, le_rfl, fun _ _ => rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem D2BuilderState.getIE_spec_eq {st : D2BuilderState} {k : IE302} {id : Nat}
    {st' : D2BuilderState} (hwf : D2BuilderStateWF st) (h : st.getIE k = (id, st')) :
    D2BuilderStateWF st' ∧ D2BuilderStateExt st st' ∧
    id < st'.ieList.size ∧ st'.ieList.getD id default = k := by
  have hs := D2BuilderState.getIE_spec hwf k
  rw [h] at hs; exact hs

theorem D2BuilderState.regFace_spec {st : D2BuilderState} (hwf : D2BuilderStateWF st)
    (ft : Nat) (c0 c1 c2 : Corner302) (gl0 : List (Nat × Nat × Rat) := []) :
    let res := st.regFace ft c0 c1 c2 gl0
    D2BuilderStateWF res.2 ∧ D2BuilderStateExt st res.2 ∧
    res.1 < res.2.fList.size := by
  unfold D2BuilderState.regFace
  dsimp only
  set key : FSpecKey302 :=
    ⟨ft, (sortCorners3 c0 c1 c2).1, (sortCorners3 c0 c1 c2).2.1, (sortCorners3 c0 c1 c2).2.2.1, _⟩
  cases hf : st.fMap.find? key with
  | some id =>
    have hv := hwf.fMap_val key id hf
    exact ⟨hwf, d2BuilderStateExt_refl st, hv.1⟩
  | none =>
    refine ⟨?_, ?_, by simp⟩
    · refine ⟨hwf.ieMap_wf, hwf.ieMap_val, (k2Map_insert_fullWF hwf.fMap_wf key st.fList.size).1, ?_,
        hwf.bMap_wf, hwf.bMap_val⟩
      intro k' id' hfind
      rw [k2Map_insert_find? hwf.fMap_wf] at hfind
      by_cases hkeq : k' = key
      · subst hkeq
        simp only [↓reduceIte, Option.some.injEq] at hfind
        subst hfind
        exact ⟨by simp, array_getD_push_eq st.fList _ default⟩
      · simp only [hkeq, ↓reduceIte] at hfind
        have hv := hwf.fMap_val k' id' hfind
        exact ⟨by simp; omega, by rw [array_getD_push_lt _ _ hv.1, hv.2]⟩
    · exact ⟨le_rfl, fun _ _ => rfl, by simp, fun i hi => array_getD_push_lt _ _ hi default,
        le_rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem D2BuilderState.regFace_spec_eq {st : D2BuilderState} {ft : Nat}
    {c0 c1 c2 : Corner302} {gl0 : List (Nat × Nat × Rat)} {fi : Nat} {st' : D2BuilderState}
    (hwf : D2BuilderStateWF st) (h : st.regFace ft c0 c1 c2 gl0 = (fi, st')) :
    D2BuilderStateWF st' ∧ D2BuilderStateExt st st' ∧ fi < st'.fList.size := by
  have hs := D2BuilderState.regFace_spec hwf ft c0 c1 c2 gl0
  rw [h] at hs; exact hs

theorem D2BuilderState.regBnd_spec {st : D2BuilderState} (hwf : D2BuilderStateWF st)
    (ou ov : V302) (ekOO : E302) (gL gf1i gf1j : List (Nat × Rat)) (isCut : Bool) :
    let res := st.regBnd ou ov ekOO gL gf1i gf1j isCut
    D2BuilderStateWF res.2 ∧ D2BuilderStateExt st res.2 ∧
    res.1 < res.2.bList.size ∧ (res.2.bList.getD res.1 default).isCut = isCut := by
  unfold D2BuilderState.regBnd
  dsimp only
  set key : BSpecKey302 := ⟨ou, ov, ekOO, sortRatPairs gL, sortRatPairs gf1i, sortRatPairs gf1j, isCut⟩
  cases hf : st.bMap.find? key with
  | some id =>
    have hv := hwf.bMap_val key id hf
    exact ⟨hwf, d2BuilderStateExt_refl st, hv.1, by rw [hv.2]⟩
  | none =>
    refine ⟨?_, ?_, by simp, by rw [array_getD_push_eq]⟩
    · refine ⟨hwf.ieMap_wf, hwf.ieMap_val, hwf.fMap_wf, hwf.fMap_val,
        (k2Map_insert_fullWF hwf.bMap_wf key st.bList.size).1, ?_⟩
      intro k' id' hfind
      rw [k2Map_insert_find? hwf.bMap_wf] at hfind
      by_cases hkeq : k' = key
      · subst hkeq
        simp only [↓reduceIte, Option.some.injEq] at hfind
        subst hfind
        exact ⟨by simp, array_getD_push_eq st.bList _ default⟩
      · simp only [hkeq, ↓reduceIte] at hfind
        have hv := hwf.bMap_val k' id' hfind
        exact ⟨by simp; omega, by rw [array_getD_push_lt _ _ hv.1, hv.2]⟩
    · exact ⟨le_rfl, fun _ _ => rfl, le_rfl, fun _ _ => rfl,
        by simp, fun i hi => array_getD_push_lt _ _ hi default,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem D2BuilderState.regBnd_spec_eq {st : D2BuilderState} {ou ov : V302} {ekOO : E302}
    {gL gf1i gf1j : List (Nat × Rat)} {isCut : Bool} {bi : Nat} {st' : D2BuilderState}
    (hwf : D2BuilderStateWF st) (h : st.regBnd ou ov ekOO gL gf1i gf1j isCut = (bi, st')) :
    D2BuilderStateWF st' ∧ D2BuilderStateExt st st' ∧
    bi < st'.bList.size ∧ (st'.bList.getD bi default).isCut = isCut := by
  have hs := D2BuilderState.regBnd_spec hwf ou ov ekOO gL gf1i gf1j isCut
  rw [h] at hs; exact hs

/-- Well-formedness of face/boundary/cut-option index collections with respect to a builder state `st`. -/
structure RawAtomListsWF (st : D2BuilderState)
    (fs bs : List Nat) (cs : List D2CutOption) : Prop where
  fs_lt : ∀ fi ∈ fs, fi < st.fList.size
  bs_lt : ∀ bi ∈ bs, bi < st.bList.size
  bs_ord : ∀ bi ∈ bs, (st.bList.getD bi default).isCut = false
  cs_ordF : ∀ c ∈ cs, c.ordFaceIdx ∈ fs
  cs_ordB : ∀ c ∈ cs, c.ordBndIdx ∈ bs
  cs_cutF : ∀ c ∈ cs, c.cutFaceIdx < st.fList.size
  cs_cutB : ∀ c ∈ cs, c.cutBndIdx < st.bList.size
  cs_cut : ∀ c ∈ cs, (st.bList.getD c.cutBndIdx default).isCut = true

theorem RawAtomListsWF.mono {st1 st2 : D2BuilderState} {fs bs : List Nat} {cs : List D2CutOption}
    (h : RawAtomListsWF st1 fs bs cs) (hext : D2BuilderStateExt st1 st2) :
    RawAtomListsWF st2 fs bs cs where
  fs_lt fi hfi := lt_of_lt_of_le (h.fs_lt fi hfi) hext.f_le
  bs_lt bi hbi := lt_of_lt_of_le (h.bs_lt bi hbi) hext.b_le
  bs_ord bi hbi := by rw [hext.b_eq bi (h.bs_lt bi hbi)]; exact h.bs_ord bi hbi
  cs_ordF := h.cs_ordF
  cs_ordB := h.cs_ordB
  cs_cutF c hc := lt_of_lt_of_le (h.cs_cutF c hc) hext.f_le
  cs_cutB c hc := lt_of_lt_of_le (h.cs_cutB c hc) hext.b_le
  cs_cut c hc := by rw [hext.b_eq c.cutBndIdx (h.cs_cutB c hc)]; exact h.cs_cut c hc

theorem RawAtomListsWF.empty (st : D2BuilderState) : RawAtomListsWF st [] [] [] where
  fs_lt _ h := by cases h
  bs_lt _ h := by cases h
  bs_ord _ h := by cases h
  cs_ordF _ h := by cases h
  cs_ordB _ h := by cases h
  cs_cutF _ h := by cases h
  cs_cutB _ h := by cases h
  cs_cut _ h := by cases h

theorem RawAtomListsWF.ofFaces (st : D2BuilderState) (fs : List Nat)
    (h : ∀ fi ∈ fs, fi < st.fList.size) : RawAtomListsWF st fs [] [] where
  fs_lt := h
  bs_lt _ h := by cases h
  bs_ord _ h := by cases h
  cs_ordF _ h := by cases h
  cs_ordB _ h := by cases h
  cs_cutF _ h := by cases h
  cs_cutB _ h := by cases h
  cs_cut _ h := by cases h

theorem RawAtomListsWF.append {st : D2BuilderState}
    {fs1 bs1 fs2 bs2 : List Nat} {cs1 cs2 : List D2CutOption}
    (h1 : RawAtomListsWF st fs1 bs1 cs1) (h2 : RawAtomListsWF st fs2 bs2 cs2) :
    RawAtomListsWF st (fs1 ++ fs2) (bs1 ++ bs2) (cs1 ++ cs2) where
  fs_lt fi hfi := (List.mem_append.mp hfi).elim (h1.fs_lt fi) (h2.fs_lt fi)
  bs_lt bi hbi := (List.mem_append.mp hbi).elim (h1.bs_lt bi) (h2.bs_lt bi)
  bs_ord bi hbi := (List.mem_append.mp hbi).elim (h1.bs_ord bi) (h2.bs_ord bi)
  cs_ordF c hc := (List.mem_append.mp hc).elim
    (fun h => List.mem_append_left _ (h1.cs_ordF c h))
    (fun h => List.mem_append_right _ (h2.cs_ordF c h))
  cs_ordB c hc := (List.mem_append.mp hc).elim
    (fun h => List.mem_append_left _ (h1.cs_ordB c h))
    (fun h => List.mem_append_right _ (h2.cs_ordB c h))
  cs_cutF c hc := (List.mem_append.mp hc).elim (h1.cs_cutF c) (h2.cs_cutF c)
  cs_cutB c hc := (List.mem_append.mp hc).elim (h1.cs_cutB c) (h2.cs_cutB c)
  cs_cut c hc := (List.mem_append.mp hc).elim (h1.cs_cut c) (h2.cs_cut c)

private theorem buildSooCost302Step_spec (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bkt : D2Bucket) (sv : V302) (g : Nat) (oSeq : List V302) (mFrac m2 : Rat)
    (gLC : List (Nat × Rat)) (endRole : Option Nat) (firstRadGf1i : List (Nat × Rat))
    {st0 : D2BuilderState}
    (acc : List Nat × List Nat × List D2CutOption × D2BuilderState) (ai : Nat)
    (hA : D2BuilderStateWF acc.2.2.2) (hExtA : D2BuilderStateExt st0 acc.2.2.2)
    (hAtA : RawAtomListsWF acc.2.2.2 acc.1 acc.2.1 acc.2.2.1) :
    let nxt := buildSooCost302Step gamMeta bktGams bkt sv g oSeq mFrac m2 gLC endRole firstRadGf1i acc ai
    D2BuilderStateWF nxt.2.2.2 ∧ D2BuilderStateExt acc.2.2.2 nxt.2.2.2 ∧
    RawAtomListsWF nxt.2.2.2 nxt.1 nxt.2.1 nxt.2.2.1 ∧
    nxt.1.length = acc.1.length + 1 ∧
    nxt.2.1.length = acc.2.1.length + 1 ∧
    nxt.2.2.1.length = acc.2.2.1.length + (if st0.e1Flag then 1 else 0) := by
  rcases acc with ⟨fAcc, bAcc, cAcc, s⟩
  dsimp only [buildSooCost302Step] at hA hExtA hAtA ⊢
  generalize hr1 : s.regFace 2 _ _ _ _ = p1
  rcases p1 with ⟨fi, s1⟩
  have h1 := D2BuilderState.regFace_spec_eq hA hr1
  dsimp only
  generalize hr2 : s1.regBnd _ _ _ _ _ _ false = p2
  rcases p2 with ⟨biO, s2⟩
  have h2 := D2BuilderState.regBnd_spec_eq h1.1 hr2
  dsimp only
  have hExt02 : D2BuilderStateExt s s2 := d2BuilderStateExt_trans h1.2.1 h2.2.1
  have he1Eq : s2.e1Flag = st0.e1Flag := hExt02.e1Flag_eq.trans hExtA.e1Flag_eq
  have hfiLt2 : fi < s2.fList.size := lt_of_lt_of_le h1.2.2 h2.2.1.f_le
  cases he1 : st0.e1Flag with
  | false =>
    have hnot : (!s2.e1Flag) = true := by rw [he1Eq, he1]; rfl
    simp only [hnot, ↓reduceIte]
    have hOne : RawAtomListsWF s2 [fi] [biO] [] :=
      ⟨fun fi' h => by simp at h; subst h; exact hfiLt2,
       fun bi' h => by simp at h; subst h; exact h2.2.2.1,
       fun bi' h => by simp at h; subst h; exact h2.2.2.2,
       (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
       (fun _ h => by cases h), (fun _ h => by cases h)⟩
    exact ⟨h2.1, hExt02, by simpa using (hAtA.mono hExt02).append hOne, by simp, by simp, by simp⟩
  | true =>
    have hnot : (!s2.e1Flag) = false := by rw [he1Eq, he1]; rfl
    simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    generalize hr3 : s2.regFace 2 _ _ _ _ = p3
    rcases p3 with ⟨fiC, s3⟩
    have h3 := D2BuilderState.regFace_spec_eq h2.1 hr3
    dsimp only
    generalize hr4 : s3.regBnd _ _ _ _ _ _ true = p4
    rcases p4 with ⟨biC, s4⟩
    have h4 := D2BuilderState.regBnd_spec_eq h3.1 hr4
    dsimp only
    have hExt24 : D2BuilderStateExt s2 s4 := d2BuilderStateExt_trans h3.2.1 h4.2.1
    have hExt04 : D2BuilderStateExt s s4 := d2BuilderStateExt_trans hExt02 hExt24
    have hOne : RawAtomListsWF s4 [fi] [biO] [⟨fi, biO, fiC, biC⟩] :=
      ⟨fun fi' h => by simp at h; subst h; exact lt_of_lt_of_le hfiLt2 hExt24.f_le,
       fun bi' h => by simp at h; subst h; exact lt_of_lt_of_le h2.2.2.1 hExt24.b_le,
       fun bi' h => by simp at h; subst h; rw [hExt24.b_eq _ h2.2.2.1]; exact h2.2.2.2,
       fun c h => by simp at h; subst h; simp,
       fun c h => by simp at h; subst h; simp,
       fun c h => by simp at h; subst h; exact lt_of_lt_of_le h3.2.2 h4.2.1.f_le,
       fun c h => by simp at h; subst h; exact h4.2.2.1,
       fun c h => by simp at h; subst h; exact h4.2.2.2⟩
    exact ⟨h4.1, hExt04, (hAtA.mono hExt04).append hOne, by simp, by simp, by simp⟩

private theorem buildSooCost302_fold_spec (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bkt : D2Bucket) (sv : V302) (g : Nat) (oSeq : List V302) (mFrac m2 : Rat)
    (gLC : List (Nat × Rat)) (endRole : Option Nat) (firstRadGf1i : List (Nat × Rat))
    {st0 : D2BuilderState}
    (xs : List Nat) (acc : List Nat × List Nat × List D2CutOption × D2BuilderState)
    (hA : D2BuilderStateWF acc.2.2.2) (hExtA : D2BuilderStateExt st0 acc.2.2.2)
    (hAtA : RawAtomListsWF acc.2.2.2 acc.1 acc.2.1 acc.2.2.1) :
    let out := xs.foldl
      (buildSooCost302Step gamMeta bktGams bkt sv g oSeq mFrac m2 gLC endRole firstRadGf1i) acc
    D2BuilderStateWF out.2.2.2 ∧ D2BuilderStateExt acc.2.2.2 out.2.2.2 ∧
    RawAtomListsWF out.2.2.2 out.1 out.2.1 out.2.2.1 ∧
    out.1.length = acc.1.length + xs.length ∧
    out.2.1.length = acc.2.1.length + xs.length ∧
    out.2.2.1.length = acc.2.2.1.length + (if st0.e1Flag then xs.length else 0) := by
  induction xs generalizing acc with
  | nil =>
    exact ⟨hA, d2BuilderStateExt_refl _, hAtA, by simp, by simp, by split_ifs <;> simp⟩
  | cons ai rest ih =>
    have hStep := buildSooCost302Step_spec gamMeta bktGams bkt sv g oSeq mFrac m2 gLC endRole
      firstRadGf1i acc ai hA hExtA hAtA
    have hRec := ih _ hStep.1 (d2BuilderStateExt_trans hExtA hStep.2.1) hStep.2.2.1
    dsimp only [List.foldl_cons]
    refine ⟨hRec.1, d2BuilderStateExt_trans hStep.2.1 hRec.2.1, hRec.2.2.1, ?_, ?_, ?_⟩
    · rw [hRec.2.2.2.1, hStep.2.2.2.1]; simp; omega
    · rw [hRec.2.2.2.2.1, hStep.2.2.2.2.1]; simp; omega
    · rw [hRec.2.2.2.2.2, hStep.2.2.2.2.2]; split_ifs <;> simp; omega

theorem buildSooCost302_spec {st0 : D2BuilderState} (hwf : D2BuilderStateWF st0)
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (sig : Sig302) (oL oR : V302) (gbp gbn : Nat) (xyOn : Bool)
    (gLC : List (Nat × Rat)) (endRole : Option Nat) (firstRadGf1i : List (Nat × Rat)) :
    let res := buildSooCost302 st0 gamMeta bktGams bkt sig oL oR gbp gbn xyOn gLC endRole firstRadGf1i
    let (sv, fs, bs, cs, stF) := res
    sv = svOf302 st0.secTag xyOn sig ∧
    D2BuilderStateWF stF ∧ D2BuilderStateExt st0 stF ∧
    RawAtomListsWF stF fs bs cs ∧
    fs.length = sig.g ∧ bs.length = sig.g ∧
    cs.length = (if st0.e1Flag then sig.g else 0) := by
  unfold buildSooCost302
  cases hg0 : (sig.g == 0) with
  | true =>
    simp only [↓reduceIte]
    have hgEq : sig.g = 0 := beq_iff_eq.mp hg0
    exact ⟨trivial, hwf, d2BuilderStateExt_refl st0, RawAtomListsWF.empty st0,
      by simp [hgEq], by simp [hgEq], by split_ifs <;> simp [hgEq]⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hRes := buildSooCost302_fold_spec gamMeta bktGams bkt (svOf302 st0.secTag xyOn sig) sig.g
      ((oL :: (List.range (sig.g - 1)).map
        (fun p => o3Label302 st0.secTag st0.keepO3Gb sig.g p sig.tp gbp gbn sig.sjt sig.pt)) ++ [oR])
      st0.mFrac (st0.mFrac * st0.mFrac) gLC endRole firstRadGf1i
      (List.range sig.g) ([], [], [], st0) hwf (d2BuilderStateExt_refl st0) (RawAtomListsWF.empty st0)
    generalize hF : (List.range sig.g).foldl
      (buildSooCost302Step gamMeta bktGams bkt (svOf302 st0.secTag xyOn sig) sig.g
        ((oL :: (List.range (sig.g - 1)).map
          (fun p => o3Label302 st0.secTag st0.keepO3Gb sig.g p sig.tp gbp gbn sig.sjt sig.pt)) ++ [oR])
        st0.mFrac (st0.mFrac * st0.mFrac) gLC endRole firstRadGf1i) ([], [], [], st0) = out at hRes ⊢
    rcases out with ⟨fs, bs, cs, stF⟩
    dsimp only at hRes ⊢
    refine ⟨trivial, hRes.1, hRes.2.1, hRes.2.2.1, ?_, ?_, ?_⟩
    · rw [hRes.2.2.2.1, List.length_range]; simp
    · rw [hRes.2.2.2.2.1, List.length_range]; simp
    · rw [hRes.2.2.2.2.2, List.length_range]; simp

theorem buildSooCost302_spec_eq {st0 : D2BuilderState} {gamMeta : Array GamMeta302}
    {bktGams : List Nat} {bkt : D2Bucket} {sig : Sig302} {oL oR : V302} {gbp gbn : Nat}
    {xyOn : Bool} {gLC : List (Nat × Rat)} {endRole : Option Nat} {firstRadGf1i : List (Nat × Rat)}
    {sv : V302} {fs bs : List Nat} {cs : List D2CutOption} {stF : D2BuilderState}
    (hwf : D2BuilderStateWF st0)
    (h : buildSooCost302 st0 gamMeta bktGams bkt sig oL oR gbp gbn xyOn gLC endRole firstRadGf1i =
      (sv, fs, bs, cs, stF)) :
    sv = svOf302 st0.secTag xyOn sig ∧
    D2BuilderStateWF stF ∧ D2BuilderStateExt st0 stF ∧
    RawAtomListsWF stF fs bs cs ∧
    fs.length = sig.g ∧ bs.length = sig.g ∧
    cs.length = (if st0.e1Flag then sig.g else 0) := by
  have hs := buildSooCost302_spec hwf gamMeta bktGams bkt sig oL oR gbp gbn xyOn gLC endRole firstRadGf1i
  rw [h] at hs; exact hs

theorem getC2_302_spec {st0 : D2BuilderState} (hwf : D2BuilderStateWF st0)
    (s1 s2 : Sig302) (oR tau : V302) (sj : Nat) (xyOn : Bool)
    (glSo1 glSo2 : List (Nat × Rat)) :
    let (fs, ies, stF) := getC2_302 st0 s1 s2 oR tau sj xyOn glSo1 glSo2
    D2BuilderStateWF stF ∧ D2BuilderStateExt st0 stF ∧
    RawAtomListsWF stF fs [] [] ∧
    (∀ ei ∈ ies, ei < stF.ieList.size) := by
  unfold getC2_302
  dsimp only
  generalize hr1 : st0.getIE _ = r1; rcases r1 with ⟨eid, st1⟩
  have h1 := D2BuilderState.getIE_spec_eq hwf hr1; dsimp only
  generalize hr2 : st1.regFace 0 _ _ _ [] = r2; rcases r2 with ⟨f1, st2⟩
  have h2 := D2BuilderState.regFace_spec_eq h1.1 hr2; dsimp only
  generalize hr3 : st2.regFace 3 _ _ _ _ = r3; rcases r3 with ⟨f2, st3⟩
  have h3 := D2BuilderState.regFace_spec_eq h2.1 hr3; dsimp only
  have hExt : D2BuilderStateExt st0 st3 :=
    d2BuilderStateExt_trans h1.2.1 (d2BuilderStateExt_trans h2.2.1 h3.2.1)
  refine ⟨h3.1, hExt, RawAtomListsWF.ofFaces st3 [f1, f2] (fun fi hfi => ?_), ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfi
    rcases hfi with rfl | rfl
    · exact lt_of_lt_of_le h2.2.2 h3.2.1.f_le
    · exact h3.2.2
  · intro ei hei
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hei
    subst hei
    exact lt_of_lt_of_le h1.2.2.1 (d2BuilderStateExt_trans h2.2.1 h3.2.1).ie_le

theorem getC2_302_spec_eq {st0 : D2BuilderState} {s1 s2 : Sig302} {oR tau : V302} {sj : Nat}
    {xyOn : Bool} {glSo1 glSo2 : List (Nat × Rat)} {fs ies : List Nat} {stF : D2BuilderState}
    (hwf : D2BuilderStateWF st0)
    (h : getC2_302 st0 s1 s2 oR tau sj xyOn glSo1 glSo2 = (fs, ies, stF)) :
    D2BuilderStateWF stF ∧ D2BuilderStateExt st0 stF ∧
    RawAtomListsWF stF fs [] [] ∧ (∀ ei ∈ ies, ei < stF.ieList.size) := by
  have hs := getC2_302_spec hwf s1 s2 oR tau sj xyOn glSo1 glSo2
  rw [h] at hs; exact hs

theorem getC4_302_spec {st0 : D2BuilderState} (hwf : D2BuilderStateWF st0)
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (s1 s2 : Sig302) (gT : Nat) (oL oR tau : V302) (sj : Nat) (xyOn : Bool)
    (gLC glSo1 glSo2 firstRad : List (Nat × Rat)) :
    let r := getC4_302 st0 gamMeta bktGams bkt s1 s2 gT oL oR tau sj xyOn gLC glSo1 glSo2 firstRad
    D2BuilderStateWF r.2.2.2.2.2 ∧ D2BuilderStateExt st0 r.2.2.2.2.2 ∧
    RawAtomListsWF r.2.2.2.2.2 r.1 r.2.1 r.2.2.1 ∧
    (∀ ei ∈ r.2.2.2.1, ei < r.2.2.2.2.2.ieList.size) ∧
    r.2.2.1.length = (if st0.e1Flag then gT else 0) := by
  unfold getC4_302
  dsimp only
  generalize hr1 : st0.getIE _ = r1; rcases r1 with ⟨eR, st1⟩
  have h1 := D2BuilderState.getIE_spec_eq hwf hr1; dsimp only
  generalize hr2 : st1.getIE _ = r2; rcases r2 with ⟨eL, st2⟩
  have h2 := D2BuilderState.getIE_spec_eq h1.1 hr2; dsimp only
  generalize hr3 : st2.getIE _ = r3; rcases r3 with ⟨e2, st3⟩
  have h3 := D2BuilderState.getIE_spec_eq h2.1 hr3; dsimp only
  generalize hr4 : st3.regFace 0 _ _ _ [] = r4; rcases r4 with ⟨fDss, st4⟩
  have h4 := D2BuilderState.regFace_spec_eq h3.1 hr4; dsimp only
  generalize hr5 : st4.regFace 4 _ _ _ [] = r5; rcases r5 with ⟨fSss, st5⟩
  have h5 := D2BuilderState.regFace_spec_eq h4.1 hr5; dsimp only
  generalize hr6 : st5.regFace 3 _ _ _ _ = r6; rcases r6 with ⟨fOL, st6⟩
  have h6 := D2BuilderState.regFace_spec_eq h5.1 hr6; dsimp only
  generalize hr7 : st6.regFace 3 _ _ _ _ = r7; rcases r7 with ⟨fOR, st7⟩
  have h7 := D2BuilderState.regFace_spec_eq h6.1 hr7; dsimp only
  generalize hr8 : buildSooCost302 st7 gamMeta bktGams bkt ⟨0, gT, 1, if st0.secTag then sj else 0, 0⟩ oL oR _ _ xyOn gLC none firstRad = r8
  rcases r8 with ⟨_, fSoo, bSoo, cSoo, st8⟩
  have h8 := buildSooCost302_spec_eq h7.1 hr8; dsimp only
  have hExt07 : D2BuilderStateExt st0 st7 :=
    d2BuilderStateExt_trans h1.2.1 (d2BuilderStateExt_trans h2.2.1
      (d2BuilderStateExt_trans h3.2.1 (d2BuilderStateExt_trans h4.2.1
        (d2BuilderStateExt_trans h5.2.1 (d2BuilderStateExt_trans h6.2.1 h7.2.1)))))
  have hExt08 : D2BuilderStateExt st0 st8 := d2BuilderStateExt_trans hExt07 h8.2.2.1
  have hBaseAt : RawAtomListsWF st8 [fDss, fSss, fOL, fOR] [] [] := by
    apply RawAtomListsWF.ofFaces
    intro fi hfi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfi
    rcases hfi with rfl | rfl | rfl | rfl
    · exact lt_of_lt_of_le h4.2.2 (d2BuilderStateExt_trans h5.2.1
        (d2BuilderStateExt_trans h6.2.1 (d2BuilderStateExt_trans h7.2.1 h8.2.2.1))).f_le
    · exact lt_of_lt_of_le h5.2.2 (d2BuilderStateExt_trans h6.2.1
        (d2BuilderStateExt_trans h7.2.1 h8.2.2.1)).f_le
    · exact lt_of_lt_of_le h6.2.2 (d2BuilderStateExt_trans h7.2.1 h8.2.2.1).f_le
    · exact lt_of_lt_of_le h7.2.2 h8.2.2.1.f_le
  refine ⟨h8.2.1, hExt08, hBaseAt.append h8.2.2.2.1, ?_, ?_⟩
  · intro ei hei
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hei
    rcases hei with rfl | rfl | rfl
    · exact lt_of_lt_of_le h1.2.2.1 (d2BuilderStateExt_trans h2.2.1
        (d2BuilderStateExt_trans h3.2.1 (d2BuilderStateExt_trans h4.2.1
          (d2BuilderStateExt_trans h5.2.1 (d2BuilderStateExt_trans h6.2.1
            (d2BuilderStateExt_trans h7.2.1 h8.2.2.1)))))).ie_le
    · exact lt_of_lt_of_le h2.2.2.1 (d2BuilderStateExt_trans h3.2.1
        (d2BuilderStateExt_trans h4.2.1 (d2BuilderStateExt_trans h5.2.1
          (d2BuilderStateExt_trans h6.2.1 (d2BuilderStateExt_trans h7.2.1 h8.2.2.1))))).ie_le
    · exact lt_of_lt_of_le h3.2.2.1 (d2BuilderStateExt_trans h4.2.1
        (d2BuilderStateExt_trans h5.2.1 (d2BuilderStateExt_trans h6.2.1
          (d2BuilderStateExt_trans h7.2.1 h8.2.2.1)))).ie_le
  · have hc8 : cSoo.length = (if st7.e1Flag then gT else 0) := h8.2.2.2.2.2.2
    rw [hc8, hExt07.e1Flag_eq]

theorem getC4_302_spec_eq {st0 : D2BuilderState} {gamMeta : Array GamMeta302}
    {bktGams : List Nat} {bkt : D2Bucket} {s1 s2 : Sig302} {gT : Nat} {oL oR tau : V302}
    {sj : Nat} {xyOn : Bool} {gLC glSo1 glSo2 firstRad : List (Nat × Rat)}
    {fs bs : List Nat} {cs : List D2CutOption} {ies : List Nat} {svs : List V302}
    {stF : D2BuilderState} (hwf : D2BuilderStateWF st0)
    (h : getC4_302 st0 gamMeta bktGams bkt s1 s2 gT oL oR tau sj xyOn gLC glSo1 glSo2 firstRad =
      (fs, bs, cs, ies, svs, stF)) :
    D2BuilderStateWF stF ∧ D2BuilderStateExt st0 stF ∧
    RawAtomListsWF stF fs bs cs ∧ (∀ ei ∈ ies, ei < stF.ieList.size) ∧
    cs.length = (if st0.e1Flag then gT else 0) := by
  have hs := getC4_302_spec hwf gamMeta bktGams bkt s1 s2 gT oL oR tau sj xyOn gLC glSo1 glSo2 firstRad
  rw [h] at hs; exact hs

private theorem getC6_302_ies_spec_eq {st0 : D2BuilderState} {sjt diag : Nat} {xyOn : Bool}
    {sv1 sv2 svA svB : V302} {e12 e1A eAB eB2 eDg : Nat} {st5 : D2BuilderState}
    (hwf : D2BuilderStateWF st0)
    (h : getC6_302_ies st0 sjt diag xyOn sv1 sv2 svA svB = (e12, e1A, eAB, eB2, eDg, st5)) :
    D2BuilderStateWF st5 ∧ D2BuilderStateExt st0 st5 ∧
    e12 < st5.ieList.size ∧ e1A < st5.ieList.size ∧ eAB < st5.ieList.size ∧
    eB2 < st5.ieList.size ∧ eDg < st5.ieList.size := by
  suffices hs : let r := getC6_302_ies st0 sjt diag xyOn sv1 sv2 svA svB
      D2BuilderStateWF r.2.2.2.2.2 ∧ D2BuilderStateExt st0 r.2.2.2.2.2 ∧
      r.1 < r.2.2.2.2.2.ieList.size ∧ r.2.1 < r.2.2.2.2.2.ieList.size ∧
      r.2.2.1 < r.2.2.2.2.2.ieList.size ∧ r.2.2.2.1 < r.2.2.2.2.2.ieList.size ∧
      r.2.2.2.2.1 < r.2.2.2.2.2.ieList.size by
    rw [h] at hs; exact hs
  unfold getC6_302_ies
  cases htie : st0.tieC6Ie with
  | true =>
    simp only [↓reduceIte]
    generalize haE : st0.getIE _ = ra; rcases ra with ⟨a, s1_⟩; have ha := D2BuilderState.getIE_spec_eq hwf haE; dsimp only
    generalize hbE : s1_.getIE _ = rb; rcases rb with ⟨b, s2_⟩; have hb := D2BuilderState.getIE_spec_eq ha.1 hbE; dsimp only
    generalize hcE : s2_.getIE _ = rc; rcases rc with ⟨c, s3_⟩; have hc := D2BuilderState.getIE_spec_eq hb.1 hcE; dsimp only
    generalize hdE : s3_.getIE _ = rd; rcases rd with ⟨d, s4_⟩; have hd := D2BuilderState.getIE_spec_eq hc.1 hdE; dsimp only
    generalize heE : s4_.getIE _ = re; rcases re with ⟨e, s5_⟩; have he := D2BuilderState.getIE_spec_eq hd.1 heE; dsimp only
    exact ⟨he.1, d2BuilderStateExt_trans ha.2.1 (d2BuilderStateExt_trans hb.2.1 (d2BuilderStateExt_trans hc.2.1 (d2BuilderStateExt_trans hd.2.1 he.2.1))),
      lt_of_lt_of_le ha.2.2.1 (d2BuilderStateExt_trans hb.2.1 (d2BuilderStateExt_trans hc.2.1 (d2BuilderStateExt_trans hd.2.1 he.2.1))).ie_le,
      lt_of_lt_of_le hb.2.2.1 (d2BuilderStateExt_trans hc.2.1 (d2BuilderStateExt_trans hd.2.1 he.2.1)).ie_le,
      lt_of_lt_of_le hc.2.2.1 (d2BuilderStateExt_trans hd.2.1 he.2.1).ie_le,
      lt_of_lt_of_le hd.2.2.1 he.2.1.ie_le, he.2.2.1⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    generalize haE : st0.getIE _ = ra; rcases ra with ⟨a, s1_⟩; have ha := D2BuilderState.getIE_spec_eq hwf haE; dsimp only
    generalize hbE : s1_.getIE _ = rb; rcases rb with ⟨b, s2_⟩; have hb := D2BuilderState.getIE_spec_eq ha.1 hbE; dsimp only
    generalize hcE : s2_.getIE _ = rc; rcases rc with ⟨c, s3_⟩; have hc := D2BuilderState.getIE_spec_eq hb.1 hcE; dsimp only
    generalize hdE : s3_.getIE _ = rd; rcases rd with ⟨d, s4_⟩; have hd := D2BuilderState.getIE_spec_eq hc.1 hdE; dsimp only
    generalize heE : s4_.getIE _ = re; rcases re with ⟨e, s5_⟩; have he := D2BuilderState.getIE_spec_eq hd.1 heE; dsimp only
    exact ⟨he.1, d2BuilderStateExt_trans ha.2.1 (d2BuilderStateExt_trans hb.2.1 (d2BuilderStateExt_trans hc.2.1 (d2BuilderStateExt_trans hd.2.1 he.2.1))),
      lt_of_lt_of_le ha.2.2.1 (d2BuilderStateExt_trans hb.2.1 (d2BuilderStateExt_trans hc.2.1 (d2BuilderStateExt_trans hd.2.1 he.2.1))).ie_le,
      lt_of_lt_of_le hb.2.2.1 (d2BuilderStateExt_trans hc.2.1 (d2BuilderStateExt_trans hd.2.1 he.2.1)).ie_le,
      lt_of_lt_of_le hc.2.2.1 (d2BuilderStateExt_trans hd.2.1 he.2.1).ie_le,
      lt_of_lt_of_le hd.2.2.1 he.2.1.ie_le, he.2.2.1⟩

private theorem getC6_302_diag_spec_eq {st6 : D2BuilderState} {diag : Nat}
    {sv1 sv2 svA svB : V302} {e12 e1A eAB eB2 eDg fS1 fS2 : Nat} {st8 : D2BuilderState}
    (hwf : D2BuilderStateWF st6)
    (h : getC6_302_diag st6 diag sv1 sv2 svA svB e12 e1A eAB eB2 eDg = (fS1, fS2, st8)) :
    D2BuilderStateWF st8 ∧ D2BuilderStateExt st6 st8 ∧
    fS1 < st8.fList.size ∧ fS2 < st8.fList.size := by
  suffices hs : let r := getC6_302_diag st6 diag sv1 sv2 svA svB e12 e1A eAB eB2 eDg
      D2BuilderStateWF r.2.2 ∧ D2BuilderStateExt st6 r.2.2 ∧
      r.1 < r.2.2.fList.size ∧ r.2.1 < r.2.2.fList.size by
    rw [h] at hs; exact hs
  unfold getC6_302_diag
  cases hd0 : (diag == 0) with
  | true =>
    simp only [↓reduceIte]
    generalize h7E : st6.regFace 4 _ _ _ [] = r7; rcases r7 with ⟨fa, s7⟩; have h7 := D2BuilderState.regFace_spec_eq hwf h7E; dsimp only
    generalize h8E : s7.regFace 4 _ _ _ [] = r8; rcases r8 with ⟨fb, s8⟩; have h8 := D2BuilderState.regFace_spec_eq h7.1 h8E; dsimp only
    exact ⟨h8.1, d2BuilderStateExt_trans h7.2.1 h8.2.1, lt_of_lt_of_le h7.2.2 h8.2.1.f_le, h8.2.2⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    generalize h7E : st6.regFace 4 _ _ _ [] = r7; rcases r7 with ⟨fa, s7⟩; have h7 := D2BuilderState.regFace_spec_eq hwf h7E; dsimp only
    generalize h8E : s7.regFace 4 _ _ _ [] = r8; rcases r8 with ⟨fb, s8⟩; have h8 := D2BuilderState.regFace_spec_eq h7.1 h8E; dsimp only
    exact ⟨h8.1, d2BuilderStateExt_trans h7.2.1 h8.2.1, lt_of_lt_of_le h7.2.2 h8.2.1.f_le, h8.2.2⟩

theorem getC6_302_spec {st0 : D2BuilderState} (hwf : D2BuilderStateWF st0)
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (s1 s2 : Sig302) (gA gB diag : Nat) (oL oM oR tau : V302) (sj : Nat) (xyOn : Bool)
    (gLC glSo1 glSo2 firstRad : List (Nat × Rat)) :
    let (fs, bs, cs, ies, _, stF) :=
      getC6_302 st0 gamMeta bktGams bkt s1 s2 gA gB diag oL oM oR tau sj xyOn gLC glSo1 glSo2 firstRad
    D2BuilderStateWF stF ∧ D2BuilderStateExt st0 stF ∧
    RawAtomListsWF stF fs bs cs ∧
    (∀ ei ∈ ies, ei < stF.ieList.size) ∧
    cs.length = (if st0.e1Flag then gA + gB else 0) := by
  unfold getC6_302
  dsimp only
  generalize hr5 : getC6_302_ies st0 _ diag xyOn _ _ _ _ = r5; rcases r5 with ⟨e12, e1A, eAB, eB2, eDg, st5⟩
  have h5 := getC6_302_ies_spec_eq hwf hr5; dsimp only
  generalize hr6 : st5.regFace 0 _ _ _ [] = r6; rcases r6 with ⟨fDss, st6⟩
  have h6 := D2BuilderState.regFace_spec_eq h5.1 hr6; dsimp only
  generalize hr8 : getC6_302_diag st6 diag _ _ _ _ e12 e1A eAB eB2 eDg = r8; rcases r8 with ⟨fS1, fS2, st8⟩
  have h8 := getC6_302_diag_spec_eq h6.1 hr8; dsimp only
  generalize hr9 : st8.regFace 3 _ _ _ _ = r9; rcases r9 with ⟨fOL, st9⟩
  have h9 := D2BuilderState.regFace_spec_eq h8.1 hr9; dsimp only
  generalize hr10 : st9.regFace 3 _ _ _ [] = r10; rcases r10 with ⟨fOM, st10⟩
  have h10 := D2BuilderState.regFace_spec_eq h9.1 hr10; dsimp only
  generalize hr11 : st10.regFace 3 _ _ _ _ = r11; rcases r11 with ⟨fOR, st11⟩
  have h11 := D2BuilderState.regFace_spec_eq h10.1 hr11; dsimp only
  generalize hr12 : buildSooCost302 st11 gamMeta bktGams bkt _ oL oM _ _ xyOn gLC none _ = r12
  rcases r12 with ⟨_, fA, bA, cA, st12⟩
  have h12 := buildSooCost302_spec_eq h11.1 hr12; dsimp only
  generalize hr13 : buildSooCost302 st12 gamMeta bktGams bkt _ oM oR _ _ xyOn gLC none _ = r13
  rcases r13 with ⟨_, fB, bB, cB, st13⟩
  have h13 := buildSooCost302_spec_eq h12.2.1 hr13; dsimp only
  have hExt5_11 : D2BuilderStateExt st5 st11 :=
    d2BuilderStateExt_trans h6.2.1 (d2BuilderStateExt_trans h8.2.1
      (d2BuilderStateExt_trans h9.2.1 (d2BuilderStateExt_trans h10.2.1 h11.2.1)))
  have hExt0_11 : D2BuilderStateExt st0 st11 := d2BuilderStateExt_trans h5.2.1 hExt5_11
  have hExt11_13 : D2BuilderStateExt st11 st13 := d2BuilderStateExt_trans h12.2.2.1 h13.2.2.1
  have hExt0_13 : D2BuilderStateExt st0 st13 := d2BuilderStateExt_trans hExt0_11 hExt11_13
  have hBaseAt : RawAtomListsWF st13 [fDss, fS1, fS2, fOL, fOM, fOR] [] [] := by
    apply RawAtomListsWF.ofFaces
    intro fi hfi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfi
    rcases hfi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact lt_of_lt_of_le h6.2.2 (d2BuilderStateExt_trans h8.2.1
        (d2BuilderStateExt_trans h9.2.1 (d2BuilderStateExt_trans h10.2.1
          (d2BuilderStateExt_trans h11.2.1 hExt11_13)))).f_le
    · exact lt_of_lt_of_le h8.2.2.1 (d2BuilderStateExt_trans h9.2.1
        (d2BuilderStateExt_trans h10.2.1 (d2BuilderStateExt_trans h11.2.1 hExt11_13))).f_le
    · exact lt_of_lt_of_le h8.2.2.2 (d2BuilderStateExt_trans h9.2.1
        (d2BuilderStateExt_trans h10.2.1 (d2BuilderStateExt_trans h11.2.1 hExt11_13))).f_le
    · exact lt_of_lt_of_le h9.2.2 (d2BuilderStateExt_trans h10.2.1
        (d2BuilderStateExt_trans h11.2.1 hExt11_13)).f_le
    · exact lt_of_lt_of_le h10.2.2 (d2BuilderStateExt_trans h11.2.1 hExt11_13).f_le
    · exact lt_of_lt_of_le h11.2.2 hExt11_13.f_le
  have hABAt : RawAtomListsWF st13 (fA ++ fB) (bA ++ bB) (cA ++ cB) :=
    (h12.2.2.2.1.mono h13.2.2.1).append h13.2.2.2.1
  refine ⟨h13.2.1, hExt0_13, ?_, ?_, ?_⟩
  · simpa [List.append_assoc] using hBaseAt.append hABAt
  · intro ei hei
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hei
    have hIeLe : st5.ieList.size ≤ st13.ieList.size :=
      (d2BuilderStateExt_trans hExt5_11 hExt11_13).ie_le
    rcases hei with rfl | rfl | rfl | rfl | rfl
    · exact lt_of_lt_of_le h5.2.2.1 hIeLe
    · exact lt_of_lt_of_le h5.2.2.2.1 hIeLe
    · exact lt_of_lt_of_le h5.2.2.2.2.1 hIeLe
    · exact lt_of_lt_of_le h5.2.2.2.2.2.1 hIeLe
    · exact lt_of_lt_of_le h5.2.2.2.2.2.2 hIeLe
  · have hcA : cA.length = (if st11.e1Flag then gA else 0) := h12.2.2.2.2.2.2
    have hcB : cB.length = (if st12.e1Flag then gB else 0) := h13.2.2.2.2.2.2
    rw [List.length_append, hcA, hcB, h12.2.2.1.e1Flag_eq, hExt0_11.e1Flag_eq]
    split_ifs <;> simp

theorem getC6_302_spec_eq {st0 : D2BuilderState} {gamMeta : Array GamMeta302}
    {bktGams : List Nat} {bkt : D2Bucket} {s1 s2 : Sig302} {gA gB diag : Nat}
    {oL oM oR tau : V302} {sj : Nat} {xyOn : Bool} {gLC glSo1 glSo2 firstRad : List (Nat × Rat)}
    {fs bs : List Nat} {cs : List D2CutOption} {ies : List Nat} {svs : List V302}
    {stF : D2BuilderState} (hwf : D2BuilderStateWF st0)
    (h : getC6_302 st0 gamMeta bktGams bkt s1 s2 gA gB diag oL oM oR tau sj xyOn gLC glSo1 glSo2 firstRad =
      (fs, bs, cs, ies, svs, stF)) :
    D2BuilderStateWF stF ∧ D2BuilderStateExt st0 stF ∧
    RawAtomListsWF stF fs bs cs ∧ (∀ ei ∈ ies, ei < stF.ieList.size) ∧
    cs.length = (if st0.e1Flag then gA + gB else 0) := by
  have hs := getC6_302_spec hwf gamMeta bktGams bkt s1 s2 gA gB diag oL oM oR tau sj xyOn gLC glSo1 glSo2 firstRad
  rw [h] at hs; exact hs

/-! ### Sector Choice Sequences & `buildOneSector302Exact` Completeness -/

/-- One step choice in the canonical `d = 2` sector automaton. -/
inductive D2SectorChoiceKind where
  | c2
  | c4 (gT : Nat)
  | c6 (diag : Bool) (gA gB : Nat)
  deriving DecidableEq

/-- Convert `D2SectorChoiceKind` to `D2BlockKind`. -/
def D2SectorChoiceKind.toBlockKind : D2SectorChoiceKind → D2BlockKind
  | .c2 => .c2
  | .c4 _ => .c4
  | .c6 diag _ _ => .c6 diag

/-- Ear-vertex delta of a choice step. -/
def D2SectorChoiceKind.earDelta : D2SectorChoiceKind → Nat
  | .c2 => 0
  | .c4 _ => 1
  | .c6 _ _ _ => 2

/-- Pocket outer-edge delta of a choice step. -/
def D2SectorChoiceKind.lDelta : D2SectorChoiceKind → Nat
  | .c2 => 0
  | .c4 gT => gT
  | .c6 _ gA gB => gA + gB

/-- One complete step input `(gNext, kind)` for sector step `t < aj`. -/
structure D2SectorStepInput where
  gNext : Nat
  kind : D2SectorChoiceKind
  deriving DecidableEq

/-- Ear count accumulated over a list of sector steps. -/
def sectorStepsEars (steps : List D2SectorStepInput) : Nat :=
  (steps.map fun st => st.kind.earDelta).sum

/-- Outer boundary edge count accumulated over a sector step sequence of length `aj`:
every step `t < aj - 1` adds `gNext + kind.lDelta`; the last step `t = aj - 1` adds `kind.lDelta`. -/
def sectorStepsOuter (aj : Nat) (steps : List D2SectorStepInput) (t0 : Nat := 0) : Nat :=
  match steps with
  | [] => 0
  | st :: rest =>
    (if t0 < aj - 1 then st.gNext else 0) + st.kind.lDelta + sectorStepsOuter aj rest (t0 + 1)

/-- Whether any internal core vertex or pocket tip in `steps` achieves fan degree `≥ gmm`. -/
def sectorStepsHasH3 (gmm aj : Nat) (steps : List D2SectorStepInput) (t0 : Nat := 0) : Bool :=
  match steps with
  | [] => false
  | st :: rest =>
    let vH3 := decide (t0 < aj - 1) && decide (gmm ≤ st.gNext)
    let bH3 := match st.kind with
      | .c2 => false
      | .c4 gT => decide (gmm ≤ gT)
      | .c6 _ gA gB => decide (gmm ≤ gA) || decide (gmm ≤ gB)
    vH3 || bH3 || sectorStepsHasH3 gmm aj rest (t0 + 1)

/-- Legality predicate for a sector step sequence matching header `hd` and bucket parameters
`(eTot, aj, Lj)`. -/
structure D2SectorChoiceValid (hd : K302FullHdr) (eTot aj Lj : Nat)
    (sStart sEnd : Sig302) (steps : List D2SectorStepInput) : Prop where
  len_eq : steps.length = aj
  aj_ge_two : 2 ≤ aj
  gNext_le : ∀ t (ht : t < aj), t < aj - 1 → (steps[t]'(len_eq ▸ ht)).gNext ≤ hd.gmc
  kind_ok : ∀ t (ht : t < aj),
    let st := steps[t]'(len_eq ▸ ht)
    match st.kind with
    | .c2 =>
      let prevG := if t = 0 then sStart.g else (steps[t - 1]'(by omega)).gNext
      let prevXb := if t = 0 then sStart.xb else 0
      let nxtG := if t < aj - 1 then st.gNext else sEnd.g
      let nxtXb := if t < aj - 1 then 0 else sEnd.xb
      ¬(hd.fc200 = true ∧ prevXb = 0 ∧ nxtXb = 0 ∧ prevG = 0 ∧ nxtG = 0)
    | .c4 gT => hd.ac4 = true ∧ 1 ≤ gT ∧ gT ≤ hd.gmt
    | .c6 _ gA gB => hd.ac6 = true ∧ gA ≤ hd.gmt ∧ gB ≤ hd.gmt
  ears_le : sectorStepsEars steps ≤ eTot
  outer_eq : sectorStepsOuter aj steps 0 = Lj

private theorem sectorSteps_split (aj : Nat) (steps : List D2SectorStepInput) (t : Nat) :
    sectorStepsEars steps = sectorStepsEars (steps.take t) + sectorStepsEars (steps.drop t) ∧
    sectorStepsOuter aj steps 0 =
      sectorStepsOuter aj (steps.take t) 0 + sectorStepsOuter aj (steps.drop t) t := by
  suffices hGen : ∀ (k : Nat) (xs : List D2SectorStepInput) (t0 : Nat),
      sectorStepsEars xs = sectorStepsEars (xs.take k) + sectorStepsEars (xs.drop k) ∧
      sectorStepsOuter aj xs t0 =
        sectorStepsOuter aj (xs.take k) t0 + sectorStepsOuter aj (xs.drop k) (t0 + min k xs.length) by
    have h := hGen t steps 0
    by_cases hle : t ≤ steps.length
    · simpa [Nat.min_eq_left hle] using h
    · have hgt : steps.length ≤ t := Nat.le_of_not_ge hle
      have hdrop : steps.drop t = [] := List.drop_eq_nil_of_le hgt
      have htake : steps.take t = steps := List.take_of_length_le hgt
      simp [hdrop, htake, sectorStepsEars, sectorStepsOuter]
  intro k
  induction k with
  | zero => intro xs t0; simp [sectorStepsEars, sectorStepsOuter]
  | succ k ih =>
    intro xs t0
    cases xs with
    | nil => simp [sectorStepsEars, sectorStepsOuter]
    | cons x xt =>
      have hrec := ih xt (t0 + 1)
      have hmin : t0 + min (k + 1) (xt.length + 1) = (t0 + 1) + min k xt.length := by omega
      constructor
      · simp only [List.take_succ_cons, List.drop_succ_cons, sectorStepsEars,
          List.map_cons, List.sum_cons] at hrec ⊢
        omega
      · simp only [List.take_succ_cons, List.drop_succ_cons, sectorStepsOuter, List.length_cons,
          hmin] at hrec ⊢
        omega

private theorem sectorSteps_suffix_bounds {hd : K302FullHdr} {eTot aj Lj : Nat}
    {sStart sEnd : Sig302} {steps : List D2SectorStepInput}
    (hv : D2SectorChoiceValid hd eTot aj Lj sStart sEnd steps) (k : Nat) (hk : k ≤ aj) :
    let sMaxEff := if hd.ac6 then 2 else if hd.ac4 then 1 else 0
    let remVerts := if aj ≥ k + 1 then aj - 1 - k else 0
    let remEdges := aj - k
    sectorStepsEars (steps.drop k) ≤ remEdges * sMaxEff ∧
    sectorStepsOuter aj (steps.drop k) k ≤
      remVerts * hd.gmc + sectorStepsEars (steps.drop k) * hd.gmt := by
  intro sMaxEff
  have hStepBound : ∀ t (ht : t < aj),
      let st := steps[t]'(hv.len_eq ▸ ht)
      st.kind.earDelta ≤ sMaxEff ∧ st.kind.lDelta ≤ st.kind.earDelta * hd.gmt := by
    intro t ht
    have hok := hv.kind_ok t ht
    dsimp only at hok ⊢
    cases hkd : (steps[t]'(hv.len_eq ▸ ht)).kind with
    | c2 => simp [D2SectorChoiceKind.earDelta, D2SectorChoiceKind.lDelta]
    | c4 gT =>
      rw [hkd] at hok
      simp only [D2SectorChoiceKind.earDelta, D2SectorChoiceKind.lDelta, one_mul]
      refine ⟨?_, hok.2.2⟩
      dsimp only [sMaxEff]; split_ifs with h6 h4 <;> simp_all
    | c6 diag gA gB =>
      rw [hkd] at hok
      simp only [D2SectorChoiceKind.earDelta, D2SectorChoiceKind.lDelta]
      refine ⟨?_, by omega⟩
      dsimp only [sMaxEff]; simp [hok.1]
  induction hrem : aj - k generalizing k with
  | zero =>
    have hge : steps.length ≤ k := by rw [hv.len_eq]; omega
    have hnil : steps.drop k = [] := List.drop_eq_nil_of_le hge
    simp [hnil, sectorStepsEars, sectorStepsOuter]
  | succ m ih =>
    have hkLt : k < aj := by omega
    have hkSteps : k < steps.length := hv.len_eq ▸ hkLt
    have hdrop : steps.drop k = steps[k]'hkSteps :: steps.drop (k + 1) :=
      List.drop_eq_getElem_cons hkSteps
    have hrec := ih (k + 1) (by omega) (by omega)
    have hsb := hStepBound k hkLt
    rw [hdrop]
    simp only [sectorStepsEars, List.map_cons, List.sum_cons, sectorStepsOuter]
    constructor
    · rw [Nat.add_mul, one_mul]
      have hrec1 : (List.map (fun st => st.kind.earDelta) (steps.drop (k + 1))).sum ≤ m * sMaxEff := hrec.1
      have hsb1 : (steps[k]'hkSteps).kind.earDelta ≤ sMaxEff := hsb.1
      omega
    · by_cases hlt1 : k < aj - 1
      · have hgN := hv.gNext_le k hkLt hlt1
        have hrv1 : (if aj ≥ k + 1 then aj - 1 - k else 0) =
            (if aj ≥ k + 1 + 1 then aj - 1 - (k + 1) else 0) + 1 := by
          split_ifs <;> omega
        simp only [hlt1, ↓reduceIte, hrv1]
        rw [Nat.add_mul, one_mul, Nat.add_mul]
        have h1 : (steps[k]'hkSteps).kind.lDelta ≤ (steps[k]'hkSteps).kind.earDelta * hd.gmt := hsb.2
        have h2 : sectorStepsOuter aj (steps.drop (k + 1)) (k + 1) ≤
            (if aj ≥ k + 1 + 1 then aj - 1 - (k + 1) else 0) * hd.gmc +
              (List.map (fun st => st.kind.earDelta) (steps.drop (k + 1))).sum * hd.gmt := hrec.2
        omega
      · have hrv0 : (if aj ≥ k + 1 then aj - 1 - k else 0) = 0 := by split_ifs <;> omega
        have hrv1 : (if aj ≥ k + 1 + 1 then aj - 1 - (k + 1) else 0) = 0 := by split_ifs <;> omega
        simp only [hlt1, ↓reduceIte, hrv0, hrv1, zero_mul, Nat.zero_add] at hrec ⊢
        rw [Nat.add_mul]
        have h1 : (steps[k]'hkSteps).kind.lDelta ≤ (steps[k]'hkSteps).kind.earDelta * hd.gmt := hsb.2
        have h2 : sectorStepsOuter aj (steps.drop (k + 1)) (k + 1) ≤
            (List.map (fun st => st.kind.earDelta) (steps.drop (k + 1))).sum * hd.gmt := hrec.2
        omega

/-- Well-formedness of a single `D2RawTrans` against node array `nds` and builder state `st`. -/
structure RawTransWF (allowC4 allowC6 : Bool) (nds : Array D2NdKey2) (st : D2BuilderState)
    (tr : D2RawTrans) : Prop where
  src_lt_dst : tr.src < tr.dst
  dst_lt : tr.dst < nds.size
  de_eq : tr.de = blockEarDelta tr.bk
  eCur_eq : (nds.getD tr.dst default).eCur = (nds.getD tr.src default).eCur + tr.de
  bk_ok : match tr.bk with | .c2 => true | .c4 => allowC4 | .c6 _ => allowC6
  atoms_wf : RawAtomListsWF st tr.fs.toList tr.bs.toList tr.cs.toList

theorem RawTransWF.mono {allowC4 allowC6 : Bool} {nds1 nds2 : Array D2NdKey2}
    {st1 st2 : D2BuilderState} {tr : D2RawTrans}
    (h : RawTransWF allowC4 allowC6 nds1 st1 tr)
    (hNdsLe : nds1.size ≤ nds2.size)
    (hNdsEq : ∀ i < nds1.size, nds2.getD i default = nds1.getD i default)
    (hStExt : D2BuilderStateExt st1 st2) :
    RawTransWF allowC4 allowC6 nds2 st2 tr where
  src_lt_dst := h.src_lt_dst
  dst_lt := lt_of_lt_of_le h.dst_lt hNdsLe
  de_eq := h.de_eq
  eCur_eq := by
    rw [hNdsEq tr.dst h.dst_lt, hNdsEq tr.src (lt_trans h.src_lt_dst h.dst_lt)]
    exact h.eCur_eq
  bk_ok := h.bk_ok
  atoms_wf := h.atoms_wf.mono hStExt

/-- Invariant maintained across all inner folds inside layer `t` of `buildOneSector302Exact`. -/
structure SectorLayerInv (allowC4 allowC6 : Bool) (st0 : D2BuilderState) (t : Nat)
    (nBefore : Nat) (acc : SectorBuildAcc) : Prop where
  st_wf : D2BuilderStateWF acc.2.2.2.2.2.2
  st_ext : D2BuilderStateExt st0 acc.2.2.2.2.2.2
  mp_wf : K2MapFullWF acc.2.2.1
  mp_val : ∀ k id, acc.2.2.1.find? k = some id →
    id < acc.1.size ∧ acc.1.getD id default = k
  mp_inv : ∀ i < acc.1.size, acc.2.2.1.find? (acc.1.getD i default) = some i
  vmp_wf : K2MapFullWF acc.2.2.2.1
  vmp_val : ∀ v id, acc.2.2.2.1.find? v = some id →
    id < acc.2.2.2.2.1.size ∧ acc.2.2.2.2.1.getD id default = v
  nBefore_le : nBefore ≤ acc.1.size
  pre_step_le : ∀ i < nBefore, (acc.1.getD i default).stepT ≤ t
  post_step_eq : ∀ i, nBefore ≤ i → i < acc.1.size →
    (acc.1.getD i default).stepT = t + 1 ∧ i ∈ acc.2.2.2.2.2.1.toList
  nxt_mem_valid : ∀ id ∈ acc.2.2.2.2.2.1.toList,
    nBefore ≤ id ∧ id < acc.1.size ∧ (acc.1.getD id default).stepT = t + 1
  trs_wf : ∀ tr ∈ acc.2.1.toList, RawTransWF allowC4 allowC6 acc.1 acc.2.2.2.2.2.2 tr

/-- Extension relation between two states of `SectorBuildAcc` inside a layer. -/
structure SectorAccExt (a1 a2 : SectorBuildAcc) : Prop where
  nds_le : a1.1.size ≤ a2.1.size
  nds_eq : ∀ i < a1.1.size, a2.1.getD i default = a1.1.getD i default
  trs_le : a1.2.1.size ≤ a2.2.1.size
  trs_sub : IsSubseq a1.2.1.toList a2.2.1.toList
  vlist_le : a1.2.2.2.2.1.size ≤ a2.2.2.2.2.1.size
  vlist_eq : ∀ i < a1.2.2.2.2.1.size, a2.2.2.2.2.1.getD i default = a1.2.2.2.2.1.getD i default
  nxt_sub : ∀ id ∈ a1.2.2.2.2.2.1.toList, id ∈ a2.2.2.2.2.2.1.toList
  st_ext : D2BuilderStateExt a1.2.2.2.2.2.2 a2.2.2.2.2.2.2

theorem sectorAccExt_refl (a : SectorBuildAcc) : SectorAccExt a a :=
  ⟨le_rfl, fun _ _ => rfl, le_rfl, isSubseq_refl _, le_rfl, fun _ _ => rfl,
   fun _ h => h, d2BuilderStateExt_refl _⟩

theorem sectorAccExt_trans {a1 a2 a3 : SectorBuildAcc}
    (h12 : SectorAccExt a1 a2) (h23 : SectorAccExt a2 a3) : SectorAccExt a1 a3 where
  nds_le := h12.nds_le.trans h23.nds_le
  nds_eq i hi := (h23.nds_eq i (lt_of_lt_of_le hi h12.nds_le)).trans (h12.nds_eq i hi)
  trs_le := h12.trs_le.trans h23.trs_le
  trs_sub := isSubseq_trans h12.trs_sub h23.trs_sub
  vlist_le := h12.vlist_le.trans h23.vlist_le
  vlist_eq i hi := (h23.vlist_eq i (lt_of_lt_of_le hi h12.vlist_le)).trans (h12.vlist_eq i hi)
  nxt_sub id hid := h23.nxt_sub id (h12.nxt_sub id hid)
  st_ext := d2BuilderStateExt_trans h12.st_ext h23.st_ext

private theorem isSubseq_push_right {α : Type _} (a : Array α) (x : α) :
    IsSubseq a.toList (a.push x).toList := by
  rw [Array.toList_push]
  exact isSubseq_append_right [x] (isSubseq_refl a.toList)

private theorem internV302_spec {vm : K2Map V302 Nat} {vl : Array V302}
    (hwf : K2MapFullWF vm)
    (hval : ∀ v id, vm.find? v = some id → id < vl.size ∧ vl.getD id default = v)
    (v : V302) :
    let (id, vm', vl') := internV302 vm vl v
    K2MapFullWF vm' ∧
    (∀ v' id', vm'.find? v' = some id' → id' < vl'.size ∧ vl'.getD id' default = v') ∧
    vl.size ≤ vl'.size ∧ (∀ i < vl.size, vl'.getD i default = vl.getD i default) ∧
    id < vl'.size ∧ vl'.getD id default = v := by
  unfold internV302
  cases hf : vm.find? v with
  | some id =>
    have hv := hval v id hf
    exact ⟨hwf, hval, le_rfl, fun _ _ => rfl, hv.1, hv.2⟩
  | none =>
    refine ⟨(k2Map_insert_fullWF hwf v vl.size).1, ?_, by simp,
      fun i hi => array_getD_push_lt _ _ hi default, by simp, array_getD_push_eq _ _ default⟩
    intro v' id' hfind
    rw [k2Map_insert_find? hwf] at hfind
    by_cases hveq : v' = v
    · subst hveq
      simp only [↓reduceIte, Option.some.injEq] at hfind
      subst hfind
      exact ⟨by simp, array_getD_push_eq _ _ default⟩
    · simp only [hveq, ↓reduceIte] at hfind
      have hv := hval v' id' hfind
      exact ⟨by simp; omega, by rw [array_getD_push_lt _ _ hv.1, hv.2]⟩

private theorem internN302_spec {mp : K2Map D2NdKey2 Nat} {nds : Array D2NdKey2}
    (hwf : K2MapFullWF mp)
    (hval : ∀ k id, mp.find? k = some id → id < nds.size ∧ nds.getD id default = k)
    (hinv : ∀ i < nds.size, mp.find? (nds.getD i default) = some i)
    (k : D2NdKey2) :
    let (id, isNew, mp', nds') := internN302 mp nds k
    K2MapFullWF mp' ∧
    (∀ k' id', mp'.find? k' = some id' → id' < nds'.size ∧ nds'.getD id' default = k') ∧
    (∀ i < nds'.size, mp'.find? (nds'.getD i default) = some i) ∧
    nds.size ≤ nds'.size ∧ (∀ i < nds.size, nds'.getD i default = nds.getD i default) ∧
    id < nds'.size ∧ nds'.getD id default = k ∧
    (isNew = true → id = nds.size ∧ nds' = nds.push k) ∧
    (isNew = false → id < nds.size ∧ nds' = nds) := by
  unfold internN302
  cases hf : mp.find? k with
  | some id =>
    have hv := hval k id hf
    exact ⟨hwf, hval, hinv, le_rfl, fun _ _ => rfl, hv.1, hv.2,
      (fun h => by cases h), fun _ => ⟨hv.1, rfl⟩⟩
  | none =>
    refine ⟨(k2Map_insert_fullWF hwf k nds.size).1, ?_, ?_, by simp,
      fun i hi => array_getD_push_lt _ _ hi default, by simp, array_getD_push_eq _ _ default,
      fun _ => ⟨rfl, rfl⟩, (fun h => by cases h)⟩
    · intro k' id' hfind
      rw [k2Map_insert_find? hwf] at hfind
      by_cases hkeq : k' = k
      · subst hkeq
        simp only [↓reduceIte, Option.some.injEq] at hfind
        subst hfind
        exact ⟨by simp, array_getD_push_eq _ _ default⟩
      · simp only [hkeq, ↓reduceIte] at hfind
        have hv := hval k' id' hfind
        exact ⟨by simp; omega, by rw [array_getD_push_lt _ _ hv.1, hv.2]⟩
    · intro i hi
      rw [Array.size_push] at hi
      rw [k2Map_insert_find? hwf]
      by_cases hil : i < nds.size
      · rw [array_getD_push_lt _ _ hil default]
        have hne : nds.getD i default ≠ k := by
          intro heq
          have h1 := hinv i hil
          rw [heq, hf] at h1
          cases h1
        simp only [hne, ↓reduceIte, hinv i hil]
      · have hieq : i = nds.size := by omega
        subst hieq
        rw [array_getD_push_eq]
        simp

/-- Exact preservation & transition-emission specification of `emitCand302`. -/
theorem emitCand302_spec {allowC4 allowC6 : Bool} {st0 : D2BuilderState}
    {gamMeta : Array GamMeta302} {bktGams : List Nat} {bkt : D2Bucket}
    {aj t srcId lCur eCur nBefore : Nat} {nd : D2NdKey2} {sCur sNxt : Sig302} {prevOV : V302}
    {xyOn : Bool} {gLC radScur : List (Nat × Rat)} {gAddV : Nat} {h3V : Bool}
    {acc : SectorBuildAcc}
    {bk : D2BlockKind} {de dl : Nat} {oBlkL oBlkR : V302}
    {oRG oRT oLG oLT : Nat} {fb bb : List Nat} {cb : List D2CutOption}
    {ieb : List Nat} {svb : List V302} {h3B : Bool}
    (htLt : t < aj)
    (hInv : SectorLayerInv allowC4 allowC6 st0 t nBefore acc)
    (hSrcLt : srcId < nBefore)
    (hNdEq : nd = acc.1.getD srcId default)
    (hECurEq : eCur = nd.eCur)
    (hDeEq : de = blockEarDelta bk)
    (hBkOk : (match bk with | .c2 => true | .c4 => allowC4 | .c6 _ => allowC6) = true)
    (hAtWF : RawAtomListsWF acc.2.2.2.2.2.2 fb bb cb) :
    let out := emitCand302 gamMeta bktGams bkt aj t srcId lCur eCur nd sCur sNxt prevOV
      xyOn gLC radScur gAddV h3V acc bk de dl oBlkL oBlkR oRG oRT oLG oLT fb bb cb ieb svb h3B
    SectorLayerInv allowC4 allowC6 st0 t nBefore out ∧
    SectorAccExt acc out ∧
    ∃ tr, out.2.1 = acc.2.1.push tr ∧
      tr.src = srcId ∧ tr.bk = bk ∧ tr.de = de ∧
      tr.dst ∈ out.2.2.2.2.2.1.toList ∧
      (out.1.getD tr.dst default).eCur = eCur + de ∧
      (out.1.getD tr.dst default).h3 =
        (if t == aj - 1 then st0.hasH3 && (nd.h3 || h3V || h3B) else nd.h3 || h3V || h3B) ∧
      (if t == aj - 1 then
        out.1.getD tr.dst default =
          ⟨aj, 2, 0, eCur + de, ⟨0, 0, 0, 0, 0⟩, 0, 0,
           if t == 0 then oRG else nd.foG, if t == 0 then oRT else nd.foT,
           oLG, oLT, st0.hasH3 && (nd.h3 || h3V || h3B)⟩
       else
        (out.1.getD tr.dst default).stepT = t + 1 ∧
        (out.1.getD tr.dst default).lCur = lCur + gAddV + dl ∧
        (out.1.getD tr.dst default).sig = sNxt ∧
        out.2.2.2.2.1.getD (out.1.getD tr.dst default).prevOId default = oBlkR ∧
        (out.1.getD tr.dst default).prevG = oLG ∧
        (out.1.getD tr.dst default).foG = (if t == 0 then oRG else nd.foG) ∧
        (out.1.getD tr.dst default).foT = (if t == 0 then oRT else nd.foT)) ∧
      tr.cs.size = cb.length + (if t > 0 && st0.e1Flag then sCur.g else 0) := by
  rcases acc with ⟨nX, tX, mX, vmX, vlX, nxX, stX⟩
  unfold emitCand302
  dsimp only at hInv hNdEq hAtWF ⊢
  -- Analyze the `t > 0` `buildSooCost302` branch cleanly
  have hSoo :
      let rS := if t > 0 then
        let (_, fsC, bsC, csC, stC) := buildSooCost302 stX gamMeta bktGams bkt sCur prevOV oBlkL
          (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur
        (svb ++ [svOf302 stX.secTag xyOn sCur], fb ++ fsC, bb ++ bsC, cb ++ csC, stC)
      else (svb, fb, bb, cb, stX)
      D2BuilderStateWF rS.2.2.2.2 ∧ D2BuilderStateExt stX rS.2.2.2.2 ∧
      RawAtomListsWF rS.2.2.2.2 rS.2.1 rS.2.2.1 rS.2.2.2.1 ∧
      rS.2.2.2.1.length = cb.length + (if t > 0 && st0.e1Flag then sCur.g else 0) := by
    by_cases ht0 : t > 0
    · simp only [ht0, ↓reduceIte]
      have hB := buildSooCost302_spec hInv.st_wf gamMeta bktGams bkt sCur prevOV oBlkL
        (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur
      dsimp only at hB ⊢
      refine ⟨hB.2.1, hB.2.2.1, (hAtWF.mono hB.2.2.1).append hB.2.2.2.1, ?_⟩
      rw [List.length_append, hB.2.2.2.2.2.2, hInv.st_ext.e1Flag_eq]
      simp
    · simp only [ht0, ↓reduceIte]
      refine ⟨hInv.st_wf, d2BuilderStateExt_refl stX, hAtWF, ?_⟩
      simp
  dsimp only at hSoo
  set rS := if t > 0 then
      let (_, fsC, bsC, csC, stC) := buildSooCost302 stX gamMeta bktGams bkt sCur prevOV oBlkL
        (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur
      (svb ++ [svOf302 stX.secTag xyOn sCur], fb ++ fsC, bb ++ bsC, cb ++ csC, stC)
    else (svb, fb, bb, cb, stX)
  have hHasH3Eq : stX.hasH3 = st0.hasH3 := hInv.st_ext.hasH3_eq
  -- Common node-interning + transition-pushing helper
  have hPushNode : ∀ (newK : D2NdKey2) (vmY : K2Map V302 Nat) (vlY : Array V302),
      newK.stepT = t + 1 →
      newK.eCur = eCur + de →
      K2MapFullWF vmY →
      (∀ v id, vmY.find? v = some id → id < vlY.size ∧ vlY.getD id default = v) →
      vlX.size ≤ vlY.size →
      (∀ i < vlX.size, vlY.getD i default = vlX.getD i default) →
      let (dstId, isNew, mY, nY) := internN302 mX nX newK
      let tr : D2RawTrans := ⟨srcId, dstId, bk, rS.2.1.toArray, rS.2.2.1.toArray,
        rS.2.2.2.1.toArray, ieb.toArray, rS.1.toArray, de⟩
      let out : SectorBuildAcc :=
        (nY, tX.push tr, mY, vmY, vlY, if isNew then nxX.push dstId else nxX, rS.2.2.2.2)
      SectorLayerInv allowC4 allowC6 st0 t nBefore out ∧
      SectorAccExt (nX, tX, mX, vmX, vlX, nxX, stX) out ∧
      dstId ∈ out.2.2.2.2.2.1.toList ∧
      out.1.getD dstId default = newK := by
    intro newK vmY vlY hStepNew hENew hVmWF hVmVal hVlLe hVlEq
    dsimp only
    generalize hrN : internN302 mX nX newK = rN
    have hIn := internN302_spec hInv.mp_wf hInv.mp_val hInv.mp_inv newK
    rw [hrN] at hIn
    rcases rN with ⟨dstId, isNew, mY, nY⟩
    dsimp only at hIn ⊢
    set tr : D2RawTrans := ⟨srcId, dstId, bk, rS.2.1.toArray, rS.2.2.1.toArray,
      rS.2.2.2.1.toArray, ieb.toArray, rS.1.toArray, de⟩
    set nxY := if isNew then nxX.push dstId else nxX
    have hDstGeBefore : nBefore ≤ dstId := by
      cases hNew : isNew with
      | true =>
        have hEq := (hIn.2.2.2.2.2.2.2.1 hNew).1
        rw [hEq]; exact hInv.nBefore_le
      | false =>
        have hLt := (hIn.2.2.2.2.2.2.2.2 hNew).1
        have hEqN := (hIn.2.2.2.2.2.2.2.2 hNew).2
        by_contra hltB
        have hltB' : dstId < nBefore := Nat.lt_of_not_ge hltB
        have hle := hInv.pre_step_le dstId hltB'
        have hget : nX.getD dstId default = newK := by
          simpa [hEqN] using hIn.2.2.2.2.2.2.1
        rw [hget, hStepNew] at hle
        omega
    have hDstMemNxY : dstId ∈ nxY.toList := by
      cases hNew : isNew with
      | true =>
        simp only [nxY, hNew, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton]
        exact Or.inr trivial
      | false =>
        simp only [nxY, hNew, Bool.false_eq_true, ↓reduceIte]
        have hLt := (hIn.2.2.2.2.2.2.2.2 hNew).1
        exact (hInv.post_step_eq dstId hDstGeBefore hLt).2
    have hNxSub : ∀ id ∈ nxX.toList, id ∈ nxY.toList := by
      intro id hid
      cases hNew : isNew with
      | true =>
        simp only [nxY, hNew, ↓reduceIte, Array.toList_push, List.mem_append]
        exact Or.inl hid
      | false =>
        simp only [nxY, hNew, Bool.false_eq_true, ↓reduceIte]
        exact hid
    have hTrWF : RawTransWF allowC4 allowC6 nY rS.2.2.2.2 tr := by
      refine ⟨lt_of_lt_of_le hSrcLt hDstGeBefore, hIn.2.2.2.2.2.1, hDeEq, ?_,
        by cases bk <;> simp [tr, hBkOk], ?_⟩
      · have hSrcLtNX : srcId < nX.size := lt_of_lt_of_le hSrcLt hInv.nBefore_le
        rw [hIn.2.2.2.2.2.2.1, hENew, hIn.2.2.2.2.1 srcId hSrcLtNX, ← hNdEq, hECurEq]
      · simpa [tr] using hSoo.2.2.1
    refine ⟨?_, ?_, hDstMemNxY, hIn.2.2.2.2.2.2.1⟩
    · refine ⟨hSoo.1, d2BuilderStateExt_trans hInv.st_ext hSoo.2.1,
        hIn.1, hIn.2.1, hIn.2.2.1, hVmWF, hVmVal,
        hInv.nBefore_le.trans hIn.2.2.2.1, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rw [hIn.2.2.2.2.1 i (lt_of_lt_of_le hi hInv.nBefore_le)]
        exact hInv.pre_step_le i hi
      · intro i hge hlt
        cases hNew : isNew with
        | true =>
          have hP := hIn.2.2.2.2.2.2.2.1 hNew
          by_cases hil : i < nX.size
          · rw [hIn.2.2.2.2.1 i hil]
            have hpost := hInv.post_step_eq i hge hil
            exact ⟨hpost.1, hNxSub i hpost.2⟩
          · have hieq : i = nX.size := by rw [hP.2, Array.size_push] at hlt; omega
            subst hieq
            rw [← hP.1, hIn.2.2.2.2.2.2.1]
            exact ⟨hStepNew, hDstMemNxY⟩
        | false =>
          have hEqN := (hIn.2.2.2.2.2.2.2.2 hNew).2
          rw [hEqN] at hlt ⊢
          have hpost := hInv.post_step_eq i hge hlt
          exact ⟨hpost.1, hNxSub i hpost.2⟩
      · intro id hid
        cases hNew : isNew with
        | true =>
          simp only [nxY, hNew, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton] at hid
          rcases hid with hidOld | rfl
          · have hOld := hInv.nxt_mem_valid id hidOld
            refine ⟨hOld.1, lt_of_lt_of_le hOld.2.1 hIn.2.2.2.1, ?_⟩
            rw [hIn.2.2.2.2.1 id hOld.2.1]; exact hOld.2.2
          · exact ⟨hDstGeBefore, hIn.2.2.2.2.2.1, by rw [hIn.2.2.2.2.2.2.1]; exact hStepNew⟩
        | false =>
          simp only [nxY, hNew, Bool.false_eq_true, ↓reduceIte] at hid
          have hOld := hInv.nxt_mem_valid id hid
          refine ⟨hOld.1, lt_of_lt_of_le hOld.2.1 hIn.2.2.2.1, ?_⟩
          rw [hIn.2.2.2.2.1 id hOld.2.1]; exact hOld.2.2
      · intro tr' htr'
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at htr'
        rcases htr' with hOld | rfl
        · exact (hInv.trs_wf tr' hOld).mono hIn.2.2.2.1 hIn.2.2.2.2.1 hSoo.2.1
        · exact hTrWF
    · exact ⟨hIn.2.2.2.1, hIn.2.2.2.2.1, by simp, isSubseq_push_right tX tr,
        hVlLe, hVlEq, hNxSub, hSoo.2.1⟩
  cases hLast : (t == aj - 1) with
  | true =>
    have hLastEq : t + 1 = aj := by have := beq_iff_eq.mp hLast; omega
    simp only [↓reduceIte]
    set newK : D2NdKey2 :=
      ⟨aj, 2, 0, eCur + de, ⟨0, 0, 0, 0, 0⟩, 0, 0,
        if t == 0 then oRG else nd.foG, if t == 0 then oRT else nd.foT,
        oLG, oLT, stX.hasH3 && (nd.h3 || h3V || h3B)⟩
    have hP := hPushNode newK vmX vlX hLastEq.symm rfl hInv.vmp_wf hInv.vmp_val le_rfl (fun _ _ => rfl)
    generalize hrN : internN302 mX nX newK = rN at hP ⊢
    rcases rN with ⟨dstId, isNew, mY, nY⟩
    dsimp only at hP ⊢
    refine ⟨hP.1, hP.2.1, _, rfl, rfl, rfl, rfl, hP.2.2.1, ?_, ?_, ?_, ?_⟩
    · rw [hP.2.2.2]
    · rw [hP.2.2.2]; simp only [newK, hHasH3Eq]
    · rw [hP.2.2.2]; simp only [newK, hHasH3Eq]
    · simpa using hSoo.2.2.2
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    generalize hrV : internV302 vmX vlX oBlkR = rV
    have hV := internV302_spec hInv.vmp_wf hInv.vmp_val oBlkR
    rw [hrV] at hV
    rcases rV with ⟨oid, vmY, vlY⟩
    dsimp only at hV ⊢
    set newK : D2NdKey2 :=
      ⟨t + 1, 1, lCur + gAddV + dl, eCur + de, sNxt, oid, oLG,
        if t == 0 then oRG else nd.foG, if t == 0 then oRT else nd.foT,
        0, 0, nd.h3 || h3V || h3B⟩
    have hP := hPushNode newK vmY vlY rfl rfl hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1
    generalize hrN : internN302 mX nX newK = rN at hP ⊢
    rcases rN with ⟨dstId, isNew, mY, nY⟩
    dsimp only at hP ⊢
    refine ⟨hP.1, hP.2.1, _, rfl, rfl, rfl, rfl, hP.2.2.1, ?_, ?_, ?_, ?_⟩
    · rw [hP.2.2.2]
    · rw [hP.2.2.2]
    · rw [hP.2.2.2]
      exact ⟨rfl, rfl, rfl, hV.2.2.2.2.2, rfl, rfl, rfl⟩
    · simpa using hSoo.2.2.2

theorem emitCand302_spec_eq {allowC4 allowC6 : Bool} {st0 : D2BuilderState}
    {gamMeta : Array GamMeta302} {bktGams : List Nat} {bkt : D2Bucket}
    {aj t srcId lCur eCur nBefore : Nat} {nd : D2NdKey2} {sCur sNxt : Sig302} {prevOV : V302}
    {xyOn : Bool} {gLC radScur : List (Nat × Rat)} {gAddV : Nat} {h3V : Bool}
    {acc out : SectorBuildAcc}
    {bk : D2BlockKind} {de dl : Nat} {oBlkL oBlkR : V302}
    {oRG oRT oLG oLT : Nat} {fb bb : List Nat} {cb : List D2CutOption}
    {ieb : List Nat} {svb : List V302} {h3B : Bool}
    (hOut : emitCand302 gamMeta bktGams bkt aj t srcId lCur eCur nd sCur sNxt prevOV
      xyOn gLC radScur gAddV h3V acc bk de dl oBlkL oBlkR oRG oRT oLG oLT fb bb cb ieb svb h3B = out)
    (htLt : t < aj)
    (hInv : SectorLayerInv allowC4 allowC6 st0 t nBefore acc)
    (hSrcLt : srcId < nBefore)
    (hNdEq : nd = acc.1.getD srcId default)
    (hECurEq : eCur = nd.eCur)
    (hDeEq : de = blockEarDelta bk)
    (hBkOk : (match bk with | .c2 => true | .c4 => allowC4 | .c6 _ => allowC6) = true)
    (hAtWF : RawAtomListsWF acc.2.2.2.2.2.2 fb bb cb) :
    SectorLayerInv allowC4 allowC6 st0 t nBefore out ∧
    SectorAccExt acc out ∧
    ∃ tr, out.2.1 = acc.2.1.push tr ∧
      tr.src = srcId ∧ tr.bk = bk ∧ tr.de = de ∧
      tr.dst ∈ out.2.2.2.2.2.1.toList ∧
      (out.1.getD tr.dst default).eCur = eCur + de ∧
      (out.1.getD tr.dst default).h3 =
        (if t == aj - 1 then st0.hasH3 && (nd.h3 || h3V || h3B) else nd.h3 || h3V || h3B) ∧
      (if t == aj - 1 then
        out.1.getD tr.dst default =
          ⟨aj, 2, 0, eCur + de, ⟨0, 0, 0, 0, 0⟩, 0, 0,
           if t == 0 then oRG else nd.foG, if t == 0 then oRT else nd.foT,
           oLG, oLT, st0.hasH3 && (nd.h3 || h3V || h3B)⟩
       else
        (out.1.getD tr.dst default).stepT = t + 1 ∧
        (out.1.getD tr.dst default).lCur = lCur + gAddV + dl ∧
        (out.1.getD tr.dst default).sig = sNxt ∧
        out.2.2.2.2.1.getD (out.1.getD tr.dst default).prevOId default = oBlkR ∧
        (out.1.getD tr.dst default).prevG = oLG ∧
        (out.1.getD tr.dst default).foG = (if t == 0 then oRG else nd.foG) ∧
        (out.1.getD tr.dst default).foT = (if t == 0 then oRT else nd.foT)) ∧
      tr.cs.size = cb.length + (if t > 0 && st0.e1Flag then sCur.g else 0) := by
  have hs := emitCand302_spec (gamMeta := gamMeta) (bktGams := bktGams) (bkt := bkt)
    (lCur := lCur) (sCur := sCur) (sNxt := sNxt) (prevOV := prevOV) (xyOn := xyOn)
    (gLC := gLC) (radScur := radScur) (gAddV := gAddV) (h3V := h3V) (dl := dl)
    (oBlkL := oBlkL) (oBlkR := oBlkR) (oRG := oRG) (oRT := oRT) (oLG := oLG) (oLT := oLT)
    (ieb := ieb) (svb := svb) (h3B := h3B)
    htLt hInv hSrcLt hNdEq hECurEq hDeEq (by cases bk <;> simp [hBkOk]) hAtWF
  rw [hOut] at hs; exact hs

private theorem foldl_sectorAcc_preserve {α : Type _} {allowC4 allowC6 : Bool}
    {st0 : D2BuilderState} {t nBefore : Nat} (f : SectorBuildAcc → α → SectorBuildAcc)
    (hStep : ∀ acc x, SectorLayerInv allowC4 allowC6 st0 t nBefore acc →
      SectorLayerInv allowC4 allowC6 st0 t nBefore (f acc x) ∧ SectorAccExt acc (f acc x))
    (xs : List α) (acc : SectorBuildAcc)
    (hInit : SectorLayerInv allowC4 allowC6 st0 t nBefore acc) :
    SectorLayerInv allowC4 allowC6 st0 t nBefore (xs.foldl f acc) ∧
    SectorAccExt acc (xs.foldl f acc) := by
  induction xs generalizing acc with
  | nil => exact ⟨hInit, sectorAccExt_refl acc⟩
  | cons x rest ih =>
    have h1 := hStep acc x hInit
    have h2 := ih (f acc x) h1.1
    exact ⟨h2.1, sectorAccExt_trans h1.2 h2.2⟩

private theorem foldl_sectorAcc_hits {α : Type _} {allowC4 allowC6 : Bool}
    {st0 : D2BuilderState} {t nBefore : Nat} (f : SectorBuildAcc → α → SectorBuildAcc)
    (hStep : ∀ acc x, SectorLayerInv allowC4 allowC6 st0 t nBefore acc →
      SectorLayerInv allowC4 allowC6 st0 t nBefore (f acc x) ∧ SectorAccExt acc (f acc x))
    (xs : List α) (acc : SectorBuildAcc)
    (hInit : SectorLayerInv allowC4 allowC6 st0 t nBefore acc)
    {x0 : α} (hx0 : x0 ∈ xs) :
    ∃ accMid, SectorLayerInv allowC4 allowC6 st0 t nBefore accMid ∧
      SectorAccExt acc accMid ∧
      SectorAccExt (f accMid x0) (xs.foldl f acc) := by
  induction xs generalizing acc with
  | nil => cases hx0
  | cons x rest ih =>
    rcases List.mem_cons.mp hx0 with rfl | hrest
    · have h1 := hStep acc x0 hInit
      have h2 := foldl_sectorAcc_preserve f hStep rest (f acc x0) h1.1
      exact ⟨acc, hInit, sectorAccExt_refl acc, h2.2⟩
    · have h1 := hStep acc x hInit
      obtain ⟨accMid, hMidInv, hMidExt, hTailExt⟩ := ih (f acc x) h1.1 hrest
      exact ⟨accMid, hMidInv, sectorAccExt_trans h1.2 hMidExt, hTailExt⟩

private theorem sectorSteps_take_succ (gmm aj : Nat) (steps : List D2SectorStepInput)
    {t : Nat} (ht : t < steps.length) :
    let st := steps[t]'ht
    sectorStepsEars (steps.take (t + 1)) = sectorStepsEars (steps.take t) + st.kind.earDelta ∧
    sectorStepsOuter aj (steps.take (t + 1)) 0 =
      sectorStepsOuter aj (steps.take t) 0 + (if t < aj - 1 then st.gNext else 0) + st.kind.lDelta ∧
    sectorStepsHasH3 gmm aj (steps.take (t + 1)) 0 =
      (sectorStepsHasH3 gmm aj (steps.take t) 0 ||
        (decide (t < aj - 1) && decide (gmm ≤ st.gNext)) ||
        (match st.kind with
         | .c2 => false
         | .c4 gT => decide (gmm ≤ gT)
         | .c6 _ gA gB => decide (gmm ≤ gA) || decide (gmm ≤ gB))) := by
  have hApp : ∀ (xs : List D2SectorStepInput) (x : D2SectorStepInput) (t0 : Nat),
      sectorStepsEars (xs ++ [x]) = sectorStepsEars xs + x.kind.earDelta ∧
      sectorStepsOuter aj (xs ++ [x]) t0 =
        sectorStepsOuter aj xs t0 + (if t0 + xs.length < aj - 1 then x.gNext else 0) + x.kind.lDelta ∧
      sectorStepsHasH3 gmm aj (xs ++ [x]) t0 =
        (sectorStepsHasH3 gmm aj xs t0 ||
          (decide (t0 + xs.length < aj - 1) && decide (gmm ≤ x.gNext)) ||
          (match x.kind with
           | .c2 => false
           | .c4 gT => decide (gmm ≤ gT)
           | .c6 _ gA gB => decide (gmm ≤ gA) || decide (gmm ≤ gB))) := by
    intro xs x
    induction xs with
    | nil =>
      intro t0
      simp only [List.nil_append, List.length_nil, Nat.add_zero, sectorStepsEars, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, Nat.zero_add, sectorStepsOuter,
        sectorStepsHasH3, Bool.false_or, Bool.or_false, and_self]
    | cons y ys ih =>
      intro t0
      have hrec := ih (t0 + 1)
      have hlen : t0 + (y :: ys).length = (t0 + 1) + ys.length := by simp; omega
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.cons_append, sectorStepsEars, List.map_cons, List.sum_cons] at hrec ⊢
        omega
      · simp only [List.cons_append, sectorStepsOuter, hlen] at hrec ⊢
        omega
      · simp only [List.cons_append, sectorStepsHasH3, hlen] at hrec ⊢
        rw [hrec.2.2]
        cases decide (t0 < aj - 1) <;> cases decide (gmm ≤ y.gNext) <;>
          cases sectorStepsHasH3 gmm aj ys (t0 + 1) <;>
          cases y.kind <;> simp [Bool.or_assoc]
  rw [List.take_succ_eq_append_getElem ht]
  have h := hApp (steps.take t) (steps[t]'ht) 0
  have htl : (steps.take t).length = t := by simp [List.length_take]; omega
  simpa [htl] using h

private theorem sectorAcc_updSt {allowC4 allowC6 : Bool} {st0 : D2BuilderState}
    {t nBefore : Nat} (a : SectorBuildAcc) (s' : D2BuilderState)
    (hI : SectorLayerInv allowC4 allowC6 st0 t nBefore a)
    (hW : D2BuilderStateWF s') (hE : D2BuilderStateExt a.2.2.2.2.2.2 s') :
    SectorLayerInv allowC4 allowC6 st0 t nBefore
      (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1, s') ∧
    SectorAccExt a (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1, s') :=
  ⟨⟨hW, d2BuilderStateExt_trans hI.st_ext hE, hI.mp_wf, hI.mp_val, hI.mp_inv,
    hI.vmp_wf, hI.vmp_val, hI.nBefore_le, hI.pre_step_le, hI.post_step_eq, hI.nxt_mem_valid,
    fun tr htr => (hI.trs_wf tr htr).mono le_rfl (fun _ _ => rfl) hE⟩,
   ⟨le_rfl, fun _ _ => rfl, le_rfl, isSubseq_refl _, le_rfl, fun _ _ => rfl, fun _ h => h, hE⟩⟩

private theorem sectorStepC2_302_pres {st0 : D2BuilderState}
    (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (eTot sj aj Lj sMaxEff t remVerts remEdges srcId lCur eCur nBefore : Nat)
    (tau : V302) (nd : D2NdKey2) (sCur sNxt : Sig302) (prevOV : V302) (xyOn : Bool)
    (gLC glSo1 glSo2 radScur : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool)
    (accB : SectorBuildAcc)
    (htLt : t < aj) (hSrcLt : srcId < nBefore) (hNdEq : nd = accB.1.getD srcId default)
    (hECurEq : eCur = nd.eCur)
    (hInv : SectorLayerInv cert.hd.ac4 cert.hd.ac6 st0 t nBefore accB) :
    let out := sectorStepC2_302 cert gamMeta bktGams bkt eTot sj aj Lj sMaxEff t remVerts remEdges
      srcId lCur eCur tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur gAddV h3V accB
    SectorLayerInv cert.hd.ac4 cert.hd.ac6 st0 t nBefore out ∧
    SectorAccExt accB out ∧ nd = out.1.getD srcId default := by
  unfold sectorStepC2_302
  dsimp only
  cases hForb : (accB.2.2.2.2.2.2.forbidC200 && sCur.xb == 0 && sNxt.xb == 0 && sCur.g == 0 && sNxt.g == 0) with
  | true => simp only [↓reduceIte]; exact ⟨hInv, sectorAccExt_refl accB, hNdEq⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hOk : (!(if t < aj - 1 then lCur + gAddV ≤ Lj && Lj - (lCur + gAddV) ≤ remVerts * cert.hd.gmc + min (eTot - eCur) (remEdges * sMaxEff) * cert.hd.gmt else lCur + gAddV == Lj)) with
    | true => simp only [↓reduceIte]; exact ⟨hInv, sectorAccExt_refl accB, hNdEq⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      generalize hr2 : getC2_302 accB.2.2.2.2.2.2 sCur sNxt _ tau sj xyOn glSo1 glSo2 = r2
      rcases r2 with ⟨f2, ie2, s2⟩
      have h2 := getC2_302_spec_eq hInv.st_wf hr2; dsimp only
      have hU := sectorAcc_updSt accB s2 hInv h2.1 h2.2.1
      generalize hrE : emitCand302 gamMeta bktGams bkt aj t srcId lCur eCur nd sCur sNxt prevOV
        xyOn gLC radScur gAddV h3V _ .c2 0 0 _ _ _ _ _ _ f2 [] [] ie2 [] false = outE
      have hE := emitCand302_spec_eq hrE htLt hU.1 hSrcLt hNdEq hECurEq rfl rfl h2.2.2.1
      have hExt := sectorAccExt_trans hU.2 hE.2.1
      exact ⟨hE.1, hExt, by rw [hExt.nds_eq srcId (lt_of_lt_of_le hSrcLt hInv.nBefore_le), ← hNdEq]⟩

private theorem sectorStepC4Body_302_pres {st0 : D2BuilderState}
    (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur nBefore : Nat)
    (tau : V302) (nd : D2NdKey2) (sCur sNxt : Sig302) (prevOV : V302) (xyOn : Bool)
    (gLC glSo1 glSo2 radScur radBlk : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool)
    (accX : SectorBuildAcc) (gT0 : Nat)
    (htLt : t < aj) (hac4 : cert.hd.ac4 = true)
    (hSrcLt : srcId < nBefore) (hNdEq : nd = accX.1.getD srcId default)
    (hECurEq : eCur = nd.eCur)
    (hInv : SectorLayerInv cert.hd.ac4 cert.hd.ac6 st0 t nBefore accX) :
    let out := sectorStepC4Body_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t remVerts remEdges
      srcId lCur eCur tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur radBlk gAddV h3V accX gT0
    SectorLayerInv cert.hd.ac4 cert.hd.ac6 st0 t nBefore out ∧
    SectorAccExt accX out ∧ nd = out.1.getD srcId default := by
  unfold sectorStepC4Body_302
  dsimp only
  cases hOk : (!(if t < aj - 1 then lCur + gAddV + (gT0 + 1) ≤ Lj && Lj - (lCur + gAddV + (gT0 + 1)) ≤ remVerts * cert.hd.gmc + min (eTot - (eCur + 1)) (remEdges * sMaxEff) * cert.hd.gmt else lCur + gAddV + (gT0 + 1) == Lj)) with
  | true => simp only [↓reduceIte]; exact ⟨hInv, sectorAccExt_refl accX, hNdEq⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    generalize hr4 : getC4_302 accX.2.2.2.2.2.2 gamMeta bktGams bkt sCur sNxt (gT0 + 1) _ _ tau sj xyOn gLC glSo1 glSo2 radBlk = r4
    rcases r4 with ⟨f4, b4, c4, ie4, sv4, sx'⟩
    have h4 := getC4_302_spec_eq hInv.st_wf hr4; dsimp only
    have hU := sectorAcc_updSt accX sx' hInv h4.1 h4.2.1
    generalize hrE : emitCand302 gamMeta bktGams bkt aj t srcId lCur eCur nd sCur sNxt prevOV
      xyOn gLC radScur gAddV h3V _ .c4 1 _ _ _ _ _ _ _ f4 b4 c4 ie4 sv4 _ = outE
    have hE := emitCand302_spec_eq hrE htLt hU.1 hSrcLt hNdEq hECurEq rfl hac4 h4.2.2.1
    have hExt := sectorAccExt_trans hU.2 hE.2.1
    exact ⟨hE.1, hExt, by rw [hExt.nds_eq srcId (lt_of_lt_of_le hSrcLt hInv.nBefore_le), ← hNdEq]⟩

private theorem foldl_sectorAcc_nd_pres {α : Type _} {allowC4 allowC6 : Bool}
    {st0 : D2BuilderState} {t nBefore srcId : Nat} {nd : D2NdKey2}
    (f : SectorBuildAcc → α → SectorBuildAcc)
    (hStep : ∀ acc x, SectorLayerInv allowC4 allowC6 st0 t nBefore acc →
      nd = acc.1.getD srcId default →
      SectorLayerInv allowC4 allowC6 st0 t nBefore (f acc x) ∧
      SectorAccExt acc (f acc x) ∧ nd = (f acc x).1.getD srcId default)
    (xs : List α) (acc : SectorBuildAcc)
    (hInit : SectorLayerInv allowC4 allowC6 st0 t nBefore acc)
    (hNd : nd = acc.1.getD srcId default) :
    SectorLayerInv allowC4 allowC6 st0 t nBefore (xs.foldl f acc) ∧
    SectorAccExt acc (xs.foldl f acc) ∧
    nd = (xs.foldl f acc).1.getD srcId default := by
  induction xs generalizing acc with
  | nil => exact ⟨hInit, sectorAccExt_refl acc, hNd⟩
  | cons x rest ih =>
    have h1 := hStep acc x hInit hNd
    have h2 := ih (f acc x) h1.1 h1.2.2
    exact ⟨h2.1, sectorAccExt_trans h1.2.1 h2.2.1, h2.2.2⟩

private theorem foldl_sectorAcc_nd_hits {α : Type _} {allowC4 allowC6 : Bool}
    {st0 : D2BuilderState} {t nBefore srcId : Nat} {nd : D2NdKey2}
    (f : SectorBuildAcc → α → SectorBuildAcc)
    (hStep : ∀ acc x, SectorLayerInv allowC4 allowC6 st0 t nBefore acc →
      nd = acc.1.getD srcId default →
      SectorLayerInv allowC4 allowC6 st0 t nBefore (f acc x) ∧
      SectorAccExt acc (f acc x) ∧ nd = (f acc x).1.getD srcId default)
    (xs : List α) (acc : SectorBuildAcc)
    (hInit : SectorLayerInv allowC4 allowC6 st0 t nBefore acc)
    (hNd : nd = acc.1.getD srcId default)
    {x0 : α} (hx0 : x0 ∈ xs) :
    ∃ accMid, SectorLayerInv allowC4 allowC6 st0 t nBefore accMid ∧
      SectorAccExt acc accMid ∧ nd = accMid.1.getD srcId default ∧
      SectorAccExt (f accMid x0) (xs.foldl f acc) := by
  induction xs generalizing acc with
  | nil => cases hx0
  | cons x rest ih =>
    rcases List.mem_cons.mp hx0 with rfl | hrest
    · have h1 := hStep acc x0 hInit hNd
      have h2 := foldl_sectorAcc_nd_pres f hStep rest (f acc x0) h1.1 h1.2.2
      exact ⟨acc, hInit, sectorAccExt_refl acc, hNd, h2.2.1⟩
    · have h1 := hStep acc x hInit hNd
      obtain ⟨accMid, hMI, hME, hMNd, hMT⟩ := ih (f acc x) h1.1 h1.2.2 hrest
      exact ⟨accMid, hMI, sectorAccExt_trans h1.2.1 hME, hMNd, hMT⟩

private theorem sectorStepC4_302_pres {st0 : D2BuilderState}
    (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur nBefore : Nat)
    (tau : V302) (nd : D2NdKey2) (sCur sNxt : Sig302) (prevOV : V302) (xyOn : Bool)
    (gLC glSo1 glSo2 radScur radBlk : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool)
    (accC : SectorBuildAcc)
    (htLt : t < aj) (hSrcLt : srcId < nBefore) (hNdEq : nd = accC.1.getD srcId default)
    (hECurEq : eCur = nd.eCur)
    (hInv : SectorLayerInv cert.hd.ac4 cert.hd.ac6 st0 t nBefore accC) :
    let out := sectorStepC4_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t remVerts remEdges
      srcId lCur eCur tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur radBlk gAddV h3V accC
    SectorLayerInv cert.hd.ac4 cert.hd.ac6 st0 t nBefore out ∧
    SectorAccExt accC out ∧ nd = out.1.getD srcId default := by
  unfold sectorStepC4_302
  by_cases hSkip : (!cert.hd.ac4 || eCur + 1 > eTot) = true
  · simp only [hSkip, ↓reduceIte]; exact ⟨hInv, sectorAccExt_refl accC, hNdEq⟩
  · simp only [hSkip]
    have hac4 : cert.hd.ac4 = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hSkip
      exact Bool.eq_true_of_not_eq_false hSkip.1
    exact foldl_sectorAcc_nd_pres _
      (fun a gT0 hI hN => sectorStepC4Body_302_pres cert gamMeta bktGams bkt eTot sj aj Lj sjt
        sMaxEff t remVerts remEdges srcId lCur eCur nBefore tau nd sCur sNxt prevOV xyOn
        gLC glSo1 glSo2 radScur radBlk gAddV h3V a gT0 htLt hac4 hSrcLt hN hECurEq hI)
      (List.range cert.hd.gmt) accC hInv hNdEq

private theorem sectorStepC6Dg_302_pres {st0 : D2BuilderState}
    (allowC4 allowC6 : Bool) (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (sj aj t srcId lCur eCur nBefore : Nat)
    (tau : V302) (nd : D2NdKey2) (sCur sNxt : Sig302) (prevOV : V302) (xyOn : Bool)
    (gLC glSo1 glSo2 radScur radBlk : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool)
    (gA gB : Nat) (oL oM oR : V302) (h3C6 : Bool) (accY : SectorBuildAcc) (dg : Nat)
    (htLt : t < aj) (hac6 : allowC6 = true)
    (hSrcLt : srcId < nBefore) (hNdEq : nd = accY.1.getD srcId default)
    (hECurEq : eCur = nd.eCur)
    (hInv : SectorLayerInv allowC4 allowC6 st0 t nBefore accY) :
    let out := sectorStepC6Dg_302 gamMeta bktGams bkt sj aj t srcId lCur eCur tau nd sCur sNxt
      prevOV xyOn gLC glSo1 glSo2 radScur radBlk gAddV h3V gA gB oL oM oR h3C6 accY dg
    SectorLayerInv allowC4 allowC6 st0 t nBefore out ∧
    SectorAccExt accY out ∧ nd = out.1.getD srcId default := by
  unfold sectorStepC6Dg_302
  dsimp only
  generalize hr6 : getC6_302 accY.2.2.2.2.2.2 gamMeta bktGams bkt sCur sNxt gA gB dg oL oM oR tau sj xyOn gLC glSo1 glSo2 radBlk = r6
  rcases r6 with ⟨f6, b6, c6, ie6, sv6, sy'⟩
  have h6 := getC6_302_spec_eq hInv.st_wf hr6; dsimp only
  have hU := sectorAcc_updSt accY sy' hInv h6.1 h6.2.1
  generalize hrE : emitCand302 gamMeta bktGams bkt aj t srcId lCur eCur nd sCur sNxt prevOV
    xyOn gLC radScur gAddV h3V _ (.c6 (dg != 0)) 2 _ _ _ _ _ _ _ f6 b6 c6 ie6 sv6 _ = outE
  have hE := emitCand302_spec_eq hrE htLt hU.1 hSrcLt hNdEq hECurEq rfl hac6 h6.2.2.1
  have hExt := sectorAccExt_trans hU.2 hE.2.1
  exact ⟨hE.1, hExt, by rw [hExt.nds_eq srcId (lt_of_lt_of_le hSrcLt hInv.nBefore_le), ← hNdEq]⟩

private theorem sectorStepC6B_302_pres {st0 : D2BuilderState}
    (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur nBefore : Nat)
    (tau : V302) (nd : D2NdKey2) (sCur sNxt : Sig302) (prevOV : V302) (xyOn : Bool)
    (gLC glSo1 glSo2 radScur radBlk : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool)
    (gA : Nat) (accX : SectorBuildAcc) (gB : Nat)
    (htLt : t < aj) (hac6 : cert.hd.ac6 = true)
    (hSrcLt : srcId < nBefore) (hNdEq : nd = accX.1.getD srcId default)
    (hECurEq : eCur = nd.eCur)
    (hInv : SectorLayerInv cert.hd.ac4 cert.hd.ac6 st0 t nBefore accX) :
    let out := sectorStepC6B_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t remVerts remEdges
      srcId lCur eCur tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur radBlk gAddV h3V gA accX gB
    SectorLayerInv cert.hd.ac4 cert.hd.ac6 st0 t nBefore out ∧
    SectorAccExt accX out ∧ nd = out.1.getD srcId default := by
  unfold sectorStepC6B_302
  dsimp only
  cases hOk : (!(if t < aj - 1 then lCur + gAddV + gA + gB ≤ Lj && Lj - (lCur + gAddV + gA + gB) ≤ remVerts * cert.hd.gmc + min (eTot - (eCur + 2)) (remEdges * sMaxEff) * cert.hd.gmt else lCur + gAddV + gA + gB == Lj)) with
  | true => simp only [↓reduceIte]; exact ⟨hInv, sectorAccExt_refl accX, hNdEq⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact foldl_sectorAcc_nd_pres _
      (fun a dg hI hN => sectorStepC6Dg_302_pres cert.hd.ac4 cert.hd.ac6 gamMeta bktGams bkt sj aj t
        srcId lCur eCur nBefore tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur radBlk
        gAddV h3V gA gB _ _ _ _ a dg htLt hac6 hSrcLt hN hECurEq hI)
      [0, 1] accX hInv hNdEq

private theorem sectorStepC6_302_pres {st0 : D2BuilderState}
    (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur nBefore : Nat)
    (tau : V302) (nd : D2NdKey2) (sCur sNxt : Sig302) (prevOV : V302) (xyOn : Bool)
    (gLC glSo1 glSo2 radScur radBlk : List (Nat × Rat)) (gAddV : Nat) (h3V : Bool)
    (accD : SectorBuildAcc)
    (htLt : t < aj) (hSrcLt : srcId < nBefore) (hNdEq : nd = accD.1.getD srcId default)
    (hECurEq : eCur = nd.eCur)
    (hInv : SectorLayerInv cert.hd.ac4 cert.hd.ac6 st0 t nBefore accD) :
    let out := sectorStepC6_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t remVerts remEdges
      srcId lCur eCur tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur radBlk gAddV h3V accD
    SectorLayerInv cert.hd.ac4 cert.hd.ac6 st0 t nBefore out ∧
    SectorAccExt accD out ∧ nd = out.1.getD srcId default := by
  unfold sectorStepC6_302
  by_cases hSkip : (!cert.hd.ac6 || eCur + 2 > eTot) = true
  · simp only [hSkip, ↓reduceIte]; exact ⟨hInv, sectorAccExt_refl accD, hNdEq⟩
  · simp only [hSkip]
    have hac6 : cert.hd.ac6 = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hSkip
      exact Bool.eq_true_of_not_eq_false hSkip.1
    exact foldl_sectorAcc_nd_pres _
      (fun aA gA hIA hNA =>
        foldl_sectorAcc_nd_pres _
          (fun aX gB hIX hNX => sectorStepC6B_302_pres cert gamMeta bktGams bkt eTot sj aj Lj sjt
            sMaxEff t remVerts remEdges srcId lCur eCur nBefore tau nd sCur sNxt prevOV xyOn
            gLC glSo1 glSo2 radScur radBlk gAddV h3V gA aX gB htLt hac6 hSrcLt hNX hECurEq hIX)
          (List.range (cert.hd.gmt + 1)) aA hIA hNA)
      (List.range (cert.hd.gmt + 1)) accD hInv hNdEq

private theorem sectorStepSNxt_302_pres {st0 : D2BuilderState}
    (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur nBefore : Nat)
    (tau : V302) (nd : D2NdKey2) (sCur : Sig302) (prevOV : V302) (xyOn : Bool)
    (gLC glSo1 glSo2 radScur radBlk : List (Nat × Rat))
    (accB : SectorBuildAcc) (sNxt : Sig302)
    (htLt : t < aj) (hSrcLt : srcId < nBefore) (hNdEq : nd = accB.1.getD srcId default)
    (hECurEq : eCur = nd.eCur)
    (hInv : SectorLayerInv cert.hd.ac4 cert.hd.ac6 st0 t nBefore accB) :
    let out := sectorStepSNxt_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t remVerts remEdges
      srcId lCur eCur tau nd sCur prevOV xyOn gLC glSo1 glSo2 radScur radBlk accB sNxt
    SectorLayerInv cert.hd.ac4 cert.hd.ac6 st0 t nBefore out ∧
    SectorAccExt accB out ∧ nd = out.1.getD srcId default := by
  unfold sectorStepSNxt_302
  dsimp only
  set gAddV := if t < aj - 1 then sNxt.g else 0
  set h3V := accB.2.2.2.2.2.2.hasH3 && t < aj - 1 && sNxt.g ≥ cert.hd.gmm
  have hC := sectorStepC2_302_pres cert gamMeta bktGams bkt eTot sj aj Lj sMaxEff t remVerts remEdges
    srcId lCur eCur nBefore tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur gAddV h3V accB
    htLt hSrcLt hNdEq hECurEq hInv
  have hD := sectorStepC4_302_pres cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t remVerts remEdges
    srcId lCur eCur nBefore tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur radBlk gAddV h3V _
    htLt hSrcLt hC.2.2 hECurEq hC.1
  have hF := sectorStepC6_302_pres cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t remVerts remEdges
    srcId lCur eCur nBefore tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur radBlk gAddV h3V _
    htLt hSrcLt hD.2.2 hECurEq hD.1
  exact ⟨hF.1, sectorAccExt_trans hC.2.1 (sectorAccExt_trans hD.2.1 hF.2.1), hF.2.2⟩

/-- Exact layer-sweep + completeness theorem for `buildOneSector302Exact` BEFORE pruning. -/
private theorem buildOneSector302Exact_raw_complete
    {st0 : D2BuilderState} (hwf : D2BuilderStateWF st0)
    (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (eTot sj aj Lj : Nat) (tau : V302) (sStart sEnd : Sig302) (xyOn : Bool)
    (gLC gx0Gl gy0Gl radX radY : List (Nat × Rat))
    {steps : List D2SectorStepInput}
    (hv : D2SectorChoiceValid cert.hd eTot aj Lj sStart sEnd steps)
    (hFcEq : st0.forbidC200 = cert.hd.fc200) :
    let sMaxEff := if cert.hd.ac6 then 2 else if cert.hd.ac4 then 1 else 0
    let sjt := if st0.secTag then sj else 0
    let rootKey : D2NdKey2 := ⟨0, 0, 0, 0, ⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, false⟩
    let stepRes := (List.range aj).foldl
      (sectorLayer302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff tau sStart sEnd xyOn
        gLC gx0Gl gy0Gl radX radY)
      (#[rootKey], #[], (K2Map.empty 64).insert rootKey 0, K2Map.empty 32, #[], #[0], st0)
    let (ndsRaw, trsRaw, _, _, _, endIdsRaw, stF) := stepRes
    D2BuilderStateWF stF ∧ D2BuilderStateExt st0 stF ∧
    (∀ tr ∈ trsRaw.toList, RawTransWF cert.hd.ac4 cert.hd.ac6 ndsRaw stF tr) ∧
    (∀ eid ∈ endIdsRaw.toList, eid < ndsRaw.size) ∧
    0 < ndsRaw.size ∧
    ∃ (rawPath : List D2RawTrans) (endId : Nat),
      IsSubseq rawPath trsRaw.toList ∧
      rawPath.length = aj ∧
      endId ∈ endIdsRaw.toList ∧
      rawPath.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) = some endId ∧
      (ndsRaw.getD endId default).eCur = sectorStepsEars steps ∧
      (ndsRaw.getD endId default).h3 = (st0.hasH3 && sectorStepsHasH3 cert.hd.gmm aj steps 0) ∧
      (∀ r : Fin aj,
        (rawPath.getD r.val default).bk = (steps[r.val]'(hv.len_eq ▸ r.isLt)).kind.toBlockKind ∧
        (rawPath.getD r.val default).cs.size =
          (if st0.e1Flag then (steps[r.val]'(hv.len_eq ▸ r.isLt)).kind.lDelta else 0) +
          (if 0 < r.val && st0.e1Flag then (steps[r.val - 1]'(by have := hv.len_eq; omega)).gNext else 0)) := by
  intro sMaxEff sjt rootKey stepRes
  let layerFn := sectorLayer302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff tau sStart sEnd xyOn
    gLC gx0Gl gy0Gl radX radY
  let initAcc : SectorBuildAcc :=
    (#[rootKey], #[], (K2Map.empty 64).insert rootKey 0, K2Map.empty 32, #[], #[0], st0)
  let PostLayerInv (k : Nat) (acc : SectorBuildAcc) : Prop :=
    D2BuilderStateWF acc.2.2.2.2.2.2 ∧
    D2BuilderStateExt st0 acc.2.2.2.2.2.2 ∧
    K2MapFullWF acc.2.2.1 ∧
    (∀ key id, acc.2.2.1.find? key = some id → id < acc.1.size ∧ acc.1.getD id default = key) ∧
    (∀ i < acc.1.size, acc.2.2.1.find? (acc.1.getD i default) = some i) ∧
    K2MapFullWF acc.2.2.2.1 ∧
    (∀ v id, acc.2.2.2.1.find? v = some id →
      id < acc.2.2.2.2.1.size ∧ acc.2.2.2.2.1.getD id default = v) ∧
    0 < acc.1.size ∧
    (∀ i < acc.1.size, (acc.1.getD i default).stepT ≤ k) ∧
    (k = 0 → ∀ i < acc.1.size, (acc.1.getD i default).eCur = 0) ∧
    (∀ id ∈ acc.2.2.2.2.2.1.toList, id < acc.1.size ∧ (acc.1.getD id default).stepT = k) ∧
    (∀ tr ∈ acc.2.1.toList, RawTransWF cert.hd.ac4 cert.hd.ac6 acc.1 acc.2.2.2.2.2.2 tr) ∧
    ∃ (path : List D2RawTrans) (curId : Nat),
      IsSubseq path acc.2.1.toList ∧
      path.length = k ∧
      curId ∈ acc.2.2.2.2.2.1.toList ∧
      path.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) = some curId ∧
      (acc.1.getD curId default).eCur = sectorStepsEars (steps.take k) ∧
      (k < aj → (acc.1.getD curId default).lCur = sectorStepsOuter aj (steps.take k) 0) ∧
      (0 < k → k < aj → (acc.1.getD curId default).sig = ⟨0, (steps.getD (k - 1) ⟨0, .c2⟩).gNext, 0, sjt, 0⟩) ∧
      (acc.1.getD curId default).h3 = (st0.hasH3 && sectorStepsHasH3 cert.hd.gmm aj (steps.take k) 0) ∧
      (∀ r : Fin k,
        k ≤ aj →
        (path.getD r.val default).bk = (steps.getD r.val ⟨0, .c2⟩).kind.toBlockKind ∧
        (path.getD r.val default).cs.size =
          (if st0.e1Flag then (steps.getD r.val ⟨0, .c2⟩).kind.lDelta else 0) +
          (if 0 < r.val && st0.e1Flag then (steps.getD (r.val - 1) ⟨0, .c2⟩).gNext else 0))
  have hBase : PostLayerInv 0 initAcc := by
    refine ⟨hwf, d2BuilderStateExt_refl st0, (k2Map_insert_fullWF (k2Map_empty_fullWF 64) rootKey 0).1, ?_, ?_,
      k2Map_empty_fullWF 32, ?_, by change 0 < (#[rootKey] : Array D2NdKey2).size; simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro key id hf
      rw [k2Map_insert_find? (k2Map_empty_fullWF 64)] at hf
      by_cases hk : key = rootKey
      · subst hk; simp only [↓reduceIte, Option.some.injEq] at hf
        subst hf; exact ⟨by change 0 < (#[rootKey] : Array D2NdKey2).size; simp, rfl⟩
      · simp only [hk, ↓reduceIte] at hf
        exfalso
        rcases (k2Map_find?_eq_some_iff (k2Map_empty_fullWF 64) key id).mp hf with ⟨i, hi, hg⟩
        have : (K2Map.empty 64 : K2Map D2NdKey2 Nat).buckets[i]'hi = none := by simp [K2Map.empty]
        rw [this] at hg; cases hg
    · intro i hi
      have hi0 : i = 0 := by simp [initAcc] at hi; omega
      subst hi0
      rw [k2Map_insert_find? (k2Map_empty_fullWF 64)]
      simp [initAcc]
    · intro v id hf
      exfalso
      rcases (k2Map_find?_eq_some_iff (k2Map_empty_fullWF 32) v id).mp hf with ⟨i, hi, hg⟩
      have : (K2Map.empty 32 : K2Map V302 Nat).buckets[i]'hi = none := by simp [K2Map.empty]
      rw [this] at hg; cases hg
    · intro i hi
      have hi0 : i = 0 := by simp [initAcc] at hi; omega
      subst hi0; simp [initAcc, rootKey]
    · intro _ i hi
      have hi0 : i = 0 := by simp [initAcc] at hi; omega
      subst hi0; simp [initAcc, rootKey]
    · intro id hid
      simp only [initAcc, List.mem_singleton] at hid
      subst hid; exact ⟨by change 0 < (#[rootKey] : Array D2NdKey2).size; simp, rfl⟩
    · intro tr htr; cases htr
    · refine ⟨[], 0, isSubseq_nil _, rfl, by simp [initAcc], rfl, rfl,
        fun _ => rfl, fun h _ => by omega, ?_, fun r _ => by exact absurd r.isLt (Nat.not_lt_zero _)⟩
      simp [initAcc, rootKey, sectorStepsHasH3]
  have hInd : ∀ k ≤ aj, PostLayerInv k ((List.range k).foldl layerFn initAcc) := by
    intro k
    induction k with
    | zero => intro _; simpa using hBase
    | succ t ih =>
      intro htLe
      have htLt : t < aj := by omega
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prevAcc := (List.range t).foldl layerFn initAcc
      have hPrev := ih (by omega)
      rcases prevAcc with ⟨nds, trs, mp, vmp, vlist, curIds, s⟩
      obtain ⟨hStWF, hStExt, hMpWF, hMpVal, hMpInv, hVmpWF, hVmpVal, hNdsPos, hPreStep, hZeroE,
        hCurVal, hTrsWF, path0, src0, hPath0Sub, hPath0Len, hSrc0Cur, hPath0Walk, hSrc0E, hSrc0L,
        hSrc0Sig, hSrc0H3, hPath0Spec⟩ := hPrev
      set startAcc : SectorBuildAcc := (nds, trs, mp, vmp, vlist, #[], s)
      have hStartInv : SectorLayerInv cert.hd.ac4 cert.hd.ac6 st0 t nds.size startAcc :=
        ⟨hStWF, hStExt, hMpWF, hMpVal, hMpInv, hVmpWF, hVmpVal, le_rfl, hPreStep,
         fun i hge hlt => absurd hlt (Nat.not_lt_of_ge hge),
         (fun _ h => by cases h), hTrsWF⟩
      set remVerts := if aj ≥ t + 2 then aj - 2 - t else 0
      set remEdges := aj - 1 - t
      set glSo1 := if sj == 0 && t == 0 then gx0Gl else []
      set glSo2 := if sj == 0 && t == aj - 1 then gy0Gl else []
      set nxtOpts : List Sig302 :=
        if t == aj - 1 then [sEnd]
        else (List.range (cert.hd.gmc + 1)).map (fun g => ⟨0, g, 0, sjt, 0⟩)
      set sortedCurIds := if t == 0 || curIds.size ≤ 1 then curIds else curIds.mergeSort (cmpD2Nd2 nds vlist)
      have hSortedMem : ∀ id, id ∈ sortedCurIds.toList ↔ id ∈ curIds.toList := by
        intro id
        dsimp only [sortedCurIds]
        split_ifs
        · rfl
        · rw [Array.mem_toList_iff, Array.mem_toList_iff, Array.mem_mergeSort]
      let srcFn := sectorStepSrc_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t
        remVerts remEdges tau sStart xyOn gLC glSo1 glSo2 radX radY nxtOpts
      have hSrcPres : ∀ (accA : SectorBuildAcc) (srcId : Nat),
          srcId ∈ sortedCurIds.toList →
          SectorLayerInv cert.hd.ac4 cert.hd.ac6 st0 t nds.size accA →
          SectorAccExt startAcc accA →
          SectorLayerInv cert.hd.ac4 cert.hd.ac6 st0 t nds.size (srcFn accA srcId) ∧
          SectorAccExt accA (srcFn accA srcId) := by
        intro accA srcId hSrcM hIA hExtA
        have hSrcLt : srcId < nds.size := (hCurVal srcId ((hSortedMem srcId).mp hSrcM)).1
        dsimp only [srcFn]
        unfold sectorStepSrc_302
        dsimp only
        have hECurEq : (if t == 0 then 0 else (accA.1.getD srcId default).eCur) =
            (accA.1.getD srcId default).eCur := by
          by_cases ht0 : t = 0
          · simp only [ht0, beq_self_eq_true, ↓reduceIte]
            rw [hExtA.nds_eq srcId hSrcLt, hZeroE ht0 srcId hSrcLt]
          · simp [beq_false_of_ne ht0]
        refine (fun hL => ⟨hL.1, hL.2.1⟩) (foldl_sectorAcc_nd_pres _
          (fun aB sn hIB hNB => sectorStepSNxt_302_pres cert gamMeta bktGams bkt eTot sj aj Lj sjt
            sMaxEff t remVerts remEdges srcId _ _ nds.size tau _ _ _ xyOn gLC glSo1 glSo2 _ _
            aB sn htLt hSrcLt hNB hECurEq hIB)
          nxtOpts accA hIA rfl)
      have hOuterSweep : ∀ (xs : List Nat) (a0 : SectorBuildAcc),
          (∀ id ∈ xs, id ∈ sortedCurIds.toList) →
          SectorLayerInv cert.hd.ac4 cert.hd.ac6 st0 t nds.size a0 →
          SectorAccExt startAcc a0 →
          SectorLayerInv cert.hd.ac4 cert.hd.ac6 st0 t nds.size (xs.foldl srcFn a0) ∧
          SectorAccExt a0 (xs.foldl srcFn a0) := by
        intro xs
        induction xs with
        | nil => intro a0 _ h0 _; exact ⟨h0, sectorAccExt_refl a0⟩
        | cons x rest ihO =>
          intro a0 hxSub h0 hExt0
          have h1 := hSrcPres a0 x (hxSub x List.mem_cons_self) h0 hExt0
          have h2 := ihO (srcFn a0 x) (fun y hy => hxSub y (List.mem_cons_of_mem x hy))
            h1.1 (sectorAccExt_trans hExt0 h1.2)
          exact ⟨h2.1, sectorAccExt_trans h1.2 h2.2⟩
      have hOuterHits : ∀ (xs : List Nat) (a0 : SectorBuildAcc) (x0 : Nat),
          (∀ id ∈ xs, id ∈ sortedCurIds.toList) → x0 ∈ xs →
          SectorLayerInv cert.hd.ac4 cert.hd.ac6 st0 t nds.size a0 →
          SectorAccExt startAcc a0 →
          ∃ aMid, SectorLayerInv cert.hd.ac4 cert.hd.ac6 st0 t nds.size aMid ∧
            SectorAccExt startAcc aMid ∧
            SectorAccExt (srcFn aMid x0) (xs.foldl srcFn a0) := by
        intro xs
        induction xs with
        | nil => intro _ _ _ h; cases h
        | cons x rest ihO =>
          intro a0 x0 hxSub hx0 h0 hExt0
          rcases List.mem_cons.mp hx0 with rfl | hrest
          · have h1 := hSrcPres a0 x0 (hxSub x0 List.mem_cons_self) h0 hExt0
            have h2 := hOuterSweep rest (srcFn a0 x0)
              (fun y hy => hxSub y (List.mem_cons_of_mem x0 hy)) h1.1 (sectorAccExt_trans hExt0 h1.2)
            exact ⟨a0, h0, hExt0, h2.2⟩
          · have h1 := hSrcPres a0 x (hxSub x List.mem_cons_self) h0 hExt0
            exact ihO (srcFn a0 x) x0 (fun y hy => hxSub y (List.mem_cons_of_mem x hy))
              hrest h1.1 (sectorAccExt_trans hExt0 h1.2)
      have hLayerEq : layerFn (nds, trs, mp, vmp, vlist, curIds, s) t =
          sortedCurIds.toList.foldl srcFn startAcc := by
        dsimp only [layerFn, sectorLayer302]
        rw [← Array.foldl_toList]
      rw [hLayerEq]
      set finAcc := sortedCurIds.toList.foldl srcFn startAcc
      have hFinRes := hOuterSweep sortedCurIds.toList startAcc (fun _ h => h) hStartInv (sectorAccExt_refl startAcc)
      have hFinInv := hFinRes.1
      -- Witness at `src0`
      obtain ⟨accMid, hMidInv, hMidExt, hMidTail⟩ :=
        hOuterHits sortedCurIds.toList startAcc src0 (fun _ h => h) ((hSortedMem src0).mpr hSrc0Cur)
          hStartInv (sectorAccExt_refl startAcc)
      have hSrc0Lt : src0 < nds.size := (hCurVal src0 hSrc0Cur).1
      set nd0 := accMid.1.getD src0 default
      have hNd0EqOrig : nd0 = nds.getD src0 default := hMidExt.nds_eq src0 hSrc0Lt
      set sCur0 : Sig302 := if t == 0 then sStart else nd0.sig
      set lCur0 : Nat := if t == 0 then 0 else nd0.lCur
      set eCur0 : Nat := if t == 0 then 0 else nd0.eCur
      have hECur0Val : eCur0 = sectorStepsEars (steps.take t) := by
        dsimp only [eCur0]
        by_cases ht0 : t = 0
        · simp [ht0, sectorStepsEars]
        · simp only [beq_false_of_ne ht0, Bool.false_eq_true, ↓reduceIte]
          rw [hNd0EqOrig, hSrc0E]
      have hECur0EqNd : eCur0 = nd0.eCur := by rw [hECur0Val, hNd0EqOrig, hSrc0E]
      have hLCur0Val : lCur0 = sectorStepsOuter aj (steps.take t) 0 := by
        dsimp only [lCur0]
        by_cases ht0 : t = 0
        · simp [ht0, sectorStepsOuter]
        · simp only [beq_false_of_ne ht0, Bool.false_eq_true, ↓reduceIte]
          rw [hNd0EqOrig, hSrc0L htLt]
      have hSCur0Val : sCur0 = if t = 0 then sStart else ⟨0, (steps.getD (t - 1) ⟨0, .c2⟩).gNext, 0, sjt, 0⟩ := by
        dsimp only [sCur0]
        by_cases ht0 : t = 0
        · simp [ht0]
        · simp only [beq_false_of_ne ht0, Bool.false_eq_true, ht0, ↓reduceIte]
          rw [hNd0EqOrig, hSrc0Sig (by omega) htLt]
      have hNd0H3 : nd0.h3 = (st0.hasH3 && sectorStepsHasH3 cert.hd.gmm aj (steps.take t) 0) := by
        rw [hNd0EqOrig, hSrc0H3]
      have htSteps : t < steps.length := hv.len_eq ▸ htLt
      set stStep := steps[t]'htSteps
      set sNxt0 : Sig302 := if t == aj - 1 then sEnd else ⟨0, stStep.gNext, 0, sjt, 0⟩
      have hsNxt0Mem : sNxt0 ∈ nxtOpts := by
        dsimp only [sNxt0, nxtOpts]
        by_cases hlast : (t == aj - 1) = true
        · simp [hlast]
        · simp only [hlast, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_range]
          have hlt1 : t < aj - 1 := by
            have hne : t ≠ aj - 1 := fun h => hlast (beq_iff_eq.mpr h)
            omega
          exact ⟨stStep.gNext, by have := hv.gNext_le t htLt hlt1; dsimp only [stStep]; omega, rfl⟩
      set radScur0 := if t > 0 && sCur0.g > 0 then
          if sj == 0 && (if t > 0 then lCur0 - sCur0.g else 0) == 0 then radX
          else if sj == 1 && (if t > 0 then lCur0 - sCur0.g else 0) == 0 then radY else []
        else []
      set radBlk0 := if t > 0 && sCur0.g > 0 then []
        else if sj == 0 && (if t > 0 then lCur0 - sCur0.g else 0) == 0 then radX
        else if sj == 1 && (if t > 0 then lCur0 - sCur0.g else 0) == 0 then radY else []
      set prevOV0 := if t == 0 then default else accMid.2.2.2.2.1.getD nd0.prevOId default
      let sNxtFn := sectorStepSNxt_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t
        remVerts remEdges src0 lCur0 eCur0 tau nd0 sCur0 prevOV0 xyOn gLC glSo1 glSo2 radScur0 radBlk0
      obtain ⟨accM2, hM2Inv, hM2Ext, hM2Nd, hM2Tail⟩ :=
        foldl_sectorAcc_nd_hits sNxtFn
          (fun aB sn hIB hNB => sectorStepSNxt_302_pres cert gamMeta bktGams bkt eTot sj aj Lj sjt
            sMaxEff t remVerts remEdges src0 lCur0 eCur0 nds.size tau nd0 sCur0 prevOV0 xyOn
            gLC glSo1 glSo2 radScur0 radBlk0 aB sn htLt hSrc0Lt hNB hECur0EqNd hIB)
          nxtOpts accMid hMidInv rfl hsNxt0Mem
      have hM2FromStart : SectorAccExt startAcc accM2 := sectorAccExt_trans hMidExt hM2Ext
      have hM2ToFin : SectorAccExt (sNxtFn accM2 sNxt0) finAcc :=
        sectorAccExt_trans hM2Tail hMidTail
      -- Common arithmetic for `okL = true` and `eCur0 + de ≤ eTot`
      have hSplit1 := sectorSteps_split aj steps (t + 1)
      have hTake1 := sectorSteps_take_succ cert.hd.gmm aj steps htSteps
      have hSuf1 := sectorSteps_suffix_bounds hv (t + 1) (by omega)
      have hEarsNext : eCur0 + stStep.kind.earDelta = sectorStepsEars (steps.take (t + 1)) := by
        rw [hECur0Val, hTake1.1]
      have hEarsNextLe : eCur0 + stStep.kind.earDelta ≤ eTot := by
        have := hv.ears_le; omega
      have hGAddV : (if t < aj - 1 then sNxt0.g else 0) = (if t < aj - 1 then stStep.gNext else 0) := by
        by_cases hlt1 : t < aj - 1
        · simp [hlt1, sNxt0, beq_false_of_ne (by omega : t ≠ aj - 1)]
        · simp [hlt1]
      have hOuterNext : lCur0 + (if t < aj - 1 then sNxt0.g else 0) + stStep.kind.lDelta =
          sectorStepsOuter aj (steps.take (t + 1)) 0 := by
        rw [hLCur0Val, hGAddV, hTake1.2.1]
      have hOkLTrue :
          let lN := lCur0 + (if t < aj - 1 then sNxt0.g else 0) + stStep.kind.lDelta
          let maxERem := min (eTot - (eCur0 + stStep.kind.earDelta)) (remEdges * sMaxEff)
          (if t < aj - 1 then
            lN ≤ Lj && Lj - lN ≤ remVerts * cert.hd.gmc + maxERem * cert.hd.gmt
           else lN == Lj) = true := by
        dsimp only
        rw [hOuterNext]
        by_cases hlt1 : t < aj - 1
        · simp only [hlt1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
          have hOutEq : Lj = sectorStepsOuter aj (steps.take (t + 1)) 0 +
              sectorStepsOuter aj (steps.drop (t + 1)) (t + 1) := by
            rw [← hv.outer_eq, hSplit1.2]
          have hDiff : Lj - sectorStepsOuter aj (steps.take (t + 1)) 0 =
              sectorStepsOuter aj (steps.drop (t + 1)) (t + 1) := by omega
          have hEarSufLe1 : sectorStepsEars (steps.drop (t + 1)) ≤ eTot - (eCur0 + stStep.kind.earDelta) := by
            have := hv.ears_le; omega
          have hEarSufLe2 : sectorStepsEars (steps.drop (t + 1)) ≤ remEdges * sMaxEff := by
            have hre : remEdges = aj - (t + 1) := by dsimp only [remEdges]; omega
            rw [hre]; exact hSuf1.1
          have hEarMin : sectorStepsEars (steps.drop (t + 1)) ≤
              min (eTot - (eCur0 + stStep.kind.earDelta)) (remEdges * sMaxEff) :=
            le_min hEarSufLe1 hEarSufLe2
          have hRvEq : remVerts = (if aj ≥ t + 1 + 1 then aj - 1 - (t + 1) else 0) := by
            dsimp only [remVerts]; split_ifs <;> omega
          refine ⟨by omega, ?_⟩
          rw [hDiff, hRvEq]
          exact le_trans hSuf1.2 (Nat.add_le_add_left (Nat.mul_le_mul_right cert.hd.gmt hEarMin) _)
        · simp only [hlt1, ↓reduceIte, beq_iff_eq]
          have hEqAj : t + 1 = aj := by omega
          have hAll : steps.take (t + 1) = steps := by
            rw [hEqAj, ← hv.len_eq]; exact List.take_length
          rw [hAll, hv.outer_eq]
      -- Unpack `sNxtFn accM2 sNxt0` into C2 → C4 → C6
      set gAddV0 := if t < aj - 1 then sNxt0.g else 0
      set h3V0 := accM2.2.2.2.2.2.2.hasH3 && t < aj - 1 && sNxt0.g ≥ cert.hd.gmm
      have hH3V0Eq : h3V0 = (st0.hasH3 && decide (t < aj - 1) && decide (cert.hd.gmm ≤ sNxt0.g)) := by
        simp [h3V0, hM2Inv.st_ext.hasH3_eq]
      set accC0 := sectorStepC2_302 cert gamMeta bktGams bkt eTot sj aj Lj sMaxEff t remVerts remEdges
        src0 lCur0 eCur0 tau nd0 sCur0 sNxt0 prevOV0 xyOn gLC glSo1 glSo2 radScur0 gAddV0 h3V0 accM2
      set accD0 := sectorStepC4_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t remVerts remEdges
        src0 lCur0 eCur0 tau nd0 sCur0 sNxt0 prevOV0 xyOn gLC glSo1 glSo2 radScur0 radBlk0 gAddV0 h3V0 accC0
      have hC0 := sectorStepC2_302_pres cert gamMeta bktGams bkt eTot sj aj Lj sMaxEff t remVerts remEdges
        src0 lCur0 eCur0 nds.size tau nd0 sCur0 sNxt0 prevOV0 xyOn gLC glSo1 glSo2 radScur0 gAddV0 h3V0 accM2
        htLt hSrc0Lt hM2Nd hECur0EqNd hM2Inv
      have hD0 := sectorStepC4_302_pres cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t remVerts remEdges
        src0 lCur0 eCur0 nds.size tau nd0 sCur0 sNxt0 prevOV0 xyOn gLC glSo1 glSo2 radScur0 radBlk0 gAddV0 h3V0 accC0
        htLt hSrc0Lt hC0.2.2 hECur0EqNd hC0.1
      have hF0 := sectorStepC6_302_pres cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t remVerts remEdges
        src0 lCur0 eCur0 nds.size tau nd0 sCur0 sNxt0 prevOV0 xyOn gLC glSo1 glSo2 radScur0 radBlk0 gAddV0 h3V0 accD0
        htLt hSrc0Lt hD0.2.2 hECur0EqNd hD0.1
      have hDToFin : SectorAccExt accD0 finAcc := sectorAccExt_trans hF0.2.1 hM2ToFin
      have hCToFin : SectorAccExt accC0 finAcc := sectorAccExt_trans hD0.2.1 hDToFin
      -- Shared upgrade helper from any `emitCand302_spec` hit to layer-`t+1` postcondition
      have hFinishEmit : ∀ (accIn accOut : SectorBuildAcc) (tr : D2RawTrans)
          (h3B : Bool) (cbLen : Nat),
          SectorAccExt startAcc accIn →
          SectorLayerInv cert.hd.ac4 cert.hd.ac6 st0 t nds.size accOut →
          SectorAccExt accOut finAcc →
          accOut.2.1 = accIn.2.1.push tr →
          tr.src = src0 →
          tr.bk = stStep.kind.toBlockKind →
          tr.dst ∈ accOut.2.2.2.2.2.1.toList →
          (accOut.1.getD tr.dst default).eCur = eCur0 + stStep.kind.earDelta →
          (accOut.1.getD tr.dst default).h3 =
            (if t == aj - 1 then
              st0.hasH3 && (nd0.h3 || (st0.hasH3 && decide (t < aj - 1) && decide (cert.hd.gmm ≤ sNxt0.g)) || h3B)
             else nd0.h3 || (st0.hasH3 && decide (t < aj - 1) && decide (cert.hd.gmm ≤ sNxt0.g)) || h3B) →
          (t < aj - 1 →
            (accOut.1.getD tr.dst default).lCur = lCur0 + gAddV0 + stStep.kind.lDelta ∧
            (accOut.1.getD tr.dst default).sig = sNxt0) →
          h3B = (st0.hasH3 && match stStep.kind with
            | .c2 => false
            | .c4 gT => decide (cert.hd.gmm ≤ gT)
            | .c6 _ gA gB => decide (cert.hd.gmm ≤ gA) || decide (cert.hd.gmm ≤ gB)) →
          cbLen = (if st0.e1Flag then stStep.kind.lDelta else 0) →
          tr.cs.size = cbLen + (if t > 0 && st0.e1Flag then sCur0.g else 0) →
          ∃ tr' : D2RawTrans,
            IsSubseq (path0 ++ [tr']) finAcc.2.1.toList ∧
            tr'.src = src0 ∧ tr'.bk = stStep.kind.toBlockKind ∧
            tr'.dst ∈ finAcc.2.2.2.2.2.1.toList ∧
            (finAcc.1.getD tr'.dst default).eCur = sectorStepsEars (steps.take (t + 1)) ∧
            (t + 1 < aj → (finAcc.1.getD tr'.dst default).lCur = sectorStepsOuter aj (steps.take (t + 1)) 0) ∧
            (t + 1 < aj → (finAcc.1.getD tr'.dst default).sig = ⟨0, stStep.gNext, 0, sjt, 0⟩) ∧
            (finAcc.1.getD tr'.dst default).h3 =
              (st0.hasH3 && sectorStepsHasH3 cert.hd.gmm aj (steps.take (t + 1)) 0) ∧
            tr'.cs.size =
              (if st0.e1Flag then stStep.kind.lDelta else 0) +
              (if 0 < t && st0.e1Flag then (steps.getD (t - 1) ⟨0, .c2⟩).gNext else 0) := by
        intro accIn accOut tr h3B cbLen hExtIn hOutInv hExtFin hPush hSrc hBk hDstM hEC hH3 hMid hH3B hCb hCs
        have hDstLtOut : tr.dst < accOut.1.size := (hOutInv.nxt_mem_valid tr.dst hDstM).2.1
        have hDstEqFin : finAcc.1.getD tr.dst default = accOut.1.getD tr.dst default :=
          hExtFin.nds_eq tr.dst hDstLtOut
        refine ⟨tr, ?_, hSrc, hBk, hExtFin.nxt_sub tr.dst hDstM, ?_, ?_, ?_, ?_, ?_⟩
        · have hSub1 : IsSubseq path0 accIn.2.1.toList := isSubseq_trans hPath0Sub hExtIn.trs_sub
          have hSub2 : IsSubseq (path0 ++ [tr]) accOut.2.1.toList := by
            rw [hPush]; exact isSubseq_push_append tr hSub1
          exact isSubseq_trans hSub2 hExtFin.trs_sub
        · rw [hDstEqFin, hEC, hEarsNext]
        · intro hlt
          rw [hDstEqFin, (hMid (by omega)).1]; exact hOuterNext
        · intro hlt
          rw [hDstEqFin, (hMid (by omega)).2]
          simp [sNxt0, beq_false_of_ne (by omega : t ≠ aj - 1)]
        · have hT3 : sectorStepsHasH3 cert.hd.gmm aj (steps.take (t + 1)) 0 =
              (sectorStepsHasH3 cert.hd.gmm aj (steps.take t) 0 ||
                (decide (t < aj - 1) && decide (cert.hd.gmm ≤ stStep.gNext)) ||
                (match stStep.kind with
                 | .c2 => false
                 | .c4 gT => decide (cert.hd.gmm ≤ gT)
                 | .c6 _ gA gB => decide (cert.hd.gmm ≤ gA) || decide (cert.hd.gmm ≤ gB))) := hTake1.2.2
          rw [hDstEqFin, hH3, hNd0H3, hH3B, hT3]
          have hG : (decide (t < aj - 1) && decide (cert.hd.gmm ≤ sNxt0.g)) =
              (decide (t < aj - 1) && decide (cert.hd.gmm ≤ stStep.gNext)) := by
            by_cases hlt1 : t < aj - 1
            · simp [hlt1, sNxt0, beq_false_of_ne (by omega : t ≠ aj - 1)]
            · simp [hlt1]
          have hV : (st0.hasH3 && decide (t < aj - 1) && decide (cert.hd.gmm ≤ sNxt0.g)) =
              (st0.hasH3 && (decide (t < aj - 1) && decide (cert.hd.gmm ≤ stStep.gNext))) := by
            rw [Bool.and_assoc, hG]
          rw [hV]
          generalize (match stStep.kind with
            | .c2 => false
            | .c4 gT => decide (cert.hd.gmm ≤ gT)
            | .c6 _ gA gB => decide (cert.hd.gmm ≤ gA) || decide (cert.hd.gmm ≤ gB)) = bKind
          cases st0.hasH3 <;> cases (t == aj - 1) <;>
            cases sectorStepsHasH3 cert.hd.gmm aj (steps.take t) 0 <;>
            cases (decide (t < aj - 1) && decide (cert.hd.gmm ≤ stStep.gNext)) <;>
            cases bKind <;> rfl
        · rw [hCs, hCb]
          congr 1
          by_cases ht0 : t = 0
          · simp [ht0]
          · have hsG : sCur0.g = (steps.getD (t - 1) ⟨0, .c2⟩).gNext := by
              rw [hSCur0Val]; simp [ht0]
            simp [show 0 < t by omega, hsG]
      -- Dispatch on `stStep.kind`
      have hEmitHit :
          ∃ tr' : D2RawTrans,
            IsSubseq (path0 ++ [tr']) finAcc.2.1.toList ∧
            tr'.src = src0 ∧ tr'.bk = stStep.kind.toBlockKind ∧
            tr'.dst ∈ finAcc.2.2.2.2.2.1.toList ∧
            (finAcc.1.getD tr'.dst default).eCur = sectorStepsEars (steps.take (t + 1)) ∧
            (t + 1 < aj → (finAcc.1.getD tr'.dst default).lCur = sectorStepsOuter aj (steps.take (t + 1)) 0) ∧
            (t + 1 < aj → (finAcc.1.getD tr'.dst default).sig = ⟨0, stStep.gNext, 0, sjt, 0⟩) ∧
            (finAcc.1.getD tr'.dst default).h3 =
              (st0.hasH3 && sectorStepsHasH3 cert.hd.gmm aj (steps.take (t + 1)) 0) ∧
            tr'.cs.size =
              (if st0.e1Flag then stStep.kind.lDelta else 0) +
              (if 0 < t && st0.e1Flag then (steps.getD (t - 1) ⟨0, .c2⟩).gNext else 0) := by
        have hKindOk := hv.kind_ok t htLt
        dsimp only at hKindOk
        cases hKd : stStep.kind with
        | c2 =>
          dsimp only [stStep] at hKd
          rw [hKd] at hKindOk
          have hOkL2 : (if t < aj - 1 then
              lCur0 + (if t < aj - 1 then sNxt0.g else 0) + 0 ≤ Lj &&
              Lj - (lCur0 + (if t < aj - 1 then sNxt0.g else 0) + 0) ≤
                remVerts * cert.hd.gmc + min (eTot - (eCur0 + 0)) (remEdges * sMaxEff) * cert.hd.gmt
            else lCur0 + (if t < aj - 1 then sNxt0.g else 0) + 0 == Lj) = true := by
            simpa [stStep, hKd, D2SectorChoiceKind.earDelta, D2SectorChoiceKind.lDelta] using hOkLTrue
          have hNotForb :
              (accM2.2.2.2.2.2.2.forbidC200 && sCur0.xb == 0 && sNxt0.xb == 0 && sCur0.g == 0 && sNxt0.g == 0) = false := by
            apply Bool.eq_false_iff.mpr; intro hT
            simp only [Bool.and_eq_true, beq_iff_eq] at hT
            have hfc : cert.hd.fc200 = true := by
              rw [← hFcEq, ← hM2Inv.st_ext.forbidC200_eq]; exact hT.1.1.1.1
            have hpxb : (if t = 0 then sStart.xb else 0) = 0 := by
              by_cases ht0 : t = 0
              · simp only [ht0, ↓reduceIte]; simpa [hSCur0Val, ht0] using hT.1.1.1.2
              · simp [ht0]
            have hnxb : (if t < aj - 1 then 0 else sEnd.xb) = 0 := by
              by_cases hlt1 : t < aj - 1
              · simp only [hlt1, ↓reduceIte]
              · simp only [hlt1, ↓reduceIte]
                simpa [sNxt0, beq_iff_eq.mpr (by omega : t = aj - 1)] using hT.1.1.2
            have hpg : (if t = 0 then sStart.g else (steps[t - 1]'(by have := hv.len_eq; omega)).gNext) = 0 := by
              by_cases ht0 : t = 0
              · simp only [ht0, ↓reduceIte]; simpa [hSCur0Val, ht0] using hT.1.2
              · simp only [ht0, ↓reduceIte]
                have hgt : steps.getD (t - 1) ⟨0, .c2⟩ = steps[t - 1]'(by have := hv.len_eq; omega) := by
                  simp [List.getD, List.getElem?_eq_getElem (show t - 1 < steps.length by have := hv.len_eq; omega)]
                have h1 := hT.1.2
                rw [hSCur0Val] at h1
                simp only [ht0, ↓reduceIte] at h1
                rw [hgt] at h1
                exact h1
            have hng : (if t < aj - 1 then stStep.gNext else sEnd.g) = 0 := by
              by_cases hlt1 : t < aj - 1
              · simp only [hlt1, ↓reduceIte]
                simpa [sNxt0, beq_false_of_ne (by omega : t ≠ aj - 1)] using hT.2
              · simp only [hlt1, ↓reduceIte]
                simpa [sNxt0, beq_iff_eq.mpr (by omega : t = aj - 1)] using hT.2
            exact hKindOk ⟨hfc, hpxb, hnxb, hpg, hng⟩
          have hOk2 : (if t < aj - 1 then
              lCur0 + gAddV0 ≤ Lj &&
              Lj - (lCur0 + gAddV0) ≤ remVerts * cert.hd.gmc + min (eTot - eCur0) (remEdges * sMaxEff) * cert.hd.gmt
            else lCur0 + gAddV0 == Lj) = true := by
            simpa [gAddV0] using hOkL2
          set oR2 := oBetween302 accM2.2.2.2.2.2.2.secTag xyOn sCur0 sNxt0 sj lCur0 Lj bkt.gX bkt.gY
          have hAccCEq : accC0 =
              let (f2, ie2, s2) := getC2_302 accM2.2.2.2.2.2.2 sCur0 sNxt0 oR2 tau sj xyOn glSo1 glSo2
              emitCand302 gamMeta bktGams bkt aj t src0 lCur0 eCur0 nd0 sCur0 sNxt0 prevOV0
                xyOn gLC radScur0 gAddV0 h3V0
                (accM2.1, accM2.2.1, accM2.2.2.1, accM2.2.2.2.1, accM2.2.2.2.2.1, accM2.2.2.2.2.2.1, s2)
                .c2 0 0 oR2 oR2 (min sNxt0.g 2) sNxt0.tp (min sCur0.g 2) sCur0.tp f2 [] [] ie2 [] false := by
            dsimp only [accC0, oR2]; unfold sectorStepC2_302
            simp only [hNotForb, Bool.false_eq_true, ↓reduceIte, hOk2, Bool.not_true]
          generalize hr2 : getC2_302 accM2.2.2.2.2.2.2 sCur0 sNxt0 oR2 tau sj xyOn glSo1 glSo2 = r2
          rcases r2 with ⟨f2, ie2, s2⟩
          have h2 := getC2_302_spec_eq hM2Inv.st_wf hr2
          rw [hr2] at hAccCEq; dsimp only at hAccCEq
          have hU := sectorAcc_updSt accM2 s2 hM2Inv h2.1 h2.2.1
          have hE := emitCand302_spec_eq hAccCEq.symm htLt hU.1 hSrc0Lt hM2Nd hECur0EqNd rfl rfl h2.2.2.1
          obtain ⟨tr, hPush, hSrc, hBk, _, hDstM, hEC, hH3, hCase, hCs⟩ := hE.2.2
          have hRes := hFinishEmit _ accC0 tr false 0
            (sectorAccExt_trans hM2FromStart hU.2) hE.1 hCToFin
            hPush hSrc (by rw [hBk]; simp [stStep, hKd, D2SectorChoiceKind.toBlockKind])
            hDstM
            (by simpa [stStep, hKd, D2SectorChoiceKind.earDelta] using hEC)
            (by simpa [hH3V0Eq] using hH3)
            (fun hlt1 => by
              simp only [beq_false_of_ne (by omega : t ≠ aj - 1), Bool.false_eq_true, ↓reduceIte] at hCase
              exact ⟨by simpa [stStep, hKd, D2SectorChoiceKind.lDelta] using hCase.2.1, hCase.2.2.1⟩)
            (by simp [stStep, hKd]) (by simp [stStep, hKd, D2SectorChoiceKind.lDelta]) hCs
          simpa [stStep, hKd] using hRes
        | c4 gT =>
          dsimp only [stStep] at hKd
          rw [hKd] at hKindOk
          have hNotSkip4 : (!cert.hd.ac4 || eCur0 + 1 > eTot) = false := by
            simp only [hKindOk.1, Bool.not_true, Bool.false_or, decide_eq_false_iff_not]
            simpa [stStep, hKd, D2SectorChoiceKind.earDelta] using hEarsNextLe
          let c4Fn := sectorStepC4Body_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t
            remVerts remEdges src0 lCur0 eCur0 tau nd0 sCur0 sNxt0 prevOV0 xyOn gLC glSo1 glSo2 radScur0 radBlk0 gAddV0 h3V0
          have hAccDEq : accD0 = (List.range cert.hd.gmt).foldl c4Fn accC0 := by
            dsimp only [accD0]; unfold sectorStepC4_302
            simp only [hNotSkip4, Bool.false_eq_true, ↓reduceIte]; rfl
          obtain ⟨accX, hXInv, hXExt, hXNd, hXTail⟩ :=
            foldl_sectorAcc_nd_hits c4Fn
              (fun a gT0 hI hN => sectorStepC4Body_302_pres cert gamMeta bktGams bkt eTot sj aj Lj sjt
                sMaxEff t remVerts remEdges src0 lCur0 eCur0 nds.size tau nd0 sCur0 sNxt0 prevOV0
                xyOn gLC glSo1 glSo2 radScur0 radBlk0 gAddV0 h3V0 a gT0 htLt hKindOk.1 hSrc0Lt hN hECur0EqNd hI)
              (List.range cert.hd.gmt) accC0 hC0.1 hC0.2.2 (by rw [List.mem_range]; omega : gT - 1 ∈ _)
          have hgTEq : (gT - 1) + 1 = gT := by omega
          have hOk4 : (if t < aj - 1 then
              lCur0 + gAddV0 + gT ≤ Lj &&
              Lj - (lCur0 + gAddV0 + gT) ≤ remVerts * cert.hd.gmc + min (eTot - (eCur0 + 1)) (remEdges * sMaxEff) * cert.hd.gmt
            else lCur0 + gAddV0 + gT == Lj) = true := by
            simpa [stStep, hKd, D2SectorChoiceKind.earDelta, D2SectorChoiceKind.lDelta, gAddV0] using hOkLTrue
          set oL4 := oBetween302 accX.2.2.2.2.2.2.secTag xyOn sCur0 ⟨0, gT, 1, sjt, 0⟩ sj lCur0 Lj bkt.gX bkt.gY
          set oR4 := oBetween302 accX.2.2.2.2.2.2.secTag xyOn ⟨0, gT, 1, sjt, 0⟩ sNxt0 sj (lCur0 + gT) Lj bkt.gX bkt.gY
          have hBodyEq : c4Fn accX (gT - 1) =
              let (f4, b4, c4, ie4, sv4, sx') :=
                getC4_302 accX.2.2.2.2.2.2 gamMeta bktGams bkt sCur0 sNxt0 gT oL4 oR4 tau sj xyOn gLC glSo1 glSo2 radBlk0
              emitCand302 gamMeta bktGams bkt aj t src0 lCur0 eCur0 nd0 sCur0 sNxt0 prevOV0
                xyOn gLC radScur0 gAddV0 h3V0
                (accX.1, accX.2.1, accX.2.2.1, accX.2.2.2.1, accX.2.2.2.2.1, accX.2.2.2.2.2.1, sx')
                .c4 1 gT oL4 oR4 (min gT 2) 1 (min gT 2) 1 f4 b4 c4 ie4 sv4 (sx'.hasH3 && gT ≥ cert.hd.gmm) := by
            dsimp only [c4Fn, oL4, oR4]; unfold sectorStepC4Body_302
            simp only [hgTEq, hOk4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          generalize hr4 : getC4_302 accX.2.2.2.2.2.2 gamMeta bktGams bkt sCur0 sNxt0 gT oL4 oR4 tau sj xyOn gLC glSo1 glSo2 radBlk0 = r4
          rcases r4 with ⟨f4, b4, c4, ie4, sv4, sx'⟩
          have h4 := getC4_302_spec_eq hXInv.st_wf hr4
          rw [hr4] at hBodyEq; dsimp only at hBodyEq
          have hU := sectorAcc_updSt accX sx' hXInv h4.1 h4.2.1
          have hE := emitCand302_spec_eq hBodyEq.symm htLt hU.1 hSrc0Lt hXNd hECur0EqNd rfl hKindOk.1 h4.2.2.1
          obtain ⟨tr, hPush, hSrc, hBk, _, hDstM, hEC, hH3, hCase, hCs⟩ := hE.2.2
          have hOutToFin : SectorAccExt (c4Fn accX (gT - 1)) finAcc :=
            sectorAccExt_trans (by rw [← hAccDEq] at hXTail; exact hXTail) hDToFin
          have hInFromStart := sectorAccExt_trans hM2FromStart (sectorAccExt_trans hC0.2.1 (sectorAccExt_trans hXExt hU.2))
          have hRes := hFinishEmit _ (c4Fn accX (gT - 1)) tr (sx'.hasH3 && decide (gT ≥ cert.hd.gmm)) c4.length
            hInFromStart hE.1 hOutToFin
            hPush hSrc (by rw [hBk]; simp [stStep, hKd, D2SectorChoiceKind.toBlockKind])
            hDstM
            (by simpa [stStep, hKd, D2SectorChoiceKind.earDelta] using hEC)
            (by simpa [hH3V0Eq] using hH3)
            (fun hlt1 => by
              simp only [beq_false_of_ne (by omega : t ≠ aj - 1), Bool.false_eq_true, ↓reduceIte] at hCase
              exact ⟨by simpa [stStep, hKd, D2SectorChoiceKind.lDelta] using hCase.2.1, hCase.2.2.1⟩)
            (by simp [stStep, hKd, h4.2.1.hasH3_eq, hXInv.st_ext.hasH3_eq])
            (by simp [stStep, hKd, D2SectorChoiceKind.lDelta, h4.2.2.2.2, hXInv.st_ext.e1Flag_eq]) hCs
          simpa [stStep, hKd] using hRes
        | c6 diag gA gB =>
          dsimp only [stStep] at hKd
          rw [hKd] at hKindOk
          have hNotSkip6 : (!cert.hd.ac6 || eCur0 + 2 > eTot) = false := by
            simp only [hKindOk.1, Bool.not_true, Bool.false_or, decide_eq_false_iff_not]
            simpa [stStep, hKd, D2SectorChoiceKind.earDelta] using hEarsNextLe
          let c6BFn (gA' : Nat) := sectorStepC6B_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t
            remVerts remEdges src0 lCur0 eCur0 tau nd0 sCur0 sNxt0 prevOV0 xyOn gLC glSo1 glSo2 radScur0 radBlk0 gAddV0 h3V0 gA'
          let c6AFn (aA : SectorBuildAcc) (gA' : Nat) := (List.range (cert.hd.gmt + 1)).foldl (c6BFn gA') aA
          have hFToFin : SectorAccExt ((List.range (cert.hd.gmt + 1)).foldl c6AFn accD0) finAcc := by
            have hEq : sNxtFn accM2 sNxt0 = (List.range (cert.hd.gmt + 1)).foldl c6AFn accD0 := by
              dsimp only [sNxtFn, sectorStepSNxt_302, accC0, accD0, c6AFn, c6BFn, gAddV0, h3V0]
              unfold sectorStepC6_302
              simp only [hNotSkip6, Bool.false_eq_true, ↓reduceIte]
            rw [← hEq]; exact hM2ToFin
          obtain ⟨accA, hAInv, hAExt, hANd, hATail⟩ :=
            foldl_sectorAcc_nd_hits c6AFn
              (fun aA gA' hIA hNA => foldl_sectorAcc_nd_pres (c6BFn gA')
                (fun aX gB' hIX hNX => sectorStepC6B_302_pres cert gamMeta bktGams bkt eTot sj aj Lj sjt
                  sMaxEff t remVerts remEdges src0 lCur0 eCur0 nds.size tau nd0 sCur0 sNxt0 prevOV0
                  xyOn gLC glSo1 glSo2 radScur0 radBlk0 gAddV0 h3V0 gA' aX gB' htLt hKindOk.1 hSrc0Lt hNX hECur0EqNd hIX)
                (List.range (cert.hd.gmt + 1)) aA hIA hNA)
              (List.range (cert.hd.gmt + 1)) accD0 hD0.1 hD0.2.2 (by rw [List.mem_range]; omega : gA ∈ _)
          obtain ⟨accX, hXInv, hXExt, hXNd, hXTail⟩ :=
            foldl_sectorAcc_nd_hits (c6BFn gA)
              (fun aX gB' hIX hNX => sectorStepC6B_302_pres cert gamMeta bktGams bkt eTot sj aj Lj sjt
                sMaxEff t remVerts remEdges src0 lCur0 eCur0 nds.size tau nd0 sCur0 sNxt0 prevOV0
                xyOn gLC glSo1 glSo2 radScur0 radBlk0 gAddV0 h3V0 gA aX gB' htLt hKindOk.1 hSrc0Lt hNX hECur0EqNd hIX)
              (List.range (cert.hd.gmt + 1)) accA hAInv hANd (by rw [List.mem_range]; omega : gB ∈ _)
          have hOk6 : (if t < aj - 1 then
              lCur0 + gAddV0 + gA + gB ≤ Lj &&
              Lj - (lCur0 + gAddV0 + gA + gB) ≤ remVerts * cert.hd.gmc + min (eTot - (eCur0 + 2)) (remEdges * sMaxEff) * cert.hd.gmt
            else lCur0 + gAddV0 + gA + gB == Lj) = true := by
            simpa [stStep, hKd, D2SectorChoiceKind.earDelta, D2SectorChoiceKind.lDelta, gAddV0, Nat.add_assoc] using hOkLTrue
          set sA0 : Sig302 := ⟨0, gA, 1, sjt, if accX.2.2.2.2.2.2.secTag then 1 else 0⟩
          set sB0 : Sig302 := ⟨0, gB, 1, sjt, if accX.2.2.2.2.2.2.secTag then 2 else 0⟩
          set oL6 := oBetween302 accX.2.2.2.2.2.2.secTag xyOn sCur0 sA0 sj lCur0 Lj bkt.gX bkt.gY
          set oM6 := oBetween302 accX.2.2.2.2.2.2.secTag xyOn sA0 sB0 sj (lCur0 + gA) Lj bkt.gX bkt.gY
          set oR6 := oBetween302 accX.2.2.2.2.2.2.secTag xyOn sB0 sNxt0 sj (lCur0 + gA + gB) Lj bkt.gX bkt.gY
          set h3C60 := accX.2.2.2.2.2.2.hasH3 && (gA ≥ cert.hd.gmm || gB ≥ cert.hd.gmm)
          let dgFn := sectorStepC6Dg_302 gamMeta bktGams bkt sj aj t src0 lCur0 eCur0 tau nd0 sCur0
            sNxt0 prevOV0 xyOn gLC glSo1 glSo2 radScur0 radBlk0 gAddV0 h3V0 gA gB oL6 oM6 oR6 h3C60
          have hBBodyEq : c6BFn gA accX gB = [0, 1].foldl dgFn accX := by
            dsimp only [c6BFn]; unfold sectorStepC6B_302
            simp only [hOk6, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
          have hDgMem : (if diag then 1 else 0) ∈ ([0, 1] : List Nat) := by cases diag <;> simp
          obtain ⟨accY, hYInv, hYExt, hYNd, hYTail⟩ :=
            foldl_sectorAcc_nd_hits dgFn
              (fun aY dg hIY hNY => sectorStepC6Dg_302_pres cert.hd.ac4 cert.hd.ac6 gamMeta bktGams
                bkt sj aj t src0 lCur0 eCur0 nds.size tau nd0 sCur0 sNxt0 prevOV0 xyOn gLC glSo1 glSo2
                radScur0 radBlk0 gAddV0 h3V0 gA gB oL6 oM6 oR6 h3C60 aY dg htLt hKindOk.1 hSrc0Lt hNY hECur0EqNd hIY)
              [0, 1] accX hXInv hXNd hDgMem
          have hDgBne : ((if diag then 1 else 0) != 0) = diag := by cases diag <;> rfl
          have hDgEq : dgFn accY (if diag then 1 else 0) =
              let (f6, b6, c6, ie6, sv6, sy') :=
                getC6_302 accY.2.2.2.2.2.2 gamMeta bktGams bkt sCur0 sNxt0 gA gB (if diag then 1 else 0) oL6 oM6 oR6 tau sj xyOn gLC glSo1 glSo2 radBlk0
              emitCand302 gamMeta bktGams bkt aj t src0 lCur0 eCur0 nd0 sCur0 sNxt0 prevOV0
                xyOn gLC radScur0 gAddV0 h3V0
                (accY.1, accY.2.1, accY.2.2.1, accY.2.2.2.1, accY.2.2.2.2.1, accY.2.2.2.2.2.1, sy')
                (.c6 diag) 2 (gA + gB) oL6 oR6
                (min gA 2) (if gA == 0 then 0 else 1) (min gB 2) (if gB == 0 then 0 else 1) f6 b6 c6 ie6 sv6 h3C60 := by
            dsimp only [dgFn]; unfold sectorStepC6Dg_302; simp only [hDgBne]
          generalize hr6 : getC6_302 accY.2.2.2.2.2.2 gamMeta bktGams bkt sCur0 sNxt0 gA gB (if diag then 1 else 0) oL6 oM6 oR6 tau sj xyOn gLC glSo1 glSo2 radBlk0 = r6
          rcases r6 with ⟨f6, b6, c6, ie6, sv6, sy'⟩
          have h6 := getC6_302_spec_eq hYInv.st_wf hr6
          rw [hr6] at hDgEq; dsimp only at hDgEq
          have hU := sectorAcc_updSt accY sy' hYInv h6.1 h6.2.1
          have hE := emitCand302_spec_eq hDgEq.symm htLt hU.1 hSrc0Lt hYNd hECur0EqNd rfl hKindOk.1 h6.2.2.1
          obtain ⟨tr, hPush, hSrc, hBk, _, hDstM, hEC, hH3, hCase, hCs⟩ := hE.2.2
          have hOutToFin : SectorAccExt (dgFn accY (if diag then 1 else 0)) finAcc :=
            sectorAccExt_trans hYTail (by rw [← hBBodyEq]; exact sectorAccExt_trans hXTail (sectorAccExt_trans hATail hFToFin))
          have hInFromStart := sectorAccExt_trans hM2FromStart (sectorAccExt_trans hC0.2.1
            (sectorAccExt_trans hD0.2.1 (sectorAccExt_trans hAExt (sectorAccExt_trans hXExt (sectorAccExt_trans hYExt hU.2)))))
          have hRes := hFinishEmit _ (dgFn accY (if diag then 1 else 0)) tr h3C60 c6.length
            hInFromStart hE.1 hOutToFin
            hPush hSrc (by rw [hBk]; simp [stStep, hKd, D2SectorChoiceKind.toBlockKind])
            hDstM
            (by simpa [stStep, hKd, D2SectorChoiceKind.earDelta, blockEarDelta] using hEC)
            (by simpa [hH3V0Eq] using hH3)
            (fun hlt1 => by
              simp only [beq_false_of_ne (by omega : t ≠ aj - 1), Bool.false_eq_true, ↓reduceIte] at hCase
              exact ⟨by simpa [stStep, hKd, D2SectorChoiceKind.lDelta] using hCase.2.1, hCase.2.2.1⟩)
            (by simp [stStep, hKd, h3C60, hXInv.st_ext.hasH3_eq])
            (by simp [stStep, hKd, D2SectorChoiceKind.lDelta, h6.2.2.2.2, hYInv.st_ext.e1Flag_eq]) hCs
          simpa [stStep, hKd] using hRes
      -- Assemble `PostLayerInv (t + 1) finAcc`
      obtain ⟨tr, hSub1, hTrSrc, hTrBk, hDstMem, hDstE, hDstL, hDstSig, hDstH3, hTrCs⟩ := hEmitHit
      refine ⟨hFinInv.st_wf, hFinInv.st_ext, hFinInv.mp_wf, hFinInv.mp_val, hFinInv.mp_inv,
        hFinInv.vmp_wf, hFinInv.vmp_val, lt_of_lt_of_le hNdsPos hFinInv.nBefore_le, ?_,
        fun h => by omega, ?_, hFinInv.trs_wf, ?_⟩
      · intro i hi
        by_cases hlt : i < nds.size
        · exact Nat.le_succ_of_le (hFinInv.pre_step_le i hlt)
        · exact le_of_eq (hFinInv.post_step_eq i (Nat.le_of_not_lt hlt) hi).1
      · intro id hid
        have hv' := hFinInv.nxt_mem_valid id hid
        exact ⟨hv'.2.1, hv'.2.2⟩
      · refine ⟨path0 ++ [tr], tr.dst, hSub1, by simp [hPath0Len], hDstMem, ?_,
          hDstE, hDstL, fun _ hlt => ?_, hDstH3, ?_⟩
        · rw [List.foldl_append, hPath0Walk, List.foldl_cons, List.foldl_nil, hTrSrc]
          simp
        · have hgd : steps.getD t ⟨0, .c2⟩ = stStep := by
            simp [stStep, List.getD, List.getElem?_eq_getElem htSteps]
          have h := hDstSig hlt
          rw [← hgd] at h
          exact h
        · intro r _
          by_cases hr : r.val < t
          · have hr0 : r.val < path0.length := by omega
            have hGet : (path0 ++ [tr]).getD r.val default = path0.getD r.val default := by
              simp [List.getD, List.getElem?_append_left hr0]
            rw [hGet]
            exact hPath0Spec ⟨r.val, hr⟩ (by omega)
          · have hrEq : r.val = t := by have := r.isLt; omega
            have hGet : (path0 ++ [tr]).getD r.val default = tr := by
              have : r.val = path0.length := by omega
              simp [List.getD, this]
            have hgd : steps.getD t ⟨0, .c2⟩ = stStep := by
              rw [List.getD_eq_getElem _ _ htSteps]
            rw [hGet]; simp only [hrEq, hgd]
            exact ⟨hTrBk, hTrCs⟩
  have hFin := hInd aj le_rfl
  change PostLayerInv aj stepRes at hFin
  rcases stepRes with ⟨ndsRaw, trsRaw, mpRaw, vmpRaw, vlistRaw, endIdsRaw, stF⟩
  obtain ⟨hStWF, hStExt, _, _, _, _, _, hNdsPos, _, _, hEndVal, hTrsWF,
    rawPath, endId, hSub, hLen, hEndMem, hWalk, hEndE, _, _, hEndH3, hSpec⟩ := hFin
  have hTakeAll : steps.take aj = steps := by rw [← hv.len_eq]; exact List.take_length
  rw [hTakeAll] at hEndE hEndH3
  refine ⟨hStWF, hStExt, hTrsWF, fun eid heid => (hEndVal eid heid).1, hNdsPos,
    rawPath, endId, hSub, hLen, hEndMem, hWalk, hEndE, hEndH3, fun r => ?_⟩
  have hS := hSpec r le_rfl
  have hrLt : r.val < steps.length := by rw [hv.len_eq]; exact r.isLt
  have hrPrevLt : r.val - 1 < steps.length := by rw [hv.len_eq]; have := r.isLt; omega
  have hgd1 : steps.getD r.val ⟨0, .c2⟩ = steps[r.val]'hrLt := List.getD_eq_getElem _ _ hrLt
  have hgd2 : steps.getD (r.val - 1) ⟨0, .c2⟩ = steps[r.val - 1]'hrPrevLt := List.getD_eq_getElem _ _ hrPrevLt
  rw [hgd1, hgd2] at hS
  exact hS

/-! ### Backward Reachability Pruning (`pruneSector302`) Preservation & Completeness -/

/-- Monotone helper for marking `canEnd` entries `true` across any fold of `set! _ true`. -/
private theorem canEnd_foldl_endIds_spec (n : Nat) (eids : List Nat) (ce0 : Array Bool)
    (hsz : ce0.size = n) :
    let ce1 := eids.foldl (fun ce eid => ce.set! eid true) ce0
    ce1.size = n ∧
    (∀ i, ce0.getD i false = true → ce1.getD i false = true) ∧
    (∀ eid ∈ eids, eid < n → ce1.getD eid false = true) := by
  induction eids generalizing ce0 with
  | nil => exact ⟨hsz, fun _ h => h, fun _ h => by cases h⟩
  | cons e rest ih =>
    have hsz1 : (ce0.set! e true).size = n := by simpa [Array.set!] using hsz
    have h1 := ih (ce0.set! e true) hsz1
    refine ⟨h1.1, ?_, ?_⟩
    · intro i hi
      apply h1.2.1 i
      by_cases he : e = i
      · subst he
        have hilt : e < ce0.size := by
          by_contra hge
          have : ce0.getD e false = false := by simp [Array.getD, hge]
          rw [this] at hi; cases hi
        exact array_getD_set!_eq ce0 hilt true false
      · rw [array_getD_set!_ne ce0 he true false]; exact hi
    · intro eid heid hlt
      rcases List.mem_cons.mp heid with rfl | hrest
      · exact h1.2.1 eid (array_getD_set!_eq ce0 (hsz.symm ▸ hlt) true false)
      · exact h1.2.2 eid hrest hlt

/-- Backward-sweep monotonicity on `canEnd`: every previously marked node stays marked,
and any reverse walk subsequence whose destination is initially marked marks every
vertex on the walk (including the start vertex). -/
private theorem canEnd_backSweep_mono (n : Nat) (trs : List D2RawTrans) (ce0 : Array Bool)
    (hsz : ce0.size = n) :
    let ce1 := trs.foldl (fun ce tr => if ce.getD tr.dst false then ce.set! tr.src true else ce) ce0
    ce1.size = n ∧ (∀ i, ce0.getD i false = true → ce1.getD i false = true) := by
  induction trs generalizing ce0 with
  | nil => exact ⟨hsz, fun _ h => h⟩
  | cons tr rest ih =>
    dsimp only [List.foldl_cons]
    by_cases hd : ce0.getD tr.dst false = true
    · simp only [hd, ↓reduceIte]
      have hsz1 : (ce0.set! tr.src true).size = n := by simpa [Array.set!] using hsz
      have h1 := ih (ce0.set! tr.src true) hsz1
      refine ⟨h1.1, fun i hi => h1.2 i ?_⟩
      by_cases hs : tr.src = i
      · subst hs
        have hilt : tr.src < ce0.size := by
          by_contra hge
          have : ce0.getD tr.src false = false := by simp [Array.getD, hge]
          rw [this] at hi; cases hi
        exact array_getD_set!_eq ce0 hilt true false
      · rw [array_getD_set!_ne ce0 hs true false]; exact hi
    · simp only [hd]
      exact ih ce0 hsz

/-- Walk decomposition along a reversed path: if `path.foldl walk (some s) = some e`,
then `path.reverse` steps backwards from `e` to `s`. -/
private theorem walk_append_singleton_iff {path : List D2RawTrans} {tr : D2RawTrans}
    {s e : Nat} :
    (path ++ [tr]).foldl (fun cur t => if cur == some t.src then some t.dst else none) (some s) = some e ↔
    path.foldl (fun cur t => if cur == some t.src then some t.dst else none) (some s) = some tr.src ∧
      tr.dst = e := by
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases h : path.foldl (fun cur t => if cur == some t.src then some t.dst else none) (some s) with
  | none => simp
  | some u =>
    by_cases hu : u = tr.src
    · subst hu; simp
    · simp [hu]

/-- Along any valid subsequence walk ending at a `canEnd`-marked node `e`, the backward
sweep marks `s` and every `tr.src, tr.dst` along the walk. -/
private theorem canEnd_backSweep_marks_walk (n : Nat)
    {revPath revTrs : List D2RawTrans} (hSub : IsSubseq revPath revTrs)
    (hLt : ∀ tr ∈ revPath, tr.src < n)
    {s e : Nat}
    (hWalk : revPath.reverse.foldl (fun cur t => if cur == some t.src then some t.dst else none) (some s) = some e)
    (ce0 : Array Bool) (hsz : ce0.size = n) (he : ce0.getD e false = true) :
    let ce1 := revTrs.foldl (fun ce tr => if ce.getD tr.dst false then ce.set! tr.src true else ce) ce0
    ce1.getD s false = true ∧
    ∀ tr ∈ revPath, ce1.getD tr.src false = true ∧ ce1.getD tr.dst false = true := by
  induction hSub generalizing e ce0 with
  | nil l =>
    simp only [List.reverse_nil, List.foldl_nil, Option.some.injEq] at hWalk
    subst hWalk
    have hm := canEnd_backSweep_mono n l ce0 hsz
    exact ⟨hm.2 s he, fun _ h => by cases h⟩
  | skip hSub' ih =>
    rename_i a xs ys
    dsimp only [List.foldl_cons]
    by_cases hd : ce0.getD a.dst false = true
    · simp only [hd, ↓reduceIte]
      have hsz1 : (ce0.set! a.src true).size = n := by simpa [Array.set!] using hsz
      have he1 : (ce0.set! a.src true).getD e false = true := by
        by_cases ha : a.src = e
        · subst ha
          have hilt : a.src < ce0.size := by
            by_contra hge; have : ce0.getD a.src false = false := by simp [Array.getD, hge]
            rw [this] at he; cases he
          exact array_getD_set!_eq ce0 hilt true false
        · rw [array_getD_set!_ne ce0 ha true false]; exact he
      exact ih hLt hWalk (ce0.set! a.src true) hsz1 he1
    · simp only [hd]
      exact ih hLt hWalk ce0 hsz he
  | cons hSub' ih =>
    rename_i tr xs ys
    simp only [List.reverse_cons] at hWalk
    obtain ⟨hWPrev, hDstEq⟩ := walk_append_singleton_iff.mp hWalk
    subst hDstEq
    dsimp only [List.foldl_cons]
    simp only [he, ↓reduceIte]
    have hSrcLt : tr.src < ce0.size := hsz.symm ▸ hLt tr List.mem_cons_self
    have hsz1 : (ce0.set! tr.src true).size = n := by simpa [Array.set!] using hsz
    have hSrc1 : (ce0.set! tr.src true).getD tr.src false = true :=
      array_getD_set!_eq ce0 hSrcLt true false
    have hDst1 : (ce0.set! tr.src true).getD tr.dst false = true := by
      by_cases hsd : tr.src = tr.dst
      · rw [← hsd]; exact hSrc1
      · rw [array_getD_set!_ne ce0 hsd true false]; exact he
    have hRec := ih (fun t ht => hLt t (List.mem_cons_of_mem tr ht)) hWPrev
      (ce0.set! tr.src true) hsz1 hSrc1
    have hMono := canEnd_backSweep_mono n ys (ce0.set! tr.src true) hsz1
    refine ⟨hRec.1, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | hrest
    · exact ⟨hMono.2 t.src hSrc1, hMono.2 t.dst hDst1⟩
    · exact hRec.2 t hrest

/-- Compaction loop invariant for `pruneSector302`: strictly order-preserving injection
on all `canEnd`-marked indices, mapping `0 ↦ 0` whenever `canEnd[0] = true`. -/
private theorem pruneSector302_compact_spec (ndsRaw : Array D2NdKey2) (canEnd : Array Bool) :
    let (oldToNew, keepNds) := (List.range ndsRaw.size).foldl (fun (o2n, knds) i =>
      if canEnd.getD i false then
        (o2n.set! i knds.size, knds.push (ndsRaw.getD i default))
      else (o2n, knds)) (Array.replicate ndsRaw.size 0, #[])
    oldToNew.size = ndsRaw.size ∧
    (∀ i < ndsRaw.size, canEnd.getD i false = true →
      oldToNew.getD i 0 < keepNds.size ∧
      keepNds.getD (oldToNew.getD i 0) default = ndsRaw.getD i default) ∧
    (∀ i j, i < j → j < ndsRaw.size →
      canEnd.getD i false = true → canEnd.getD j false = true →
      oldToNew.getD i 0 < oldToNew.getD j 0) ∧
    (0 < ndsRaw.size → canEnd.getD 0 false = true → oldToNew.getD 0 0 = 0) := by
  let stepFn (acc : Array Nat × Array D2NdKey2) (i : Nat) : Array Nat × Array D2NdKey2 :=
    if canEnd.getD i false then
      (acc.1.set! i acc.2.size, acc.2.push (ndsRaw.getD i default))
    else acc
  have hInd : ∀ k ≤ ndsRaw.size,
      let (o2n, knds) := (List.range k).foldl stepFn (Array.replicate ndsRaw.size 0, #[])
      o2n.size = ndsRaw.size ∧
      (∀ i < k, canEnd.getD i false = true →
        o2n.getD i 0 < knds.size ∧ knds.getD (o2n.getD i 0) default = ndsRaw.getD i default) ∧
      (∀ i j, i < j → j < k → canEnd.getD i false = true → canEnd.getD j false = true →
        o2n.getD i 0 < o2n.getD j 0) ∧
      (0 < k → canEnd.getD 0 false = true → o2n.getD 0 0 = 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨by simp, fun i hi => by omega, fun _ _ _ hj => by omega, fun h => by omega⟩
    | succ m ih =>
      intro hmLe
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hPrev := ih (by omega)
      generalize hEq : (List.range m).foldl stepFn (Array.replicate ndsRaw.size 0, #[]) = prev at hPrev ⊢
      rcases prev with ⟨o2n, knds⟩
      obtain ⟨hSz, hVal, hMono, hZero⟩ := hPrev
      dsimp only [stepFn]
      by_cases hm : canEnd.getD m false = true
      · simp only [hm, ↓reduceIte]
        have hmLt : m < o2n.size := by omega
        refine ⟨by simpa [Array.set!] using hSz, ?_, ?_, ?_⟩
        · intro i hi hci
          by_cases him : i < m
          · have hne : m ≠ i := by omega
            rw [array_getD_set!_ne o2n hne _ 0]
            have hv := hVal i him hci
            exact ⟨by rw [Array.size_push]; exact Nat.lt_succ_of_lt hv.1,
                   by rw [array_getD_push_lt _ _ hv.1, hv.2]⟩
          · have hieq : i = m := by omega
            subst hieq
            rw [array_getD_set!_eq o2n hmLt _ 0]
            exact ⟨by simp, array_getD_push_eq _ _ default⟩
        · intro i j hij hj hci hcj
          by_cases hjm : j < m
          · rw [array_getD_set!_ne o2n (by omega : m ≠ i) _ 0,
                array_getD_set!_ne o2n (by omega : m ≠ j) _ 0]
            exact hMono i j hij hjm hci hcj
          · have hjeq : j = m := by omega
            subst hjeq
            rw [array_getD_set!_ne o2n (by omega : j ≠ i) _ 0,
                array_getD_set!_eq o2n hmLt _ 0]
            exact (hVal i hij hci).1
        · intro _ hc0
          by_cases hm0 : m = 0
          · subst hm0
            rw [array_getD_set!_eq o2n hmLt _ 0]
            simp only [List.range_zero, List.foldl_nil] at hEq
            cases hEq; rfl
          · rw [array_getD_set!_ne o2n hm0 _ 0]
            exact hZero (by omega) hc0
      · simp only [hm]
        refine ⟨hSz, ?_, ?_, ?_⟩
        · intro i hi hci
          have him : i < m := by
            by_contra hge
            have : i = m := by omega
            subst this; exact hm hci
          exact hVal i him hci
        · intro i j hij hj hci hcj
          have hjm : j < m := by
            by_contra hge
            have : j = m := by omega
            subst this; exact hm hcj
          exact hMono i j hij hjm hci hcj
        · intro _ hc0
          have hm0 : 0 < m := by
            by_contra hle
            have : m = 0 := by omega
            subst this; exact hm hc0
          exact hZero hm0 hc0
  exact hInd ndsRaw.size le_rfl

/-- Exact completeness and well-formedness preservation of `pruneSector302`. -/
private theorem pruneSector302_complete {allowC4 allowC6 : Bool} {st : D2BuilderState}
    {ndsRaw : Array D2NdKey2} {trsRaw : Array D2RawTrans} {endIdsRaw : Array Nat}
    (hNdsPos : 0 < ndsRaw.size)
    (hTrsWF : ∀ tr ∈ trsRaw.toList, RawTransWF allowC4 allowC6 ndsRaw st tr)
    (hEndLt : ∀ eid ∈ endIdsRaw.toList, eid < ndsRaw.size)
    {rawPath : List D2RawTrans} {endId : Nat}
    (hSub : IsSubseq rawPath trsRaw.toList)
    (hEndMem : endId ∈ endIdsRaw.toList)
    (hWalk : rawPath.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) = some endId) :
    let (keepNds, keepTrs, keepEnds) := pruneSector302 ndsRaw trsRaw endIdsRaw
    (∀ tr ∈ keepTrs.toList, RawTransWF allowC4 allowC6 keepNds st tr) ∧
    (∀ eid ∈ keepEnds.toList, eid < keepNds.size) ∧
    ∃ (path : List D2RawTrans) (kEndId : Nat),
      IsSubseq path keepTrs.toList ∧
      path.length = rawPath.length ∧
      kEndId ∈ keepEnds.toList ∧
      path.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) = some kEndId ∧
      keepNds.getD kEndId default = ndsRaw.getD endId default ∧
      (∀ i < rawPath.length,
        (path.getD i default).bk = (rawPath.getD i default).bk ∧
        (path.getD i default).cs.size = (rawPath.getD i default).cs.size) := by
  unfold pruneSector302
  dsimp only
  set canEnd0 := endIdsRaw.foldl (fun ce eid => ce.set! eid true) (Array.replicate ndsRaw.size false)
  have hCE0 : canEnd0.size = ndsRaw.size ∧
      (∀ eid ∈ endIdsRaw.toList, eid < ndsRaw.size → canEnd0.getD eid false = true) := by
    have h := canEnd_foldl_endIds_spec ndsRaw.size endIdsRaw.toList (Array.replicate ndsRaw.size false) (by simp)
    rw [Array.foldl_toList] at h
    exact ⟨h.1, h.2.2⟩
  set canEnd := trsRaw.toList.reverse.foldl (fun ce tr =>
    if ce.getD tr.dst false then ce.set! tr.src true else ce) canEnd0
  have hCEEnd : canEnd0.getD endId false = true := hCE0.2 endId hEndMem (hEndLt endId hEndMem)
  have hCEMono := canEnd_backSweep_mono ndsRaw.size trsRaw.toList.reverse canEnd0 hCE0.1
  have hRawLt : ∀ tr ∈ rawPath.reverse, tr.src < ndsRaw.size := by
    intro tr htr
    have hwf := hTrsWF tr (isSubseq_mem hSub (List.mem_reverse.mp htr))
    exact lt_trans hwf.src_lt_dst hwf.dst_lt
  have hMarks := canEnd_backSweep_marks_walk ndsRaw.size (isSubseq_reverse hSub) hRawLt
    (by simpa using hWalk) canEnd0 hCE0.1 hCEEnd
  have hCE0Mark : canEnd.getD 0 false = true := hMarks.1
  have hCEEndMark : canEnd.getD endId false = true := hCEMono.2 endId hCEEnd
  have hCompact := pruneSector302_compact_spec ndsRaw canEnd
  generalize hCEq : (List.range ndsRaw.size).foldl (fun (o2n, knds) i =>
    if canEnd.getD i false then
      (o2n.set! i knds.size, knds.push (ndsRaw.getD i default))
    else (o2n, knds)) (Array.replicate ndsRaw.size 0, #[]) = compRes at hCompact ⊢
  rcases compRes with ⟨oldToNew, keepNds⟩
  obtain ⟨_, hMapVal, hMapMono, hMapZero⟩ := hCompact
  let remap (tr : D2RawTrans) : D2RawTrans :=
    { tr with src := oldToNew.getD tr.src 0, dst := oldToNew.getD tr.dst 0 }
  -- Filter-push helper for `keepTrs` (maintains `IsSubseq (acc.toList ++ ys.map remap) out.toList`)
  have hKeepTrs : ∀ (xs : List D2RawTrans) (acc : Array D2RawTrans),
      (∀ tr ∈ xs, RawTransWF allowC4 allowC6 ndsRaw st tr) →
      (∀ tr ∈ acc.toList, RawTransWF allowC4 allowC6 keepNds st tr) →
      let out := xs.foldl (fun a tr =>
        if canEnd.getD tr.src false && canEnd.getD tr.dst false then a.push (remap tr) else a) acc
      (∀ tr ∈ out.toList, RawTransWF allowC4 allowC6 keepNds st tr) ∧
      (∀ ys, IsSubseq ys xs →
        (∀ tr ∈ ys, canEnd.getD tr.src false = true ∧ canEnd.getD tr.dst false = true) →
        IsSubseq (acc.toList ++ ys.map remap) out.toList) := by
    intro xs
    induction xs with
    | nil =>
      intro acc _ hAcc
      refine ⟨hAcc, fun ys hys _ => ?_⟩
      cases hys; simpa using isSubseq_refl acc.toList
    | cons tr rest ih =>
      intro acc hXs hAcc
      dsimp only [List.foldl_cons]
      have hTrWF := hXs tr List.mem_cons_self
      have hRestWF : ∀ t ∈ rest, RawTransWF allowC4 allowC6 ndsRaw st t :=
        fun t ht => hXs t (List.mem_cons_of_mem tr ht)
      by_cases hKeep : (canEnd.getD tr.src false && canEnd.getD tr.dst false) = true
      · simp only [hKeep, ↓reduceIte]
        have ⟨hCs, hCd⟩ := Bool.and_eq_true _ _ |>.mp hKeep
        have hSrcLt := lt_trans hTrWF.src_lt_dst hTrWF.dst_lt
        have hRemapWF : RawTransWF allowC4 allowC6 keepNds st (remap tr) := by
          refine ⟨hMapMono tr.src tr.dst hTrWF.src_lt_dst hTrWF.dst_lt hCs hCd,
            (hMapVal tr.dst hTrWF.dst_lt hCd).1, hTrWF.de_eq, ?_, hTrWF.bk_ok, hTrWF.atoms_wf⟩
          dsimp only [remap]
          rw [(hMapVal tr.dst hTrWF.dst_lt hCd).2, (hMapVal tr.src hSrcLt hCs).2]
          exact hTrWF.eCur_eq
        have hAcc1 : ∀ t ∈ (acc.push (remap tr)).toList, RawTransWF allowC4 allowC6 keepNds st t := by
          intro t ht
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at ht
          rcases ht with hOld | rfl
          · exact hAcc t hOld
          · exact hRemapWF
        have hRec := ih (acc.push (remap tr)) hRestWF hAcc1
        refine ⟨hRec.1, fun ys hys hAllM => ?_⟩
        cases hys with
        | nil =>
          have h0 := hRec.2 [] (isSubseq_nil rest) (fun _ h => by cases h)
          simpa using isSubseq_trans (isSubseq_push_right acc (remap tr)) (by simpa using h0)
        | skip hys' =>
          have h1 := hRec.2 ys hys' hAllM
          exact isSubseq_trans (isSubseq_append (isSubseq_push_right acc (remap tr)) (isSubseq_refl _)) h1
        | cons hys' =>
          rename_i ys'
          have h1 := hRec.2 ys' hys' (fun t ht => hAllM t (List.mem_cons_of_mem tr ht))
          simpa [Array.toList_push, List.append_assoc] using h1
      · simp only [hKeep]
        have hRec := ih acc hRestWF hAcc
        refine ⟨hRec.1, fun ys hys hAllM => ?_⟩
        cases hys with
        | nil => exact hRec.2 [] (isSubseq_nil rest) (fun _ h => by cases h)
        | skip hys' => exact hRec.2 ys hys' hAllM
        | cons _ =>
          exfalso
          have hM := hAllM tr List.mem_cons_self
          have : (canEnd.getD tr.src false && canEnd.getD tr.dst false) = true := by simp [hM.1, hM.2]
          exact hKeep this
  -- Filter-push helper for `keepEnds`
  have hKeepEnds : ∀ (xs : List Nat) (acc : Array Nat),
      (∀ eid ∈ xs, eid < ndsRaw.size) →
      (∀ eid ∈ acc.toList, eid < keepNds.size) →
      let out := xs.foldl (fun a eid => if canEnd.getD eid false then a.push (oldToNew.getD eid 0) else a) acc
      (∀ eid ∈ out.toList, eid < keepNds.size) ∧
      (∀ x ∈ acc.toList, x ∈ out.toList) ∧
      (∀ eid ∈ xs, canEnd.getD eid false = true → oldToNew.getD eid 0 ∈ out.toList) := by
    intro xs
    induction xs with
    | nil => intro acc _ hAcc; exact ⟨hAcc, fun _ h => h, fun _ h => by cases h⟩
    | cons e rest ih =>
      intro acc hXs hAcc
      dsimp only [List.foldl_cons]
      have hRestLt : ∀ x ∈ rest, x < ndsRaw.size := fun x hx => hXs x (List.mem_cons_of_mem e hx)
      by_cases hce : canEnd.getD e false = true
      · simp only [hce, ↓reduceIte]
        have hAcc1 : ∀ x ∈ (acc.push (oldToNew.getD e 0)).toList, x < keepNds.size := by
          intro x hx
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rcases hx with hOld | rfl
          · exact hAcc x hOld
          · exact (hMapVal e (hXs e List.mem_cons_self) hce).1
        have hRec := ih (acc.push (oldToNew.getD e 0)) hRestLt hAcc1
        refine ⟨hRec.1,
          fun x hx => hRec.2.1 x (by rw [Array.toList_push, List.mem_append]; exact Or.inl hx),
          fun eid heid hceid => ?_⟩
        rcases List.mem_cons.mp heid with rfl | hrm
        · exact hRec.2.1 _ (by rw [Array.toList_push, List.mem_append, List.mem_singleton]; exact Or.inr rfl)
        · exact hRec.2.2 eid hrm hceid
      · simp only [hce]
        have hRec := ih acc hRestLt hAcc
        refine ⟨hRec.1, hRec.2.1, fun eid heid hceid => ?_⟩
        rcases List.mem_cons.mp heid with rfl | hrm
        · exact absurd hceid hce
        · exact hRec.2.2 eid hrm hceid
  -- Remapped walk preservation
  have hRemapWalk : ∀ (p : List D2RawTrans) (s e : Nat),
      p.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some s) = some e →
      (p.map remap).foldl (fun cur tr => if cur == some tr.src then some tr.dst else none)
        (some (oldToNew.getD s 0)) = some (oldToNew.getD e 0) := by
    intro p
    induction p with
    | nil =>
      intro s e h
      simp only [List.foldl_nil, Option.some.injEq] at h
      subst h; rfl
    | cons tr rest ih =>
      intro s e h
      simp only [List.foldl_cons, List.map_cons] at h ⊢
      by_cases hs : s = tr.src
      · subst hs
        simp only [beq_self_eq_true, ↓reduceIte] at h
        have h1 : (some (oldToNew.getD tr.src 0) == some (remap tr).src) = true := by simp [remap]
        simp only [h1, ↓reduceIte]
        exact ih tr.dst e h
      · have hne : (some s == some tr.src) = false := by simp [hs]
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
        exfalso
        have hNone : ∀ (xs : List D2RawTrans),
            xs.foldl (fun cur t => if cur == some t.src then some t.dst else none) none = none := by
          intro xs; induction xs with | nil => rfl | cons _ _ ihN => simpa using ihN
        rw [hNone] at h; cases h
  have hTrsRes := hKeepTrs trsRaw.toList #[] hTrsWF (fun _ h => by cases h)
  have hEndsRes := hKeepEnds endIdsRaw.toList #[] hEndLt (fun _ h => by cases h)
  rw [Array.foldl_toList] at hTrsRes hEndsRes
  have hAllMarks : ∀ tr ∈ rawPath, canEnd.getD tr.src false = true ∧ canEnd.getD tr.dst false = true :=
    fun tr htr => hMarks.2 tr (List.mem_reverse.mpr htr)
  have hSubKeep : IsSubseq (rawPath.map remap)
      (trsRaw.foldl (fun acc tr =>
        if canEnd.getD tr.src false && canEnd.getD tr.dst false then
          acc.push { tr with src := oldToNew.getD tr.src 0, dst := oldToNew.getD tr.dst 0 }
        else acc) #[]).toList := by
    simpa [remap] using hTrsRes.2 rawPath hSub hAllMarks
  have hWalkKeep := hRemapWalk rawPath 0 endId hWalk
  rw [hMapZero hNdsPos hCE0Mark] at hWalkKeep
  refine ⟨hTrsRes.1, hEndsRes.1, rawPath.map remap, oldToNew.getD endId 0,
    hSubKeep, by simp, hEndsRes.2.2 endId hEndMem hCEEndMark, hWalkKeep,
    (hMapVal endId (hEndLt endId hEndMem) hCEEndMark).2, ?_⟩
  intro i hi
  simp [List.getD, hi, remap]

/-- **Full Online Sector Automaton Completeness (`buildOneSector302Exact`)**:
for any legal sector choice sequence `steps`, `buildOneSector302Exact` preserves
`D2BuilderStateWF` & `D2BuilderStateExt`, maintains `RawTransWF` on all pruned
transitions, and contains a pruned path of length `aj` walking from `0` to a pruned
endpoint `endId ∈ keepEnds` matching exact ear counts, `h3`, block kinds, and cut-option
counts. -/
theorem buildOneSector302Exact_complete
    {st0 : D2BuilderState} (hwf : D2BuilderStateWF st0)
    (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (eTot sj aj Lj : Nat) (tau : V302) (sStart sEnd : Sig302) (xyOn : Bool)
    (gLC gx0Gl gy0Gl radX radY : List (Nat × Rat))
    {steps : List D2SectorStepInput}
    (hv : D2SectorChoiceValid cert.hd eTot aj Lj sStart sEnd steps)
    (hFcEq : st0.forbidC200 = cert.hd.fc200) :
    let (keepNds, keepTrs, keepEnds, stF) :=
      buildOneSector302Exact st0 cert gamMeta bktGams bkt eTot sj aj Lj tau sStart sEnd xyOn
        gLC gx0Gl gy0Gl radX radY
    D2BuilderStateWF stF ∧ D2BuilderStateExt st0 stF ∧
    (∀ tr ∈ keepTrs.toList, RawTransWF cert.hd.ac4 cert.hd.ac6 keepNds stF tr) ∧
    (∀ eid ∈ keepEnds.toList, eid < keepNds.size) ∧
    ∃ (path : List D2RawTrans) (endId : Nat),
      IsSubseq path keepTrs.toList ∧
      path.length = aj ∧
      endId ∈ keepEnds.toList ∧
      path.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) = some endId ∧
      (keepNds.getD endId default).eCur = sectorStepsEars steps ∧
      (keepNds.getD endId default).h3 = (st0.hasH3 && sectorStepsHasH3 cert.hd.gmm aj steps 0) ∧
      (∀ r : Fin aj,
        (path.getD r.val default).bk = (steps[r.val]'(hv.len_eq ▸ r.isLt)).kind.toBlockKind ∧
        (path.getD r.val default).cs.size =
          (if st0.e1Flag then (steps[r.val]'(hv.len_eq ▸ r.isLt)).kind.lDelta else 0) +
          (if 0 < r.val && st0.e1Flag then (steps[r.val - 1]'(by have := hv.len_eq; omega)).gNext else 0)) := by
  unfold buildOneSector302Exact
  dsimp only
  have hRaw := buildOneSector302Exact_raw_complete hwf cert gamMeta bktGams bkt eTot sj aj Lj
    tau sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY hv hFcEq
  dsimp only at hRaw
  generalize hEqStep : (List.range aj).foldl
    (sectorLayer302 cert gamMeta bktGams bkt eTot sj aj Lj (if st0.secTag then sj else 0)
      (if cert.hd.ac6 then 2 else if cert.hd.ac4 then 1 else 0) tau sStart sEnd xyOn
      gLC gx0Gl gy0Gl radX radY)
    (#[⟨0, 0, 0, 0, ⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, false⟩], #[],
      (K2Map.empty 64).insert ⟨0, 0, 0, 0, ⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, false⟩ 0,
      K2Map.empty 32, #[], #[0], st0) = stepRes at hRaw ⊢
  rcases stepRes with ⟨ndsRaw, trsRaw, mpRaw, vmpRaw, vlistRaw, endIdsRaw, stF⟩
  obtain ⟨hStWF, hStExt, hTrsWF, hEndLt, hNdsPos,
    rawPath, endId, hSub, hLen, hEndMem, hWalk, hEndE, hEndH3, hSpec⟩ := hRaw
  have hPr := pruneSector302_complete hNdsPos hTrsWF hEndLt hSub hEndMem hWalk
  generalize hEqPr : pruneSector302 ndsRaw trsRaw endIdsRaw = prRes at hPr ⊢
  rcases prRes with ⟨keepNds, keepTrs, keepEnds⟩
  obtain ⟨hKTrsWF, hKEndLt, path, kEndId, hKSub, hKLen, hKEndMem, hKWalk, hKNdEq, hKStep⟩ := hPr
  refine ⟨hStWF, hStExt, hKTrsWF, hKEndLt, path, kEndId, hKSub, hKLen.trans hLen, hKEndMem,
    hKWalk, by rw [hKNdEq, hEndE], by rw [hKNdEq, hEndH3], ?_⟩
  intro r
  have hS := hKStep r.val (by rw [hLen]; exact r.isLt)
  have hR := hSpec r
  exact ⟨hS.1.trans hR.1, hS.2.trans hR.2⟩

/-- Unconditional well-formedness of `pruneSector302` (no path witness needed). -/
private theorem pruneSector302_wf {allowC4 allowC6 : Bool} {st : D2BuilderState}
    {ndsRaw : Array D2NdKey2} {trsRaw : Array D2RawTrans} {endIdsRaw : Array Nat}
    (hTrsWF : ∀ tr ∈ trsRaw.toList, RawTransWF allowC4 allowC6 ndsRaw st tr)
    (hEndLt : ∀ eid ∈ endIdsRaw.toList, eid < ndsRaw.size) :
    let (keepNds, keepTrs, keepEnds) := pruneSector302 ndsRaw trsRaw endIdsRaw
    (∀ tr ∈ keepTrs.toList, RawTransWF allowC4 allowC6 keepNds st tr) ∧
    (∀ eid ∈ keepEnds.toList, eid < keepNds.size) := by
  unfold pruneSector302
  dsimp only
  set canEnd0 := endIdsRaw.foldl (fun ce eid => ce.set! eid true) (Array.replicate ndsRaw.size false)
  set canEnd := trsRaw.toList.reverse.foldl (fun ce tr =>
    if ce.getD tr.dst false then ce.set! tr.src true else ce) canEnd0
  set mapPair := (List.range ndsRaw.size).foldl (fun (mp, kn) i =>
    if canEnd.getD i false then (mp.set! i kn.size, kn.push (ndsRaw.getD i default))
    else (mp, kn)) (Array.replicate ndsRaw.size 0, #[])
  set oldToNew := mapPair.1
  set keepNds := mapPair.2
  have hMapLoop : ∀ (k : Nat), k ≤ ndsRaw.size →
      let p := (List.range k).foldl (fun (mp, kn) i =>
        if canEnd.getD i false then (mp.set! i kn.size, kn.push (ndsRaw.getD i default))
        else (mp, kn)) (Array.replicate ndsRaw.size 0, #[])
      p.1.size = ndsRaw.size ∧
      (∀ i < k, canEnd.getD i false = true →
        p.1.getD i 0 < p.2.size ∧ p.2.getD (p.1.getD i 0) default = ndsRaw.getD i default) ∧
      (∀ i j, i < j → j < k → canEnd.getD i false = true → canEnd.getD j false = true →
        p.1.getD i 0 < p.1.getD j 0) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨by simp, fun _ h => by omega, fun _ _ _ h => by omega⟩
    | succ m ih =>
      intro hm
      have hRec := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize hP : (List.range m).foldl _ _ = p at hRec ⊢
      rcases p with ⟨mp, kn⟩; dsimp only at hRec ⊢
      cases hcm : canEnd.getD m false with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨hRec.1, fun i hi hci => hRec.2.1 i (by
            by_cases him : i = m
            · subst him; rw [hcm] at hci; cases hci
            · omega) hci,
          fun i j hij hj hci hcj => hRec.2.2 i j hij (by
            by_cases hjm : j = m
            · subst hjm; rw [hcm] at hcj; cases hcj
            · omega) hci hcj⟩
      | true =>
        simp only [↓reduceIte]
        have hmMp : m < mp.size := by rw [hRec.1]; omega
        refine ⟨by simp [hRec.1], ?_, ?_⟩
        · intro i hi hci
          by_cases him : i < m
          · have h1 := hRec.2.1 i him hci
            rw [array_getD_set!_ne mp (by omega : m ≠ i) kn.size 0]
            exact ⟨by rw [Array.size_push]; exact Nat.lt_succ_of_lt h1.1,
              by rw [array_getD_push_lt _ _ h1.1]; exact h1.2⟩
          · have hieq : i = m := by omega
            subst hieq
            rw [array_getD_set!_eq mp hmMp kn.size 0]
            exact ⟨by simp, array_getD_push_eq _ _ default⟩
        · intro i j hij hj hci hcj
          have him : i < m := by omega
          by_cases hjm : j < m
          · rw [array_getD_set!_ne mp (by omega : m ≠ i) kn.size 0,
                array_getD_set!_ne mp (by omega : m ≠ j) kn.size 0]
            exact hRec.2.2 i j hij hjm hci hcj
          · have hjeq : j = m := by omega
            subst hjeq
            rw [array_getD_set!_ne mp (by omega : j ≠ i) kn.size 0,
                array_getD_set!_eq mp hmMp kn.size 0]
            exact (hRec.2.1 i him hci).1
  have hMap := hMapLoop ndsRaw.size le_rfl
  have hMapVal : ∀ i < ndsRaw.size, canEnd.getD i false = true →
      oldToNew.getD i 0 < keepNds.size ∧ keepNds.getD (oldToNew.getD i 0) default = ndsRaw.getD i default :=
    hMap.2.1
  have hMapMono : ∀ i j, i < j → j < ndsRaw.size →
      canEnd.getD i false = true → canEnd.getD j false = true →
      oldToNew.getD i 0 < oldToNew.getD j 0 := hMap.2.2
  have hKeepTrs : ∀ (xs : List D2RawTrans) (acc : Array D2RawTrans),
      (∀ tr ∈ xs, RawTransWF allowC4 allowC6 ndsRaw st tr) →
      (∀ tr ∈ acc.toList, RawTransWF allowC4 allowC6 keepNds st tr) →
      ∀ tr ∈ (xs.foldl (fun acc tr =>
        if canEnd.getD tr.src false && canEnd.getD tr.dst false then
          acc.push { tr with src := oldToNew.getD tr.src 0, dst := oldToNew.getD tr.dst 0 }
        else acc) acc).toList, RawTransWF allowC4 allowC6 keepNds st tr := by
    intro xs
    induction xs with
    | nil => intro acc _ hAcc; exact hAcc
    | cons tr rest ih =>
      intro acc hXs hAcc
      dsimp only [List.foldl_cons]
      have hTrWF := hXs tr List.mem_cons_self
      have hRestWF : ∀ t ∈ rest, RawTransWF allowC4 allowC6 ndsRaw st t :=
        fun t ht => hXs t (List.mem_cons_of_mem tr ht)
      cases hkeep : (canEnd.getD tr.src false && canEnd.getD tr.dst false) with
      | true =>
        simp only [↓reduceIte]
        have ⟨hcS, hcD⟩ := Bool.and_eq_true_iff.mp hkeep
        have hSrcLt : tr.src < ndsRaw.size := lt_trans hTrWF.src_lt_dst hTrWF.dst_lt
        have hMV_S := hMapVal tr.src hSrcLt hcS
        have hMV_D := hMapVal tr.dst hTrWF.dst_lt hcD
        have hNewWF : RawTransWF allowC4 allowC6 keepNds st
            { tr with src := oldToNew.getD tr.src 0, dst := oldToNew.getD tr.dst 0 } :=
          ⟨hMapMono tr.src tr.dst hTrWF.src_lt_dst hTrWF.dst_lt hcS hcD,
           hMV_D.1, hTrWF.de_eq, by rw [hMV_D.2, hMV_S.2]; exact hTrWF.eCur_eq,
           hTrWF.bk_ok, hTrWF.atoms_wf⟩
        refine ih _ hRestWF (fun t ht => ?_)
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at ht
        exact ht.elim (hAcc t) (fun h => h ▸ hNewWF)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih acc hRestWF hAcc
  have hKeepEnds : ∀ (xs : List Nat) (acc : Array Nat),
      (∀ e ∈ xs, e < ndsRaw.size) →
      (∀ eid ∈ acc.toList, eid < keepNds.size) →
      ∀ eid ∈ (xs.foldl (fun acc e =>
        if canEnd.getD e false then acc.push (oldToNew.getD e 0) else acc) acc).toList,
        eid < keepNds.size := by
    intro xs
    induction xs with
    | nil => intro acc _ hAcc; exact hAcc
    | cons e rest ih =>
      intro acc hXs hAcc
      dsimp only [List.foldl_cons]
      have hRestLt : ∀ x ∈ rest, x < ndsRaw.size := fun x hx => hXs x (List.mem_cons_of_mem e hx)
      cases hce : canEnd.getD e false with
      | true =>
        simp only [↓reduceIte]
        refine ih _ hRestLt (fun x hx => ?_)
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
        exact hx.elim (hAcc x) (fun h => h ▸ (hMapVal e (hXs e List.mem_cons_self) hce).1)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih acc hRestLt hAcc
  have hT := hKeepTrs trsRaw.toList #[] hTrsWF (fun _ h => by cases h)
  have hE := hKeepEnds endIdsRaw.toList #[] hEndLt (fun _ h => by cases h)
  rw [Array.foldl_toList] at hT hE
  exact ⟨hT, hE⟩

/-- Unconditional well-formedness of `buildOneSector302Exact` (works even for dead sectors). -/
theorem buildOneSector302Exact_wf
    {st0 : D2BuilderState} (hwf : D2BuilderStateWF st0)
    (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (eTot sj aj Lj : Nat) (tau : V302) (sStart sEnd : Sig302) (xyOn : Bool)
    (gLC gx0Gl gy0Gl radX radY : List (Nat × Rat)) :
    let (keepNds, keepTrs, keepEnds, stF) :=
      buildOneSector302Exact st0 cert gamMeta bktGams bkt eTot sj aj Lj tau sStart sEnd xyOn
        gLC gx0Gl gy0Gl radX radY
    D2BuilderStateWF stF ∧ D2BuilderStateExt st0 stF ∧
    (∀ tr ∈ keepTrs.toList, RawTransWF cert.hd.ac4 cert.hd.ac6 keepNds stF tr) ∧
    (∀ eid ∈ keepEnds.toList, eid < keepNds.size) := by
  unfold buildOneSector302Exact
  dsimp only
  set sMaxEff := if cert.hd.ac6 then 2 else if cert.hd.ac4 then 1 else 0
  set sjt := if st0.secTag then sj else 0
  set rootKey : D2NdKey2 := ⟨0, 0, 0, 0, ⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, false⟩
  let PostWF (t : Nat) (a : SectorBuildAcc) : Prop :=
    D2BuilderStateWF a.2.2.2.2.2.2 ∧ D2BuilderStateExt st0 a.2.2.2.2.2.2 ∧
    K2MapFullWF a.2.2.1 ∧
    (∀ k id, a.2.2.1.find? k = some id → id < a.1.size ∧ a.1.getD id default = k) ∧
    (∀ i < a.1.size, a.2.2.1.find? (a.1.getD i default) = some i) ∧
    K2MapFullWF a.2.2.2.1 ∧
    (∀ v id, a.2.2.2.1.find? v = some id →
      id < a.2.2.2.2.1.size ∧ a.2.2.2.2.1.getD id default = v) ∧
    (∀ i < a.1.size, (a.1.getD i default).stepT ≤ t) ∧
    (t = 0 → ∀ i < a.1.size, (a.1.getD i default).eCur = 0) ∧
    (∀ id ∈ a.2.2.2.2.2.1.toList, id < a.1.size ∧ (a.1.getD id default).stepT = t) ∧
    (∀ tr ∈ a.2.1.toList, RawTransWF cert.hd.ac4 cert.hd.ac6 a.1 a.2.2.2.2.2.2 tr)
  have hBase : PostWF 0
      (#[rootKey], #[], (K2Map.empty 64).insert rootKey 0, K2Map.empty 32, #[], #[0], st0) := by
    have hIns := k2Map_insert_fullWF (k2Map_empty_fullWF (α := D2NdKey2) (β := Nat) 64) rootKey 0
    refine ⟨hwf, d2BuilderStateExt_refl st0, hIns.1, ?_, ?_, k2Map_empty_fullWF 32,
      (fun _ _ h => by rw [k2Map_empty_find?] at h; cases h), ?_, ?_, ?_, (fun _ h => by cases h)⟩
    · intro k id hfind
      rw [k2Map_insert_find? (k2Map_empty_fullWF 64)] at hfind
      by_cases hkeq : k = rootKey
      · subst hkeq; simp only [↓reduceIte, Option.some.injEq] at hfind; subst hfind
        exact ⟨by simp, rfl⟩
      · simp only [hkeq, ↓reduceIte, k2Map_empty_find?] at hfind; cases hfind
    · intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simpa [Array.getD] using hIns.2.1
    · intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp [rootKey]
    · intro _ i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp [rootKey]
    · intro id hid; simp only [List.mem_singleton] at hid; subst hid
      exact ⟨by simp, by simp [rootKey]⟩
  have hLoop : ∀ (k : Nat), k ≤ aj →
      PostWF k ((List.range k).foldl
        (sectorLayer302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff tau sStart sEnd xyOn
          gLC gx0Gl gy0Gl radX radY)
        (#[rootKey], #[], (K2Map.empty 64).insert rootKey 0, K2Map.empty 32, #[], #[0], st0)) := by
    intro k
    induction k with
    | zero => intro _; simpa using hBase
    | succ t ih =>
      intro htk
      have htLt : t < aj := by omega
      have hPrev := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize hEqA : (List.range t).foldl _ _ = prevAcc at hPrev ⊢
      rcases prevAcc with ⟨nds, trs, mp, vmp, vlist, curIds, s⟩
      obtain ⟨hStWF, hStExt, hMpWF, hMpVal, hMpInv, hVmpWF, hVmpVal, hStepLe, hZeroE, hCurVal, hTrsWF⟩ := hPrev
      unfold sectorLayer302; dsimp only
      set remVerts := if aj ≥ t + 2 then aj - 2 - t else 0
      set remEdges := aj - 1 - t
      set glSo1 := if sj == 0 && t == 0 then gx0Gl else []
      set glSo2 := if sj == 0 && t == aj - 1 then gy0Gl else []
      set nxtOpts : List Sig302 :=
        if t == aj - 1 then [sEnd]
        else (List.range (cert.hd.gmc + 1)).map (fun g => ⟨0, g, 0, sjt, 0⟩)
      set sortedCurIds := if t == 0 || curIds.size ≤ 1 then curIds else curIds.mergeSort (cmpD2Nd2 nds vlist)
      set startAcc : SectorBuildAcc := (nds, trs, mp, vmp, vlist, #[], s)
      have hStartInv : SectorLayerInv cert.hd.ac4 cert.hd.ac6 st0 t nds.size startAcc :=
        ⟨hStWF, hStExt, hMpWF, hMpVal, hMpInv, hVmpWF, hVmpVal, le_rfl, hStepLe,
         (fun _ hge hlt => by dsimp only [startAcc] at hlt; omega), (fun _ h => by cases h), hTrsWF⟩
      have hSortedMem : ∀ id, id ∈ sortedCurIds.toList ↔ id ∈ curIds.toList := by
        intro id; dsimp only [sortedCurIds]
        split_ifs
        · rfl
        · rw [Array.mem_toList_iff, Array.mem_toList_iff, Array.mem_mergeSort]
      let srcFn := sectorStepSrc_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t
        remVerts remEdges tau sStart xyOn gLC glSo1 glSo2 radX radY nxtOpts
      have hSrcPres : ∀ (accA : SectorBuildAcc) (srcId : Nat),
          srcId ∈ sortedCurIds.toList →
          SectorLayerInv cert.hd.ac4 cert.hd.ac6 st0 t nds.size accA →
          SectorAccExt startAcc accA →
          SectorLayerInv cert.hd.ac4 cert.hd.ac6 st0 t nds.size (srcFn accA srcId) ∧
          SectorAccExt accA (srcFn accA srcId) := by
        intro accA srcId hSrcM hIA hExtA
        have hSrcLt : srcId < nds.size := (hCurVal srcId ((hSortedMem srcId).mp hSrcM)).1
        dsimp only [srcFn]; unfold sectorStepSrc_302; dsimp only
        have hECurEq : (if t == 0 then 0 else (accA.1.getD srcId default).eCur) =
            (accA.1.getD srcId default).eCur := by
          by_cases ht0 : t = 0
          · simp only [ht0, beq_self_eq_true, ↓reduceIte]
            rw [hExtA.nds_eq srcId hSrcLt, hZeroE ht0 srcId hSrcLt]
          · simp [beq_false_of_ne ht0]
        refine (fun hL => ⟨hL.1, hL.2.1⟩) (foldl_sectorAcc_nd_pres _
          (fun aB sn hIB hNB => sectorStepSNxt_302_pres cert gamMeta bktGams bkt eTot sj aj Lj sjt
            sMaxEff t remVerts remEdges srcId _ _ nds.size tau _ _ _ xyOn gLC glSo1 glSo2 _ _
            aB sn htLt hSrcLt hNB hECurEq hIB)
          nxtOpts accA hIA rfl)
      have hOuter : ∀ (xs : List Nat) (a0 : SectorBuildAcc),
          (∀ id ∈ xs, id ∈ sortedCurIds.toList) →
          SectorLayerInv cert.hd.ac4 cert.hd.ac6 st0 t nds.size a0 →
          SectorAccExt startAcc a0 →
          SectorLayerInv cert.hd.ac4 cert.hd.ac6 st0 t nds.size (xs.foldl srcFn a0) := by
        intro xs
        induction xs with
        | nil => intro a0 _ h0 _; exact h0
        | cons x rest ihO =>
          intro a0 hxSub h0 hExt0
          have h1 := hSrcPres a0 x (hxSub x List.mem_cons_self) h0 hExt0
          exact ihO _ (fun y hy => hxSub y (List.mem_cons_of_mem x hy)) h1.1 (sectorAccExt_trans hExt0 h1.2)
      have hFinInv : SectorLayerInv cert.hd.ac4 cert.hd.ac6 st0 t nds.size (sortedCurIds.foldl srcFn startAcc) := by
        rw [← Array.foldl_toList]
        exact hOuter sortedCurIds.toList startAcc (fun _ h => h) hStartInv (sectorAccExt_refl startAcc)
      refine ⟨hFinInv.st_wf, hFinInv.st_ext, hFinInv.mp_wf, hFinInv.mp_val, hFinInv.mp_inv,
        hFinInv.vmp_wf, hFinInv.vmp_val, ?_, fun h => by omega, ?_, hFinInv.trs_wf⟩
      · intro i hi
        by_cases hlt : i < nds.size
        · exact Nat.le_succ_of_le (hFinInv.pre_step_le i hlt)
        · exact le_of_eq (hFinInv.post_step_eq i (Nat.le_of_not_lt hlt) hi).1
      · intro id hid
        have hv' := hFinInv.nxt_mem_valid id hid
        exact ⟨hv'.2.1, hv'.2.2⟩
  have hFinal := hLoop aj le_rfl
  generalize hEqStep : (List.range aj).foldl _ _ = stepRes at hFinal ⊢
  rcases stepRes with ⟨ndsRaw, trsRaw, mpRaw, vmpRaw, vlistRaw, endIdsRaw, stF⟩
  have hPr := pruneSector302_wf hFinal.2.2.2.2.2.2.2.2.2.2
    (fun eid heid => (hFinal.2.2.2.2.2.2.2.2.2.1 eid heid).1)
  generalize hEqPr : pruneSector302 ndsRaw trsRaw endIdsRaw = prRes at hPr ⊢
  rcases prRes with ⟨keepNds, keepTrs, keepEnds⟩
  exact ⟨hFinal.1, hFinal.2.1, hPr.1, hPr.2⟩

theorem buildOneSector302Exact_wf_eq
    {st0 stF : D2BuilderState} {cert : K302FullCert} {gamMeta : Array GamMeta302}
    {bktGams : List Nat} {bkt : D2Bucket} {eTot sj aj Lj : Nat} {tau : V302}
    {sStart sEnd : Sig302} {xyOn : Bool} {gLC gx0Gl gy0Gl radX radY : List (Nat × Rat)}
    {keepNds : Array D2NdKey2} {keepTrs : Array D2RawTrans} {keepEnds : Array Nat}
    (hwf : D2BuilderStateWF st0)
    (h : buildOneSector302Exact st0 cert gamMeta bktGams bkt eTot sj aj Lj tau sStart sEnd xyOn
        gLC gx0Gl gy0Gl radX radY = (keepNds, keepTrs, keepEnds, stF)) :
    D2BuilderStateWF stF ∧ D2BuilderStateExt st0 stF ∧
    (∀ tr ∈ keepTrs.toList, RawTransWF cert.hd.ac4 cert.hd.ac6 keepNds stF tr) ∧
    (∀ eid ∈ keepEnds.toList, eid < keepNds.size) := by
  have hs := buildOneSector302Exact_wf hwf cert gamMeta bktGams bkt eTot sj aj Lj tau sStart sEnd
    xyOn gLC gx0Gl gy0Gl radX radY
  rw [h] at hs; exact hs

theorem buildOneSector302Exact_complete_eq
    {st0 stF : D2BuilderState} {cert : K302FullCert} {gamMeta : Array GamMeta302}
    {bktGams : List Nat} {bkt : D2Bucket} {eTot sj aj Lj : Nat} {tau : V302}
    {sStart sEnd : Sig302} {xyOn : Bool} {gLC gx0Gl gy0Gl radX radY : List (Nat × Rat)}
    {steps : List D2SectorStepInput}
    {keepNds : Array D2NdKey2} {keepTrs : Array D2RawTrans} {keepEnds : Array Nat}
    (hwf : D2BuilderStateWF st0)
    (h : buildOneSector302Exact st0 cert gamMeta bktGams bkt eTot sj aj Lj tau sStart sEnd xyOn
        gLC gx0Gl gy0Gl radX radY = (keepNds, keepTrs, keepEnds, stF))
    (hv : D2SectorChoiceValid cert.hd eTot aj Lj sStart sEnd steps)
    (hFcEq : st0.forbidC200 = cert.hd.fc200) :
    D2BuilderStateWF stF ∧ D2BuilderStateExt st0 stF ∧
    (∀ tr ∈ keepTrs.toList, RawTransWF cert.hd.ac4 cert.hd.ac6 keepNds stF tr) ∧
    (∀ eid ∈ keepEnds.toList, eid < keepNds.size) ∧
    ∃ (path : List D2RawTrans) (endId : Nat),
      IsSubseq path keepTrs.toList ∧
      path.length = aj ∧
      endId ∈ keepEnds.toList ∧
      path.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) = some endId ∧
      (keepNds.getD endId default).eCur = sectorStepsEars steps ∧
      (keepNds.getD endId default).h3 = (st0.hasH3 && sectorStepsHasH3 cert.hd.gmm aj steps 0) ∧
      (∀ r : Fin aj,
        (path.getD r.val default).bk = (steps[r.val]'(by rw [hv.len_eq]; exact r.isLt)).kind.toBlockKind ∧
        (path.getD r.val default).cs.size =
          (if st0.e1Flag then (steps[r.val]'(by rw [hv.len_eq]; exact r.isLt)).kind.lDelta else 0) +
          (if 0 < r.val && st0.e1Flag then (steps[r.val - 1]'(by have := hv.len_eq; omega)).gNext else 0)) := by
  have hs := buildOneSector302Exact_complete hwf cert gamMeta bktGams bkt eTot sj aj Lj tau
    sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY hv hFcEq
  rw [h] at hs; exact hs

/-! ### Bucket-Level Well-Formedness & Completeness (`buildOneBucket302`, `buildAllBucketsByBi302`) -/

/-- Well-formedness of one raw endpoint fan `D2RawFan` inside builder state `st`. -/
def RawFanWF (st : D2BuilderState) (fx : D2RawFan) : Prop :=
  RawAtomListsWF st fx.fs.toList fx.bs.toList fx.cs.toList

theorem RawFanWF.mono {st1 st2 : D2BuilderState} {fx : D2RawFan}
    (h : RawFanWF st1 fx) (hExt : D2BuilderStateExt st1 st2) : RawFanWF st2 fx :=
  RawAtomListsWF.mono h hExt

/-- Well-formedness of a built bucket `D2BuiltBkt` inside builder state `st`. -/
structure BuiltBktWF (allowC4 allowC6 : Bool) (st : D2BuilderState) (bb : D2BuiltBkt) : Prop where
  fSddX_lt : bb.fSddX < st.fList.size
  fSddY_lt : bb.fSddY < st.fList.size
  sec0_wf : ∀ tr ∈ bb.sec0Trans.toList, RawTransWF allowC4 allowC6 bb.sec0Nodes st tr
  sec1_wf : ∀ tr ∈ bb.sec1Trans.toList, RawTransWF allowC4 allowC6 bb.sec1Nodes st tr
  fansX_wf : ∀ fx ∈ bb.fansX.toList, RawFanWF st fx
  fansY_wf : ∀ fy ∈ bb.fansY.toList, RawFanWF st fy
  joins_valid : ∀ jn ∈ bb.joins.toList,
    jn.end0 < bb.sec0Nodes.size ∧ jn.end1 < bb.sec1Nodes.size ∧
    jn.fanXIdx < bb.fansX.size ∧ jn.fanYIdx < bb.fansY.size

theorem BuiltBktWF.mono {allowC4 allowC6 : Bool} {st1 st2 : D2BuilderState} {bb : D2BuiltBkt}
    (h : BuiltBktWF allowC4 allowC6 st1 bb) (hExt : D2BuilderStateExt st1 st2) :
    BuiltBktWF allowC4 allowC6 st2 bb where
  fSddX_lt := lt_of_lt_of_le h.fSddX_lt hExt.f_le
  fSddY_lt := lt_of_lt_of_le h.fSddY_lt hExt.f_le
  sec0_wf tr htr := (h.sec0_wf tr htr).mono le_rfl (fun _ _ => rfl) hExt
  sec1_wf tr htr := (h.sec1_wf tr htr).mono le_rfl (fun _ _ => rfl) hExt
  fansX_wf fx hfx := (h.fansX_wf fx hfx).mono hExt
  fansY_wf fy hfy := (h.fansY_wf fy hfy).mono hExt
  joins_valid := h.joins_valid

private structure JoinInv302 (st0 : D2BuilderState) (bkt : D2Bucket)
    (s0N s1N : Array D2NdKey2) (acc : JoinAcc302) : Prop where
  st_wf : D2BuilderStateWF acc.2.2.2.2.2
  st_ext : D2BuilderStateExt st0 acc.2.2.2.2.2
  fxM_wf : K2MapFullWF acc.1
  fxM_val : ∀ k id, acc.1.find? k = some id →
    id < acc.2.2.1.size ∧ (acc.2.2.1.getD id default).cs.size = (if st0.e1Flag then bkt.gX else 0)
  fyM_wf : K2MapFullWF acc.2.1
  fyM_val : ∀ k id, acc.2.1.find? k = some id →
    id < acc.2.2.2.1.size ∧ (acc.2.2.2.1.getD id default).cs.size = (if st0.e1Flag then bkt.gY else 0)
  fansX_wf : ∀ fx ∈ acc.2.2.1.toList, RawFanWF acc.2.2.2.2.2 fx
  fansY_wf : ∀ fy ∈ acc.2.2.2.1.toList, RawFanWF acc.2.2.2.2.2 fy
  fansX_cs : ∀ fx ∈ acc.2.2.1.toList, fx.cs.size = (if st0.e1Flag then bkt.gX else 0)
  fansY_cs : ∀ fy ∈ acc.2.2.2.1.toList, fy.cs.size = (if st0.e1Flag then bkt.gY else 0)
  joins_valid : ∀ jn ∈ acc.2.2.2.2.1.toList,
    jn.end0 < s0N.size ∧ jn.end1 < s1N.size ∧
    jn.fanXIdx < acc.2.2.1.size ∧ jn.fanYIdx < acc.2.2.2.1.size

private structure JoinAccExt (a1 a2 : JoinAcc302) : Prop where
  fx_le : a1.2.2.1.size ≤ a2.2.2.1.size
  fx_eq : ∀ i < a1.2.2.1.size, a2.2.2.1.getD i default = a1.2.2.1.getD i default
  fy_le : a1.2.2.2.1.size ≤ a2.2.2.2.1.size
  fy_eq : ∀ i < a1.2.2.2.1.size, a2.2.2.2.1.getD i default = a1.2.2.2.1.getD i default
  jns_sub : ∀ jn ∈ a1.2.2.2.2.1.toList, jn ∈ a2.2.2.2.2.1.toList
  st_ext : D2BuilderStateExt a1.2.2.2.2.2 a2.2.2.2.2.2

private theorem joinAccExt_refl (a : JoinAcc302) : JoinAccExt a a :=
  ⟨le_rfl, fun _ _ => rfl, le_rfl, fun _ _ => rfl, fun _ h => h, d2BuilderStateExt_refl _⟩

private theorem joinAccExt_trans {a1 a2 a3 : JoinAcc302}
    (h12 : JoinAccExt a1 a2) (h23 : JoinAccExt a2 a3) : JoinAccExt a1 a3 where
  fx_le := h12.fx_le.trans h23.fx_le
  fx_eq i hi := (h23.fx_eq i (lt_of_lt_of_le hi h12.fx_le)).trans (h12.fx_eq i hi)
  fy_le := h12.fy_le.trans h23.fy_le
  fy_eq i hi := (h23.fy_eq i (lt_of_lt_of_le hi h12.fy_le)).trans (h12.fy_eq i hi)
  jns_sub jn hjn := h23.jns_sub jn (h12.jns_sub jn hjn)
  st_ext := d2BuilderStateExt_trans h12.st_ext h23.st_ext

private theorem joinInnerStep302_spec {st0 : D2BuilderState}
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (eTot : Nat) (portGe3 xyOn : Bool) (sX sY : Sig302)
    (hsXg : sX.g = bkt.gX) (hsYg : sY.g = bkt.gY)
    (s0N s1N : Array D2NdKey2) (e0Id e1Id : Nat)
    (he0Lt : e0Id < s0N.size) (he1Lt : e1Id < s1N.size)
    (acc : JoinAcc302) (hInv : JoinInv302 st0 bkt s0N s1N acc) :
    let out := joinInnerStep302 gamMeta bktGams bkt eTot portGe3 xyOn sX sY s0N s1N e0Id acc e1Id
    JoinInv302 st0 bkt s0N s1N out ∧ JoinAccExt acc out ∧
    (((s0N.getD e0Id default).eCur + (s1N.getD e1Id default).eCur == eTot &&
      (!st0.hasH3 || portGe3 || (s0N.getD e0Id default).h3 || (s1N.getD e1Id default).h3)) = true →
      ∃ fxId fyId, ⟨e0Id, e1Id, fxId, fyId⟩ ∈ out.2.2.2.2.1.toList) := by
  rcases acc with ⟨fxM, fyM, fXs, fYs, jns, sC⟩
  unfold joinInnerStep302
  dsimp only at hInv ⊢
  have hH3Eq : sC.hasH3 = st0.hasH3 := hInv.st_ext.hasH3_eq
  cases hcond : ((s0N.getD e0Id default).eCur + (s1N.getD e1Id default).eCur == eTot &&
      (!sC.hasH3 || portGe3 || (s0N.getD e0Id default).h3 || (s1N.getD e1Id default).h3)) with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    exact ⟨hInv, joinAccExt_refl _, fun hT => by rw [← hH3Eq] at hT; rw [hcond] at hT; cases hT⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set kx : Array Int := #[Int.ofNat (s1N.getD e1Id default).oLeftG, Int.ofNat (s1N.getD e1Id default).oLeftT,
      Int.ofNat (s0N.getD e0Id default).foG, Int.ofNat (s0N.getD e0Id default).foT]
    set ky : Array Int := #[Int.ofNat (s0N.getD e0Id default).oLeftG, Int.ofNat (s0N.getD e0Id default).oLeftT,
      Int.ofNat (s1N.getD e1Id default).foG, Int.ofNat (s1N.getD e1Id default).foT]
    have hFanX :
        let rX := match fxM.find? kx with
          | some id => (id, fxM, fXs, sC)
          | none =>
            let oXL : V302 :=
              if xyOn && bkt.gX ≥ 1 then ⟨5, []⟩
              else if (s1N.getD e1Id default).oLeftG == 0 || bkt.gX == 0 then ⟨3, [0]⟩
              else ⟨2, [Int.ofNat (s1N.getD e1Id default).oLeftG, Int.ofNat (min bkt.gX 2),
                Int.ofNat (s1N.getD e1Id default).oLeftT, 0]⟩
            let oXR : V302 :=
              if xyOn && bkt.gX ≥ 1 then ⟨6, []⟩
              else if (s0N.getD e0Id default).foG == 0 || bkt.gX == 0 then ⟨3, [0]⟩
              else ⟨2, [Int.ofNat (min bkt.gX 2), Int.ofNat (s0N.getD e0Id default).foG, 0,
                Int.ofNat (s0N.getD e0Id default).foT]⟩
            let (_, fs, bs, cs, st') := buildSooCost302 sC gamMeta bktGams bkt sX oXL oXR
              (max 1 (s1N.getD e1Id default).oLeftG) (max 1 (s0N.getD e0Id default).foG) xyOn [] (some 0) []
            (fXs.size, fxM.insert kx fXs.size, fXs.push ⟨fs.toArray, bs.toArray, cs.toArray⟩, st')
        rX.1 < rX.2.2.1.size ∧ K2MapFullWF rX.2.1 ∧
        (∀ k id, rX.2.1.find? k = some id →
          id < rX.2.2.1.size ∧ (rX.2.2.1.getD id default).cs.size = (if st0.e1Flag then bkt.gX else 0)) ∧
        fXs.size ≤ rX.2.2.1.size ∧ (∀ i < fXs.size, rX.2.2.1.getD i default = fXs.getD i default) ∧
        D2BuilderStateWF rX.2.2.2 ∧ D2BuilderStateExt sC rX.2.2.2 ∧
        (∀ fx ∈ rX.2.2.1.toList, RawFanWF rX.2.2.2 fx) ∧
        (∀ fx ∈ rX.2.2.1.toList, fx.cs.size = (if st0.e1Flag then bkt.gX else 0)) := by
      cases hfx : fxM.find? kx with
      | some id =>
        have hv := hInv.fxM_val kx id hfx
        exact ⟨hv.1, hInv.fxM_wf, hInv.fxM_val, le_rfl, fun _ _ => rfl,
          hInv.st_wf, d2BuilderStateExt_refl sC, hInv.fansX_wf, hInv.fansX_cs⟩
      | none =>
        dsimp only
        generalize hrB : buildSooCost302 sC gamMeta bktGams bkt sX _ _ _ _ xyOn [] (some 0) [] = rB
        rcases rB with ⟨_, fs, bs, cs, st'⟩
        have hB := buildSooCost302_spec_eq hInv.st_wf hrB; dsimp only
        have hCsEq : cs.length = (if st0.e1Flag then bkt.gX else 0) := by
          rw [hB.2.2.2.2.2.2, hInv.st_ext.e1Flag_eq, hsXg]
        refine ⟨by simp, (k2Map_insert_fullWF hInv.fxM_wf kx fXs.size).1, ?_, by simp,
          fun i hi => array_getD_push_lt _ _ hi default, hB.2.1, hB.2.2.1, ?_, ?_⟩
        · intro k id hfind
          rw [k2Map_insert_find? hInv.fxM_wf] at hfind
          by_cases hkeq : k = kx
          · subst hkeq; simp only [↓reduceIte, Option.some.injEq] at hfind; subst hfind
            refine ⟨by simp, ?_⟩
            rw [array_getD_push_eq]; simpa using hCsEq
          · simp only [hkeq, ↓reduceIte] at hfind
            have hv := hInv.fxM_val k id hfind
            exact ⟨by rw [Array.size_push]; exact Nat.lt_succ_of_lt hv.1,
              by rw [array_getD_push_lt _ _ hv.1]; exact hv.2⟩
        · intro fx hfxMem
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hfxMem
          rcases hfxMem with hOld | rfl
          · exact (hInv.fansX_wf fx hOld).mono hB.2.2.1
          · simpa [RawFanWF] using hB.2.2.2.1
        · intro fx hfxMem
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hfxMem
          rcases hfxMem with hOld | rfl
          · exact hInv.fansX_cs fx hOld
          · simpa using hCsEq
    generalize hrX : (match fxM.find? kx with | some id => _ | none => _) = rX at hFanX ⊢
    rcases rX with ⟨fxId, fxM', fXs', sC1⟩
    dsimp only at hFanX ⊢
    have hExt01 : D2BuilderStateExt st0 sC1 := d2BuilderStateExt_trans hInv.st_ext hFanX.2.2.2.2.2.2.1
    have hFanY :
        let rY := match fyM.find? ky with
          | some id => (id, fyM, fYs, sC1)
          | none =>
            let oYL : V302 :=
              if xyOn && bkt.gY ≥ 1 then ⟨8, []⟩
              else if (s0N.getD e0Id default).oLeftG == 0 || bkt.gY == 0 then ⟨3, [0]⟩
              else ⟨2, [Int.ofNat (s0N.getD e0Id default).oLeftG, Int.ofNat (min bkt.gY 2),
                Int.ofNat (s0N.getD e0Id default).oLeftT, 0]⟩
            let oYR : V302 :=
              if xyOn && bkt.gY ≥ 1 then ⟨9, []⟩
              else if (s1N.getD e1Id default).foG == 0 || bkt.gY == 0 then ⟨3, [0]⟩
              else ⟨2, [Int.ofNat (min bkt.gY 2), Int.ofNat (s1N.getD e1Id default).foG, 0,
                Int.ofNat (s1N.getD e1Id default).foT]⟩
            let (_, fs, bs, cs, st') := buildSooCost302 sC1 gamMeta bktGams bkt sY oYL oYR
              (max 1 (s0N.getD e0Id default).oLeftG) (max 1 (s1N.getD e1Id default).foG) xyOn [] (some 1) []
            (fYs.size, fyM.insert ky fYs.size, fYs.push ⟨fs.toArray, bs.toArray, cs.toArray⟩, st')
        rY.1 < rY.2.2.1.size ∧ K2MapFullWF rY.2.1 ∧
        (∀ k id, rY.2.1.find? k = some id →
          id < rY.2.2.1.size ∧ (rY.2.2.1.getD id default).cs.size = (if st0.e1Flag then bkt.gY else 0)) ∧
        fYs.size ≤ rY.2.2.1.size ∧ (∀ i < fYs.size, rY.2.2.1.getD i default = fYs.getD i default) ∧
        D2BuilderStateWF rY.2.2.2 ∧ D2BuilderStateExt sC1 rY.2.2.2 ∧
        (∀ fy ∈ rY.2.2.1.toList, RawFanWF rY.2.2.2 fy) ∧
        (∀ fy ∈ rY.2.2.1.toList, fy.cs.size = (if st0.e1Flag then bkt.gY else 0)) := by
      cases hfy : fyM.find? ky with
      | some id =>
        have hv := hInv.fyM_val ky id hfy
        exact ⟨hv.1, hInv.fyM_wf, hInv.fyM_val, le_rfl, fun _ _ => rfl,
          hFanX.2.2.2.2.2.1, d2BuilderStateExt_refl sC1,
          fun fy hfyM => (hInv.fansY_wf fy hfyM).mono hFanX.2.2.2.2.2.2.1, hInv.fansY_cs⟩
      | none =>
        dsimp only
        generalize hrB : buildSooCost302 sC1 gamMeta bktGams bkt sY _ _ _ _ xyOn [] (some 1) [] = rB
        rcases rB with ⟨_, fs, bs, cs, st'⟩
        have hB := buildSooCost302_spec_eq hFanX.2.2.2.2.2.1 hrB; dsimp only
        have hCsEq : cs.length = (if st0.e1Flag then bkt.gY else 0) := by
          rw [hB.2.2.2.2.2.2, hExt01.e1Flag_eq, hsYg]
        have hExt12 : D2BuilderStateExt sC st' := d2BuilderStateExt_trans hFanX.2.2.2.2.2.2.1 hB.2.2.1
        refine ⟨by simp, (k2Map_insert_fullWF hInv.fyM_wf ky fYs.size).1, ?_, by simp,
          fun i hi => array_getD_push_lt _ _ hi default, hB.2.1, hB.2.2.1, ?_, ?_⟩
        · intro k id hfind
          rw [k2Map_insert_find? hInv.fyM_wf] at hfind
          by_cases hkeq : k = ky
          · subst hkeq; simp only [↓reduceIte, Option.some.injEq] at hfind; subst hfind
            refine ⟨by simp, ?_⟩
            rw [array_getD_push_eq]; simpa using hCsEq
          · simp only [hkeq, ↓reduceIte] at hfind
            have hv := hInv.fyM_val k id hfind
            exact ⟨by rw [Array.size_push]; exact Nat.lt_succ_of_lt hv.1,
              by rw [array_getD_push_lt _ _ hv.1]; exact hv.2⟩
        · intro fy hfyMem
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hfyMem
          rcases hfyMem with hOld | rfl
          · exact (hInv.fansY_wf fy hOld).mono hExt12
          · simpa [RawFanWF] using hB.2.2.2.1
        · intro fy hfyMem
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hfyMem
          rcases hfyMem with hOld | rfl
          · exact hInv.fansY_cs fy hOld
          · simpa using hCsEq
    generalize hrY : (match fyM.find? ky with | some id => _ | none => _) = rY at hFanY ⊢
    rcases rY with ⟨fyId, fyM', fYs', sC2⟩
    dsimp only at hFanY ⊢
    have hExt12 : D2BuilderStateExt sC sC2 := d2BuilderStateExt_trans hFanX.2.2.2.2.2.2.1 hFanY.2.2.2.2.2.2.1
    refine ⟨⟨hFanY.2.2.2.2.2.1, d2BuilderStateExt_trans hInv.st_ext hExt12,
      hFanX.2.1, hFanX.2.2.1, hFanY.2.1, hFanY.2.2.1,
      fun fx hfx => (hFanX.2.2.2.2.2.2.2.1 fx hfx).mono hFanY.2.2.2.2.2.2.1,
      hFanY.2.2.2.2.2.2.2.1, hFanX.2.2.2.2.2.2.2.2, hFanY.2.2.2.2.2.2.2.2, ?_⟩,
      ⟨hFanX.2.2.2.1, hFanX.2.2.2.2.1, hFanY.2.2.2.1, hFanY.2.2.2.2.1,
       fun jn hjn => by rw [Array.toList_push, List.mem_append]; exact Or.inl hjn, hExt12⟩,
      fun _ => ⟨fxId, fyId, by rw [Array.toList_push, List.mem_append, List.mem_singleton]; exact Or.inr rfl⟩⟩
    intro jn hjn
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at hjn
    rcases hjn with hOld | rfl
    · have hv := hInv.joins_valid jn hOld
      exact ⟨hv.1, hv.2.1, lt_of_lt_of_le hv.2.2.1 hFanX.2.2.2.1, lt_of_lt_of_le hv.2.2.2 hFanY.2.2.2.1⟩
    · exact ⟨he0Lt, he1Lt, hFanX.1, hFanY.1⟩

private theorem joinLoops302_spec {st0 : D2BuilderState}
    (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (eTot : Nat) (portGe3 xyOn : Bool) (sX sY : Sig302)
    (hsXg : sX.g = bkt.gX) (hsYg : sY.g = bkt.gY)
    (s0N s1N : Array D2NdKey2) (s0E s1E : Array Nat)
    (hs0ELt : ∀ e ∈ s0E.toList, e < s0N.size)
    (hs1ELt : ∀ e ∈ s1E.toList, e < s1N.size)
    (initAcc : JoinAcc302) (hInit : JoinInv302 st0 bkt s0N s1N initAcc) :
    let out := s0E.foldl (fun acc0 e0Id =>
      s1E.foldl (joinInnerStep302 gamMeta bktGams bkt eTot portGe3 xyOn sX sY s0N s1N e0Id) acc0) initAcc
    JoinInv302 st0 bkt s0N s1N out ∧ JoinAccExt initAcc out ∧
    (∀ e0Id ∈ s0E.toList, ∀ e1Id ∈ s1E.toList,
      ((s0N.getD e0Id default).eCur + (s1N.getD e1Id default).eCur == eTot &&
        (!st0.hasH3 || portGe3 || (s0N.getD e0Id default).h3 || (s1N.getD e1Id default).h3)) = true →
      ∃ fxId fyId, ⟨e0Id, e1Id, fxId, fyId⟩ ∈ out.2.2.2.2.1.toList) := by
  have hInnerPres : ∀ (e0Id : Nat), e0Id < s0N.size →
      ∀ (ys : List Nat) (acc : JoinAcc302),
      (∀ e1 ∈ ys, e1 < s1N.size) → JoinInv302 st0 bkt s0N s1N acc →
      let out := ys.foldl (joinInnerStep302 gamMeta bktGams bkt eTot portGe3 xyOn sX sY s0N s1N e0Id) acc
      JoinInv302 st0 bkt s0N s1N out ∧ JoinAccExt acc out ∧
      (∀ e1Id ∈ ys,
        ((s0N.getD e0Id default).eCur + (s1N.getD e1Id default).eCur == eTot &&
          (!st0.hasH3 || portGe3 || (s0N.getD e0Id default).h3 || (s1N.getD e1Id default).h3)) = true →
        ∃ fxId fyId, ⟨e0Id, e1Id, fxId, fyId⟩ ∈ out.2.2.2.2.1.toList) := by
    intro e0Id he0Lt ys
    induction ys with
    | nil => intro acc _ hI; exact ⟨hI, joinAccExt_refl acc, fun _ h => by cases h⟩
    | cons y rest ih =>
      intro acc hYs hI
      dsimp only [List.foldl_cons]
      have h1 := joinInnerStep302_spec gamMeta bktGams bkt eTot portGe3 xyOn sX sY hsXg hsYg
        s0N s1N e0Id y he0Lt (hYs y List.mem_cons_self) acc hI
      have h2 := ih _ (fun z hz => hYs z (List.mem_cons_of_mem y hz)) h1.1
      refine ⟨h2.1, joinAccExt_trans h1.2.1 h2.2.1, fun e1Id he1M hCond => ?_⟩
      rcases List.mem_cons.mp he1M with rfl | hrest
      · obtain ⟨fxId, fyId, hMem⟩ := h1.2.2 hCond
        exact ⟨fxId, fyId, h2.2.1.jns_sub _ hMem⟩
      · exact h2.2.2 e1Id hrest hCond
  have hOuter : ∀ (xs : List Nat) (acc : JoinAcc302),
      (∀ e0 ∈ xs, e0 < s0N.size) → JoinInv302 st0 bkt s0N s1N acc →
      let out := xs.foldl (fun acc0 e0Id =>
        s1E.foldl (joinInnerStep302 gamMeta bktGams bkt eTot portGe3 xyOn sX sY s0N s1N e0Id) acc0) acc
      JoinInv302 st0 bkt s0N s1N out ∧ JoinAccExt acc out ∧
      (∀ e0Id ∈ xs, ∀ e1Id ∈ s1E.toList,
        ((s0N.getD e0Id default).eCur + (s1N.getD e1Id default).eCur == eTot &&
          (!st0.hasH3 || portGe3 || (s0N.getD e0Id default).h3 || (s1N.getD e1Id default).h3)) = true →
        ∃ fxId fyId, ⟨e0Id, e1Id, fxId, fyId⟩ ∈ out.2.2.2.2.1.toList) := by
    intro xs
    induction xs with
    | nil => intro acc _ hI; exact ⟨hI, joinAccExt_refl acc, fun _ h => by cases h⟩
    | cons x rest ih =>
      intro acc hXs hI
      dsimp only [List.foldl_cons]
      have h1 := hInnerPres x (hXs x List.mem_cons_self) s1E.toList acc hs1ELt hI
      rw [Array.foldl_toList] at h1
      have h2 := ih _ (fun z hz => hXs z (List.mem_cons_of_mem x hz)) h1.1
      refine ⟨h2.1, joinAccExt_trans h1.2.1 h2.2.1, fun e0Id he0M e1Id he1M hCond => ?_⟩
      rcases List.mem_cons.mp he0M with rfl | hrest
      · obtain ⟨fxId, fyId, hMem⟩ := h1.2.2 e1Id he1M hCond
        exact ⟨fxId, fyId, h2.2.1.jns_sub _ hMem⟩
      · exact h2.2.2 e0Id hrest e1Id he1M hCond
  have hRes := hOuter s0E.toList initAcc hs0ELt hInit
  rw [Array.foldl_toList] at hRes
  exact hRes

/-- Unconditional well-formedness of `buildOneBucket302`. -/
theorem buildOneBucket302_wf {st0 : D2BuilderState} (hwf : D2BuilderStateWF st0)
    (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bi : Nat) (bkt : D2Bucket) :
    let (bb, stC) := buildOneBucket302 st0 cert gamMeta bktGams bi bkt
    bb.bi = bi ∧ bb.bkt = bkt ∧
    bb.eTot = cert.hd.nTarget - cert.hd.B - 2 - bkt.a0 - bkt.a1 ∧
    bb.portGe3 = (bkt.gX ≥ cert.hd.gmm || bkt.gY ≥ cert.hd.gmm) ∧
    D2BuilderStateWF stC ∧ D2BuilderStateExt st0 stC ∧
    BuiltBktWF cert.hd.ac4 cert.hd.ac6 stC bb ∧
    (∀ fx ∈ bb.fansX.toList, fx.cs.size = (if st0.e1Flag then bkt.gX else 0)) ∧
    (∀ fy ∈ bb.fansY.toList, fy.cs.size = (if st0.e1Flag then bkt.gY else 0)) := by
  unfold buildOneBucket302
  dsimp only
  generalize hr1 : st0.regFace 1 _ _ _ _ = r1; rcases r1 with ⟨fSddX, st1⟩
  have h1 := D2BuilderState.regFace_spec_eq hwf hr1; dsimp only
  generalize hr2 : st1.regFace 1 _ _ _ _ = r2; rcases r2 with ⟨fSddY, st2⟩
  have h2 := D2BuilderState.regFace_spec_eq h1.1 hr2; dsimp only
  generalize hr3 : buildOneSector302Exact st2 cert gamMeta bktGams bkt _ 0 bkt.a0 bkt.L0 _ _ _ _ _ _ _ _ _ = r3
  rcases r3 with ⟨s0N, s0T, s0E, st3⟩
  have h3 := buildOneSector302Exact_wf_eq h2.1 hr3; dsimp only
  generalize hr4 : buildOneSector302Exact st3 cert gamMeta bktGams bkt _ 1 bkt.a1 bkt.L1 _ _ _ _ _ _ _ _ _ = r4
  rcases r4 with ⟨s1N, s1T, s1E, st4⟩
  have h4 := buildOneSector302Exact_wf_eq h3.1 hr4; dsimp only
  have hExt04 : D2BuilderStateExt st0 st4 :=
    d2BuilderStateExt_trans h1.2.1 (d2BuilderStateExt_trans h2.2.1 (d2BuilderStateExt_trans h3.2.1 h4.2.1))
  have hInitJ : JoinInv302 st0 bkt s0N s1N (K2Map.empty 32, K2Map.empty 32, #[], #[], #[], st4) :=
    ⟨h4.1, hExt04, k2Map_empty_fullWF 32, (fun _ _ h => by rw [k2Map_empty_find?] at h; cases h),
     k2Map_empty_fullWF 32, (fun _ _ h => by rw [k2Map_empty_find?] at h; cases h),
     (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
     (fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hJ := joinLoops302_spec gamMeta bktGams bkt
    (cert.hd.nTarget - cert.hd.B - 2 - bkt.a0 - bkt.a1)
    (bkt.gX ≥ cert.hd.gmm || bkt.gY ≥ cert.hd.gmm)
    (st0.xySplitReq && bkt.L0 ≥ 1 && bkt.L1 ≥ 1)
    ⟨if st0.xySplitReq && bkt.L0 ≥ 1 && bkt.L1 ≥ 1 then 11 else 1, bkt.gX, 0, 0, 0⟩
    ⟨if st0.xySplitReq && bkt.L0 ≥ 1 && bkt.L1 ≥ 1 then 12 else 1, bkt.gY, 0, 0, 0⟩
    rfl rfl s0N s1N s0E s1E h3.2.2.2 h4.2.2.2 _ hInitJ
  generalize hrJ : s0E.foldl (fun acc0 e0Id =>
      s1E.foldl (joinInnerStep302 gamMeta bktGams bkt _ _ _ _ _ s0N s1N e0Id) acc0) _ = rJ at hJ ⊢
  rcases rJ with ⟨fxM, fyM, fansX, fansY, joins, stC⟩
  dsimp only at hJ ⊢
  have hExt1C : D2BuilderStateExt st1 stC :=
    d2BuilderStateExt_trans h2.2.1 (d2BuilderStateExt_trans h3.2.1 (d2BuilderStateExt_trans h4.2.1 hJ.2.1.st_ext))
  have hExt2C : D2BuilderStateExt st2 stC :=
    d2BuilderStateExt_trans h3.2.1 (d2BuilderStateExt_trans h4.2.1 hJ.2.1.st_ext)
  have hExt3C : D2BuilderStateExt st3 stC := d2BuilderStateExt_trans h4.2.1 hJ.2.1.st_ext
  exact ⟨rfl, rfl, rfl, rfl, hJ.1.st_wf, hJ.1.st_ext,
    ⟨lt_of_lt_of_le h1.2.2 hExt1C.f_le, lt_of_lt_of_le h2.2.2 hExt2C.f_le,
     fun tr htr => (h3.2.2.1 tr htr).mono le_rfl (fun _ _ => rfl) hExt3C,
     fun tr htr => (h4.2.2.1 tr htr).mono le_rfl (fun _ _ => rfl) hJ.2.1.st_ext,
     hJ.1.fansX_wf, hJ.1.fansY_wf, hJ.1.joins_valid⟩,
    hJ.1.fansX_cs, hJ.1.fansY_cs⟩

/-- **Full Online Bucket Automaton Completeness (`buildOneBucket302_complete`)**:
for any legal pair of sector choice sequences `(steps0, steps1)` matching bucket `bkt`
(`eTot`, `L0`, `L1`, `gX`, `gY`, `h3`, `fc200`, `ac4`, `ac6`), `buildOneBucket302`
produces a non-empty join `jn ∈ bb.joins`, pruned paths `path0, path1` walking to
`jn.end0, jn.end1`, and endpoint fans `fansX[jn.fanXIdx], fansY[jn.fanYIdx]` with
exact cut-option counts. -/
theorem buildOneBucket302_complete {st0 : D2BuilderState} (hwf : D2BuilderStateWF st0)
    (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bi : Nat) (bkt : D2Bucket)
    (hFcEq : st0.forbidC200 = cert.hd.fc200)
    (hH3Eq : st0.hasH3 = decide (3 ≤ cert.hd.gmm))
    {steps0 steps1 : List D2SectorStepInput}
    (hv0 : D2SectorChoiceValid cert.hd (cert.hd.nTarget - cert.hd.B - 2 - bkt.a0 - bkt.a1)
      bkt.a0 bkt.L0
      ⟨if st0.xySplitReq && bkt.L0 ≥ 1 && bkt.L1 ≥ 1 then 11 else 1, bkt.gX, 0, 0, 0⟩
      ⟨if st0.xySplitReq && bkt.L0 ≥ 1 && bkt.L1 ≥ 1 then 12 else 1, bkt.gY, 0, 0, 0⟩ steps0)
    (hv1 : D2SectorChoiceValid cert.hd (cert.hd.nTarget - cert.hd.B - 2 - bkt.a0 - bkt.a1)
      bkt.a1 bkt.L1
      ⟨if st0.xySplitReq && bkt.L0 ≥ 1 && bkt.L1 ≥ 1 then 12 else 1, bkt.gY, 0, 0, 0⟩
      ⟨if st0.xySplitReq && bkt.L0 ≥ 1 && bkt.L1 ≥ 1 then 11 else 1, bkt.gX, 0, 0, 0⟩ steps1)
    (hEarsSum : sectorStepsEars steps0 + sectorStepsEars steps1 =
      cert.hd.nTarget - cert.hd.B - 2 - bkt.a0 - bkt.a1)
    (hH3Ok : 3 ≤ cert.hd.gmm →
      (bkt.gX ≥ cert.hd.gmm || bkt.gY ≥ cert.hd.gmm) = true ∨
      sectorStepsHasH3 cert.hd.gmm bkt.a0 steps0 0 = true ∨
      sectorStepsHasH3 cert.hd.gmm bkt.a1 steps1 0 = true) :
    let (bb, stC) := buildOneBucket302 st0 cert gamMeta bktGams bi bkt
    D2BuilderStateWF stC ∧ D2BuilderStateExt st0 stC ∧
    BuiltBktWF cert.hd.ac4 cert.hd.ac6 stC bb ∧
    ∃ (jn : D2JoinSpec) (path0 path1 : List D2RawTrans),
      jn ∈ bb.joins.toList ∧
      IsSubseq path0 bb.sec0Trans.toList ∧ IsSubseq path1 bb.sec1Trans.toList ∧
      path0.length = bkt.a0 ∧ path1.length = bkt.a1 ∧
      path0.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) = some jn.end0 ∧
      path1.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) = some jn.end1 ∧
      (3 ≤ cert.hd.gmm → bb.portGe3 = true ∨
        (bb.sec0Nodes.getD jn.end0 default).h3 = true ∨
        (bb.sec1Nodes.getD jn.end1 default).h3 = true) ∧
      (∀ r : Fin bkt.a0,
        (path0.getD r.val default).bk = (steps0[r.val]'(by rw [hv0.len_eq]; exact r.isLt)).kind.toBlockKind ∧
        (path0.getD r.val default).cs.size =
          (if st0.e1Flag then (steps0[r.val]'(by rw [hv0.len_eq]; exact r.isLt)).kind.lDelta else 0) +
          (if 0 < r.val && st0.e1Flag then (steps0[r.val - 1]'(by have := hv0.len_eq; omega)).gNext else 0)) ∧
      (∀ r : Fin bkt.a1,
        (path1.getD r.val default).bk = (steps1[r.val]'(by rw [hv1.len_eq]; exact r.isLt)).kind.toBlockKind ∧
        (path1.getD r.val default).cs.size =
          (if st0.e1Flag then (steps1[r.val]'(by rw [hv1.len_eq]; exact r.isLt)).kind.lDelta else 0) +
          (if 0 < r.val && st0.e1Flag then (steps1[r.val - 1]'(by have := hv1.len_eq; omega)).gNext else 0)) ∧
      (bb.fansX.getD jn.fanXIdx default).cs.size = (if st0.e1Flag then bkt.gX else 0) ∧
      (bb.fansY.getD jn.fanYIdx default).cs.size = (if st0.e1Flag then bkt.gY else 0) := by
  unfold buildOneBucket302
  dsimp only
  generalize hr1 : st0.regFace 1 _ _ _ _ = r1; rcases r1 with ⟨fSddX, st1⟩
  have h1 := D2BuilderState.regFace_spec_eq hwf hr1; dsimp only
  generalize hr2 : st1.regFace 1 _ _ _ _ = r2; rcases r2 with ⟨fSddY, st2⟩
  have h2 := D2BuilderState.regFace_spec_eq h1.1 hr2; dsimp only
  have hExt02 : D2BuilderStateExt st0 st2 := d2BuilderStateExt_trans h1.2.1 h2.2.1
  have hFc2 : st2.forbidC200 = cert.hd.fc200 := hExt02.forbidC200_eq.trans hFcEq
  generalize hr3 : buildOneSector302Exact st2 cert gamMeta bktGams bkt _ 0 bkt.a0 bkt.L0 _ _ _ _ _ _ _ _ _ = r3
  rcases r3 with ⟨s0N, s0T, s0E, st3⟩
  have h3 := buildOneSector302Exact_complete_eq h2.1 hr3 hv0 hFc2; dsimp only
  have hExt03 : D2BuilderStateExt st0 st3 := d2BuilderStateExt_trans hExt02 h3.2.1
  have hFc3 : st3.forbidC200 = cert.hd.fc200 := hExt03.forbidC200_eq.trans hFcEq
  generalize hr4 : buildOneSector302Exact st3 cert gamMeta bktGams bkt _ 1 bkt.a1 bkt.L1 _ _ _ _ _ _ _ _ _ = r4
  rcases r4 with ⟨s1N, s1T, s1E, st4⟩
  have h4 := buildOneSector302Exact_complete_eq h3.1 hr4 hv1 hFc3; dsimp only
  have hExt04 : D2BuilderStateExt st0 st4 := d2BuilderStateExt_trans hExt03 h4.2.1
  have hInitJ : JoinInv302 st0 bkt s0N s1N (K2Map.empty 32, K2Map.empty 32, #[], #[], #[], st4) :=
    ⟨h4.1, hExt04, k2Map_empty_fullWF 32, (fun _ _ h => by rw [k2Map_empty_find?] at h; cases h),
     k2Map_empty_fullWF 32, (fun _ _ h => by rw [k2Map_empty_find?] at h; cases h),
     (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
     (fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hJ := joinLoops302_spec gamMeta bktGams bkt
    (cert.hd.nTarget - cert.hd.B - 2 - bkt.a0 - bkt.a1)
    (bkt.gX ≥ cert.hd.gmm || bkt.gY ≥ cert.hd.gmm)
    (st0.xySplitReq && bkt.L0 ≥ 1 && bkt.L1 ≥ 1)
    ⟨if st0.xySplitReq && bkt.L0 ≥ 1 && bkt.L1 ≥ 1 then 11 else 1, bkt.gX, 0, 0, 0⟩
    ⟨if st0.xySplitReq && bkt.L0 ≥ 1 && bkt.L1 ≥ 1 then 12 else 1, bkt.gY, 0, 0, 0⟩
    rfl rfl s0N s1N s0E s1E h3.2.2.2.1 h4.2.2.2.1 _ hInitJ
  generalize hrJ : s0E.foldl (fun acc0 e0Id =>
      s1E.foldl (joinInnerStep302 gamMeta bktGams bkt _ _ _ _ _ s0N s1N e0Id) acc0) _ = rJ at hJ ⊢
  rcases rJ with ⟨fxM, fyM, fansX, fansY, joins, stC⟩
  dsimp only at hJ ⊢
  obtain ⟨path0, end0, hSub0, hLen0, hEnd0M, hWalk0, hE0, hH30, hSpec0⟩ := h3.2.2.2.2
  obtain ⟨path1, end1, hSub1, hLen1, hEnd1M, hWalk1, hE1, hH31, hSpec1⟩ := h4.2.2.2.2
  have hH30' : (s0N.getD end0 default).h3 = (st0.hasH3 && sectorStepsHasH3 cert.hd.gmm bkt.a0 steps0 0) := by
    rw [hH30, hExt02.hasH3_eq]
  have hH31' : (s1N.getD end1 default).h3 = (st0.hasH3 && sectorStepsHasH3 cert.hd.gmm bkt.a1 steps1 0) := by
    rw [hH31, hExt03.hasH3_eq]
  have hH3Disj : 3 ≤ cert.hd.gmm →
      (bkt.gX ≥ cert.hd.gmm || bkt.gY ≥ cert.hd.gmm) = true ∨
      (s0N.getD end0 default).h3 = true ∨
      (s1N.getD end1 default).h3 = true := by
    intro hg3
    have hh3T : st0.hasH3 = true := by rw [hH3Eq]; exact decide_eq_true hg3
    rcases hH3Ok hg3 with hp | hs0 | hs1
    · exact Or.inl hp
    · exact Or.inr (Or.inl (by rw [hH30', hh3T, hs0]; rfl))
    · exact Or.inr (Or.inr (by rw [hH31', hh3T, hs1]; rfl))
  have hJoinCond : ((s0N.getD end0 default).eCur + (s1N.getD end1 default).eCur ==
      cert.hd.nTarget - cert.hd.B - 2 - bkt.a0 - bkt.a1 &&
      (!st0.hasH3 || (bkt.gX ≥ cert.hd.gmm || bkt.gY ≥ cert.hd.gmm) ||
        (s0N.getD end0 default).h3 || (s1N.getD end1 default).h3)) = true := by
    rw [Bool.and_eq_true, beq_iff_eq]
    refine ⟨by rw [hE0, hE1]; exact hEarsSum, ?_⟩
    cases hh3 : st0.hasH3 with
    | false => simp
    | true =>
      have hg3 : 3 ≤ cert.hd.gmm := by
        rw [hH3Eq] at hh3; exact decide_eq_true_eq.mp hh3
      rcases hH3Disj hg3 with hp | hs0 | hs1
      · rw [hp]; simp
      · rw [hs0]; simp
      · rw [hs1]; simp
  obtain ⟨fxId, fyId, hJnMem⟩ := hJ.2.2 end0 hEnd0M end1 hEnd1M hJoinCond
  have hJnVal := hJ.1.joins_valid ⟨end0, end1, fxId, fyId⟩ hJnMem
  have hExt1C : D2BuilderStateExt st1 stC :=
    d2BuilderStateExt_trans h2.2.1 (d2BuilderStateExt_trans h3.2.1 (d2BuilderStateExt_trans h4.2.1 hJ.2.1.st_ext))
  have hExt2C : D2BuilderStateExt st2 stC :=
    d2BuilderStateExt_trans h3.2.1 (d2BuilderStateExt_trans h4.2.1 hJ.2.1.st_ext)
  have hExt3C : D2BuilderStateExt st3 stC := d2BuilderStateExt_trans h4.2.1 hJ.2.1.st_ext
  refine ⟨hJ.1.st_wf, hJ.1.st_ext,
    ⟨lt_of_lt_of_le h1.2.2 hExt1C.f_le, lt_of_lt_of_le h2.2.2 hExt2C.f_le,
     fun tr htr => (h3.2.2.1 tr htr).mono le_rfl (fun _ _ => rfl) hExt3C,
     fun tr htr => (h4.2.2.1 tr htr).mono le_rfl (fun _ _ => rfl) hJ.2.1.st_ext,
     hJ.1.fansX_wf, hJ.1.fansY_wf, hJ.1.joins_valid⟩,
    ⟨end0, end1, fxId, fyId⟩, path0, path1, hJnMem, hSub0, hSub1, hLen0, hLen1,
    hWalk0, hWalk1, hH3Disj, ?_, ?_, ?_, ?_⟩
  · intro r
    have hS := hSpec0 r
    rw [hExt02.e1Flag_eq] at hS
    exact hS
  · intro r
    have hS := hSpec1 r
    rw [hExt03.e1Flag_eq] at hS
    exact hS
  · have hMem : fansX.getD fxId default ∈ fansX.toList := by
      rw [array_getD_eq_getElem _ hJnVal.2.2.1]; exact Array.getElem_mem_toList hJnVal.2.2.1
    exact hJ.1.fansX_cs _ hMem
  · have hMem : fansY.getD fyId default ∈ fansY.toList := by
      rw [array_getD_eq_getElem _ hJnVal.2.2.2]; exact Array.getElem_mem_toList hJnVal.2.2.2
    exact hJ.1.fansY_cs _ hMem

theorem buildOneBucket302_wf_eq
    {st0 : D2BuilderState} (hwf : D2BuilderStateWF st0)
    (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bi : Nat) (bkt : D2Bucket)
    {bb : D2BuiltBkt} {stC : D2BuilderState}
    (h : buildOneBucket302 st0 cert gamMeta bktGams bi bkt = (bb, stC)) :
    D2BuilderStateWF stC ∧ D2BuilderStateExt st0 stC ∧
    bb.eTot = cert.hd.nTarget - cert.hd.B - 2 - bkt.a0 - bkt.a1 ∧
    bb.bkt = bkt ∧
    BuiltBktWF cert.hd.ac4 cert.hd.ac6 stC bb := by
  have h0 := buildOneBucket302_wf hwf cert gamMeta bktGams bi bkt
  rw [h] at h0
  exact ⟨h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.1, h0.2.1, h0.2.2.2.2.2.2.1⟩

theorem buildOneBucket302_complete_eq
    {st0 : D2BuilderState} (hwf : D2BuilderStateWF st0)
    (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bi : Nat) (bkt : D2Bucket)
    {bb : D2BuiltBkt} {stC : D2BuilderState}
    (h : buildOneBucket302 st0 cert gamMeta bktGams bi bkt = (bb, stC))
    (hFcEq : st0.forbidC200 = cert.hd.fc200)
    (hH3Eq : st0.hasH3 = decide (3 ≤ cert.hd.gmm))
    {steps0 steps1 : List D2SectorStepInput}
    (hv0 : D2SectorChoiceValid cert.hd (cert.hd.nTarget - cert.hd.B - 2 - bkt.a0 - bkt.a1)
      bkt.a0 bkt.L0
      ⟨if st0.xySplitReq && bkt.L0 ≥ 1 && bkt.L1 ≥ 1 then 11 else 1, bkt.gX, 0, 0, 0⟩
      ⟨if st0.xySplitReq && bkt.L0 ≥ 1 && bkt.L1 ≥ 1 then 12 else 1, bkt.gY, 0, 0, 0⟩ steps0)
    (hv1 : D2SectorChoiceValid cert.hd (cert.hd.nTarget - cert.hd.B - 2 - bkt.a0 - bkt.a1)
      bkt.a1 bkt.L1
      ⟨if st0.xySplitReq && bkt.L0 ≥ 1 && bkt.L1 ≥ 1 then 12 else 1, bkt.gY, 0, 0, 0⟩
      ⟨if st0.xySplitReq && bkt.L0 ≥ 1 && bkt.L1 ≥ 1 then 11 else 1, bkt.gX, 0, 0, 0⟩ steps1)
    (hEarsSum : sectorStepsEars steps0 + sectorStepsEars steps1 =
      cert.hd.nTarget - cert.hd.B - 2 - bkt.a0 - bkt.a1)
    (hH3Ok : 3 ≤ cert.hd.gmm →
      (bkt.gX ≥ cert.hd.gmm || bkt.gY ≥ cert.hd.gmm) = true ∨
      sectorStepsHasH3 cert.hd.gmm bkt.a0 steps0 0 = true ∨
      sectorStepsHasH3 cert.hd.gmm bkt.a1 steps1 0 = true) :
    D2BuilderStateWF stC ∧ D2BuilderStateExt st0 stC ∧
    BuiltBktWF cert.hd.ac4 cert.hd.ac6 stC bb ∧
    ∃ (jn : D2JoinSpec) (path0 path1 : List D2RawTrans),
      jn ∈ bb.joins.toList ∧
      IsSubseq path0 bb.sec0Trans.toList ∧ IsSubseq path1 bb.sec1Trans.toList ∧
      path0.length = bkt.a0 ∧ path1.length = bkt.a1 ∧
      path0.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) = some jn.end0 ∧
      path1.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) = some jn.end1 ∧
      (3 ≤ cert.hd.gmm → bb.portGe3 = true ∨
        (bb.sec0Nodes.getD jn.end0 default).h3 = true ∨
        (bb.sec1Nodes.getD jn.end1 default).h3 = true) ∧
      (∀ r : Fin bkt.a0,
        (path0.getD r.val default).bk = (steps0[r.val]'(by rw [hv0.len_eq]; exact r.isLt)).kind.toBlockKind ∧
        (path0.getD r.val default).cs.size =
          (if st0.e1Flag then (steps0[r.val]'(by rw [hv0.len_eq]; exact r.isLt)).kind.lDelta else 0) +
          (if 0 < r.val && st0.e1Flag then (steps0[r.val - 1]'(by have := hv0.len_eq; omega)).gNext else 0)) ∧
      (∀ r : Fin bkt.a1,
        (path1.getD r.val default).bk = (steps1[r.val]'(by rw [hv1.len_eq]; exact r.isLt)).kind.toBlockKind ∧
        (path1.getD r.val default).cs.size =
          (if st0.e1Flag then (steps1[r.val]'(by rw [hv1.len_eq]; exact r.isLt)).kind.lDelta else 0) +
          (if 0 < r.val && st0.e1Flag then (steps1[r.val - 1]'(by have := hv1.len_eq; omega)).gNext else 0)) ∧
      (bb.fansX.getD jn.fanXIdx default).cs.size = (if st0.e1Flag then bkt.gX else 0) ∧
      (bb.fansY.getD jn.fanYIdx default).cs.size = (if st0.e1Flag then bkt.gY else 0) := by
  simpa only [h] using buildOneBucket302_complete hwf cert gamMeta bktGams bi bkt
    hFcEq hH3Eq hv0 hv1 hEarsSum hH3Ok

/-- Exact specification of `buildAllBucketsByBi302`: preserves `D2BuilderStateWF` &
`BuiltBktWF`, aligns `builtAll[idx]` with `cert.activeBkts[idx]` (recording the exact
pre-bucket state `stPre` for on-demand `buildOneBucket302_complete` instantiation), and
partitions every `idx < cert.activeBkts.size` into `bktRangeByTid[cert.bktTid[idx]]`. -/
theorem buildAllBucketsByBi302_spec
    {cert : K302FullCert} {gamMeta : Array GamMeta302} {bktGams : Array (List Nat)}
    {initSt stFin : D2BuilderState} {builtAll : Array D2BuiltBkt}
    {bktRangeByTidRev : Array (List Nat)}
    (hInitWF : D2BuilderStateWF initSt)
    (hTidSz : cert.bktTid.size = cert.activeBkts.size)
    (hTidLt : ∀ i < cert.bktTid.size, cert.bktTid.getD i 0 < cert.tEnts.size)
    (hRun : buildAllBucketsByBi302 cert gamMeta bktGams 0
      (Array.emptyWithCapacity cert.activeBkts.size) initSt
      (Array.replicate cert.tEnts.size []) = some (builtAll, stFin, bktRangeByTidRev)) :
    builtAll.size = cert.activeBkts.size ∧
    bktRangeByTidRev.size = cert.tEnts.size ∧
    D2BuilderStateWF stFin ∧ D2BuilderStateExt initSt stFin ∧
    (∀ idx < cert.activeBkts.size,
      let bb := builtAll.getD idx default
      bb.bi = idx ∧
      bb.bkt = cert.activeBkts.getD idx ⟨0, 0, 0, 0, 0, 0⟩ ∧
      BuiltBktWF cert.hd.ac4 cert.hd.ac6 stFin bb ∧
      idx ∈ bktRangeByTidRev.getD (cert.bktTid.getD idx 0) [] ∧
      ∃ stPre, D2BuilderStateWF stPre ∧ D2BuilderStateExt initSt stPre ∧
        D2BuilderStateExt stPre stFin ∧
        (buildOneBucket302 stPre cert gamMeta (bktGams.getD idx []) idx
          (cert.activeBkts.getD idx ⟨0, 0, 0, 0, 0, 0⟩)).1 = bb) ∧
    (∀ tid < cert.tEnts.size, ∀ lid ∈ bktRangeByTidRev.getD tid [],
      lid < cert.activeBkts.size ∧ cert.bktTid.getD lid 0 = tid) := by
  have hLoop : ∀ (bi : Nat) (ba : Array D2BuiltBkt) (sx : D2BuilderState)
      (br : Array (List Nat)),
      bi ≤ cert.activeBkts.size →
      ba.size = bi →
      br.size = cert.tEnts.size →
      D2BuilderStateWF sx → D2BuilderStateExt initSt sx →
      (∀ idx < bi,
        let bb := ba.getD idx default
        bb.bi = idx ∧
        bb.bkt = cert.activeBkts.getD idx ⟨0, 0, 0, 0, 0, 0⟩ ∧
        BuiltBktWF cert.hd.ac4 cert.hd.ac6 sx bb ∧
        idx ∈ br.getD (cert.bktTid.getD idx 0) [] ∧
        ∃ stPre, D2BuilderStateWF stPre ∧ D2BuilderStateExt initSt stPre ∧
          D2BuilderStateExt stPre sx ∧
          (buildOneBucket302 stPre cert gamMeta (bktGams.getD idx []) idx
            (cert.activeBkts.getD idx ⟨0, 0, 0, 0, 0, 0⟩)).1 = bb) →
      (∀ tid < cert.tEnts.size, ∀ lid ∈ br.getD tid [],
        lid < bi ∧ cert.bktTid.getD lid 0 = tid) →
      buildAllBucketsByBi302 cert gamMeta bktGams bi ba sx br =
        some (builtAll, stFin, bktRangeByTidRev) →
      builtAll.size = cert.activeBkts.size ∧
      bktRangeByTidRev.size = cert.tEnts.size ∧
      D2BuilderStateWF stFin ∧ D2BuilderStateExt initSt stFin ∧
      (∀ idx < cert.activeBkts.size,
        let bb := builtAll.getD idx default
        bb.bi = idx ∧
        bb.bkt = cert.activeBkts.getD idx ⟨0, 0, 0, 0, 0, 0⟩ ∧
        BuiltBktWF cert.hd.ac4 cert.hd.ac6 stFin bb ∧
        idx ∈ bktRangeByTidRev.getD (cert.bktTid.getD idx 0) [] ∧
        ∃ stPre, D2BuilderStateWF stPre ∧ D2BuilderStateExt initSt stPre ∧
          D2BuilderStateExt stPre stFin ∧
          (buildOneBucket302 stPre cert gamMeta (bktGams.getD idx []) idx
            (cert.activeBkts.getD idx ⟨0, 0, 0, 0, 0, 0⟩)).1 = bb) ∧
      (∀ tid < cert.tEnts.size, ∀ lid ∈ bktRangeByTidRev.getD tid [],
        lid < cert.activeBkts.size ∧ cert.bktTid.getD lid 0 = tid) := by
    intro bi
    induction hrem : cert.activeBkts.size - bi generalizing bi with
    | zero =>
      intro ba sx br hLe hBaSz hBrSz hSxWF hSxExt hInv hBr hCall
      have hbiEq : bi = cert.activeBkts.size := by omega
      subst hbiEq
      unfold buildAllBucketsByBi302 at hCall
      simp only [lt_irrefl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hCall
      rcases hCall with ⟨rfl, rfl, rfl⟩
      exact ⟨hBaSz, hBrSz, hSxWF, hSxExt, hInv, hBr⟩
    | succ rem ih =>
      intro ba sx br hLe hBaSz hBrSz hSxWF hSxExt hInv hBr hCall
      have hbiLt : bi < cert.activeBkts.size := by omega
      unfold buildAllBucketsByBi302 at hCall
      simp only [hbiLt, ↓reduceIte] at hCall
      generalize hrB : buildOneBucket302 sx cert gamMeta (bktGams.getD bi []) bi
        (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩) = rB at hCall
      rcases rB with ⟨bb, sx'⟩
      have hWF := buildOneBucket302_wf hSxWF cert gamMeta (bktGams.getD bi []) bi
        (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩)
      rw [hrB] at hWF; dsimp only at hWF hCall
      cases haud : auditBucketCons302 sx' gamMeta (bktGams.getD bi []) bb with
      | false => rw [haud] at hCall; simp at hCall
      | true =>
        rw [haud] at hCall
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCall
        set tid := cert.bktTid.getD bi 0
        have htidLt : tid < cert.tEnts.size := hTidLt bi (by omega)
        have htidBr : tid < br.size := by rw [hBrSz]; exact htidLt
        set br' := br.set! tid (ba.size :: br.getD tid [])
        have hBr'Sz : br'.size = cert.tEnts.size := by simp [br', hBrSz]
        have hInv' : ∀ idx < bi + 1,
            let bb' := (ba.push bb).getD idx default
            bb'.bi = idx ∧
            bb'.bkt = cert.activeBkts.getD idx ⟨0, 0, 0, 0, 0, 0⟩ ∧
            BuiltBktWF cert.hd.ac4 cert.hd.ac6 sx' bb' ∧
            idx ∈ br'.getD (cert.bktTid.getD idx 0) [] ∧
            ∃ stPre, D2BuilderStateWF stPre ∧ D2BuilderStateExt initSt stPre ∧
              D2BuilderStateExt stPre sx' ∧
              (buildOneBucket302 stPre cert gamMeta (bktGams.getD idx []) idx
                (cert.activeBkts.getD idx ⟨0, 0, 0, 0, 0, 0⟩)).1 = bb' := by
          intro idx hidx
          by_cases hlt : idx < bi
          · have hIdxBa : idx < ba.size := by omega
            have hOld := hInv idx hlt
            rw [array_getD_push_lt _ _ hIdxBa]
            obtain ⟨stPre, hPW, hPE1, hPE2, hPB⟩ := hOld.2.2.2.2
            refine ⟨hOld.1, hOld.2.1, hOld.2.2.1.mono hWF.2.2.2.2.2.1, ?_,
              stPre, hPW, hPE1, d2BuilderStateExt_trans hPE2 hWF.2.2.2.2.2.1, hPB⟩
            dsimp only [br']
            by_cases hteq : cert.bktTid.getD idx 0 = tid
            · rw [hteq, array_getD_set!_eq br htidBr]
              exact List.mem_cons_of_mem _ (hteq ▸ hOld.2.2.2.1)
            · rw [array_getD_set!_ne br (Ne.symm hteq)]
              exact hOld.2.2.2.1
          · have hieq : idx = bi := by omega
            subst hieq
            have hGet : (ba.push bb).getD idx default = bb := by
              rw [← hBaSz]; exact array_getD_push_eq ba bb default
            rw [hGet]
            refine ⟨hWF.1, hWF.2.1, hWF.2.2.2.2.2.2.1, ?_,
              sx, hSxWF, hSxExt, hWF.2.2.2.2.2.1, by rw [hrB]⟩
            dsimp only [br']
            rw [array_getD_set!_eq br htidBr, hBaSz]
            exact List.mem_cons_self
        have hBr' : ∀ t < cert.tEnts.size, ∀ lid ∈ br'.getD t [],
            lid < bi + 1 ∧ cert.bktTid.getD lid 0 = t := by
          intro t ht lid hlid
          dsimp only [br'] at hlid
          by_cases hteq : t = tid
          · subst hteq
            rw [array_getD_set!_eq br htidBr] at hlid
            rcases List.mem_cons.mp hlid with rfl | hrest
            · exact ⟨by omega, by rw [hBaSz]⟩
            · have ho := hBr tid ht lid hrest
              exact ⟨by omega, ho.2⟩
          · rw [array_getD_set!_ne br (Ne.symm hteq)] at hlid
            have ho := hBr t ht lid hlid
            exact ⟨by omega, ho.2⟩
        exact ih (bi + 1) (by omega) (ba.push bb) sx' br' (by omega) (by simp [hBaSz]) hBr'Sz
          hWF.2.2.2.2.1 (d2BuilderStateExt_trans hSxExt hWF.2.2.2.2.2.1) hInv' hBr' hCall
  exact hLoop 0 (Array.emptyWithCapacity cert.activeBkts.size) initSt
    (Array.replicate cert.tEnts.size []) (Nat.zero_le _) (by simp) (by simp)
    hInitWF (d2BuilderStateExt_refl initSt)
    (fun _ h => by omega) (fun t ht lid hlid => by
      simp [Array.getD, ht] at hlid) hRun

/-! ### Section 4c: Online K2 Certification & Unified Materialized `D2BundleCert` Soundness -/

private theorem k2Map_find?_some_mem_buckets {α β : Type} [K2Key α] [LawfulK2Key α]
    {m : K2Map α β} (hwf : K2MapFullWF m) {k : α} {v : β} (hf : m.find? k = some v) :
    some (k, v) ∈ m.buckets.toList := by
  obtain ⟨i, hi, hget⟩ := (k2Map_find?_eq_some_iff hwf k v).mp hf
  rw [← hget]
  exact Array.getElem_mem_toList hi

private theorem k2Map_insertUnit_foldl {α γ : Type} [K2Key α] [LawfulK2Key α] [DecidableEq α]
    (f : γ → α) (xs : List γ) (m0 : K2Map α Unit) (hwf : K2MapFullWF m0) :
    let m1 := xs.foldl (fun m x => m.insert (f x) ()) m0
    K2MapFullWF m1 ∧
    (∀ k, m0.find? k = some () → m1.find? k = some ()) ∧
    (∀ x ∈ xs, m1.find? (f x) = some ()) := by
  induction xs generalizing m0 with
  | nil => exact ⟨hwf, fun _ h => h, fun _ h => by cases h⟩
  | cons x rest ih =>
    dsimp only [List.foldl_cons]
    have hIns := k2Map_insert_fullWF hwf (f x) ()
    have hRec := ih (m0.insert (f x) ()) hIns.1
    refine ⟨hRec.1, ?_, ?_⟩
    · intro k hk
      apply hRec.2.1 k
      rw [k2Map_insert_find? hwf]
      split_ifs
      · rfl
      · exact hk
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hrest
      · exact hRec.2.1 (f y) hIns.2.1
      · exact hRec.2.2 y hrest

private theorem k2Map_insertCut_foldl (xs : List D2CutOption)
    (mf0 mb0 : K2Map Nat Unit) (hwfF : K2MapFullWF mf0) (hwfB : K2MapFullWF mb0) :
    let res := xs.foldl (fun (mx, my) co => (mx.insert co.cutFaceIdx (), my.insert co.cutBndIdx ())) (mf0, mb0)
    K2MapFullWF res.1 ∧ K2MapFullWF res.2 ∧
    (∀ k, mf0.find? k = some () → res.1.find? k = some ()) ∧
    (∀ k, mb0.find? k = some () → res.2.find? k = some ()) ∧
    (∀ co ∈ xs, res.1.find? co.cutFaceIdx = some () ∧ res.2.find? co.cutBndIdx = some ()) := by
  induction xs generalizing mf0 mb0 with
  | nil => exact ⟨hwfF, hwfB, fun _ h => h, fun _ h => h, fun _ h => by cases h⟩
  | cons co rest ih =>
    dsimp only [List.foldl_cons]
    have hIF := k2Map_insert_fullWF hwfF co.cutFaceIdx ()
    have hIB := k2Map_insert_fullWF hwfB co.cutBndIdx ()
    have hRec := ih (mf0.insert co.cutFaceIdx ()) (mb0.insert co.cutBndIdx ()) hIF.1 hIB.1
    refine ⟨hRec.1, hRec.2.1, ?_, ?_, ?_⟩
    · intro k hk; apply hRec.2.2.1 k; rw [k2Map_insert_find? hwfF]; split_ifs <;> [rfl; exact hk]
    · intro k hk; apply hRec.2.2.2.1 k; rw [k2Map_insert_find? hwfB]; split_ifs <;> [rfl; exact hk]
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hrest
      · exact ⟨hRec.2.2.1 c.cutFaceIdx hIF.2.1, hRec.2.2.2.1 c.cutBndIdx hIB.2.1⟩
      · exact hRec.2.2.2.2 c hrest

/-- Complete specification of `collectUsedTid302`: every face/boundary/cut index
referenced anywhere in any bucket `lid ∈ locIds` is inserted into `usedF`/`usedB`. -/
theorem collectUsedTid302_spec (builtAll : Array D2BuiltBkt) (locIds : List Nat) :
    let (usedF, usedB) := collectUsedTid302 builtAll locIds
    K2MapFullWF usedF ∧ K2MapFullWF usedB ∧
    ∀ lid ∈ locIds,
      let bb := builtAll.getD lid default
      usedF.find? bb.fSddX = some () ∧ usedF.find? bb.fSddY = some () ∧
      (∀ tr ∈ bb.sec0Trans.toList,
        (∀ fi ∈ tr.fs.toList, usedF.find? fi = some ()) ∧
        (∀ bi ∈ tr.bs.toList, usedB.find? bi = some ()) ∧
        (∀ co ∈ tr.cs.toList, usedF.find? co.cutFaceIdx = some () ∧ usedB.find? co.cutBndIdx = some ())) ∧
      (∀ tr ∈ bb.sec1Trans.toList,
        (∀ fi ∈ tr.fs.toList, usedF.find? fi = some ()) ∧
        (∀ bi ∈ tr.bs.toList, usedB.find? bi = some ()) ∧
        (∀ co ∈ tr.cs.toList, usedF.find? co.cutFaceIdx = some () ∧ usedB.find? co.cutBndIdx = some ())) ∧
      (∀ fx ∈ bb.fansX.toList,
        (∀ fi ∈ fx.fs.toList, usedF.find? fi = some ()) ∧
        (∀ bi ∈ fx.bs.toList, usedB.find? bi = some ()) ∧
        (∀ co ∈ fx.cs.toList, usedF.find? co.cutFaceIdx = some () ∧ usedB.find? co.cutBndIdx = some ())) ∧
      (∀ fy ∈ bb.fansY.toList,
        (∀ fi ∈ fy.fs.toList, usedF.find? fi = some ()) ∧
        (∀ bi ∈ fy.bs.toList, usedB.find? bi = some ()) ∧
        (∀ co ∈ fy.cs.toList, usedF.find? co.cutFaceIdx = some () ∧ usedB.find? co.cutBndIdx = some ())) := by
  let addTr (a : K2Map Nat Unit × K2Map Nat Unit) (tr : D2RawTrans) :=
    let uf := tr.fs.foldl (fun m fi => m.insert fi ()) a.1
    let ub := tr.bs.foldl (fun m bi => m.insert bi ()) a.2
    tr.cs.foldl (fun (mx, my) co => (mx.insert co.cutFaceIdx (), my.insert co.cutBndIdx ())) (uf, ub)
  let addFan (a : K2Map Nat Unit × K2Map Nat Unit) (fx : D2RawFan) :=
    let uf := fx.fs.foldl (fun m fi => m.insert fi ()) a.1
    let ub := fx.bs.foldl (fun m bi => m.insert bi ()) a.2
    fx.cs.foldl (fun (mx, my) co => (mx.insert co.cutFaceIdx (), my.insert co.cutBndIdx ())) (uf, ub)
  have hAddTr : ∀ (a : K2Map Nat Unit × K2Map Nat Unit) (tr : D2RawTrans),
      K2MapFullWF a.1 → K2MapFullWF a.2 →
      let b := addTr a tr
      K2MapFullWF b.1 ∧ K2MapFullWF b.2 ∧
      (∀ k, a.1.find? k = some () → b.1.find? k = some ()) ∧
      (∀ k, a.2.find? k = some () → b.2.find? k = some ()) ∧
      (∀ fi ∈ tr.fs.toList, b.1.find? fi = some ()) ∧
      (∀ bi ∈ tr.bs.toList, b.2.find? bi = some ()) ∧
      (∀ co ∈ tr.cs.toList, b.1.find? co.cutFaceIdx = some () ∧ b.2.find? co.cutBndIdx = some ()) := by
    intro a tr hF hB
    dsimp only [addTr]
    have hf := k2Map_insertUnit_foldl id tr.fs.toList a.1 hF
    have hb := k2Map_insertUnit_foldl id tr.bs.toList a.2 hB
    rw [Array.foldl_toList] at hf hb
    have hc := k2Map_insertCut_foldl tr.cs.toList _ _ hf.1 hb.1
    rw [Array.foldl_toList] at hc
    exact ⟨hc.1, hc.2.1, fun k hk => hc.2.2.1 k (hf.2.1 k hk),
      fun k hk => hc.2.2.2.1 k (hb.2.1 k hk),
      fun fi hfi => hc.2.2.1 fi (hf.2.2 fi hfi),
      fun bi hbi => hc.2.2.2.1 bi (hb.2.2 bi hbi), hc.2.2.2.2⟩
  have hAddFan : ∀ (a : K2Map Nat Unit × K2Map Nat Unit) (fx : D2RawFan),
      K2MapFullWF a.1 → K2MapFullWF a.2 →
      let b := addFan a fx
      K2MapFullWF b.1 ∧ K2MapFullWF b.2 ∧
      (∀ k, a.1.find? k = some () → b.1.find? k = some ()) ∧
      (∀ k, a.2.find? k = some () → b.2.find? k = some ()) ∧
      (∀ fi ∈ fx.fs.toList, b.1.find? fi = some ()) ∧
      (∀ bi ∈ fx.bs.toList, b.2.find? bi = some ()) ∧
      (∀ co ∈ fx.cs.toList, b.1.find? co.cutFaceIdx = some () ∧ b.2.find? co.cutBndIdx = some ()) := by
    intro a fx hF hB
    dsimp only [addFan]
    have hf := k2Map_insertUnit_foldl id fx.fs.toList a.1 hF
    have hb := k2Map_insertUnit_foldl id fx.bs.toList a.2 hB
    rw [Array.foldl_toList] at hf hb
    have hc := k2Map_insertCut_foldl fx.cs.toList _ _ hf.1 hb.1
    rw [Array.foldl_toList] at hc
    exact ⟨hc.1, hc.2.1, fun k hk => hc.2.2.1 k (hf.2.1 k hk),
      fun k hk => hc.2.2.2.1 k (hb.2.1 k hk),
      fun fi hfi => hc.2.2.1 fi (hf.2.2 fi hfi),
      fun bi hbi => hc.2.2.2.1 bi (hb.2.2 bi hbi), hc.2.2.2.2⟩
  have hFoldTr : ∀ (trs : List D2RawTrans) (a : K2Map Nat Unit × K2Map Nat Unit),
      K2MapFullWF a.1 → K2MapFullWF a.2 →
      let b := trs.foldl addTr a
      K2MapFullWF b.1 ∧ K2MapFullWF b.2 ∧
      (∀ k, a.1.find? k = some () → b.1.find? k = some ()) ∧
      (∀ k, a.2.find? k = some () → b.2.find? k = some ()) ∧
      (∀ tr ∈ trs,
        (∀ fi ∈ tr.fs.toList, b.1.find? fi = some ()) ∧
        (∀ bi ∈ tr.bs.toList, b.2.find? bi = some ()) ∧
        (∀ co ∈ tr.cs.toList, b.1.find? co.cutFaceIdx = some () ∧ b.2.find? co.cutBndIdx = some ())) := by
    intro trs
    induction trs with
    | nil => intro a hF hB; exact ⟨hF, hB, fun _ h => h, fun _ h => h, fun _ h => by cases h⟩
    | cons tr rest ih =>
      intro a hF hB; dsimp only [List.foldl_cons]
      have h1 := hAddTr a tr hF hB
      have h2 := ih (addTr a tr) h1.1 h1.2.1
      refine ⟨h2.1, h2.2.1, fun k hk => h2.2.2.1 k (h1.2.2.1 k hk),
        fun k hk => h2.2.2.2.1 k (h1.2.2.2.1 k hk), fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | hrest
      · exact ⟨fun fi h => h2.2.2.1 fi (h1.2.2.2.2.1 fi h),
          fun bi h => h2.2.2.2.1 bi (h1.2.2.2.2.2.1 bi h),
          fun co h => ⟨h2.2.2.1 _ (h1.2.2.2.2.2.2 co h).1, h2.2.2.2.1 _ (h1.2.2.2.2.2.2 co h).2⟩⟩
      · exact h2.2.2.2.2 t hrest
  have hFoldFan : ∀ (fans : List D2RawFan) (a : K2Map Nat Unit × K2Map Nat Unit),
      K2MapFullWF a.1 → K2MapFullWF a.2 →
      let b := fans.foldl addFan a
      K2MapFullWF b.1 ∧ K2MapFullWF b.2 ∧
      (∀ k, a.1.find? k = some () → b.1.find? k = some ()) ∧
      (∀ k, a.2.find? k = some () → b.2.find? k = some ()) ∧
      (∀ fx ∈ fans,
        (∀ fi ∈ fx.fs.toList, b.1.find? fi = some ()) ∧
        (∀ bi ∈ fx.bs.toList, b.2.find? bi = some ()) ∧
        (∀ co ∈ fx.cs.toList, b.1.find? co.cutFaceIdx = some () ∧ b.2.find? co.cutBndIdx = some ())) := by
    intro fans
    induction fans with
    | nil => intro a hF hB; exact ⟨hF, hB, fun _ h => h, fun _ h => h, fun _ h => by cases h⟩
    | cons fx rest ih =>
      intro a hF hB; dsimp only [List.foldl_cons]
      have h1 := hAddFan a fx hF hB
      have h2 := ih (addFan a fx) h1.1 h1.2.1
      refine ⟨h2.1, h2.2.1, fun k hk => h2.2.2.1 k (h1.2.2.1 k hk),
        fun k hk => h2.2.2.2.1 k (h1.2.2.2.1 k hk), fun f hf => ?_⟩
      rcases List.mem_cons.mp hf with rfl | hrest
      · exact ⟨fun fi h => h2.2.2.1 fi (h1.2.2.2.2.1 fi h),
          fun bi h => h2.2.2.2.1 bi (h1.2.2.2.2.2.1 bi h),
          fun co h => ⟨h2.2.2.1 _ (h1.2.2.2.2.2.2 co h).1, h2.2.2.2.1 _ (h1.2.2.2.2.2.2 co h).2⟩⟩
      · exact h2.2.2.2.2 f hrest
  let stepBkt (acc : K2Map Nat Unit × K2Map Nat Unit) (lid : Nat) :=
    let bb := builtAll.getD lid default
    let uF1 := acc.1.insert bb.fSddX () |>.insert bb.fSddY ()
    let a1 := bb.sec0Trans.foldl addTr (uF1, acc.2)
    let a2 := bb.sec1Trans.foldl addTr a1
    let a3 := bb.fansX.foldl addFan a2
    bb.fansY.foldl addFan a3
  have hStepBkt : ∀ (acc : K2Map Nat Unit × K2Map Nat Unit) (lid : Nat),
      K2MapFullWF acc.1 → K2MapFullWF acc.2 →
      let out := stepBkt acc lid
      let bb := builtAll.getD lid default
      K2MapFullWF out.1 ∧ K2MapFullWF out.2 ∧
      (∀ k, acc.1.find? k = some () → out.1.find? k = some ()) ∧
      (∀ k, acc.2.find? k = some () → out.2.find? k = some ()) ∧
      out.1.find? bb.fSddX = some () ∧ out.1.find? bb.fSddY = some () ∧
      (∀ tr ∈ bb.sec0Trans.toList,
        (∀ fi ∈ tr.fs.toList, out.1.find? fi = some ()) ∧
        (∀ bi ∈ tr.bs.toList, out.2.find? bi = some ()) ∧
        (∀ co ∈ tr.cs.toList, out.1.find? co.cutFaceIdx = some () ∧ out.2.find? co.cutBndIdx = some ())) ∧
      (∀ tr ∈ bb.sec1Trans.toList,
        (∀ fi ∈ tr.fs.toList, out.1.find? fi = some ()) ∧
        (∀ bi ∈ tr.bs.toList, out.2.find? bi = some ()) ∧
        (∀ co ∈ tr.cs.toList, out.1.find? co.cutFaceIdx = some () ∧ out.2.find? co.cutBndIdx = some ())) ∧
      (∀ fx ∈ bb.fansX.toList,
        (∀ fi ∈ fx.fs.toList, out.1.find? fi = some ()) ∧
        (∀ bi ∈ fx.bs.toList, out.2.find? bi = some ()) ∧
        (∀ co ∈ fx.cs.toList, out.1.find? co.cutFaceIdx = some () ∧ out.2.find? co.cutBndIdx = some ())) ∧
      (∀ fy ∈ bb.fansY.toList,
        (∀ fi ∈ fy.fs.toList, out.1.find? fi = some ()) ∧
        (∀ bi ∈ fy.bs.toList, out.2.find? bi = some ()) ∧
        (∀ co ∈ fy.cs.toList, out.1.find? co.cutFaceIdx = some () ∧ out.2.find? co.cutBndIdx = some ())) := by
    intro acc lid hF hB
    dsimp only [stepBkt]
    set bb := builtAll.getD lid default
    have hIX := k2Map_insert_fullWF hF bb.fSddX ()
    have hIY := k2Map_insert_fullWF hIX.1 bb.fSddY ()
    have hF0 : ∀ k, acc.1.find? k = some () →
        ((acc.1.insert bb.fSddX ()).insert bb.fSddY ()).find? k = some () := by
      intro k hk
      rw [k2Map_insert_find? hIX.1]; split_ifs
      · rfl
      · rw [k2Map_insert_find? hF]; split_ifs <;> [rfl; exact hk]
    have hFX : ((acc.1.insert bb.fSddX ()).insert bb.fSddY ()).find? bb.fSddX = some () := by
      rw [k2Map_insert_find? hIX.1]; split_ifs <;> [rfl; exact hIX.2.1]
    have h1 := hFoldTr bb.sec0Trans.toList (_, acc.2) hIY.1 hB; rw [Array.foldl_toList] at h1
    have h2 := hFoldTr bb.sec1Trans.toList _ h1.1 h1.2.1; rw [Array.foldl_toList] at h2
    have h3 := hFoldFan bb.fansX.toList _ h2.1 h2.2.1; rw [Array.foldl_toList] at h3
    have h4 := hFoldFan bb.fansY.toList _ h3.1 h3.2.1; rw [Array.foldl_toList] at h4
    refine ⟨h4.1, h4.2.1,
      fun k hk => h4.2.2.1 k (h3.2.2.1 k (h2.2.2.1 k (h1.2.2.1 k (hF0 k hk)))),
      fun k hk => h4.2.2.2.1 k (h3.2.2.2.1 k (h2.2.2.2.1 k (h1.2.2.2.1 k hk))),
      h4.2.2.1 _ (h3.2.2.1 _ (h2.2.2.1 _ (h1.2.2.1 _ hFX))),
      h4.2.2.1 _ (h3.2.2.1 _ (h2.2.2.1 _ (h1.2.2.1 _ hIY.2.1))),
      fun tr htr => ⟨fun fi h => h4.2.2.1 _ (h3.2.2.1 _ (h2.2.2.1 _ ((h1.2.2.2.2 tr htr).1 fi h))),
        fun bi h => h4.2.2.2.1 _ (h3.2.2.2.1 _ (h2.2.2.2.1 _ ((h1.2.2.2.2 tr htr).2.1 bi h))),
        fun co h => ⟨h4.2.2.1 _ (h3.2.2.1 _ (h2.2.2.1 _ ((h1.2.2.2.2 tr htr).2.2 co h).1)),
                     h4.2.2.2.1 _ (h3.2.2.2.1 _ (h2.2.2.2.1 _ ((h1.2.2.2.2 tr htr).2.2 co h).2))⟩⟩,
      fun tr htr => ⟨fun fi h => h4.2.2.1 _ (h3.2.2.1 _ ((h2.2.2.2.2 tr htr).1 fi h)),
        fun bi h => h4.2.2.2.1 _ (h3.2.2.2.1 _ ((h2.2.2.2.2 tr htr).2.1 bi h)),
        fun co h => ⟨h4.2.2.1 _ (h3.2.2.1 _ ((h2.2.2.2.2 tr htr).2.2 co h).1),
                     h4.2.2.2.1 _ (h3.2.2.2.1 _ ((h2.2.2.2.2 tr htr).2.2 co h).2)⟩⟩,
      fun fx hfx => ⟨fun fi h => h4.2.2.1 _ ((h3.2.2.2.2 fx hfx).1 fi h),
        fun bi h => h4.2.2.2.1 _ ((h3.2.2.2.2 fx hfx).2.1 bi h),
        fun co h => ⟨h4.2.2.1 _ ((h3.2.2.2.2 fx hfx).2.2 co h).1,
                     h4.2.2.2.1 _ ((h3.2.2.2.2 fx hfx).2.2 co h).2⟩⟩,
      h4.2.2.2.2⟩
  have hMain : ∀ (lids : List Nat) (acc : K2Map Nat Unit × K2Map Nat Unit),
      K2MapFullWF acc.1 → K2MapFullWF acc.2 →
      let out := lids.foldl stepBkt acc
      K2MapFullWF out.1 ∧ K2MapFullWF out.2 ∧
      (∀ k, acc.1.find? k = some () → out.1.find? k = some ()) ∧
      (∀ k, acc.2.find? k = some () → out.2.find? k = some ()) ∧
      ∀ lid ∈ lids,
        let bb := builtAll.getD lid default
        out.1.find? bb.fSddX = some () ∧ out.1.find? bb.fSddY = some () ∧
        (∀ tr ∈ bb.sec0Trans.toList,
          (∀ fi ∈ tr.fs.toList, out.1.find? fi = some ()) ∧
          (∀ bi ∈ tr.bs.toList, out.2.find? bi = some ()) ∧
          (∀ co ∈ tr.cs.toList, out.1.find? co.cutFaceIdx = some () ∧ out.2.find? co.cutBndIdx = some ())) ∧
        (∀ tr ∈ bb.sec1Trans.toList,
          (∀ fi ∈ tr.fs.toList, out.1.find? fi = some ()) ∧
          (∀ bi ∈ tr.bs.toList, out.2.find? bi = some ()) ∧
          (∀ co ∈ tr.cs.toList, out.1.find? co.cutFaceIdx = some () ∧ out.2.find? co.cutBndIdx = some ())) ∧
        (∀ fx ∈ bb.fansX.toList,
          (∀ fi ∈ fx.fs.toList, out.1.find? fi = some ()) ∧
          (∀ bi ∈ fx.bs.toList, out.2.find? bi = some ()) ∧
          (∀ co ∈ fx.cs.toList, out.1.find? co.cutFaceIdx = some () ∧ out.2.find? co.cutBndIdx = some ())) ∧
        (∀ fy ∈ bb.fansY.toList,
          (∀ fi ∈ fy.fs.toList, out.1.find? fi = some ()) ∧
          (∀ bi ∈ fy.bs.toList, out.2.find? bi = some ()) ∧
          (∀ co ∈ fy.cs.toList, out.1.find? co.cutFaceIdx = some () ∧ out.2.find? co.cutBndIdx = some ())) := by
    intro lids
    induction lids with
    | nil => intro acc hF hB; exact ⟨hF, hB, fun _ h => h, fun _ h => h, fun _ h => by cases h⟩
    | cons lid rest ih =>
      intro acc hF hB; dsimp only [List.foldl_cons]
      have h1 := hStepBkt acc lid hF hB
      have h2 := ih (stepBkt acc lid) h1.1 h1.2.1
      refine ⟨h2.1, h2.2.1, fun k hk => h2.2.2.1 k (h1.2.2.1 k hk),
        fun k hk => h2.2.2.2.1 k (h1.2.2.2.1 k hk), fun l hl => ?_⟩
      rcases List.mem_cons.mp hl with rfl | hrest
      · refine ⟨h2.2.2.1 _ h1.2.2.2.2.1, h2.2.2.1 _ h1.2.2.2.2.2.1,
          fun tr htr => ⟨fun fi h => h2.2.2.1 _ ((h1.2.2.2.2.2.2.1 tr htr).1 fi h),
            fun bi h => h2.2.2.2.1 _ ((h1.2.2.2.2.2.2.1 tr htr).2.1 bi h),
            fun co h => ⟨h2.2.2.1 _ ((h1.2.2.2.2.2.2.1 tr htr).2.2 co h).1,
                         h2.2.2.2.1 _ ((h1.2.2.2.2.2.2.1 tr htr).2.2 co h).2⟩⟩,
          fun tr htr => ⟨fun fi h => h2.2.2.1 _ ((h1.2.2.2.2.2.2.2.1 tr htr).1 fi h),
            fun bi h => h2.2.2.2.1 _ ((h1.2.2.2.2.2.2.2.1 tr htr).2.1 bi h),
            fun co h => ⟨h2.2.2.1 _ ((h1.2.2.2.2.2.2.2.1 tr htr).2.2 co h).1,
                         h2.2.2.2.1 _ ((h1.2.2.2.2.2.2.2.1 tr htr).2.2 co h).2⟩⟩,
          fun fx hfx => ⟨fun fi h => h2.2.2.1 _ ((h1.2.2.2.2.2.2.2.2.1 fx hfx).1 fi h),
            fun bi h => h2.2.2.2.1 _ ((h1.2.2.2.2.2.2.2.2.1 fx hfx).2.1 bi h),
            fun co h => ⟨h2.2.2.1 _ ((h1.2.2.2.2.2.2.2.2.1 fx hfx).2.2 co h).1,
                         h2.2.2.2.1 _ ((h1.2.2.2.2.2.2.2.2.1 fx hfx).2.2 co h).2⟩⟩,
          fun fy hfy => ⟨fun fi h => h2.2.2.1 _ ((h1.2.2.2.2.2.2.2.2.2 fy hfy).1 fi h),
            fun bi h => h2.2.2.2.1 _ ((h1.2.2.2.2.2.2.2.2.2 fy hfy).2.1 bi h),
            fun co h => ⟨h2.2.2.1 _ ((h1.2.2.2.2.2.2.2.2.2 fy hfy).2.2 co h).1,
                         h2.2.2.2.1 _ ((h1.2.2.2.2.2.2.2.2.2 fy hfy).2.2 co h).2⟩⟩⟩
      · exact h2.2.2.2.2 l hrest
  have hRes := hMain locIds (K2Map.empty 512, K2Map.empty 256)
    (k2Map_empty_fullWF 512) (k2Map_empty_fullWF 256)
  exact ⟨hRes.1, hRes.2.1, hRes.2.2.2.2⟩

private def defaultFaceSpec : FaceSpec :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, false⟩

private def defaultBoundarySpec : BoundarySpec :=
  bndSpecOfRatKey 218039432 1000000000 default

def defaultBucketDP : D2BucketDP :=
  mkDeadBucketDP ⟨0, 0, 0, 0, 0, 0⟩ 0 false

/-- Exact K2 soundness specification of `evalUsedFaces302`. -/
theorem evalUsedFaces302_spec {oracle : OnlineK2Oracle} {st : D2BuilderState}
    {maps : RoleIdxMaps302} {rtb : ResolvedTid302} {gamMeta : Array GamMeta302}
    {uNum uDen : Int} {denN : Nat} {tolOrd : Int}
    {usedF : K2Map Nat Unit} {memo0 memo1 : K2Memo302}
    {fRemap : K2Map Nat Nat} {faceBounds : Array Int}
    (hUF : K2MapFullWF usedF)
    (hMemo : K2Memo302Sound uNum uDen memo0)
    (hRun : evalUsedFaces302 oracle st maps rtb gamMeta denN tolOrd usedF memo0 =
      some (fRemap, faceBounds, memo1)) :
    K2Memo302Sound uNum uDen memo1 ∧ K2MapFullWF fRemap ∧
    ∃ faceSpec : Nat → FaceSpec,
      (∀ idx < faceBounds.size, K2FaceCert (faceSpec idx) (faceBounds.getD idx 0)) ∧
      (∀ fi, usedF.find? fi = some () →
        ∃ idx < faceBounds.size, fRemap.find? fi = some idx ∧
          faceSpec idx = evalFaceSpec302 maps rtb gamMeta denN (st.fList.getD fi default)) := by
  unfold evalUsedFaces302 at hRun
  rw [← Array.foldlM_toList] at hRun
  let stepFn := fun (acc : K2Map Nat Nat × Array Int × K2Memo302) (ent : Option (Nat × Unit)) =>
    match ent with
    | none => some acc
    | some (fi, _) => do
      let fsp := st.fList.getD fi default
      let sp := evalFaceSpec302 maps rtb gamMeta denN fsp
      let (fk, cRat) := normFaceRat302 sp.p0 sp.l0 sp.m0 sp.p1 sp.l1 sp.m1 sp.p2 sp.l2 sp.m2
      let (hVal, memo') ← acc.2.2.getOrEvalFace oracle fk tolOrd
      let shiftPi := upperPiRat cRat.num (Int.ofNat cRat.den)
      some (acc.1.insert fi acc.2.1.size, acc.2.1.push (hVal + shiftPi), memo')
  have hFold : ∀ (xs : List (Option (Nat × Unit)))
      (rm0 : K2Map Nat Nat) (fb0 : Array Int) (m0 : K2Memo302)
      (sp0 : Nat → FaceSpec),
      K2Memo302Sound uNum uDen m0 →
      K2MapFullWF rm0 →
      (∀ idx < fb0.size, K2FaceCert (sp0 idx) (fb0.getD idx 0)) →
      (∀ fi idx, rm0.find? fi = some idx →
        idx < fb0.size ∧ sp0 idx = evalFaceSpec302 maps rtb gamMeta denN (st.fList.getD fi default)) →
      xs.foldlM stepFn (rm0, fb0, m0) = some (fRemap, faceBounds, memo1) →
      K2Memo302Sound uNum uDen memo1 ∧ K2MapFullWF fRemap ∧
      ∃ spF : Nat → FaceSpec,
        (∀ idx < faceBounds.size, K2FaceCert (spF idx) (faceBounds.getD idx 0)) ∧
        (∀ fi idx, fRemap.find? fi = some idx →
          idx < faceBounds.size ∧ spF idx = evalFaceSpec302 maps rtb gamMeta denN (st.fList.getD fi default)) ∧
        (∀ fi, (rm0.find? fi).isSome ∨ some (fi, ()) ∈ xs → (fRemap.find? fi).isSome) := by
    intro xs
    induction xs with
    | nil =>
      intro rm0 fb0 m0 sp0 hm0 hwf0 hcert0 hrm0 hEq
      simp only [List.foldlM_nil, pure, Option.some.injEq, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      exact ⟨hm0, hwf0, sp0, hcert0, hrm0, fun fi h => h.elim id (fun hm => by cases hm)⟩
    | cons ent rest ih =>
      intro rm0 fb0 m0 sp0 hm0 hwf0 hcert0 hrm0 hEq
      rw [List.foldlM_cons] at hEq
      cases ent with
      | none =>
        have hEq' : rest.foldlM stepFn (rm0, fb0, m0) = some (fRemap, faceBounds, memo1) := hEq
        obtain ⟨hMF, hWF, spF, hCF, hRMF, hDomF⟩ := ih rm0 fb0 m0 sp0 hm0 hwf0 hcert0 hrm0 hEq'
        refine ⟨hMF, hWF, spF, hCF, hRMF, fun fi h => hDomF fi ?_⟩
        rcases h with h0 | hm
        · exact Or.inl h0
        · rcases List.mem_cons.mp hm with h1 | h2
          · cases h1
          · exact Or.inr h2
      | some kv =>
        rcases kv with ⟨fi0, u0⟩
        cases u0
        dsimp only [stepFn] at hEq
        set sp := evalFaceSpec302 maps rtb gamMeta denN (st.fList.getD fi0 default)
        generalize hNorm : normFaceRat302 sp.p0 sp.l0 sp.m0 sp.p1 sp.l1 sp.m1 sp.p2 sp.l2 sp.m2 = nr at hEq
        rcases nr with ⟨fk, cRat⟩
        dsimp only at hEq
        cases hEv : m0.getOrEvalFace oracle fk tolOrd with
        | none => rw [hEv] at hEq; cases hEq
        | some pr =>
          rcases pr with ⟨hVal, m1⟩
          rw [hEv] at hEq
          have hEvS := getOrEvalFace302_sound hm0 hEv
          have hSpCert : K2FaceCert sp (hVal + upperPiRat cRat.num (Int.ofNat cRat.den)) := by
            have hN := normFaceRat302_sound hNorm hEvS.1
            have hSpEq : (⟨sp.p0, sp.p1, sp.p2, sp.l0, sp.l1, sp.l2, sp.m0, sp.m1, sp.m2, false⟩ : FaceSpec) = sp := rfl
            rwa [hSpEq] at hN
          have hIns := k2Map_insert_fullWF hwf0 fi0 fb0.size
          let sp1 : Nat → FaceSpec := fun idx => if idx = fb0.size then sp else sp0 idx
          have hCert1 : ∀ idx < (fb0.push (hVal + upperPiRat cRat.num (Int.ofNat cRat.den))).size,
              K2FaceCert (sp1 idx) ((fb0.push (hVal + upperPiRat cRat.num (Int.ofNat cRat.den))).getD idx 0) := by
            intro idx hidx
            rw [Array.size_push] at hidx
            by_cases hlt : idx < fb0.size
            · have hne : idx ≠ fb0.size := by omega
              rw [array_getD_push_lt _ _ hlt]
              simpa [sp1, hne] using hcert0 idx hlt
            · have heq : idx = fb0.size := by omega
              subst heq
              rw [array_getD_push_eq]
              simpa [sp1] using hSpCert
          have hRm1 : ∀ fi idx, (rm0.insert fi0 fb0.size).find? fi = some idx →
              idx < (fb0.push (hVal + upperPiRat cRat.num (Int.ofNat cRat.den))).size ∧
              sp1 idx = evalFaceSpec302 maps rtb gamMeta denN (st.fList.getD fi default) := by
            intro fi idx hfind
            rw [k2Map_insert_find? hwf0] at hfind
            by_cases hfeq : fi = fi0
            · subst hfeq; simp only [↓reduceIte, Option.some.injEq] at hfind; subst hfind
              exact ⟨by simp, by simp [sp1, sp]⟩
            · simp only [hfeq, ↓reduceIte] at hfind
              have ho := hrm0 fi idx hfind
              exact ⟨by rw [Array.size_push]; exact Nat.lt_succ_of_lt ho.1,
                by simp [sp1, show idx ≠ fb0.size by omega, ho.2]⟩
          have hEq' : rest.foldlM stepFn
              (rm0.insert fi0 fb0.size, fb0.push (hVal + upperPiRat cRat.num (Int.ofNat cRat.den)), m1) =
              some (fRemap, faceBounds, memo1) := hEq
          obtain ⟨hMF, hWF, spF, hCF, hRMF, hDomF⟩ := ih _ _ _ sp1 hEvS.2 hIns.1 hCert1 hRm1 hEq'
          refine ⟨hMF, hWF, spF, hCF, hRMF, fun fi h => hDomF fi ?_⟩
          rcases h with h0 | hm
          · left
            rw [k2Map_insert_find? hwf0]
            split_ifs <;> [rfl; exact h0]
          · rcases List.mem_cons.mp hm with h1 | h2
            · simp only [Option.some.injEq, Prod.mk.injEq] at h1
              left; rw [h1.1, hIns.2.1]; rfl
            · exact Or.inr h2
  obtain ⟨hMF, hWF, spF, hCF, hRMF, hDomF⟩ :=
    hFold usedF.buckets.toList (K2Map.empty 512) #[] memo0 (fun _ => defaultFaceSpec)
      hMemo (k2Map_empty_fullWF 512) (fun _ h => by simp at h)
      (fun _ _ h => by rw [k2Map_empty_find?] at h; cases h) hRun
  refine ⟨hMF, hWF, spF, hCF, fun fi hfi => ?_⟩
  have hSome := hDomF fi (Or.inr (k2Map_find?_some_mem_buckets hUF hfi))
  cases hRm : fRemap.find? fi with
  | none => rw [hRm] at hSome; cases hSome
  | some idx =>
    have hv := hRMF fi idx hRm
    exact ⟨idx, hv.1, rfl, hv.2⟩

/-- Exact K2 soundness specification of `evalUsedBnds302`. -/
theorem evalUsedBnds302_spec {oracle : OnlineK2Oracle} {st : D2BuilderState}
    {maps : RoleIdxMaps302} {rtb : ResolvedTid302} {gamMeta : Array GamMeta302}
    {uNum uDen : Int} {denN : Nat} {mFrac : Rat} {tolOrd tolCut : Int}
    {usedB : K2Map Nat Unit} {memo0 memo1 : K2Memo302}
    {bOrdRemap bCutRemap : K2Map Nat Nat} {bndOrdBounds bndCutBounds : Array Int}
    (hNum : uNum = 218039432) (hDen : uDen = 1000000000)
    (hUB : K2MapFullWF usedB)
    (hMemo : K2Memo302Sound uNum uDen memo0)
    (hRun : evalUsedBnds302 oracle st maps rtb gamMeta uNum uDen denN mFrac tolOrd tolCut usedB memo0 =
      some (bOrdRemap, bCutRemap, bndOrdBounds, bndCutBounds, memo1)) :
    K2Memo302Sound uNum uDen memo1 ∧ K2MapFullWF bOrdRemap ∧ K2MapFullWF bCutRemap ∧
    ∃ (ordSpec : Nat → BoundarySpec) (ordCM : Nat → Rat)
      (cutSpec : Nat → BoundarySpec) (cutCM : Nat → Rat),
      (∀ idx < bndOrdBounds.size, BndRatBoundSound (ordSpec idx) (ordCM idx) (bndOrdBounds.getD idx 0)) ∧
      (∀ idx < bndCutBounds.size,
        (cutSpec idx).enforceLo = false ∧ 2 ≤ (cutSpec idx).cutMult ∧
        BndRatBoundSound (cutSpec idx) (cutCM idx) (bndCutBounds.getD idx 0)) ∧
      (∀ bi, usedB.find? bi = some () →
        let bsp := st.bList.getD bi default
        let ev := evalBndSpecAndConstM302 maps rtb gamMeta uNum uDen denN mFrac bsp
        if bsp.isCut then
          ∃ idx < bndCutBounds.size, bCutRemap.find? bi = some idx ∧
            cutSpec idx = ev.1 ∧ cutCM idx = ev.2
        else
          ∃ idx < bndOrdBounds.size, bOrdRemap.find? bi = some idx ∧
            ordSpec idx = ev.1 ∧ ordCM idx = ev.2) := by
  unfold evalUsedBnds302 at hRun
  rw [← Array.foldlM_toList] at hRun
  let stepFn := fun (acc : K2Map Nat Nat × K2Map Nat Nat × Array Int × Array Int × K2Memo302)
      (ent : Option (Nat × Unit)) =>
    match ent with
    | none => some acc
    | some (bId, _) => do
      let bsp := st.bList.getD bId default
      let (sp0, constM) := evalBndSpecAndConstM302 maps rtb gamMeta uNum uDen denN mFrac bsp
      let cb := ratMin sp0.pi sp0.pj
      let bk : BndKeyRat :=
        ⟨sp0.L + cb, sp0.pi - cb, sp0.pj - cb, sp0.lx, sp0.le,
         sp0.p1i, sp0.p1j, sp0.p2i, sp0.p2j, bsp.isCut⟩
      let (bVal, memo') ← acc.2.2.2.2.getOrEvalBndRat oracle uNum uDen bk tolOrd tolCut
      let val := bVal + upperPiRat (-cb.num) (Int.ofNat cb.den) + ceilRatS64 constM
      if bsp.isCut then
        some (acc.1, acc.2.1.insert bId acc.2.2.2.1.size, acc.2.2.1, acc.2.2.2.1.push val, memo')
      else
        some (acc.1.insert bId acc.2.2.1.size, acc.2.1, acc.2.2.1.push val, acc.2.2.2.1, memo')
  have hFold : ∀ (xs : List (Option (Nat × Unit)))
      (rmO rmC : K2Map Nat Nat) (bo0 bc0 : Array Int) (m0 : K2Memo302)
      (oSp0 : Nat → BoundarySpec) (oCM0 : Nat → Rat)
      (cSp0 : Nat → BoundarySpec) (cCM0 : Nat → Rat),
      K2Memo302Sound uNum uDen m0 →
      K2MapFullWF rmO → K2MapFullWF rmC →
      (∀ idx < bo0.size, BndRatBoundSound (oSp0 idx) (oCM0 idx) (bo0.getD idx 0)) →
      (∀ idx < bc0.size, (cSp0 idx).enforceLo = false ∧ 2 ≤ (cSp0 idx).cutMult ∧
        BndRatBoundSound (cSp0 idx) (cCM0 idx) (bc0.getD idx 0)) →
      (∀ bi idx, rmO.find? bi = some idx →
        idx < bo0.size ∧
        oSp0 idx = (evalBndSpecAndConstM302 maps rtb gamMeta uNum uDen denN mFrac (st.bList.getD bi default)).1 ∧
        oCM0 idx = (evalBndSpecAndConstM302 maps rtb gamMeta uNum uDen denN mFrac (st.bList.getD bi default)).2) →
      (∀ bi idx, rmC.find? bi = some idx →
        idx < bc0.size ∧
        cSp0 idx = (evalBndSpecAndConstM302 maps rtb gamMeta uNum uDen denN mFrac (st.bList.getD bi default)).1 ∧
        cCM0 idx = (evalBndSpecAndConstM302 maps rtb gamMeta uNum uDen denN mFrac (st.bList.getD bi default)).2) →
      xs.foldlM stepFn (rmO, rmC, bo0, bc0, m0) =
        some (bOrdRemap, bCutRemap, bndOrdBounds, bndCutBounds, memo1) →
      K2Memo302Sound uNum uDen memo1 ∧ K2MapFullWF bOrdRemap ∧ K2MapFullWF bCutRemap ∧
      ∃ (oSpF : Nat → BoundarySpec) (oCMF : Nat → Rat)
        (cSpF : Nat → BoundarySpec) (cCMF : Nat → Rat),
        (∀ idx < bndOrdBounds.size, BndRatBoundSound (oSpF idx) (oCMF idx) (bndOrdBounds.getD idx 0)) ∧
        (∀ idx < bndCutBounds.size, (cSpF idx).enforceLo = false ∧ 2 ≤ (cSpF idx).cutMult ∧
          BndRatBoundSound (cSpF idx) (cCMF idx) (bndCutBounds.getD idx 0)) ∧
        (∀ bi idx, bOrdRemap.find? bi = some idx →
          idx < bndOrdBounds.size ∧
          oSpF idx = (evalBndSpecAndConstM302 maps rtb gamMeta uNum uDen denN mFrac (st.bList.getD bi default)).1 ∧
          oCMF idx = (evalBndSpecAndConstM302 maps rtb gamMeta uNum uDen denN mFrac (st.bList.getD bi default)).2) ∧
        (∀ bi idx, bCutRemap.find? bi = some idx →
          idx < bndCutBounds.size ∧
          cSpF idx = (evalBndSpecAndConstM302 maps rtb gamMeta uNum uDen denN mFrac (st.bList.getD bi default)).1 ∧
          cCMF idx = (evalBndSpecAndConstM302 maps rtb gamMeta uNum uDen denN mFrac (st.bList.getD bi default)).2) ∧
        (∀ bi, ((if (st.bList.getD bi default).isCut then rmC else rmO).find? bi).isSome ∨ some (bi, ()) ∈ xs →
          ((if (st.bList.getD bi default).isCut then bCutRemap else bOrdRemap).find? bi).isSome) := by
    intro xs
    induction xs with
    | nil =>
      intro rmO rmC bo0 bc0 m0 oSp0 oCM0 cSp0 cCM0 hm0 hO hC hBO hBC hRO hRC hEq
      simp only [List.foldlM_nil, pure, Option.some.injEq, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨hm0, hO, hC, oSp0, oCM0, cSp0, cCM0, hBO, hBC, hRO, hRC,
        fun bi h => h.elim id (fun hm => by cases hm)⟩
    | cons ent rest ih =>
      intro rmO rmC bo0 bc0 m0 oSp0 oCM0 cSp0 cCM0 hm0 hO hC hBO hBC hRO hRC hEq
      rw [List.foldlM_cons] at hEq
      cases ent with
      | none =>
        have hEq' : rest.foldlM stepFn (rmO, rmC, bo0, bc0, m0) =
            some (bOrdRemap, bCutRemap, bndOrdBounds, bndCutBounds, memo1) := hEq
        obtain ⟨hMF, hOF, hCF, oSpF, oCMF, cSpF, cCMF, hBOF, hBCF, hROF, hRCF, hDomF⟩ :=
          ih rmO rmC bo0 bc0 m0 oSp0 oCM0 cSp0 cCM0 hm0 hO hC hBO hBC hRO hRC hEq'
        refine ⟨hMF, hOF, hCF, oSpF, oCMF, cSpF, cCMF, hBOF, hBCF, hROF, hRCF, fun bi h => hDomF bi ?_⟩
        rcases h with h0 | hm
        · exact Or.inl h0
        · rcases List.mem_cons.mp hm with h1 | h2
          · cases h1
          · exact Or.inr h2
      | some kv =>
        rcases kv with ⟨bi0, u0⟩
        cases u0
        dsimp only [stepFn] at hEq
        set bsp := st.bList.getD bi0 default
        set ev := evalBndSpecAndConstM302 maps rtb gamMeta uNum uDen denN mFrac bsp
        set sp0 := ev.1
        set constM := ev.2
        set cb := ratMin sp0.pi sp0.pj
        set bk : BndKeyRat := ⟨sp0.L + cb, sp0.pi - cb, sp0.pj - cb, sp0.lx, sp0.le,
          sp0.p1i, sp0.p1j, sp0.p2i, sp0.p2j, bsp.isCut⟩
        cases hEv : m0.getOrEvalBndRat oracle uNum uDen bk tolOrd tolCut with
        | none => rw [hEv] at hEq; cases hEq
        | some pr =>
          rcases pr with ⟨bVal, m1⟩
          rw [hEv] at hEq
          have hEvS := getOrEvalBndRat302_sound hNum hDen hm0 hEv
          have hSp0Eq : sp0 = bndSpecOfRatKey uNum uDen
              ⟨sp0.L, sp0.pi, sp0.pj, sp0.lx, sp0.le, sp0.p1i, sp0.p1j, sp0.p2i, sp0.p2j, bsp.isCut⟩ := rfl
          have hBndS : BndRatBoundSound sp0 constM
              (bVal + upperPiRat (-cb.num) (Int.ofNat cb.den) + ceilRatS64 constM) := by
            rw [hSp0Eq]
            exact bndRat_unshifted_constM_sound hNum hDen hEvS.1
          set val := bVal + upperPiRat (-cb.num) (Int.ofNat cb.den) + ceilRatS64 constM
          cases hCut : bsp.isCut with
          | true =>
            simp only [hCut, ↓reduceIte] at hEq
            have hIns := k2Map_insert_fullWF hC bi0 bc0.size
            let cSp1 : Nat → BoundarySpec := fun idx => if idx = bc0.size then sp0 else cSp0 idx
            let cCM1 : Nat → Rat := fun idx => if idx = bc0.size then constM else cCM0 idx
            have hSpEnf : sp0.enforceLo = false := by
              rw [hSp0Eq]; simp [bndSpecOfRatKey, hCut]
            have hSpCm : 2 ≤ sp0.cutMult := by
              rw [hSp0Eq]; simp [bndSpecOfRatKey, hCut]
            have hBC1 : ∀ idx < (bc0.push val).size,
                (cSp1 idx).enforceLo = false ∧ 2 ≤ (cSp1 idx).cutMult ∧
                BndRatBoundSound (cSp1 idx) (cCM1 idx) ((bc0.push val).getD idx 0) := by
              intro idx hidx
              rw [Array.size_push] at hidx
              by_cases hlt : idx < bc0.size
              · have hne : idx ≠ bc0.size := by omega
                rw [array_getD_push_lt _ _ hlt]
                simpa [cSp1, cCM1, hne] using hBC idx hlt
              · have heq : idx = bc0.size := by omega
                subst heq; rw [array_getD_push_eq]
                simpa [cSp1, cCM1] using ⟨hSpEnf, hSpCm, hBndS⟩
            have hRC1 : ∀ bi idx, (rmC.insert bi0 bc0.size).find? bi = some idx →
                idx < (bc0.push val).size ∧
                cSp1 idx = (evalBndSpecAndConstM302 maps rtb gamMeta uNum uDen denN mFrac (st.bList.getD bi default)).1 ∧
                cCM1 idx = (evalBndSpecAndConstM302 maps rtb gamMeta uNum uDen denN mFrac (st.bList.getD bi default)).2 := by
              intro bi idx hfind
              rw [k2Map_insert_find? hC] at hfind
              by_cases hbeq : bi = bi0
              · subst hbeq; simp only [↓reduceIte, Option.some.injEq] at hfind; subst hfind
                exact ⟨by simp, by simp [cSp1, sp0, ev, bsp], by simp [cCM1, constM, ev, bsp]⟩
              · simp only [hbeq, ↓reduceIte] at hfind
                have ho := hRC bi idx hfind
                exact ⟨by rw [Array.size_push]; exact Nat.lt_succ_of_lt ho.1,
                  by simp [cSp1, show idx ≠ bc0.size by omega, ho.2.1],
                  by simp [cCM1, show idx ≠ bc0.size by omega, ho.2.2]⟩
            have hEq' : rest.foldlM stepFn (rmO, rmC.insert bi0 bc0.size, bo0, bc0.push val, m1) =
                some (bOrdRemap, bCutRemap, bndOrdBounds, bndCutBounds, memo1) := hEq
            obtain ⟨hMF, hOF, hCF, oSpF, oCMF, cSpF, cCMF, hBOF, hBCF, hROF, hRCF, hDomF⟩ :=
              ih rmO (rmC.insert bi0 bc0.size) bo0 (bc0.push val) m1 oSp0 oCM0 cSp1 cCM1
                hEvS.2 hO hIns.1 hBO hBC1 hRO hRC1 hEq'
            refine ⟨hMF, hOF, hCF, oSpF, oCMF, cSpF, cCMF, hBOF, hBCF, hROF, hRCF, fun bi h => hDomF bi ?_⟩
            rcases h with h0 | hm
            · left
              cases hb : (st.bList.getD bi default).isCut with
              | false => rw [hb] at h0; exact h0
              | true =>
                simp only [hb, ↓reduceIte] at h0 ⊢
                rw [k2Map_insert_find? hC]; split_ifs <;> [rfl; exact h0]
            · rcases List.mem_cons.mp hm with h1 | h2
              · simp only [Option.some.injEq, Prod.mk.injEq] at h1
                have hbiEq : bi = bi0 := h1.1
                subst hbiEq
                left
                rw [hCut]
                simp [hIns.2.1]
              · exact Or.inr h2
          | false =>
            simp only [hCut, Bool.false_eq_true, ↓reduceIte] at hEq
            have hIns := k2Map_insert_fullWF hO bi0 bo0.size
            let oSp1 : Nat → BoundarySpec := fun idx => if idx = bo0.size then sp0 else oSp0 idx
            let oCM1 : Nat → Rat := fun idx => if idx = bo0.size then constM else oCM0 idx
            have hBO1 : ∀ idx < (bo0.push val).size,
                BndRatBoundSound (oSp1 idx) (oCM1 idx) ((bo0.push val).getD idx 0) := by
              intro idx hidx
              rw [Array.size_push] at hidx
              by_cases hlt : idx < bo0.size
              · have hne : idx ≠ bo0.size := by omega
                rw [array_getD_push_lt _ _ hlt]
                simpa [oSp1, oCM1, hne] using hBO idx hlt
              · have heq : idx = bo0.size := by omega
                subst heq; rw [array_getD_push_eq]
                simpa [oSp1, oCM1] using hBndS
            have hRO1 : ∀ bi idx, (rmO.insert bi0 bo0.size).find? bi = some idx →
                idx < (bo0.push val).size ∧
                oSp1 idx = (evalBndSpecAndConstM302 maps rtb gamMeta uNum uDen denN mFrac (st.bList.getD bi default)).1 ∧
                oCM1 idx = (evalBndSpecAndConstM302 maps rtb gamMeta uNum uDen denN mFrac (st.bList.getD bi default)).2 := by
              intro bi idx hfind
              rw [k2Map_insert_find? hO] at hfind
              by_cases hbeq : bi = bi0
              · subst hbeq; simp only [↓reduceIte, Option.some.injEq] at hfind; subst hfind
                exact ⟨by simp, by simp [oSp1, sp0, ev, bsp], by simp [oCM1, constM, ev, bsp]⟩
              · simp only [hbeq, ↓reduceIte] at hfind
                have ho := hRO bi idx hfind
                exact ⟨by rw [Array.size_push]; exact Nat.lt_succ_of_lt ho.1,
                  by simp [oSp1, show idx ≠ bo0.size by omega, ho.2.1],
                  by simp [oCM1, show idx ≠ bo0.size by omega, ho.2.2]⟩
            have hEq' : rest.foldlM stepFn (rmO.insert bi0 bo0.size, rmC, bo0.push val, bc0, m1) =
                some (bOrdRemap, bCutRemap, bndOrdBounds, bndCutBounds, memo1) := hEq
            obtain ⟨hMF, hOF, hCF, oSpF, oCMF, cSpF, cCMF, hBOF, hBCF, hROF, hRCF, hDomF⟩ :=
              ih (rmO.insert bi0 bo0.size) rmC (bo0.push val) bc0 m1 oSp1 oCM1 cSp0 cCM0
                hEvS.2 hIns.1 hC hBO1 hBC hRO1 hRC hEq'
            refine ⟨hMF, hOF, hCF, oSpF, oCMF, cSpF, cCMF, hBOF, hBCF, hROF, hRCF, fun bi h => hDomF bi ?_⟩
            rcases h with h0 | hm
            · left
              cases hb : (st.bList.getD bi default).isCut with
              | true => rw [hb] at h0; exact h0
              | false =>
                simp only [hb, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
                rw [k2Map_insert_find? hO]; split_ifs <;> [rfl; exact h0]
            · rcases List.mem_cons.mp hm with h1 | h2
              · simp only [Option.some.injEq, Prod.mk.injEq] at h1
                have hbiEq : bi = bi0 := h1.1
                subst hbiEq
                left
                rw [hCut]
                simp [hIns.2.1]
              · exact Or.inr h2
  obtain ⟨hMF, hOF, hCF, oSpF, oCMF, cSpF, cCMF, hBOF, hBCF, hROF, hRCF, hDomF⟩ :=
    hFold usedB.buckets.toList (K2Map.empty 256) (K2Map.empty 64) #[] #[] memo0
      (fun _ => defaultBoundarySpec) (fun _ => mkRat 0 1) (fun _ => defaultBoundarySpec) (fun _ => mkRat 0 1)
      hMemo (k2Map_empty_fullWF 256) (k2Map_empty_fullWF 64)
      (fun _ h => by simp at h) (fun _ h => by simp at h)
      (fun _ _ h => by rw [k2Map_empty_find?] at h; cases h)
      (fun _ _ h => by rw [k2Map_empty_find?] at h; cases h) hRun
  refine ⟨hMF, hOF, hCF, oSpF, oCMF, cSpF, cCMF, hBOF, hBCF, fun bi hbi => ?_⟩
  have hSome := hDomF bi (Or.inr (k2Map_find?_some_mem_buckets hUB hbi))
  cases hC : (st.bList.getD bi default).isCut with
  | true =>
    simp only [hC, ↓reduceIte] at hSome ⊢
    cases hRm : bCutRemap.find? bi with
    | none => rw [hRm] at hSome; cases hSome
    | some idx =>
      have hv := hRCF bi idx hRm
      exact ⟨idx, hv.1, rfl, hv.2.1, hv.2.2⟩
  | false =>
    simp only [hC, Bool.false_eq_true, ↓reduceIte] at hSome ⊢
    cases hRm : bOrdRemap.find? bi with
    | none => rw [hRm] at hSome; cases hSome
    | some idx =>
      have hv := hROF bi idx hRm
      exact ⟨idx, hv.1, rfl, hv.2.1, hv.2.2⟩

/-- Certified online-K2 oracle bundle for a materialized `k302` `D2BundleCert`,
supporting BOTH `gam = 0` (`constM = 0`) AND `gam > 0` (`constM = (sj - si) * M0`). -/
structure D2CertifiedK2Oracle302 (cert : D2BundleCert) where
  faceSpec : Nat → FaceSpec
  faceCert : ∀ idx < cert.faceBounds.size,
    K2FaceCert (faceSpec idx) (cert.faceBounds.getD idx 0)
  bndOrdSpec : Nat → BoundarySpec
  bndOrdConstM : Nat → Rat
  bndOrdCert : ∀ idx < cert.bndOrdBounds.size,
    BndRatBoundSound (bndOrdSpec idx) (bndOrdConstM idx) (cert.bndOrdBounds.getD idx 0)
  bndCutSpec : Nat → BoundarySpec
  bndCutConstM : Nat → Rat
  bndCutEnf : ∀ idx < cert.bndCutBounds.size, (bndCutSpec idx).enforceLo = false
  bndCutCm : ∀ idx < cert.bndCutBounds.size, 2 ≤ (bndCutSpec idx).cutMult
  bndCutCert : ∀ idx < cert.bndCutBounds.size,
    BndRatBoundSound (bndCutSpec idx) (bndCutConstM idx) (cert.bndCutBounds.getD idx 0)

/-- When all radial-floor offsets `constM = 0`, `D2CertifiedK2Oracle302` embeds directly
into `Oracles.OracleAdapter.D2CertifiedK2Oracle`. -/
def D2CertifiedK2Oracle302.toD2CertifiedK2Oracle {cert : D2BundleCert}
    (O : D2CertifiedK2Oracle302 cert)
    (hOrdZero : ∀ idx < cert.bndOrdBounds.size, O.bndOrdConstM idx = mkRat 0 1)
    (hCutZero : ∀ idx < cert.bndCutBounds.size, O.bndCutConstM idx = mkRat 0 1) :
    D2CertifiedK2Oracle cert where
  faceSpec := O.faceSpec
  faceCert := O.faceCert
  bndOrdSpec := O.bndOrdSpec
  bndOrdLmax idx hlt := (O.bndOrdCert idx hlt).hlmax
  bndOrdCert idx hlt := (hOrdZero idx hlt ▸ O.bndOrdCert idx hlt).toK2BoundaryCert
  bndCutSpec := O.bndCutSpec
  bndCutEnf := O.bndCutEnf
  bndCutCm := O.bndCutCm
  bndCutLmax idx hlt := (O.bndCutCert idx hlt).hlmax
  bndCutCert idx hlt := (hCutZero idx hlt ▸ O.bndCutCert idx hlt).toK2BoundaryCert

/-- Physical single-ear cut datum for `D2CertifiedK2Oracle302` (handles arbitrary `constM`). -/
structure D2PhysicalEarCut302 (D : RadialStrictVoronoiCover 30 radius)
    (W : GlobalDualWeights D) (cert : D2BundleCert) (O : D2CertifiedK2Oracle302 cert) where
  kEar : Fin D.B
  hEar : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isRawOOOEars D kEar
  wCutL : ℝ
  wCutR : ℝ
  cutIdx : Nat
  hCutLt : cutIdx < cert.bndCutBounds.size
  hCutAlign : BoundaryWeightAlignment D W (ownerPrev D kEar) 2 wCutL wCutR (O.bndCutSpec cutIdx)

private theorem sqDist_pos_of_cross_pos_302 {p q : DiskCovering.Geometry.Radial.RadialCapCore.Point}
    (hcr : 0 < DiskCovering.Geometry.Basic.cross p q) :
    0 < DiskCovering.Geometry.Radial.RadialCapCore.sqDist p q := by
  by_contra! h0
  have hzero : DiskCovering.Geometry.Radial.RadialCapCore.sqDist p q = 0 :=
    le_antisymm h0 (by dsimp [DiskCovering.Geometry.Radial.RadialCapCore.sqDist]; positivity)
  have heq : p = q := by
    apply Prod.ext <;> dsimp [DiskCovering.Geometry.Radial.RadialCapCore.sqDist] at hzero <;> nlinarith
  have hcr0 : DiskCovering.Geometry.Basic.cross p q = 0 := by
    rw [heq]; dsimp [DiskCovering.Geometry.Basic.cross]; ring
  linarith

private theorem BndRatBoundSound.ordinary_boundary_add_constM_le
    {sp : BoundarySpec} {constM : Rat} {boundRaw : Int}
    (h : BndRatBoundSound sp constM boundRaw)
    (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius) (k : Fin D.B) :
    boundaryEdgeWeight sp D k (D.boundary.next k) + (constM : ℝ) ≤ (boundRaw : ℝ) / (S : ℝ) := by
  have hdom := (DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ordinary_boundary_domain D hU h.hQ h.hlmax k).1
  have hcr := (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.lemma_B4_ccw_order D hU).2.1 k
  have hsq_pos := sqDist_pos_of_cross_pos_302 hcr
  have heq := DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.physicalBoundaryWeight_eq_boundaryObj h.hQ
    (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaled_owner_length_pos D hU k)
    (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaled_owner_length_pos D hU (D.boundary.next k))
    hcr.le hsq_pos
  unfold boundaryEdgeWeight
  rw [heq]
  exact h.hsound hdom

private theorem BndRatBoundSound.dcut_add_constM_le
    {sp : BoundarySpec} {constM : Rat} {boundRaw : Int}
    (h : BndRatBoundSound sp constM boundRaw)
    (hEnf : sp.enforceLo = false) (hCm : 2 ≤ sp.cutMult)
    (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius)
    {kEar : Fin D.B} (hEar : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isRawOOOEars D kEar) :
    boundaryEdgeWeight sp D (ownerPrev D kEar) (ownerStep D 2 (ownerPrev D kEar)) + (constM : ℝ) ≤
      (boundRaw : ℝ) / (S : ℝ) := by
  have hadj : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent D.center
      (D.boundary.owner (ownerPrev D kEar))
      (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar))) := by
    rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.ownerStep_two_ownerPrev D kEar]
    exact (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.ear_face_structure D hEar).2.2
  have hdist : DiskCovering.Geometry.Radial.RadialCapCore.sqDist
      (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D (D.boundary.owner (ownerPrev D kEar)))
      (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter D (D.boundary.owner (ownerStep D 2 (ownerPrev D kEar)))) ≤
      (sp.lMaxSq : ℝ) * upperRadius ^ 2 :=
    (DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.scaled_voronoiAdjacent_sqDist_lt D hU hadj).le.trans
      (mul_le_mul_of_nonneg_right h.hlmax (sq_nonneg _))
  have hdom := (DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.cut_chord_boundary_domain D hU h.hQ hEnf (r := 2)
    (by omega) (by omega) hCm (ownerPrev D kEar) hdist).1
  have hcr := (DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.chain_polar_span_eq D hU (ownerPrev D kEar)
    (r := 2) (by omega) (by omega)).1
  have hsq_pos := sqDist_pos_of_cross_pos_302 hcr
  have heq := DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.physicalBoundaryWeight_eq_boundaryObj h.hQ
    (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaled_owner_length_pos D hU (ownerPrev D kEar))
    (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaled_owner_length_pos D hU (ownerStep D 2 (ownerPrev D kEar)))
    hcr.le hsq_pos
  unfold boundaryEdgeWeight
  rw [heq]
  exact h.hsound hdom

/-- **Unconditional `D2PhysicalOracleCert` Constructor Directly from `D2CertifiedK2Oracle302`**
(handles BOTH `gam = 0` and `gam > 0` with nonzero radial-floor shift `constM`). -/
noncomputable def d2_k2Oracle302_of_cover
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : D2BundleCert} (W : GlobalDualWeights D)
    (O : D2CertifiedK2Oracle302 cert)
    (survFaces : Finset D.Face)
    (faceIdxOf : D.Face → Nat)
    (hFaceAlign : ∀ f ∈ survFaces, FaceVertexAlignment D W f (O.faceSpec (faceIdxOf f)))
    (ordBnds : Finset (Fin D.B))
    (bndOrdIdxOf : Fin D.B → Nat)
    (hOrdAlign : ∀ k ∈ ordBnds,
      BoundaryWeightAlignment D W k 1 (W.wL k) (W.wR k) (O.bndOrdSpec (bndOrdIdxOf k)))
    (optCut : Option (D2PhysicalEarCut302 D W cert O)) :
    D2PhysicalOracleCert D cert where
  faceSpec := O.faceSpec
  faceVal idx :=
    finsetSupOr (survFaces.filter fun f => faceIdxOf f = idx)
      (dualFaceWeight W) ((cert.faceBounds.getD idx 0 : ℝ) / (S : ℝ))
  face_sound idx hlt := Or.inr <| finsetSupOr_le le_rfl fun f hf => by
    obtain ⟨hfs, hfi⟩ := Finset.mem_filter.mp hf
    have hcert : K2FaceCert (O.faceSpec (faceIdxOf f)) (cert.faceBounds.getD idx 0) :=
      hfi.symm ▸ O.faceCert idx hlt
    exact (hFaceAlign f hfs).dualFaceWeight_le_of_cert hT.1 hcert
  bndOrdSpec := O.bndOrdSpec
  bndOrdVal idx :=
    finsetSupOr (ordBnds.filter fun k => bndOrdIdxOf k = idx)
      (fun k => dualBoundaryWeight W k + (O.bndOrdConstM idx : ℝ))
      ((cert.bndOrdBounds.getD idx 0 : ℝ) / (S : ℝ))
  bndOrd_sound idx hlt := Or.inr <| finsetSupOr_le le_rfl fun k hk => by
    obtain ⟨hko, hki⟩ := Finset.mem_filter.mp hk
    have hcert := O.bndOrdCert idx hlt
    have hA : BoundaryWeightAlignment D W k 1 (W.wL k) (W.wR k) (O.bndOrdSpec idx) :=
      hki ▸ hOrdAlign k hko
    rw [hA.dualBoundaryWeight_eq]
    exact hcert.ordinary_boundary_add_constM_le D hT.1 k
  bndCutSpec := O.bndCutSpec
  bndCutVal idx :=
    match optCut with
    | none => (cert.bndCutBounds.getD idx 0 : ℝ) / (S : ℝ)
    | some cut =>
        if cut.cutIdx = idx then
          dualCutBoundaryWeight W (ownerPrev D cut.kEar) cut.wCutL cut.wCutR + (O.bndCutConstM idx : ℝ)
        else
          (cert.bndCutBounds.getD idx 0 : ℝ) / (S : ℝ)
  bndCut_sound idx hlt := by
    cases optCut with
    | none => exact Or.inr le_rfl
    | some cut =>
      dsimp only
      by_cases hci : cut.cutIdx = idx
      · simp only [hci, ↓reduceIte]
        right
        have hcert := O.bndCutCert idx hlt
        have hA : BoundaryWeightAlignment D W (ownerPrev D cut.kEar) 2 cut.wCutL cut.wCutR
            (O.bndCutSpec idx) := hci ▸ cut.hCutAlign
        rw [hA.dualCutBoundaryWeight_eq]
        exact hcert.dcut_add_constM_le (O.bndCutEnf idx hlt) (O.bndCutCm idx hlt) D hT.1 cut.hEar
      · simp only [hci, ↓reduceIte]
        exact Or.inr le_rfl

/-- Exact point-wise domination properties of `d2_k2Oracle302_of_cover`. -/
theorem d2_k2Oracle302_of_cover_spec
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {cert : D2BundleCert} (W : GlobalDualWeights D)
    (O : D2CertifiedK2Oracle302 cert)
    (survFaces : Finset D.Face) (faceIdxOf : D.Face → Nat)
    (hFaceAlign : ∀ f ∈ survFaces, FaceVertexAlignment D W f (O.faceSpec (faceIdxOf f)))
    (ordBnds : Finset (Fin D.B)) (bndOrdIdxOf : Fin D.B → Nat)
    (hOrdAlign : ∀ k ∈ ordBnds,
      BoundaryWeightAlignment D W k 1 (W.wL k) (W.wR k) (O.bndOrdSpec (bndOrdIdxOf k)))
    (optCut : Option (D2PhysicalEarCut302 D W cert O)) :
    let oc := d2_k2Oracle302_of_cover D hT W O survFaces faceIdxOf hFaceAlign
      ordBnds bndOrdIdxOf hOrdAlign optCut
    (∀ f ∈ survFaces, dualFaceWeight W f ≤ oc.faceVal (faceIdxOf f)) ∧
    (∀ k ∈ ordBnds, dualBoundaryWeight W k + (O.bndOrdConstM (bndOrdIdxOf k) : ℝ) ≤
      oc.bndOrdVal (bndOrdIdxOf k)) ∧
    (∀ cut : D2PhysicalEarCut302 D W cert O, optCut = some cut →
      oc.bndCutVal cut.cutIdx =
        dualCutBoundaryWeight W (ownerPrev D cut.kEar) cut.wCutL cut.wCutR +
          (O.bndCutConstM cut.cutIdx : ℝ)) := by
  refine ⟨fun f hf => le_finsetSupOr (Finset.mem_filter.mpr ⟨hf, rfl⟩),
    fun k hk => by
      simpa [d2_k2Oracle302_of_cover] using
        le_finsetSupOr (s := ordBnds.filter fun j => bndOrdIdxOf j = bndOrdIdxOf k)
          (g := fun j => dualBoundaryWeight W j + (O.bndOrdConstM (bndOrdIdxOf k) : ℝ))
          (fallback := (cert.bndOrdBounds.getD (bndOrdIdxOf k) 0 : ℝ) / (S : ℝ))
          (Finset.mem_filter.mpr ⟨hk, rfl⟩),
    fun cut hcut => by simp [d2_k2Oracle302_of_cover, hcut]⟩

/-- Exact injectivity of `bucketKey302`. -/
theorem bucketKey302_injective : Function.Injective bucketKey302 := by
  intro b1 b2 h
  unfold bucketKey302 at h
  have hL : [Int.ofNat b1.a0, Int.ofNat b1.a1, Int.ofNat b1.L0, Int.ofNat b1.L1,
      Int.ofNat b1.gX, Int.ofNat b1.gY] =
      [Int.ofNat b2.a0, Int.ofNat b2.a1, Int.ofNat b2.L0, Int.ofNat b2.L1,
       Int.ofNat b2.gX, Int.ofNat b2.gY] := congrArg Array.toList h
  simp only [List.cons.injEq, Int.ofNat.injEq, and_true] at hL
  cases b1; cases b2; simp only [D2Bucket.mk.injEq]
  exact ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2⟩

private theorem k2Map_foldl_bucketKey_sound (bkts : List D2Bucket) (m0 : K2Map (Array Int) Unit)
    (hwf : K2MapFullWF m0) (h0 : ∀ b, m0.find? (bucketKey302 b) = some () → b ∈ ([] : List D2Bucket)) :
    let m1 := bkts.foldl (fun m b => m.insert (bucketKey302 b) ()) m0
    K2MapFullWF m1 ∧ ∀ b, m1.find? (bucketKey302 b) = some () → b ∈ bkts := by
  have hGen : ∀ (xs : List D2Bucket) (m : K2Map (Array Int) Unit) (S0 : List D2Bucket),
      K2MapFullWF m → (∀ b, m.find? (bucketKey302 b) = some () → b ∈ S0) →
      let m' := xs.foldl (fun m b => m.insert (bucketKey302 b) ()) m
      K2MapFullWF m' ∧ ∀ b, m'.find? (bucketKey302 b) = some () → b ∈ S0 ∨ b ∈ xs := by
    intro xs
    induction xs with
    | nil => intro m S0 hm hS; exact ⟨hm, fun b hb => Or.inl (hS b hb)⟩
    | cons x rest ih =>
      intro m S0 hm hS
      dsimp only [List.foldl_cons]
      have hIns := k2Map_insert_fullWF hm (bucketKey302 x) ()
      have hRec := ih (m.insert (bucketKey302 x) ()) (x :: S0) hIns.1 (fun b hb => by
        rw [k2Map_insert_find? hm] at hb
        by_cases hk : bucketKey302 b = bucketKey302 x
        · exact List.mem_cons.mpr (Or.inl (bucketKey302_injective hk))
        · simp only [hk, ↓reduceIte] at hb
          exact List.mem_cons_of_mem x (hS b hb))
      refine ⟨hRec.1, fun b hb => ?_⟩
      rcases hRec.2 b hb with hIn | hRest
      · rcases List.mem_cons.mp hIn with rfl | hOld
        · exact Or.inr List.mem_cons_self
        · exact Or.inl hOld
      · exact Or.inr (List.mem_cons_of_mem x hRest)
  have hRes := hGen bkts m0 [] hwf h0
  exact ⟨hRes.1, fun b hb => (hRes.2 b hb).elim (fun h => by cases h) id⟩

/-- Per-`tid` certified check output bundling the certified online-K2 oracle, exact
remapping specs, and `checkD2BucketDP = true` for every live bucket in `locIds`. -/
structure TidCheckedSpec302 (cert : K302FullCert) (builtAll : Array D2BuiltBkt)
    (st : D2BuilderState) (maps : RoleIdxMaps302) (gamMeta : Array GamMeta302)
    (bktGams : Array (List Nat)) (mFrac : Rat) (locIds : List Nat) (tc : TidChecked302) : Prop where
  d2Cert_den : tc.d2Cert.den = cert.hd.den
  d2Cert_gmm : tc.d2Cert.gMinMax = cert.hd.gmm
  d2Cert_ac4 : tc.d2Cert.allowC4 = cert.hd.ac4
  d2Cert_ac6 : tc.d2Cert.allowC6 = cert.hd.ac6
  d2Cert_e1 : tc.d2Cert.e1Flag = (cert.hd.e1f != 0)
  d2Cert_fb : tc.d2Cert.faceBounds = tc.faceBounds
  d2Cert_bo : tc.d2Cert.bndOrdBounds = tc.bndOrdBounds
  d2Cert_bc : tc.d2Cert.bndCutBounds = tc.bndCutBounds
  usedF_wf : K2MapFullWF tc.usedF
  usedB_wf : K2MapFullWF tc.usedB
  fRemap_wf : K2MapFullWF tc.fRemap
  bOrdRemap_wf : K2MapFullWF tc.bOrdRemap
  bCutRemap_wf : K2MapFullWF tc.bCutRemap
  ilam_nonneg : ∀ i < tc.rtb.ilamA.size, 0 ≤ tc.rtb.ilamA.getD i 0
  oracle : Nonempty (D2CertifiedK2Oracle302 tc.d2Cert)
  bkt_checked : ∀ lid ∈ locIds,
    let bb := builtAll.getD lid default
    bb.joins.isEmpty = false →
    checkD2BucketDP tc.d2Cert
      (mkCheckedBucketDP302 maps tc.rtb gamMeta bktGams cert.hd.den.toNat (mFrac * mFrac)
        tc.fRemap tc.bOrdRemap tc.bCutRemap bb) = true

/-- Exact specification of `checkK302ProcessTid`. -/
theorem checkK302ProcessTid_spec {oracle : OnlineK2Oracle} {cert : K302FullCert}
    {builtAll : Array D2BuiltBkt} {st : D2BuilderState} {maps : RoleIdxMaps302}
    {gamMeta : Array GamMeta302} {bktGams : Array (List Nat)} {mFrac : Rat}
    {tolOrd tolCut : Int} {locIds : List Nat} {te : K302FullTE}
    {memo0 memo1 : K2Memo302} {resOpt : Option TidChecked302}
    (hNum : cert.hd.uNum = 218039432) (hDen : cert.hd.uDen = 1000000000)
    (hMemo : K2Memo302Sound cert.hd.uNum cert.hd.uDen memo0)
    (hRun : checkK302ProcessTid oracle cert builtAll st maps gamMeta bktGams mFrac
      tolOrd tolCut locIds te memo0 = some (resOpt, memo1)) :
    K2Memo302Sound cert.hd.uNum cert.hd.uDen memo1 ∧
    (∀ tc, resOpt = some tc →
      TidCheckedSpec302 cert builtAll st maps gamMeta bktGams mFrac locIds tc) ∧
    (locIds.isEmpty = false →
      ∃ tc, resOpt = some tc ∧
        TidCheckedSpec302 cert builtAll st maps gamMeta bktGams mFrac locIds tc) := by
  unfold checkK302ProcessTid at hRun
  cases hEmp : locIds.isEmpty with
  | true =>
    simp only [hEmp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hRun
    rcases hRun with ⟨rfl, rfl⟩
    exact ⟨hMemo, (fun _ h => by cases h), (fun h => by cases h)⟩
  | false =>
    simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hRun
    cases hp : applySparseDelta (cert.mothers.getD te.mid default).p te.dp with
    | none => rw [hp] at hRun; cases hRun
    | some pA =>
      rw [hp] at hRun
      cases hlx : applySparseDelta (cert.mothers.getD te.mid default).lx te.dlx with
      | none => rw [hlx] at hRun; cases hRun
      | some lxA =>
        rw [hlx] at hRun
        cases hle : applySparseDelta (cert.mothers.getD te.mid default).le te.dle with
        | none => rw [hle] at hRun; cases hRun
        | some leA =>
          rw [hle] at hRun
          cases hf1 : applySparseDelta (cert.mothers.getD te.mid default).f1 te.df1 with
          | none => rw [hf1] at hRun; cases hRun
          | some f1A =>
            rw [hf1] at hRun
            cases hf2 : applySparseDelta (cert.mothers.getD te.mid default).f2 te.df2 with
            | none => rw [hf2] at hRun; cases hRun
            | some f2A =>
              rw [hf2] at hRun
              cases hilx : applySparseDelta (cert.mothers.getD te.mid default).ilx te.dilx with
              | none => rw [hilx] at hRun; cases hRun
              | some ilxA =>
                rw [hilx] at hRun
                cases hile : applySparseDelta (cert.mothers.getD te.mid default).ile te.dile with
                | none => rw [hile] at hRun; cases hRun
                | some ileA =>
                  rw [hile] at hRun
                  cases hilam : applySparseDelta (cert.mothers.getD te.mid default).ilam te.dilam with
                  | none => rw [hilam] at hRun; cases hRun
                  | some ilamA =>
                    rw [hilam] at hRun
                    dsimp only [bind, Option.bind] at hRun
                    cases hall : allArray ilamA (0 ≤ ·) with
                    | false => rw [hall] at hRun; simp at hRun
                    | true =>
                      rw [hall] at hRun
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRun
                      set rtb : ResolvedTid302 :=
                        ⟨(cert.mothers.getD te.mid default).L + te.dL, pA, lxA, leA, f1A, f2A, ilxA, ileA, ilamA⟩
                      have hUsed := collectUsedTid302_spec builtAll locIds
                      generalize hrU : collectUsedTid302 builtAll locIds = rU at hUsed hRun
                      rcases rU with ⟨usedF, usedB⟩
                      dsimp only at hUsed hRun
                      cases hEF : evalUsedFaces302 oracle st maps rtb gamMeta cert.hd.den.toNat tolOrd usedF memo0 with
                      | none => rw [hEF] at hRun; cases hRun
                      | some prF =>
                        rcases prF with ⟨fRemap, faceBounds, m1⟩
                        rw [hEF] at hRun; dsimp only at hRun
                        cases hEB : evalUsedBnds302 oracle st maps rtb gamMeta cert.hd.uNum cert.hd.uDen
                            cert.hd.den.toNat mFrac tolOrd tolCut usedB m1 with
                        | none => rw [hEB] at hRun; cases hRun
                        | some prB =>
                          rcases prB with ⟨bOrdRemap, bCutRemap, bndOrdBounds, bndCutBounds, m2⟩
                          rw [hEB] at hRun; dsimp only at hRun
                          set d2Cert := mkTidD2Cert302 cert (cert.mothers.getD te.mid default)
                            faceBounds bndOrdBounds bndCutBounds
                          cases hOkB : locIds.all (fun lid =>
                              let bb := builtAll.getD lid default
                              if bb.joins.isEmpty then true
                              else
                                let bktDP := mkCheckedBucketDP302 maps rtb gamMeta bktGams
                                  cert.hd.den.toNat (mFrac * mFrac) fRemap bOrdRemap bCutRemap bb
                                checkD2BucketDPArr d2Cert bktDP) with
                          | false => rw [hOkB] at hRun; simp at hRun
                          | true =>
                            rw [hOkB] at hRun
                            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                              Option.some.injEq, Prod.mk.injEq] at hRun
                            rcases hRun with ⟨rfl, rfl⟩
                            have hFS := evalUsedFaces302_spec hUsed.1 hMemo hEF
                            have hBS := evalUsedBnds302_spec hNum hDen hUsed.2.1 hFS.1 hEB
                            obtain ⟨fSp, hFC, _⟩ := hFS.2.2
                            obtain ⟨oSp, oCM, cSp, cCM, hOC, hCC, _⟩ := hBS.2.2.2
                            have hOr : D2CertifiedK2Oracle302 d2Cert :=
                              ⟨fSp, hFC, oSp, oCM, hOC, cSp, cCM,
                               fun idx hlt => (hCC idx hlt).1,
                               fun idx hlt => (hCC idx hlt).2.1,
                               fun idx hlt => (hCC idx hlt).2.2⟩
                            have hSpec : TidCheckedSpec302 cert builtAll st maps gamMeta bktGams mFrac locIds
                                ⟨rtb, usedF, usedB, fRemap, bOrdRemap, bCutRemap,
                                 faceBounds, bndOrdBounds, bndCutBounds, d2Cert⟩ := by
                              refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                                hUsed.1, hUsed.2.1, hFS.2.1, hBS.2.1, hBS.2.2.1, ?_, ⟨hOr⟩, ?_⟩
                              · intro i hi
                                have ha := (allArray_iff ilamA (0 ≤ ·)).mp hall i hi
                                simpa [rtb, array_getD_eq_getElem _ hi] using ha
                              · intro lid hlid
                                dsimp only
                                intro hne
                                have h1 := List.all_eq_true.mp hOkB lid hlid
                                dsimp only at h1
                                rw [hne] at h1
                                simp only [Bool.false_eq_true, ↓reduceIte, checkD2BucketDPArr_eq] at h1
                                exact h1
                            exact ⟨hBS.1, fun tc htc => by cases htc; exact hSpec, fun _ => ⟨_, rfl, hSpec⟩⟩

/-- Exact specification of `checkK302TidLoop`. -/
theorem checkK302TidLoop_spec {oracle : OnlineK2Oracle} {cert : K302FullCert}
    {builtAll : Array D2BuiltBkt} {st : D2BuilderState} {maps : RoleIdxMaps302}
    {gamMeta : Array GamMeta302} {bktGams : Array (List Nat)}
    {bktRangeByTid : Array (List Nat)} {mFrac : Rat} {tolOrd tolCut : Int}
    {memo0 memoFin : K2Memo302} {tidArr : Array (Option TidChecked302)}
    (hNum : cert.hd.uNum = 218039432) (hDen : cert.hd.uDen = 1000000000)
    (hMemo : K2Memo302Sound cert.hd.uNum cert.hd.uDen memo0)
    (hRun : checkK302TidLoop oracle cert builtAll st maps gamMeta bktGams bktRangeByTid
      mFrac tolOrd tolCut 0 (Array.emptyWithCapacity cert.tEnts.size) memo0 =
      some (tidArr, memoFin)) :
    K2Memo302Sound cert.hd.uNum cert.hd.uDen memoFin ∧
    tidArr.size = cert.tEnts.size ∧
    (∀ tid < cert.tEnts.size, ∀ tc, tidArr.getD tid none = some tc →
      TidCheckedSpec302 cert builtAll st maps gamMeta bktGams mFrac
        (bktRangeByTid.getD tid []) tc) ∧
    (∀ tid < cert.tEnts.size,
      (bktRangeByTid.getD tid []).isEmpty = false →
      ∃ tc, tidArr.getD tid none = some tc ∧
        TidCheckedSpec302 cert builtAll st maps gamMeta bktGams mFrac
          (bktRangeByTid.getD tid []) tc) := by
  have hLoop : ∀ (tid : Nat) (acc : Array (Option TidChecked302)) (m : K2Memo302),
      tid ≤ cert.tEnts.size → acc.size = tid →
      K2Memo302Sound cert.hd.uNum cert.hd.uDen m →
      (∀ t < tid, ∀ tc, acc.getD t none = some tc →
        TidCheckedSpec302 cert builtAll st maps gamMeta bktGams mFrac
          (bktRangeByTid.getD t []) tc) →
      (∀ t < tid, (bktRangeByTid.getD t []).isEmpty = false →
        ∃ tc, acc.getD t none = some tc ∧
          TidCheckedSpec302 cert builtAll st maps gamMeta bktGams mFrac
            (bktRangeByTid.getD t []) tc) →
      checkK302TidLoop oracle cert builtAll st maps gamMeta bktGams bktRangeByTid
        mFrac tolOrd tolCut tid acc m = some (tidArr, memoFin) →
      K2Memo302Sound cert.hd.uNum cert.hd.uDen memoFin ∧
      tidArr.size = cert.tEnts.size ∧
      (∀ t < cert.tEnts.size, ∀ tc, tidArr.getD t none = some tc →
        TidCheckedSpec302 cert builtAll st maps gamMeta bktGams mFrac
          (bktRangeByTid.getD t []) tc) ∧
      (∀ t < cert.tEnts.size, (bktRangeByTid.getD t []).isEmpty = false →
        ∃ tc, tidArr.getD t none = some tc ∧
          TidCheckedSpec302 cert builtAll st maps gamMeta bktGams mFrac
            (bktRangeByTid.getD t []) tc) := by
    intro tid
    induction hrem : cert.tEnts.size - tid generalizing tid with
    | zero =>
      intro acc m hLe hSz hM hInvSome hInv hCall
      have hEq : tid = cert.tEnts.size := by omega
      subst hEq
      unfold checkK302TidLoop at hCall
      simp only [lt_irrefl, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hCall
      rcases hCall with ⟨rfl, rfl⟩
      exact ⟨hM, hSz, hInvSome, hInv⟩
    | succ rem ih =>
      intro acc m hLe hSz hM hInvSome hInv hCall
      have hlt : tid < cert.tEnts.size := by omega
      unfold checkK302TidLoop at hCall
      simp only [hlt, ↓reduceDIte] at hCall
      cases hP : checkK302ProcessTid oracle cert builtAll st maps gamMeta bktGams mFrac
          tolOrd tolCut (bktRangeByTid.getD tid []) cert.tEnts[tid] m with
      | none => rw [hP] at hCall; cases hCall
      | some pr =>
        rcases pr with ⟨resOpt, m'⟩
        rw [hP] at hCall
        have hPS := checkK302ProcessTid_spec hNum hDen hM hP
        refine ih (tid + 1) (by omega) (acc.push resOpt) m' (by omega) (by simp [hSz]) hPS.1 ?_ ?_ hCall
        · intro t ht tc hget
          by_cases htl : t < tid
          · rw [array_getD_push_lt _ _ (by omega)] at hget
            exact hInvSome t htl tc hget
          · have hteq : t = tid := by omega
            subst hteq
            have hGet : (acc.push resOpt).getD t none = resOpt := by
              rw [← hSz]; exact array_getD_push_eq acc resOpt none
            rw [hGet] at hget
            exact hPS.2.1 tc hget
        · intro t ht hne
          by_cases htl : t < tid
          · rw [array_getD_push_lt _ _ (by omega)]
            exact hInv t htl hne
          · have hteq : t = tid := by omega
            subst hteq
            have hGet : (acc.push resOpt).getD t none = resOpt := by
              rw [← hSz]; exact array_getD_push_eq acc resOpt none
            rw [hGet]
            exact hPS.2.2 hne
  exact hLoop 0 (Array.emptyWithCapacity cert.tEnts.size) memo0 (Nat.zero_le _) (by simp)
    hMemo (fun _ h => by omega) (fun _ h => by omega) hRun

/-- Concatenating per-`tid` bound arrays and `D2CertifiedK2Oracle302` slices into a single
unified triple of bound arrays + per-`tid` offsets `(fOff, boOff, bcOff)`. -/
private structure UnifiedBoundsAcc302 where
  fArr : Array Int
  boArr : Array Int
  bcArr : Array Int
  fOffs : Array Nat
  boOffs : Array Nat
  bcOffs : Array Nat

private def concatTidBounds302 (tidArr : Array (Option TidChecked302)) : UnifiedBoundsAcc302 :=
  tidArr.foldl (fun acc optTc =>
    let accOff := { acc with
      fOffs := acc.fOffs.push acc.fArr.size
      boOffs := acc.boOffs.push acc.boArr.size
      bcOffs := acc.bcOffs.push acc.bcArr.size }
    match optTc with
    | none => accOff
    | some tc =>
      { accOff with
        fArr := accOff.fArr ++ tc.faceBounds
        boArr := accOff.boArr ++ tc.bndOrdBounds
        bcArr := accOff.bcArr ++ tc.bndCutBounds })
    ⟨#[], #[], #[], #[], #[], #[]⟩

private theorem array_getD_append_left {α : Type _} [Inhabited α] (a b : Array α) {i : Nat}
    (hi : i < a.size) (d : α) :
    (a ++ b).getD i d = a.getD i d := by
  have hi' : i < (a ++ b).size := by rw [Array.size_append]; omega
  rw [array_getD_eq_getElem _ hi', array_getD_eq_getElem _ hi, Array.getElem_append_left hi]

private theorem array_getD_append_right {α : Type _} [Inhabited α] (a b : Array α) {i : Nat}
    (hi : i < b.size) (d : α) :
    (a ++ b).getD (a.size + i) d = b.getD i d := by
  have hi' : a.size + i < (a ++ b).size := by rw [Array.size_append]; omega
  rw [array_getD_eq_getElem _ hi', array_getD_eq_getElem _ hi,
    Array.getElem_append_right (Nat.le_add_right a.size i)]
  simp

private theorem concatTidBounds302_spec
    (tidArr : Array (Option TidChecked302))
    (hOr : ∀ tid < tidArr.size, ∀ tc, tidArr.getD tid none = some tc →
      Nonempty (D2CertifiedK2Oracle302 tc.d2Cert) ∧
      tc.d2Cert.faceBounds = tc.faceBounds ∧
      tc.d2Cert.bndOrdBounds = tc.bndOrdBounds ∧
      tc.d2Cert.bndCutBounds = tc.bndCutBounds) :
    let u := concatTidBounds302 tidArr
    u.fOffs.size = tidArr.size ∧ u.boOffs.size = tidArr.size ∧ u.bcOffs.size = tidArr.size ∧
    (∀ tid < tidArr.size, ∀ tc, tidArr.getD tid none = some tc →
      let fO := u.fOffs.getD tid 0
      let boO := u.boOffs.getD tid 0
      let bcO := u.bcOffs.getD tid 0
      fO + tc.faceBounds.size ≤ u.fArr.size ∧
      (∀ i < tc.faceBounds.size, u.fArr.getD (fO + i) 0 = tc.faceBounds.getD i 0) ∧
      boO + tc.bndOrdBounds.size ≤ u.boArr.size ∧
      (∀ i < tc.bndOrdBounds.size, u.boArr.getD (boO + i) 0 = tc.bndOrdBounds.getD i 0) ∧
      bcO + tc.bndCutBounds.size ≤ u.bcArr.size ∧
      (∀ i < tc.bndCutBounds.size, u.bcArr.getD (bcO + i) 0 = tc.bndCutBounds.getD i 0)) ∧
    ∃ (fSp : Nat → FaceSpec) (oSp : Nat → BoundarySpec) (oCM : Nat → Rat)
      (cSp : Nat → BoundarySpec) (cCM : Nat → Rat),
      (∀ idx < u.fArr.size, K2FaceCert (fSp idx) (u.fArr.getD idx 0)) ∧
      (∀ idx < u.boArr.size, BndRatBoundSound (oSp idx) (oCM idx) (u.boArr.getD idx 0)) ∧
      (∀ idx < u.bcArr.size, (cSp idx).enforceLo = false ∧ 2 ≤ (cSp idx).cutMult ∧
        BndRatBoundSound (cSp idx) (cCM idx) (u.bcArr.getD idx 0)) := by
  let stepFn := fun (acc : UnifiedBoundsAcc302) (optTc : Option TidChecked302) =>
    let accOff := { acc with
      fOffs := acc.fOffs.push acc.fArr.size
      boOffs := acc.boOffs.push acc.boArr.size
      bcOffs := acc.bcOffs.push acc.bcArr.size }
    match optTc with
    | none => accOff
    | some tc =>
      { accOff with
        fArr := accOff.fArr ++ tc.faceBounds
        boArr := accOff.boArr ++ tc.bndOrdBounds
        bcArr := accOff.bcArr ++ tc.bndCutBounds }
  have hFold : ∀ (xs : List (Option TidChecked302)) (acc : UnifiedBoundsAcc302)
      (fSp0 : Nat → FaceSpec) (oSp0 : Nat → BoundarySpec) (oCM0 : Nat → Rat)
      (cSp0 : Nat → BoundarySpec) (cCM0 : Nat → Rat),
      acc.fOffs.size = acc.boOffs.size → acc.boOffs.size = acc.bcOffs.size →
      (∀ idx < acc.fArr.size, K2FaceCert (fSp0 idx) (acc.fArr.getD idx 0)) →
      (∀ idx < acc.boArr.size, BndRatBoundSound (oSp0 idx) (oCM0 idx) (acc.boArr.getD idx 0)) →
      (∀ idx < acc.bcArr.size, (cSp0 idx).enforceLo = false ∧ 2 ≤ (cSp0 idx).cutMult ∧
        BndRatBoundSound (cSp0 idx) (cCM0 idx) (acc.bcArr.getD idx 0)) →
      (∀ optTc ∈ xs, ∀ tc, optTc = some tc →
        Nonempty (D2CertifiedK2Oracle302 tc.d2Cert) ∧
        tc.d2Cert.faceBounds = tc.faceBounds ∧
        tc.d2Cert.bndOrdBounds = tc.bndOrdBounds ∧
        tc.d2Cert.bndCutBounds = tc.bndCutBounds) →
      let out := xs.foldl stepFn acc
      out.fOffs.size = acc.fOffs.size + xs.length ∧
      out.boOffs.size = acc.boOffs.size + xs.length ∧
      out.bcOffs.size = acc.bcOffs.size + xs.length ∧
      acc.fArr.size ≤ out.fArr.size ∧ (∀ i < acc.fArr.size, out.fArr.getD i 0 = acc.fArr.getD i 0) ∧
      acc.boArr.size ≤ out.boArr.size ∧ (∀ i < acc.boArr.size, out.boArr.getD i 0 = acc.boArr.getD i 0) ∧
      acc.bcArr.size ≤ out.bcArr.size ∧ (∀ i < acc.bcArr.size, out.bcArr.getD i 0 = acc.bcArr.getD i 0) ∧
      (∀ i < acc.fOffs.size, out.fOffs.getD i 0 = acc.fOffs.getD i 0) ∧
      (∀ i < acc.boOffs.size, out.boOffs.getD i 0 = acc.boOffs.getD i 0) ∧
      (∀ i < acc.bcOffs.size, out.bcOffs.getD i 0 = acc.bcOffs.getD i 0) ∧
      (∀ k < xs.length, ∀ tc, xs.getD k none = some tc →
        let fO := out.fOffs.getD (acc.fOffs.size + k) 0
        let boO := out.boOffs.getD (acc.boOffs.size + k) 0
        let bcO := out.bcOffs.getD (acc.bcOffs.size + k) 0
        fO + tc.faceBounds.size ≤ out.fArr.size ∧
        (∀ i < tc.faceBounds.size, out.fArr.getD (fO + i) 0 = tc.faceBounds.getD i 0) ∧
        boO + tc.bndOrdBounds.size ≤ out.boArr.size ∧
        (∀ i < tc.bndOrdBounds.size, out.boArr.getD (boO + i) 0 = tc.bndOrdBounds.getD i 0) ∧
        bcO + tc.bndCutBounds.size ≤ out.bcArr.size ∧
        (∀ i < tc.bndCutBounds.size, out.bcArr.getD (bcO + i) 0 = tc.bndCutBounds.getD i 0)) ∧
      ∃ (fSp : Nat → FaceSpec) (oSp : Nat → BoundarySpec) (oCM : Nat → Rat)
        (cSp : Nat → BoundarySpec) (cCM : Nat → Rat),
        (∀ idx < out.fArr.size, K2FaceCert (fSp idx) (out.fArr.getD idx 0)) ∧
        (∀ idx < out.boArr.size, BndRatBoundSound (oSp idx) (oCM idx) (out.boArr.getD idx 0)) ∧
        (∀ idx < out.bcArr.size, (cSp idx).enforceLo = false ∧ 2 ≤ (cSp idx).cutMult ∧
          BndRatBoundSound (cSp idx) (cCM idx) (out.bcArr.getD idx 0)) := by
    intro xs
    induction xs with
    | nil =>
      intro acc fSp0 oSp0 oCM0 cSp0 cCM0 _ _ hF hBO hBC _
      exact ⟨by simp, by simp, by simp, le_rfl, fun _ _ => rfl, le_rfl, fun _ _ => rfl,
        le_rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ h => by simp at h, fSp0, oSp0, oCM0, cSp0, cCM0, hF, hBO, hBC⟩
    | cons optTc rest ih =>
      intro acc fSp0 oSp0 oCM0 cSp0 cCM0 hSz1 hSz2 hF hBO hBC hXs
      dsimp only [List.foldl_cons]
      have hRestXs : ∀ x ∈ rest, ∀ tc, x = some tc →
          Nonempty (D2CertifiedK2Oracle302 tc.d2Cert) ∧
          tc.d2Cert.faceBounds = tc.faceBounds ∧ tc.d2Cert.bndOrdBounds = tc.bndOrdBounds ∧
          tc.d2Cert.bndCutBounds = tc.bndCutBounds :=
        fun x hx => hXs x (List.mem_cons_of_mem optTc hx)
      cases optTc with
      | none =>
        set acc1 := stepFn acc none
        have hRec := ih acc1 fSp0 oSp0 oCM0 cSp0 cCM0
          (by simp [acc1, stepFn, hSz1]) (by simp [acc1, stepFn, hSz2]) hF hBO hBC hRestXs
        refine ⟨by rw [List.length_cons]; have := hRec.1; dsimp only [acc1, stepFn] at this ⊢; simp only [Array.size_push] at this; omega,
          by rw [List.length_cons]; have := hRec.2.1; dsimp only [acc1, stepFn] at this ⊢; simp only [Array.size_push] at this; omega,
          by rw [List.length_cons]; have := hRec.2.2.1; dsimp only [acc1, stepFn] at this ⊢; simp only [Array.size_push] at this; omega,
          hRec.2.2.2.1, hRec.2.2.2.2.1, hRec.2.2.2.2.2.1, hRec.2.2.2.2.2.2.1,
          hRec.2.2.2.2.2.2.2.1, hRec.2.2.2.2.2.2.2.2.1,
          fun i hi => by
            rw [hRec.2.2.2.2.2.2.2.2.2.1 i (by simp [acc1, stepFn]; omega)]
            exact array_getD_push_lt _ _ hi 0,
          fun i hi => by
            rw [hRec.2.2.2.2.2.2.2.2.2.2.1 i (by simp [acc1, stepFn]; omega)]
            exact array_getD_push_lt _ _ hi 0,
          fun i hi => by
            rw [hRec.2.2.2.2.2.2.2.2.2.2.2.1 i (by simp [acc1, stepFn]; omega)]
            exact array_getD_push_lt _ _ hi 0,
          fun k hk tc hget => ?_, hRec.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        cases k with
        | zero => simp [List.getD] at hget
        | succ k' =>
          have h1 := hRec.2.2.2.2.2.2.2.2.2.2.2.2.1 k' (by simp at hk; omega) tc (by simpa [List.getD] using hget)
          have hS1 : acc1.fOffs.size + k' = acc.fOffs.size + (k' + 1) := by simp [acc1, stepFn]; omega
          have hS2 : acc1.boOffs.size + k' = acc.boOffs.size + (k' + 1) := by simp [acc1, stepFn]; omega
          have hS3 : acc1.bcOffs.size + k' = acc.bcOffs.size + (k' + 1) := by simp [acc1, stepFn]; omega
          simpa only [hS1, hS2, hS3] using h1
      | some tc0 =>
        have hTc0 := hXs (some tc0) List.mem_cons_self tc0 rfl
        obtain ⟨O0⟩ := hTc0.1
        set acc1 := stepFn acc (some tc0)
        let fSp1 : Nat → FaceSpec := fun idx =>
          if idx < acc.fArr.size then fSp0 idx else O0.faceSpec (idx - acc.fArr.size)
        let oSp1 : Nat → BoundarySpec := fun idx =>
          if idx < acc.boArr.size then oSp0 idx else O0.bndOrdSpec (idx - acc.boArr.size)
        let oCM1 : Nat → Rat := fun idx =>
          if idx < acc.boArr.size then oCM0 idx else O0.bndOrdConstM (idx - acc.boArr.size)
        let cSp1 : Nat → BoundarySpec := fun idx =>
          if idx < acc.bcArr.size then cSp0 idx else O0.bndCutSpec (idx - acc.bcArr.size)
        let cCM1 : Nat → Rat := fun idx =>
          if idx < acc.bcArr.size then cCM0 idx else O0.bndCutConstM (idx - acc.bcArr.size)
        have hF1 : ∀ idx < acc1.fArr.size, K2FaceCert (fSp1 idx) (acc1.fArr.getD idx 0) := by
          intro idx hidx
          dsimp only [acc1, stepFn] at hidx ⊢
          by_cases hlt : idx < acc.fArr.size
          · rw [array_getD_append_left _ _ hlt]; simpa [fSp1, hlt] using hF idx hlt
          · have hsub : idx - acc.fArr.size < tc0.faceBounds.size := by rw [Array.size_append] at hidx; omega
            have heq : idx = acc.fArr.size + (idx - acc.fArr.size) := by omega
            have hget : (acc.fArr ++ tc0.faceBounds).getD idx 0 = tc0.faceBounds.getD (idx - acc.fArr.size) 0 := by
              conv_lhs => rw [heq]
              exact array_getD_append_right acc.fArr tc0.faceBounds hsub 0
            rw [hget]; simp only [fSp1, hlt, ↓reduceIte]
            have hc := O0.faceCert (idx - acc.fArr.size) (by rw [hTc0.2.1]; exact hsub)
            rwa [hTc0.2.1] at hc
        have hBO1 : ∀ idx < acc1.boArr.size, BndRatBoundSound (oSp1 idx) (oCM1 idx) (acc1.boArr.getD idx 0) := by
          intro idx hidx
          dsimp only [acc1, stepFn] at hidx ⊢
          by_cases hlt : idx < acc.boArr.size
          · rw [array_getD_append_left _ _ hlt]; simpa [oSp1, oCM1, hlt] using hBO idx hlt
          · have hsub : idx - acc.boArr.size < tc0.bndOrdBounds.size := by rw [Array.size_append] at hidx; omega
            have heq : idx = acc.boArr.size + (idx - acc.boArr.size) := by omega
            have hget : (acc.boArr ++ tc0.bndOrdBounds).getD idx 0 = tc0.bndOrdBounds.getD (idx - acc.boArr.size) 0 := by
              conv_lhs => rw [heq]
              exact array_getD_append_right acc.boArr tc0.bndOrdBounds hsub 0
            rw [hget]; simp only [oSp1, oCM1, hlt, ↓reduceIte]
            have hc := O0.bndOrdCert (idx - acc.boArr.size) (by rw [hTc0.2.2.1]; exact hsub)
            rwa [hTc0.2.2.1] at hc
        have hBC1 : ∀ idx < acc1.bcArr.size, (cSp1 idx).enforceLo = false ∧ 2 ≤ (cSp1 idx).cutMult ∧
            BndRatBoundSound (cSp1 idx) (cCM1 idx) (acc1.bcArr.getD idx 0) := by
          intro idx hidx
          dsimp only [acc1, stepFn] at hidx ⊢
          by_cases hlt : idx < acc.bcArr.size
          · rw [array_getD_append_left _ _ hlt]; simpa [cSp1, cCM1, hlt] using hBC idx hlt
          · have hsub : idx - acc.bcArr.size < tc0.bndCutBounds.size := by rw [Array.size_append] at hidx; omega
            have heq : idx = acc.bcArr.size + (idx - acc.bcArr.size) := by omega
            have hget : (acc.bcArr ++ tc0.bndCutBounds).getD idx 0 = tc0.bndCutBounds.getD (idx - acc.bcArr.size) 0 := by
              conv_lhs => rw [heq]
              exact array_getD_append_right acc.bcArr tc0.bndCutBounds hsub 0
            rw [hget]; simp only [cSp1, cCM1, hlt, ↓reduceIte]
            have hsub' : idx - acc.bcArr.size < tc0.d2Cert.bndCutBounds.size := by rw [hTc0.2.2.2]; exact hsub
            refine ⟨O0.bndCutEnf _ hsub', O0.bndCutCm _ hsub', ?_⟩
            have hc := O0.bndCutCert _ hsub'
            rwa [hTc0.2.2.2] at hc
        have hRec := ih acc1 fSp1 oSp1 oCM1 cSp1 cCM1
          (by simp [acc1, stepFn, hSz1]) (by simp [acc1, stepFn, hSz2]) hF1 hBO1 hBC1 hRestXs
        refine ⟨by rw [List.length_cons]; have := hRec.1; dsimp only [acc1, stepFn] at this ⊢; simp only [Array.size_push] at this; omega,
          by rw [List.length_cons]; have := hRec.2.1; dsimp only [acc1, stepFn] at this ⊢; simp only [Array.size_push] at this; omega,
          by rw [List.length_cons]; have := hRec.2.2.1; dsimp only [acc1, stepFn] at this ⊢; simp only [Array.size_push] at this; omega,
          le_trans (by simp [acc1, stepFn]) hRec.2.2.2.1,
          fun i hi => by
            rw [hRec.2.2.2.2.1 i (by simp [acc1, stepFn]; omega)]
            exact array_getD_append_left acc.fArr tc0.faceBounds hi 0,
          le_trans (by simp [acc1, stepFn]) hRec.2.2.2.2.2.1,
          fun i hi => by
            rw [hRec.2.2.2.2.2.2.1 i (by simp [acc1, stepFn]; omega)]
            exact array_getD_append_left acc.boArr tc0.bndOrdBounds hi 0,
          le_trans (by simp [acc1, stepFn]) hRec.2.2.2.2.2.2.2.1,
          fun i hi => by
            rw [hRec.2.2.2.2.2.2.2.2.1 i (by simp [acc1, stepFn]; omega)]
            exact array_getD_append_left acc.bcArr tc0.bndCutBounds hi 0,
          fun i hi => by
            rw [hRec.2.2.2.2.2.2.2.2.2.1 i (by simp [acc1, stepFn]; omega)]
            exact array_getD_push_lt _ _ hi 0,
          fun i hi => by
            rw [hRec.2.2.2.2.2.2.2.2.2.2.1 i (by simp [acc1, stepFn]; omega)]
            exact array_getD_push_lt _ _ hi 0,
          fun i hi => by
            rw [hRec.2.2.2.2.2.2.2.2.2.2.2.1 i (by simp [acc1, stepFn]; omega)]
            exact array_getD_push_lt _ _ hi 0,
          fun k hk tc hget => ?_, hRec.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        cases k with
        | zero =>
          simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, Option.some.injEq] at hget
          subst hget
          have hfO : (rest.foldl stepFn acc1).fOffs.getD (acc.fOffs.size + 0) 0 = acc.fArr.size := by
            rw [Nat.add_zero, hRec.2.2.2.2.2.2.2.2.2.1 acc.fOffs.size (by simp [acc1, stepFn])]
            exact array_getD_push_eq acc.fOffs acc.fArr.size 0
          have hboO : (rest.foldl stepFn acc1).boOffs.getD (acc.boOffs.size + 0) 0 = acc.boArr.size := by
            rw [Nat.add_zero, hRec.2.2.2.2.2.2.2.2.2.2.1 acc.boOffs.size (by simp [acc1, stepFn])]
            exact array_getD_push_eq acc.boOffs acc.boArr.size 0
          have hbcO : (rest.foldl stepFn acc1).bcOffs.getD (acc.bcOffs.size + 0) 0 = acc.bcArr.size := by
            rw [Nat.add_zero, hRec.2.2.2.2.2.2.2.2.2.2.2.1 acc.bcOffs.size (by simp [acc1, stepFn])]
            exact array_getD_push_eq acc.bcOffs acc.bcArr.size 0
          rw [hfO, hboO, hbcO]
          refine ⟨le_trans (by simp [acc1, stepFn]) hRec.2.2.2.1,
            fun i hi => by
              rw [hRec.2.2.2.2.1 (acc.fArr.size + i) (by simp [acc1, stepFn]; omega)]
              exact array_getD_append_right acc.fArr tc0.faceBounds hi 0,
            le_trans (by simp [acc1, stepFn]) hRec.2.2.2.2.2.1,
            fun i hi => by
              rw [hRec.2.2.2.2.2.2.1 (acc.boArr.size + i) (by simp [acc1, stepFn]; omega)]
              exact array_getD_append_right acc.boArr tc0.bndOrdBounds hi 0,
            le_trans (by simp [acc1, stepFn]) hRec.2.2.2.2.2.2.2.1,
            fun i hi => by
              rw [hRec.2.2.2.2.2.2.2.2.1 (acc.bcArr.size + i) (by simp [acc1, stepFn]; omega)]
              exact array_getD_append_right acc.bcArr tc0.bndCutBounds hi 0⟩
        | succ k' =>
          have h1 := hRec.2.2.2.2.2.2.2.2.2.2.2.2.1 k' (by simp at hk; omega) tc (by simpa [List.getD] using hget)
          have hS1 : acc1.fOffs.size + k' = acc.fOffs.size + (k' + 1) := by simp [acc1, stepFn]; omega
          have hS2 : acc1.boOffs.size + k' = acc.boOffs.size + (k' + 1) := by simp [acc1, stepFn]; omega
          have hS3 : acc1.bcOffs.size + k' = acc.bcOffs.size + (k' + 1) := by simp [acc1, stepFn]; omega
          simpa only [hS1, hS2, hS3] using h1
  have hRes := hFold tidArr.toList ⟨#[], #[], #[], #[], #[], #[]⟩
    (fun _ => defaultFaceSpec) (fun _ => defaultBoundarySpec) (fun _ => mkRat 0 1)
    (fun _ => defaultBoundarySpec) (fun _ => mkRat 0 1)
    rfl rfl (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun optTc hmem tc heq => by
      obtain ⟨tid, htid, hget⟩ := Array.mem_toList_iff.mp hmem |> fun h =>
        (Array.mem_iff_getElem.mp h)
      have hgetD : tidArr.getD tid none = some tc := by
        rw [array_getD_eq_getElem _ htid, hget, heq]
      exact hOr tid htid tc hgetD)
  unfold concatTidBounds302
  rw [Array.foldl_toList] at hRes
  refine ⟨by simpa using hRes.1, by simpa using hRes.2.1, by simpa using hRes.2.2.1,
    fun tid htid tc hget => ?_, hRes.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hgetL : tidArr.toList.getD tid none = some tc := by
    rw [List.getD_eq_getElem _ _ (by simpa using htid)]
    simpa [array_getD_eq_getElem _ htid] using hget
  simpa using hRes.2.2.2.2.2.2.2.2.2.2.2.2.1 tid (by simpa using htid) tc hgetL

/-- Verified unified `D2BundleCert` materialized from a passing `checkK302FullWithMemo` run,
bundling `checkD2Bundle = true`, complement coverage, certified online-K2 oracle, and exact
per-bucket automaton correspondence. -/
structure K302VerifiedBundle (cert : K302FullCert) where
  enumBkts : Array D2Bucket
  enum_eq : enumerateD2Buckets cert.aPairs cert.hd.nTarget cert.hd.B
    cert.hd.gmc cert.hd.gmt cert.hd.gmm cert.hd.ac4 cert.hd.ac6 cert.hd.e1f cert.hd.zm =
    some enumBkts
  unifiedCert : D2BundleCert
  header_nTarget : unifiedCert.nTarget = cert.hd.nTarget
  header_B : unifiedCert.B = cert.hd.B
  header_K : unifiedCert.K = cert.hd.K
  header_den : unifiedCert.den = cert.hd.den
  header_gmc : unifiedCert.gMaxCore = cert.hd.gmc
  header_gmt : unifiedCert.gMaxTip = cert.hd.gmt
  header_gmm : unifiedCert.gMinMax = cert.hd.gmm
  header_ac4 : unifiedCert.allowC4 = cert.hd.ac4
  header_ac6 : unifiedCert.allowC6 = cert.hd.ac6
  header_e1 : unifiedCert.e1Flag = (cert.hd.e1f != 0)
  header_e1_le : cert.hd.e1f ≤ 1
  header_zm : cert.hd.zm = 1
  check_bundle : DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.checkD2Bundle unifiedCert = true
  family_complement : checkD2FamilyComplement enumBkts.toList [unifiedCert] cert.exclBkts = true
  bucket_complement : cert.exclBkts = [] → checkD2BucketComplement enumBkts.toList unifiedCert = true
  oracle : D2CertifiedK2Oracle302 unifiedCert
  gamMeta : Array GamMeta302
  bktGams : Array (List Nat)
  builtAll : Array D2BuiltBkt
  stFin : D2BuilderState
  maps : RoleIdxMaps302
  tidArr : Array (Option TidChecked302)
  fOffs : Array Nat
  boOffs : Array Nat
  bcOffs : Array Nat
  stFin_wf : D2BuilderStateWF stFin
  builtAll_size : builtAll.size = cert.activeBkts.size
  bucketDPs_size : unifiedCert.bucketDPs.size = cert.activeBkts.size
  bucketDPs_bucket : ∀ bi < cert.activeBkts.size,
    (unifiedCert.bucketDPs.getD bi defaultBucketDP).bucket = cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩
  bucket_spec : ∀ bi < cert.activeBkts.size,
    let bb := builtAll.getD bi default
    let tid := cert.bktTid.getD bi 0
    bb.bi = bi ∧
    bb.bkt = cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩ ∧
    BuiltBktWF cert.hd.ac4 cert.hd.ac6 stFin bb ∧
    (∃ stPre, D2BuilderStateWF stPre ∧
      stPre.forbidC200 = cert.hd.fc200 ∧
      stPre.hasH3 = decide (3 ≤ cert.hd.gmm) ∧
      stPre.e1Flag = (cert.hd.e1f != 0) ∧
      stPre.xySplitReq = hasXySplit cert.hd.flags ∧
      D2BuilderStateExt stPre stFin ∧
      (buildOneBucket302 stPre cert gamMeta (bktGams.getD bi []) bi
        (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩)).1 = bb) ∧
    (bb.joins.isEmpty = false →
      ∃ tc, tidArr.getD tid none = some tc ∧
        let mFrac : Rat := mkRat (cert.hd.uDen - cert.hd.uNum) cert.hd.uNum.toNat
        unifiedCert.bucketDPs.getD bi defaultBucketDP =
          shiftBucketDP (fOffs.getD tid 0) (boOffs.getD tid 0) (bcOffs.getD tid 0)
            (mkCheckedBucketDP302 maps tc.rtb gamMeta bktGams cert.hd.den.toNat (mFrac * mFrac)
              tc.fRemap tc.bOrdRemap tc.bCutRemap bb))

/-- **Master Soundness Theorem of `checkK302FullWithMemo`**:
whenever the online-K2 `k302` verifier succeeds over a sound `OnlineK2Oracle`, there
exists a single unified `K302VerifiedBundle cert` satisfying `TwoDeepSectorDP.checkD2Bundle = true`,
exact bucket-complement coverage, certified online-K2 oracle `D2CertifiedK2Oracle302`, and
exact per-bucket online automaton correspondence. -/
theorem checkK302FullWithMemo_sound {oracle : OnlineK2Oracle} {data : Array Int}
    {memo0 memoFin : K2Memo302} {tolOrd tolCut : Int} {nEnum nAct nEq8 nGam nT : Nat}
    (hMemo0 : K2Memo302Sound 218039432 1000000000 memo0)
    (hRun : checkK302FullWithMemo oracle data memo0 tolOrd tolCut =
      some (nEnum, nAct, nEq8, nGam, nT, memoFin)) :
    ∃ cert : K302FullCert,
      decodeK302FullCert data = some cert ∧
      K2Memo302Sound 218039432 1000000000 memoFin ∧
      Nonempty (K302VerifiedBundle cert) := by
  unfold checkK302FullWithMemo at hRun
  cases hDec : decodeK302FullCert data with
  | none => rw [hDec] at hRun; cases hRun
  | some cert =>
    simp only [hDec, bind, Option.bind] at hRun
    -- Peel all header guards cleanly
    cases hg1 : (cert.hd.tag != 302 || cert.hd.d != 2 ||
        cert.hd.B + cert.hd.K + cert.hd.d != cert.hd.nTarget || cert.hd.zm != 1) with
    | true => rw [hg1] at hRun; simp at hRun
    | false =>
      rw [hg1] at hRun; simp only [Bool.false_eq_true, ↓reduceIte] at hRun
      cases hg2 : (cert.hd.uNum != 218039432 || cert.hd.uDen != 1000000000 ||
          cert.hd.den ≤ 0 || cert.hd.eqDen ≤ 0) with
      | true => rw [hg2] at hRun; simp at hRun
      | false =>
        rw [hg2] at hRun; simp only [Bool.false_eq_true, ↓reduceIte] at hRun
        cases hg3 : (cert.hd.gmc == 0 || cert.hd.gmc > 4 || cert.hd.gmt == 0 || cert.hd.gmt > 4) with
        | true => rw [hg3] at hRun; simp at hRun
        | false =>
          rw [hg3] at hRun; simp only [Bool.false_eq_true, ↓reduceIte] at hRun
          cases hg4 : (cert.hd.gmm != 0 && cert.hd.gmm != 3) with
          | true => rw [hg4] at hRun; simp at hRun
          | false =>
            rw [hg4] at hRun; simp only [Bool.false_eq_true, ↓reduceIte] at hRun
            cases hg5 : (!validD2Flags cert.hd.flags) with
            | true => rw [hg5] at hRun; simp at hRun
            | false =>
              rw [hg5] at hRun; simp only [Bool.false_eq_true, ↓reduceIte] at hRun
              cases hg6 : (cert.hd.fc200 && (cert.hd.e1f != 0 ||
                  !((!cert.hd.ac4 && !cert.hd.ac6) ||
                    (2 * cert.hd.K ≤ cert.hd.B + 2 && cert.hd.gmc ≤ 2 && cert.hd.gmt ≤ 2)))) with
              | true => rw [hg6] at hRun; simp at hRun
              | false =>
                rw [hg6] at hRun; simp only [Bool.false_eq_true, ↓reduceIte] at hRun
                cases hg7 : (cert.bktTid.size != cert.activeBkts.size ||
                    cert.tEnts.isEmpty || cert.mothers.isEmpty) with
                | true => rw [hg7] at hRun; simp at hRun
                | false =>
                  rw [hg7] at hRun; simp only [Bool.false_eq_true, ↓reduceIte] at hRun
                  cases hEnumArr : enumerateD2BucketsArr cert.aPairs cert.hd.nTarget cert.hd.B
                      cert.hd.gmc cert.hd.gmt cert.hd.gmm cert.hd.ac4 cert.hd.ac6 cert.hd.e1f cert.hd.zm with
                  | none => rw [hEnumArr] at hRun; cases hRun
                  | some enumB =>
                    rw [hEnumArr] at hRun; dsimp only at hRun
                    cases hgUniq : (!allUniqueBuckets cert.activeBkts.toList || !allUniqueBuckets cert.exclBkts) with
                    | true => rw [hgUniq] at hRun; simp at hRun
                    | false =>
                      rw [hgUniq] at hRun; simp only [Bool.false_eq_true, ↓reduceIte] at hRun
                      cases hgLen : (cert.activeBkts.toList.length + cert.exclBkts.length != enumB.size) with
                      | true => rw [hgLen] at hRun; simp at hRun
                      | false =>
                        rw [hgLen] at hRun; simp only [Bool.false_eq_true, ↓reduceIte] at hRun
                        set actSet := cert.activeBkts.foldl (fun m b => m.insert (bucketKey302 b) ())
                          (K2Map.empty (max 64 (cert.activeBkts.size * 2)))
                        set excSet := cert.exclBkts.foldl (fun m b => m.insert (bucketKey302 b) ())
                          (K2Map.empty (max 64 (cert.exclBkts.length * 2)))
                        cases hgBij : (!allArray enumB (fun b =>
                            (actSet.find? (bucketKey302 b)).isSome != (excSet.find? (bucketKey302 b)).isSome)) with
                        | true => rw [hgBij] at hRun; simp at hRun
                        | false =>
                          rw [hgBij] at hRun; simp only [Bool.false_eq_true, ↓reduceIte] at hRun
                          cases hgEq8 : (!allArray cert.eq8Rows (checkD2Eq8Row (cert.hd.B - cert.hd.e1f) cert.hd.eqDen)) with
                          | true => rw [hgEq8] at hRun; simp at hRun
                          | false =>
                            rw [hgEq8] at hRun; simp only [Bool.false_eq_true, ↓reduceIte] at hRun
                            cases hgGam : (!allArray cert.gamEntries (checkD2GamEntryArr cert.activeBkts cert.eq8Rows)) with
                            | true => rw [hgGam] at hRun; simp at hRun
                            | false =>
                              rw [hgGam] at hRun; simp only [Bool.false_eq_true, ↓reduceIte] at hRun
                              cases hgBTid : (!allArray cert.bktTid (fun tid => tid < cert.tEnts.size)) with
                              | true => rw [hgBTid] at hRun; simp at hRun
                              | false =>
                                rw [hgBTid] at hRun; simp only [Bool.false_eq_true, ↓reduceIte] at hRun
                                cases hgTE : (!allArray cert.tEnts (fun te => te.mid < cert.mothers.size)) with
                                | true => rw [hgTE] at hRun; simp at hRun
                                | false =>
                                  rw [hgTE] at hRun; simp only [Bool.false_eq_true, ↓reduceIte] at hRun
                                  cases hGM : buildGamMetaLoop302 cert 0
                                      (Array.emptyWithCapacity cert.gamEntries.size)
                                      (Array.replicate cert.activeBkts.size []) with
                                  | none => rw [hGM] at hRun; cases hRun
                                  | some prGM =>
                                    rcases prGM with ⟨gamMeta, bktGams⟩
                                    rw [hGM] at hRun; dsimp only at hRun
                                    set mFrac : Rat := mkRat (cert.hd.uDen - cert.hd.uNum) cert.hd.uNum.toNat
                                    set initSt : D2BuilderState := {
                                      ieMap := K2Map.empty 512, ieList := #[]
                                      fMap := K2Map.empty 4096, fList := #[]
                                      bMap := K2Map.empty 2048, bList := #[]
                                      secTag := hasSecTag cert.hd.flags, xySplitReq := hasXySplit cert.hd.flags
                                      tieC6Ie := hasTieC6Ie cert.hd.flags, keepO3Gb := hasKeepO3Gb cert.hd.flags
                                      hasH3 := 3 ≤ cert.hd.gmm, e1Flag := cert.hd.e1f != 0,
                                      forbidC200 := cert.hd.fc200, mFrac }
                                    cases hAllB : buildAllBucketsByBi302 cert gamMeta bktGams 0
                                        (Array.emptyWithCapacity cert.activeBkts.size) initSt
                                        (Array.replicate cert.tEnts.size []) with
                                    | none => rw [hAllB] at hRun; cases hRun
                                    | some prAB =>
                                      rcases prAB with ⟨builtAll, stFin, bktRangeByTidRev⟩
                                      rw [hAllB] at hRun; dsimp only at hRun
                                      set bktRangeByTid := bktRangeByTidRev.map List.reverse
                                      cases hMaps : buildRoleIdxMaps302 cert builtAll stFin with
                                      | none => rw [hMaps] at hRun; cases hRun
                                      | some maps =>
                                        rw [hMaps] at hRun; dsimp only at hRun
                                        cases hLoop : checkK302TidLoop oracle cert builtAll stFin maps
                                            gamMeta bktGams bktRangeByTid mFrac tolOrd tolCut 0
                                            (Array.emptyWithCapacity cert.tEnts.size) memo0 with
                                        | none => rw [hLoop] at hRun; cases hRun
                                        | some prL =>
                                          rcases prL with ⟨tidArr, mFin⟩
                                          rw [hLoop] at hRun
                                          simp only [Option.some.injEq, Prod.mk.injEq] at hRun
                                          rcases hRun with ⟨_, _, _, _, _, rfl⟩
                                          -- Extract header arithmetic facts
                                          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq,
                                            decide_eq_false_iff_not, Bool.not_eq_false',
                                            not_le] at hg1 hg2 hg5 hg7 hgBij hgEq8 hgGam hgBTid hgTE
                                          have hd2 : cert.hd.d = 2 := hg1.1.1.2
                                          have hSumN : cert.hd.B + cert.hd.K + 2 = cert.hd.nTarget := by
                                            rw [← hd2]; exact hg1.1.2
                                          have hZm : cert.hd.zm = 1 := hg1.2
                                          have hUNum : cert.hd.uNum = 218039432 := hg2.1.1.1
                                          have hUDen : cert.hd.uDen = 1000000000 := hg2.1.1.2
                                          have hDenPos : 0 < cert.hd.den := hg2.1.2
                                          have hEqDenPos : 0 < cert.hd.eqDen := hg2.2
                                          have hFlagsOk : validD2Flags cert.hd.flags = true := hg5
                                          have hBTidSz : cert.bktTid.size = cert.activeBkts.size := hg7.1.1
                                          have hMothersPos : 0 < cert.mothers.size := by
                                            have hne := hg7.2
                                            cases hsz : cert.mothers.size with
                                            | zero => simp [Array.isEmpty, hsz] at hne
                                            | succ k => omega
                                          have hEnum : enumerateD2Buckets cert.aPairs cert.hd.nTarget cert.hd.B
                                              cert.hd.gmc cert.hd.gmt cert.hd.gmm cert.hd.ac4 cert.hd.ac6
                                              cert.hd.e1f cert.hd.zm = some enumB := by
                                            rw [← enumerateD2BucketsArr_eq]; exact hEnumArr
                                          have hE1Le : cert.hd.e1f ≤ 1 := by
                                            unfold enumerateD2Buckets at hEnum
                                            by_contra hgt
                                            have h1 : (cert.hd.zm != 1 || cert.hd.e1f > 1 ||
                                                cert.hd.B < cert.hd.e1f || cert.hd.nTarget < cert.hd.B + 2) = true := by
                                              simp [show cert.hd.e1f > 1 by omega]
                                            rw [h1] at hEnum; simp at hEnum
                                          have hB0Eq : cert.hd.B - (if (cert.hd.e1f != 0) then 1 else 0) =
                                              cert.hd.B - cert.hd.e1f := by
                                            cases h0 : cert.hd.e1f with
                                            | zero => simp
                                            | succ k =>
                                              have hk0 : k = 0 := by omega
                                              subst hk0; simp
                                          -- Build-all-buckets & tid-loop specs
                                          have hInitWF : D2BuilderStateWF initSt :=
                                            ⟨k2Map_empty_fullWF 512,
                                             (fun _ _ h => by rw [k2Map_empty_find?] at h; cases h),
                                             k2Map_empty_fullWF 4096,
                                             (fun _ _ h => by rw [k2Map_empty_find?] at h; cases h),
                                             k2Map_empty_fullWF 2048,
                                             (fun _ _ h => by rw [k2Map_empty_find?] at h; cases h)⟩
                                          have hBTidLt : ∀ i < cert.bktTid.size, cert.bktTid.getD i 0 < cert.tEnts.size := by
                                            intro i hi
                                            have ha := (allArray_iff cert.bktTid (fun tid => tid < cert.tEnts.size)).mp hgBTid i hi
                                            simpa [array_getD_eq_getElem _ hi] using ha
                                          have hAB := buildAllBucketsByBi302_spec hInitWF hBTidSz hBTidLt hAllB
                                          have hMemo0' : K2Memo302Sound cert.hd.uNum cert.hd.uDen memo0 := by
                                            rw [hUNum, hUDen]; exact hMemo0
                                          have hTL := checkK302TidLoop_spec hUNum hUDen hMemo0' hLoop
                                          have hMemoFin : K2Memo302Sound 218039432 1000000000 mFin := by
                                            rw [← hUNum, ← hUDen]; exact hTL.1
                                          -- Concatenate per-tid bounds & build unified oracle
                                          have hConcat := concatTidBounds302_spec tidArr (fun tid htid tc hget => by
                                            have htidLt : tid < cert.tEnts.size := by rw [← hTL.2.1]; exact htid
                                            have hsp := hTL.2.2.1 tid htidLt tc hget
                                            exact ⟨hsp.oracle, hsp.d2Cert_fb, hsp.d2Cert_bo, hsp.d2Cert_bc⟩)
                                          set u := concatTidBounds302 tidArr
                                          obtain ⟨_, _, _, hSlice, fSp, oSp, oCM, cSp, cCM, hFC, hOC, hCC⟩ := hConcat
                                          -- Build unified `bucketDPs`
                                          let mkOneDP (bi : Nat) : D2BucketDP :=
                                            let bb := builtAll.getD bi default
                                            let tid := cert.bktTid.getD bi 0
                                            if bb.joins.isEmpty then mkDeadBucketDP bb.bkt bb.eTot bb.portGe3
                                            else match tidArr.getD tid none with
                                              | none => mkDeadBucketDP bb.bkt bb.eTot bb.portGe3
                                              | some tc =>
                                                shiftBucketDP (u.fOffs.getD tid 0) (u.boOffs.getD tid 0)
                                                  (u.bcOffs.getD tid 0)
                                                  (mkCheckedBucketDP302 maps tc.rtb gamMeta bktGams
                                                    cert.hd.den.toNat (mFrac * mFrac)
                                                    tc.fRemap tc.bOrdRemap tc.bCutRemap bb)
                                          let allBucketDPs : Array D2BucketDP :=
                                            (List.range cert.activeBkts.size).toArray.map mkOneDP
                                          let unifiedCert : D2BundleCert := {
                                            nTarget := cert.hd.nTarget, B := cert.hd.B, K := cert.hd.K
                                            den := cert.hd.den, eqDen := cert.hd.eqDen
                                            gMaxCore := cert.hd.gmc, gMaxTip := cert.hd.gmt, gMinMax := cert.hd.gmm
                                            allowC4 := cert.hd.ac4, allowC6 := cert.hd.ac6
                                            e1Flag := cert.hd.e1f != 0, flags := cert.hd.flags
                                            exclBkts := cert.exclBkts, eq8Rows := cert.eq8Rows
                                            gamEntries := cert.gamEntries
                                            motherTables := cert.mothers.map (·.p)
                                            tableEntries := #[⟨0, []⟩]
                                            faceBounds := u.fArr, bndOrdBounds := u.boArr, bndCutBounds := u.bcArr
                                            bucketDPs := allBucketDPs }
                                          have hDPSize : allBucketDPs.size = cert.activeBkts.size := by
                                            simp [allBucketDPs]
                                          have hDPGet : ∀ bi < cert.activeBkts.size,
                                              allBucketDPs.getD bi defaultBucketDP = mkOneDP bi := by
                                            intro bi hbi
                                            have hbi' : bi < allBucketDPs.size := by rw [hDPSize]; exact hbi
                                            rw [array_getD_eq_getElem _ hbi']
                                            simp [allBucketDPs]
                                          have hDPBkt : ∀ bi < cert.activeBkts.size,
                                              (allBucketDPs.getD bi defaultBucketDP).bucket =
                                                cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩ := by
                                            intro bi hbi
                                            rw [hDPGet bi hbi]
                                            have hbEq := (hAB.2.2.2.2.1 bi hbi).2.1
                                            rw [array_getD_eq_getElem cert.activeBkts hbi] at hbEq ⊢
                                            dsimp only [mkOneDP]
                                            split_ifs with hemp
                                            · exact hbEq
                                            · cases tidArr.getD (cert.bktTid.getD bi 0) none <;>
                                                exact hbEq
                                          have hMapAct : allBucketDPs.map (fun b => b.bucket) = cert.activeBkts := by
                                            apply Array.ext (by simp [hDPSize])
                                            intro bi h1 h2
                                            have hbi : bi < cert.activeBkts.size := h2
                                            have h := hDPBkt bi hbi
                                            rw [array_getD_eq_getElem _ (by rw [hDPSize]; exact hbi),
                                                array_getD_eq_getElem _ hbi] at h
                                            simpa using h
                                          have hTidNonEmpty : ∀ bi < cert.activeBkts.size,
                                              let tid := cert.bktTid.getD bi 0
                                              tid < cert.tEnts.size ∧
                                              bi ∈ bktRangeByTid.getD tid [] ∧
                                              (bktRangeByTid.getD tid []).isEmpty = false := by
                                            intro bi hbi
                                            set tid := cert.bktTid.getD bi 0
                                            have htidLt : tid < cert.tEnts.size := hBTidLt bi (by omega)
                                            have hmemRev : bi ∈ bktRangeByTidRev.getD tid [] := (hAB.2.2.2.2.1 bi hbi).2.2.2.1
                                            have hmem : bi ∈ bktRangeByTid.getD tid [] := by
                                              have hsz : tid < bktRangeByTidRev.size := by rw [hAB.2.1]; exact htidLt
                                              have hsz2 : tid < bktRangeByTid.size := by simp [bktRangeByTid, hsz]
                                              rw [array_getD_eq_getElem _ hsz2]
                                              simp only [bktRangeByTid, Array.getElem_map, List.mem_reverse]
                                              rwa [array_getD_eq_getElem _ hsz] at hmemRev
                                            refine ⟨htidLt, hmem, ?_⟩
                                            cases heq : bktRangeByTid.getD tid [] with
                                            | nil => rw [heq] at hmem; cases hmem
                                            | cons _ _ => rfl
                                          have hAllDPCheck : allArray allBucketDPs (checkD2BucketDP unifiedCert) = true := by
                                            rw [allArray_iff]
                                            intro bi hbi
                                            have hbiA : bi < cert.activeBkts.size := by rw [← hDPSize]; exact hbi
                                            rw [← array_getD_eq_getElem _ hbi (d := defaultBucketDP), hDPGet bi hbiA]
                                            dsimp only [mkOneDP]
                                            set bb := builtAll.getD bi default
                                            set tid := cert.bktTid.getD bi 0
                                            cases hemp : bb.joins.isEmpty with
                                            | true =>
                                              simp only [↓reduceIte]
                                              exact checkD2BucketDP_mkDeadBucketDP unifiedCert (by simp [unifiedCert]) bb.bkt bb.eTot bb.portGe3
                                            | false =>
                                              simp only [Bool.false_eq_true, ↓reduceIte]
                                              have ⟨htidLt, hbiMem, hne⟩ := hTidNonEmpty bi hbiA
                                              obtain ⟨tc, htcEq, htcSpec⟩ := hTL.2.2.2 tid htidLt hne
                                              rw [htcEq]
                                              have hSl := hSlice tid (by rw [hTL.2.1]; exact htidLt) tc htcEq
                                              have hChkSmall := htcSpec.bkt_checked bi hbiMem hemp
                                              exact checkD2BucketDP_shift
                                                htcSpec.d2Cert_den.symm htcSpec.d2Cert_gmm.symm
                                                htcSpec.d2Cert_ac4.symm htcSpec.d2Cert_ac6.symm
                                                htcSpec.d2Cert_e1.symm
                                                (by simp [unifiedCert, mkCheckedBucketDP302])
                                                (by rw [htcSpec.d2Cert_fb]; exact hSl.1)
                                                (by rw [htcSpec.d2Cert_fb]; exact hSl.2.1)
                                                (by rw [htcSpec.d2Cert_bo]; exact hSl.2.2.1)
                                                (by rw [htcSpec.d2Cert_bo]; exact hSl.2.2.2.1)
                                                (by rw [htcSpec.d2Cert_bc]; exact hSl.2.2.2.2.1)
                                                (by rw [htcSpec.d2Cert_bc]; exact hSl.2.2.2.2.2)
                                                hChkSmall
                                          have hCheckBundle : DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.checkD2Bundle unifiedCert = true := by
                                            rw [← checkD2BundleArr_eq]
                                            unfold checkD2BundleArr
                                            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                                            refine ⟨⟨⟨⟨hDenPos, hEqDenPos⟩, hSumN⟩, hFlagsOk⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
                                            · dsimp only [unifiedCert]; rw [hB0Eq]; exact hgEq8
                                            · dsimp only [unifiedCert]; rw [hMapAct]; exact hgGam
                                            · rw [allArray_iff]; intro i hi
                                              have hi0 : i = 0 := by simp [unifiedCert] at hi; omega
                                              subst hi0
                                              have hNe : cert.mothers ≠ #[] := fun h => by
                                                rw [h] at hMothersPos; simp at hMothersPos
                                              simp [unifiedCert, materializeD2Table, hMothersPos,
                                                applySparseDelta, DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.applySparseDeltaAux, hNe]
                                            · have hEqArr : checkD2BucketDPArr unifiedCert = checkD2BucketDP unifiedCert :=
                                                funext (checkD2BucketDPArr_eq unifiedCert)
                                              dsimp only [unifiedCert]; rw [hEqArr]; exact hAllDPCheck
                                          -- Complement coverage from `actSet` / `excSet`
                                          have hActSet : K2MapFullWF actSet ∧
                                              ∀ b, actSet.find? (bucketKey302 b) = some () → b ∈ cert.activeBkts.toList := by
                                            have h := k2Map_foldl_bucketKey_sound cert.activeBkts.toList
                                              (K2Map.empty (max 64 (cert.activeBkts.size * 2)))
                                              (k2Map_empty_fullWF _)
                                              (fun b hb => by rw [k2Map_empty_find?] at hb; cases hb)
                                            simpa [actSet, Array.foldl_toList] using h
                                          have hExcSet : K2MapFullWF excSet ∧
                                              ∀ b, excSet.find? (bucketKey302 b) = some () → b ∈ cert.exclBkts :=
                                            k2Map_foldl_bucketKey_sound cert.exclBkts
                                              (K2Map.empty (max 64 (cert.exclBkts.length * 2)))
                                              (k2Map_empty_fullWF _)
                                              (fun b hb => by rw [k2Map_empty_find?] at hb; cases hb)
                                          have hCovDisj : ∀ b ∈ enumB.toList,
                                              b ∈ cert.activeBkts.toList ∨ b ∈ cert.exclBkts := by
                                            intro b hb
                                            have h1 : (enumB.toList.all fun b =>
                                                (actSet.find? (bucketKey302 b)).isSome !=
                                                  (excSet.find? (bucketKey302 b)).isSome) = true := by
                                              rw [← allArray_eq_toList_all]; exact hgBij
                                            have h2 := List.all_eq_true.mp h1 b hb
                                            cases ha : actSet.find? (bucketKey302 b) with
                                            | some u =>
                                              cases u; exact Or.inl (hActSet.2 b ha)
                                            | none =>
                                              cases he : excSet.find? (bucketKey302 b) with
                                              | some u => cases u; exact Or.inr (hExcSet.2 b he)
                                              | none => rw [ha, he] at h2; simp at h2
                                          have hFamCov : checkD2FamilyComplement enumB.toList [unifiedCert] cert.exclBkts = true := by
                                            unfold checkD2FamilyComplement
                                            rw [List.all_eq_true]
                                            intro b hb
                                            simp only [Bool.or_eq_true, List.any_cons, List.any_nil, Bool.or_false,
                                              List.contains_eq_mem, decide_eq_true_eq]
                                            rcases hCovDisj b hb with hA | hE
                                            · left
                                              have hMapList : (unifiedCert.bucketDPs.toList.map fun x => x.bucket) =
                                                  cert.activeBkts.toList := by
                                                rw [← Array.toList_map]; exact congrArg Array.toList hMapAct
                                              rwa [hMapList]
                                            · exact Or.inr hE
                                          have hBktCov : cert.exclBkts = [] →
                                              checkD2BucketComplement enumB.toList unifiedCert = true := by
                                            intro hNil
                                            unfold checkD2BucketComplement
                                            rw [List.all_eq_true]
                                            intro b hb
                                            have h1 := List.all_eq_true.mp hFamCov b hb
                                            simp only [List.any_cons, List.any_nil, Bool.or_false,
                                              List.contains_eq_mem, hNil, List.not_mem_nil,
                                              decide_false, Bool.or_false] at h1
                                            simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq]
                                            exact Or.inl (of_decide_eq_true h1)
                                          have hOrUnified : D2CertifiedK2Oracle302 unifiedCert :=
                                            ⟨fSp, hFC, oSp, oCM, hOC, cSp, cCM,
                                             fun idx hlt => (hCC idx hlt).1,
                                             fun idx hlt => (hCC idx hlt).2.1,
                                             fun idx hlt => (hCC idx hlt).2.2⟩
                                          refine ⟨cert, rfl, hMemoFin, ⟨{
                                            enumBkts := enumB
                                            enum_eq := hEnum
                                            unifiedCert := unifiedCert
                                            header_nTarget := rfl, header_B := rfl, header_K := rfl
                                            header_den := rfl, header_gmc := rfl, header_gmt := rfl
                                            header_gmm := rfl, header_ac4 := rfl, header_ac6 := rfl
                                            header_e1 := rfl, header_e1_le := hE1Le, header_zm := hZm
                                            check_bundle := hCheckBundle
                                            family_complement := hFamCov
                                            bucket_complement := hBktCov
                                            oracle := hOrUnified
                                            gamMeta := gamMeta, bktGams := bktGams
                                            builtAll := builtAll, stFin := stFin
                                            maps := maps, tidArr := tidArr
                                            fOffs := u.fOffs, boOffs := u.boOffs, bcOffs := u.bcOffs
                                            stFin_wf := hAB.2.2.1
                                            builtAll_size := hAB.1
                                            bucketDPs_size := hDPSize
                                            bucketDPs_bucket := hDPBkt
                                            bucket_spec := fun bi hbi => by
                                              have hSpec := hAB.2.2.2.2.1 bi hbi
                                              obtain ⟨stPre, hPW, hPE1, hPE2, hPB⟩ := hSpec.2.2.2.2
                                              refine ⟨hSpec.1, hSpec.2.1, hSpec.2.2.1,
                                                ⟨stPre, hPW, hPE1.forbidC200_eq, hPE1.hasH3_eq,
                                                 hPE1.e1Flag_eq, hPE1.xySplitReq_eq, hPE2, hPB⟩,
                                                fun hne => ?_⟩
                                              have ⟨htidLt, _, hneT⟩ := hTidNonEmpty bi hbi
                                              obtain ⟨tc, htcEq, _⟩ := hTL.2.2.2 _ htidLt hneT
                                              refine ⟨tc, htcEq, ?_⟩
                                              rw [hDPGet bi hbi]
                                              dsimp only [mkOneDP]
                                              rw [hne, htcEq]
                                              simp only [Bool.false_eq_true, ↓reduceIte]
                                              rfl
                                          }⟩⟩

/-- **`CompactStream.Payload`-Parameterized Soundness Theorem of `checkK302OnlineFromPayload`**:
whenever `checkK302OnlineFromPayload oracle payload = true`, `payload` decodes to a
`cert: K302FullCert` backed by a materialized `K302VerifiedBundle cert` satisfying
`TwoDeepSectorDP.checkD2Bundle = true`, complement coverage, `D2CertifiedK2Oracle302`,
and exact online automaton completeness. -/
theorem checkK302OnlineFromPayload_sound {oracle : OnlineK2Oracle} {payload : Payload}
    (hRun : checkK302OnlineFromPayload oracle payload = true) :
    ∃ (data : Array Int) (cert : K302FullCert),
      payload.decode = some data ∧
      decodeK302FullCert data = some cert ∧
      Nonempty (K302VerifiedBundle cert) := by
  unfold checkK302OnlineFromPayload at hRun
  cases hDec : payload.decode with
  | none => rw [hDec] at hRun; cases hRun
  | some data =>
    simp only [hDec] at hRun
    unfold checkK302FullFromArray at hRun
    cases hFull : checkK302FullWithMemo oracle data (K2Memo302.empty 8192 4096) with
    | none => rw [hFull] at hRun; cases hRun
    | some res =>
      rcases res with ⟨nE, nA, n8, nG, nT, mF⟩
      obtain ⟨cert, hCert, _, hVB⟩ := checkK302FullWithMemo_sound
        (k2Memo302_empty_sound 218039432 1000000000 8192 4096) hFull
      exact ⟨data, cert, rfl, hCert, hVB⟩

end AutomatonCompleteness

/-! ## Section 5: Direct Wiring into `D2LayoutExtraction` & Exported Exclusion Theorems -/

/-- Cut-option selector for constructing `D2GeneratedTransitionsContain` from `k302`. -/
inductive D2CutChoice where
  | none : D2CutChoice
  | sec0 (idx ci : Nat) : D2CutChoice
  | sec1 (idx ci : Nat) : D2CutChoice
  | portX (ci : Nat) : D2CutChoice
  | portY (ci : Nat) : D2CutChoice
  deriving DecidableEq, Repr

theorem walk_map_src_dst {α β : Type _} (f : α → β)
    (srcA : α → Nat) (dstA : α → Nat) (srcB : β → Nat) (dstB : β → Nat)
    (hSrc : ∀ a, srcB (f a) = srcA a) (hDst : ∀ a, dstB (f a) = dstA a)
    (xs : List α) (cur : Option Nat) :
    (xs.map f).foldl (fun c b => if c == some (srcB b) then some (dstB b) else none) cur =
      xs.foldl (fun c a => if c == some (srcA a) then some (dstA a) else none) cur := by
  induction xs generalizing cur with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.foldl_cons, hSrc, hDst]
    exact ih _

/-- **Automatic `D2GeneratedTransitionsContain` Constructor from `K302VerifiedBundle`**:
for ANY legal sector choice sequences `(steps0, steps1)` matching bucket `bi` of a
verified `k302` bundle `vb` and matching `trace.layout.blockKind0/1`, constructs
`D2LayoutExtraction.D2GeneratedTransitionsContain vb.unifiedCert bktDP trace` directly
from `buildOneBucket302_complete`, `BuiltBktWF`, and `shiftBucketDP`. -/
noncomputable def k302_generatedTransitionsContain
    {D : RadialStrictVoronoiCover 30 radius}
    {bridge : TwoDeepBridge D} {S : TwoDeepSectorData D bridge} {e1Flag : Bool}
    {cert : K302FullCert} (vb : K302VerifiedBundle cert)
    (trace : D2PhysicalSectorTrace D bridge S e1Flag)
    {bi : Nat} (hbi : bi < cert.activeBkts.size)
    (hBktEq : (vb.unifiedCert.bucketDPs.getD bi defaultBucketDP).bucket = trace.layout.toBucket)
    (hE1 : (cert.hd.e1f != 0) = e1Flag)
    (hETot : (pureShellSites D).card =
      cert.hd.nTarget - cert.hd.B - 2 - S.a0 - S.a1)
    (steps0 steps1 : List D2SectorStepInput)
    (hv0 : D2SectorChoiceValid cert.hd (cert.hd.nTarget - cert.hd.B - 2 - S.a0 - S.a1)
      S.a0 trace.layout.L0
      ⟨if hasXySplit cert.hd.flags && trace.layout.L0 ≥ 1 && trace.layout.L1 ≥ 1 then 11 else 1,
        trace.layout.gXEff, 0, 0, 0⟩
      ⟨if hasXySplit cert.hd.flags && trace.layout.L0 ≥ 1 && trace.layout.L1 ≥ 1 then 12 else 1,
        trace.layout.gYEff, 0, 0, 0⟩ steps0)
    (hv1 : D2SectorChoiceValid cert.hd (cert.hd.nTarget - cert.hd.B - 2 - S.a0 - S.a1)
      S.a1 trace.layout.L1
      ⟨if hasXySplit cert.hd.flags && trace.layout.L0 ≥ 1 && trace.layout.L1 ≥ 1 then 12 else 1,
        trace.layout.gYEff, 0, 0, 0⟩
      ⟨if hasXySplit cert.hd.flags && trace.layout.L0 ≥ 1 && trace.layout.L1 ≥ 1 then 11 else 1,
        trace.layout.gXEff, 0, 0, 0⟩ steps1)
    (hKinds0 : ∀ r : Fin S.a0,
      (steps0[r.val]'(by rw [hv0.len_eq]; exact r.isLt)).kind.toBlockKind = trace.layout.blockKind0 r)
    (hKinds1 : ∀ r : Fin S.a1,
      (steps1[r.val]'(by rw [hv1.len_eq]; exact r.isLt)).kind.toBlockKind = trace.layout.blockKind1 r)
    (hEarsSum : sectorStepsEars steps0 + sectorStepsEars steps1 =
      cert.hd.nTarget - cert.hd.B - 2 - S.a0 - S.a1)
    (hH3Ok : 3 ≤ cert.hd.gmm →
      (trace.layout.gXEff ≥ cert.hd.gmm || trace.layout.gYEff ≥ cert.hd.gmm) = true ∨
      sectorStepsHasH3 cert.hd.gmm S.a0 steps0 0 = true ∨
      sectorStepsHasH3 cert.hd.gmm S.a1 steps1 0 = true)
    (cutChoice : D2CutChoice)
    (hCutOk : match e1Flag, cutChoice with
      | false, .none => True
      | true, .sec0 idx ci =>
          ∃ hidx : idx < S.a0,
            ci < (steps0[idx]'(by rw [hv0.len_eq]; exact hidx)).kind.lDelta +
              (if 0 < idx then (steps0[idx - 1]'(by have := hv0.len_eq; omega)).gNext else 0)
      | true, .sec1 idx ci =>
          ∃ hidx : idx < S.a1,
            ci < (steps1[idx]'(by rw [hv1.len_eq]; exact hidx)).kind.lDelta +
              (if 0 < idx then (steps1[idx - 1]'(by have := hv1.len_eq; omega)).gNext else 0)
      | true, .portX ci => ci < trace.layout.gXEff
      | true, .portY ci => ci < trace.layout.gYEff
      | _, _ => False) :
    D2GeneratedTransitionsContain vb.unifiedCert (vb.unifiedCert.bucketDPs.getD bi defaultBucketDP) trace := by
  classical
  have hSpec := vb.bucket_spec bi hbi
  have hbEqAct : cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩ = trace.layout.toBucket := by
    rw [← vb.bucketDPs_bucket bi hbi, hBktEq]
  let bb := vb.builtAll.getD bi default
  have hbbWF : BuiltBktWF cert.hd.ac4 cert.hd.ac6 vb.stFin bb := hSpec.2.2.1
  have hExWitness :
      bb.eTot = cert.hd.nTarget - cert.hd.B - 2 -
          (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a0 -
          (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a1 ∧
      ∃ (jn : D2JoinSpec) (path0 path1 : List D2RawTrans),
        jn ∈ bb.joins.toList ∧
        IsSubseq path0 bb.sec0Trans.toList ∧ IsSubseq path1 bb.sec1Trans.toList ∧
        path0.length = (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a0 ∧
        path1.length = (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a1 ∧
        path0.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) = some jn.end0 ∧
        path1.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) = some jn.end1 ∧
        (3 ≤ cert.hd.gmm → bb.portGe3 = true ∨
          (bb.sec0Nodes.getD jn.end0 default).h3 = true ∨
          (bb.sec1Nodes.getD jn.end1 default).h3 = true) ∧
        (∀ r : Fin (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a0,
          (path0.getD r.val default).bk =
            (steps0[r.val]'(by
              rw [hv0.len_eq]; exact Nat.lt_of_lt_of_eq r.isLt (congrArg D2Bucket.a0 hbEqAct))).kind.toBlockKind ∧
          (path0.getD r.val default).cs.size =
            (if e1Flag then
              (steps0[r.val]'(by
                rw [hv0.len_eq]; exact Nat.lt_of_lt_of_eq r.isLt (congrArg D2Bucket.a0 hbEqAct))).kind.lDelta
             else 0) +
            (if 0 < r.val && e1Flag then
              (steps0[r.val - 1]'(by
                have hL := hv0.len_eq
                have hr : r.val < S.a0 := Nat.lt_of_lt_of_eq r.isLt (congrArg D2Bucket.a0 hbEqAct)
                omega)).gNext
             else 0)) ∧
        (∀ r : Fin (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).a1,
          (path1.getD r.val default).bk =
            (steps1[r.val]'(by
              rw [hv1.len_eq]; exact Nat.lt_of_lt_of_eq r.isLt (congrArg D2Bucket.a1 hbEqAct))).kind.toBlockKind ∧
          (path1.getD r.val default).cs.size =
            (if e1Flag then
              (steps1[r.val]'(by
                rw [hv1.len_eq]; exact Nat.lt_of_lt_of_eq r.isLt (congrArg D2Bucket.a1 hbEqAct))).kind.lDelta
             else 0) +
            (if 0 < r.val && e1Flag then
              (steps1[r.val - 1]'(by
                have hL := hv1.len_eq
                have hr : r.val < S.a1 := Nat.lt_of_lt_of_eq r.isLt (congrArg D2Bucket.a1 hbEqAct)
                omega)).gNext
             else 0)) ∧
        (bb.fansX.getD jn.fanXIdx default).cs.size =
          (if e1Flag then (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gX else 0) ∧
        (bb.fansY.getD jn.fanYIdx default).cs.size =
          (if e1Flag then (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩).gY else 0) := by
    obtain ⟨stPre, hPW, hPFc, hPH3, hPE1, hPXy, _, hPB⟩ := hSpec.2.2.2.1
    generalize hrB : buildOneBucket302 stPre cert vb.gamMeta (vb.bktGams.getD bi []) bi
      (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩) = rB at hPB
    rcases rB with ⟨bb', stC⟩
    dsimp only at hPB
    have hComp := buildOneBucket302_complete_eq hPW cert vb.gamMeta (vb.bktGams.getD bi []) bi
      (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩) hrB hPFc hPH3 (steps0 := steps0) (steps1 := steps1)
      (by simpa [hbEqAct, hPXy, PhysicalD2SectorLayout.toBucket] using hv0)
      (by simpa [hbEqAct, hPXy, PhysicalD2SectorLayout.toBucket] using hv1)
      (by simpa [hbEqAct, PhysicalD2SectorLayout.toBucket] using hEarsSum)
      (by simpa [hbEqAct, PhysicalD2SectorLayout.toBucket] using hH3Ok)
    have hBktWF_bb := buildOneBucket302_wf_eq hPW cert vb.gamMeta (vb.bktGams.getD bi []) bi
      (cert.activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩) hrB
    have hbbEq : bb = bb' := hPB.symm
    rw [hbbEq]
    have hE1Pre : stPre.e1Flag = e1Flag := hPE1.trans hE1
    obtain ⟨_, _, _, jn, path0, path1, hRest⟩ := hComp
    refine ⟨hBktWF_bb.2.2.1, jn, path0, path1, ?_⟩
    simpa only [hE1Pre] using hRest
  let jn := Classical.choose hExWitness.2
  let hJn1 := Classical.choose_spec hExWitness.2
  let path0 := Classical.choose hJn1
  let hJn2 := Classical.choose_spec hJn1
  let path1 := Classical.choose hJn2
  have hW := Classical.choose_spec hJn2
  obtain ⟨hJnMem, hSub0, hSub1, hLen0, hLen1, hWalk0, hWalk1, hH3Disj, hSpec0, hSpec1, hFXCs, hFYCs⟩ := hW
  have hJnNonEmpty : bb.joins.isEmpty = false := by
    cases he : bb.joins.isEmpty with
    | false => rfl
    | true =>
      have hPos : 0 < bb.joins.toList.length := List.length_pos_of_mem hJnMem
      have hsz0 : bb.joins.size = 0 := by simpa [Array.isEmpty] using he
      simp [hsz0] at hPos
  set tid := cert.bktTid.getD bi 0
  set fOff := vb.fOffs.getD tid 0
  set boOff := vb.boOffs.getD tid 0
  set bcOff := vb.bcOffs.getD tid 0
  set mFrac : Rat := mkRat (cert.hd.uDen - cert.hd.uNum) cert.hd.uNum.toNat
  let tc : TidChecked302 := (vb.tidArr.getD tid none).getD default
  have hDPEq : vb.unifiedCert.bucketDPs.getD bi defaultBucketDP =
      shiftBucketDP fOff boOff bcOff
        (mkCheckedBucketDP302 vb.maps tc.rtb vb.gamMeta vb.bktGams cert.hd.den.toNat (mFrac * mFrac)
          tc.fRemap tc.bOrdRemap tc.bCutRemap bb) := by
    obtain ⟨tc', htc', hdp⟩ := hSpec.2.2.2.2 hJnNonEmpty
    have htcEq : tc = tc' := by simp [tc, htc']
    rw [htcEq]; exact hdp
  let rmF (fi : Nat) := (tc.fRemap.find? fi).getD 0
  let rmBO (bi' : Nat) := (tc.bOrdRemap.find? bi').getD 0
  let rmBC (bi' : Nat) := (tc.bCutRemap.find? bi').getD 0
  let liftTr (tr : D2RawTrans) : D2SectorTrans :=
    shiftSectorTrans fOff boOff bcOff
      { src := tr.src, dst := tr.dst, blockKind := tr.bk
        faceIdxs := tr.fs.map rmF, bndIdxs := tr.bs.map rmBO
        cutOpts := tr.cs.map fun c => ⟨rmF c.ordFaceIdx, rmBO c.ordBndIdx, rmF c.cutFaceIdx, rmBC c.cutBndIdx⟩
        piAngleNum :=
          tr.ies.foldl (fun a ei => a + tc.rtb.ilamA.getD ((vb.maps.ieIdxMap.find? ei).getD 0) 0) 0 +
          tr.svsP.foldl (fun a sv => a - 2 * tc.rtb.pA.getD ((vb.maps.vIdxMap.find? sv).getD 0) 0) 0
        fluxDelta := #[0] }
  let liftFan (fx : D2RawFan) : D2EndpointFan :=
    shiftEndpointFan fOff boOff bcOff
      { faceIdxs := fx.fs.map rmF, bndIdxs := fx.bs.map rmBO
        cutOpts := fx.cs.map fun c => ⟨rmF c.ordFaceIdx, rmBO c.ordBndIdx, rmF c.cutFaceIdx, rmBC c.cutBndIdx⟩
        fluxDelta := #[0] }
  have hDPTr0 : (vb.unifiedCert.bucketDPs.getD bi defaultBucketDP).sec0Trans.toList =
      bb.sec0Trans.toList.map liftTr := by
    rw [hDPEq]; simp [shiftBucketDP, mkCheckedBucketDP302, Array.toList_map,
      Function.comp_def, liftTr, rmF, rmBO, rmBC]
  have hDPTr1 : (vb.unifiedCert.bucketDPs.getD bi defaultBucketDP).sec1Trans.toList =
      bb.sec1Trans.toList.map liftTr := by
    rw [hDPEq]; simp [shiftBucketDP, mkCheckedBucketDP302, Array.toList_map,
      Function.comp_def, liftTr, rmF, rmBO, rmBC]
  have hDPJn : (vb.unifiedCert.bucketDPs.getD bi defaultBucketDP).joins = bb.joins := by
    rw [hDPEq]; rfl
  have hDPPort : (vb.unifiedCert.bucketDPs.getD bi defaultBucketDP).portGe3 = bb.portGe3 := by
    rw [hDPEq]; rfl
  have hDPETot : (vb.unifiedCert.bucketDPs.getD bi defaultBucketDP).eTot = bb.eTot := by
    rw [hDPEq]; rfl
  have hSec0Len : (path0.map liftTr).length = S.a0 := by
    rw [List.length_map, hLen0, hbEqAct]; rfl
  have hSec1Len : (path1.map liftTr).length = S.a1 := by
    rw [List.length_map, hLen1, hbEqAct]; rfl
  have hLiftCutValid : ∀ {fs bs : Array Nat} {cs : Array D2CutOption}
      (hAt : RawAtomListsWF vb.stFin fs.toList bs.toList cs.toList)
      {ci : Nat} (hci : ci < cs.size),
      let cLift := shiftCutOption fOff boOff bcOff
        ⟨rmF (cs[ci]'hci).ordFaceIdx, rmBO (cs[ci]'hci).ordBndIdx,
         rmF (cs[ci]'hci).cutFaceIdx, rmBC (cs[ci]'hci).cutBndIdx⟩
      cLift ∈ ((cs.map fun c => ⟨rmF c.ordFaceIdx, rmBO c.ordBndIdx,
          rmF c.cutFaceIdx, rmBC c.cutBndIdx⟩).map (shiftCutOption fOff boOff bcOff)).toList ∧
      cLift.ordFaceIdx ∈ ((fs.map rmF).map (fOff + ·)).toList ∧
      cLift.ordBndIdx ∈ ((bs.map rmBO).map (boOff + ·)).toList := by
    intro fs bs cs hAt ci hci
    have hcMem : cs[ci]'hci ∈ cs.toList := Array.getElem_mem_toList hci
    have hOF := hAt.cs_ordF _ hcMem
    have hOB := hAt.cs_ordB _ hcMem
    refine ⟨?_, ?_, ?_⟩
    · rw [Array.toList_map, Array.toList_map, List.map_map]
      exact List.mem_map.mpr ⟨cs[ci]'hci, hcMem, rfl⟩
    · rw [Array.toList_map, Array.toList_map, List.map_map]
      exact List.mem_map.mpr ⟨(cs[ci]'hci).ordFaceIdx, hOF, rfl⟩
    · rw [Array.toList_map, Array.toList_map, List.map_map]
      exact List.mem_map.mpr ⟨(cs[ci]'hci).ordBndIdx, hOB, rfl⟩
  let sec0Path := path0.map liftTr
  let sec1Path := path1.map liftTr
  let cutLoc : Option D2CutPlacement :=
    match e1Flag, cutChoice with
    | false, .none => none
    | true, .sec0 idx ci =>
        if h : idx < sec0Path.length then
          some (.sec0 idx ((sec0Path[idx]'h).cutOpts.getD ci ⟨0, 0, 0, 0⟩))
        else none
    | true, .sec1 idx ci =>
        if h : idx < sec1Path.length then
          some (.sec1 idx ((sec1Path[idx]'h).cutOpts.getD ci ⟨0, 0, 0, 0⟩))
        else none
    | true, .portX ci =>
        some (.portX (((vb.unifiedCert.bucketDPs.getD bi defaultBucketDP).fansX.getD jn.fanXIdx
          ⟨#[], #[], #[], #[]⟩).cutOpts.getD ci ⟨0, 0, 0, 0⟩))
    | true, .portY ci =>
        some (.portY (((vb.unifiedCert.bucketDPs.getD bi defaultBucketDP).fansY.getD jn.fanYIdx
          ⟨#[], #[], #[], #[]⟩).cutOpts.getD ci ⟨0, 0, 0, 0⟩))
    | _, _ => none
  have hJnVal := hbbWF.joins_valid jn hJnMem
  have hDPFX : (vb.unifiedCert.bucketDPs.getD bi defaultBucketDP).fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩ =
      liftFan (bb.fansX.getD jn.fanXIdx default) := by
    rw [hDPEq]
    dsimp only [shiftBucketDP, mkCheckedBucketDP302]
    rw [hJnNonEmpty]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [array_getD_eq_getElem _ (by simp [hJnVal.2.2.1]), array_getD_eq_getElem _ hJnVal.2.2.1]
    simp [liftFan, rmF, rmBO, rmBC]
  have hDPFY : (vb.unifiedCert.bucketDPs.getD bi defaultBucketDP).fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩ =
      liftFan (bb.fansY.getD jn.fanYIdx default) := by
    rw [hDPEq]
    dsimp only [shiftBucketDP, mkCheckedBucketDP302]
    rw [hJnNonEmpty]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [array_getD_eq_getElem _ (by simp [hJnVal.2.2.2]), array_getD_eq_getElem _ hJnVal.2.2.2]
    simp [liftFan, rmF, rmBO, rmBC]
  have hE1Match : vb.unifiedCert.e1Flag = e1Flag := vb.header_e1.trans hE1
  refine {
    e1_match := hE1Match
    eTot_match := by rw [hDPETot, hExWitness.1, hbEqAct]; exact hETot
    jn := jn
    jn_mem := by rw [hDPJn]; exact hJnMem
    sec0Path := sec0Path
    sec1Path := sec1Path
    sec0_sub := by rw [hDPTr0]; exact isSubseq_map liftTr hSub0
    sec1_sub := by rw [hDPTr1]; exact isSubseq_map liftTr hSub1
    sec0_len := hSec0Len
    sec1_len := hSec1Len
    sec0_kinds := fun r => by
      have hr0 : r.val < path0.length := by rw [hLen0, hbEqAct]; exact r.isLt
      have hS := (hSpec0 ⟨r.val, by rw [hbEqAct]; exact r.isLt⟩).1
      rw [List.getD_eq_getElem _ _ hr0] at hS
      simpa [sec0Path, liftTr, shiftSectorTrans, hKinds0 r] using hS
    sec1_kinds := fun r => by
      have hr1 : r.val < path1.length := by rw [hLen1, hbEqAct]; exact r.isLt
      have hS := (hSpec1 ⟨r.val, by rw [hbEqAct]; exact r.isLt⟩).1
      rw [List.getD_eq_getElem _ _ hr1] at hS
      simpa [sec1Path, liftTr, shiftSectorTrans, hKinds1 r] using hS
    sec0_walk :=
      (walk_map_src_dst liftTr (·.src) (·.dst) (·.src) (·.dst)
        (fun _ => rfl) (fun _ => rfl) path0 (some 0)).trans hWalk0
    sec1_walk :=
      (walk_map_src_dst liftTr (·.src) (·.dst) (·.src) (·.dst)
        (fun _ => rfl) (fun _ => rfl) path1 (some 0)).trans hWalk1
    h3_active := fun hg3 => by
      have hDisj := hH3Disj (by rw [← vb.header_gmm]; exact hg3)
      rw [hDPPort, hDPEq]
      dsimp only [shiftBucketDP, mkCheckedBucketDP302]
      have h0 : ((bb.sec0Nodes.map fun nd => ({ eCur := nd.eCur, hasH3 := nd.h3, fluxVec := #[0] } : D2NodeFlux)).getD
          jn.end0 ⟨0, false, #[]⟩).hasH3 = (bb.sec0Nodes.getD jn.end0 default).h3 := by
        rw [array_getD_eq_getElem _ (by simpa using hJnVal.1), Array.getElem_map,
          array_getD_eq_getElem _ hJnVal.1]
      have h1 : ((bb.sec1Nodes.map fun nd => ({ eCur := nd.eCur, hasH3 := nd.h3, fluxVec := #[0] } : D2NodeFlux)).getD
          jn.end1 ⟨0, false, #[]⟩).hasH3 = (bb.sec1Nodes.getD jn.end1 default).h3 := by
        rw [array_getD_eq_getElem _ (by simpa using hJnVal.2.1), Array.getElem_map,
          array_getD_eq_getElem _ hJnVal.2.1]
      rw [h0, h1]
      exact hDisj
    cutLoc := cutLoc
    cut_valid := by
      rw [hE1Match]
      cases he1 : e1Flag with
      | false =>
        cases hc : cutChoice with
        | none => simp [cutLoc, he1, hc]
        | sec0 _ _ | sec1 _ _ | portX _ | portY _ => simp [he1, hc] at hCutOk
      | true =>
        cases hc : cutChoice with
        | none => simp [he1, hc] at hCutOk
        | sec0 idx ci =>
          simp only [he1, hc] at hCutOk
          obtain ⟨hidx, hci⟩ := hCutOk
          have hidx' : idx < sec0Path.length := by rw [hSec0Len]; exact hidx
          have hidx0 : idx < path0.length := by rw [hLen0, hbEqAct]; exact hidx
          have hCutLoc : cutLoc = some (.sec0 idx ((sec0Path[idx]'hidx').cutOpts.getD ci ⟨0, 0, 0, 0⟩)) := by
            simp [cutLoc, he1, hc, hidx']
          rw [hCutLoc]
          refine ⟨hidx', ?_⟩
          set trRaw := path0[idx]'hidx0
          have htrMem : trRaw ∈ bb.sec0Trans.toList := isSubseq_mem hSub0 (List.getElem_mem hidx0)
          have htrWF := hbbWF.sec0_wf trRaw htrMem
          have hCsSz : trRaw.cs.size =
              (steps0[idx]'(by rw [hv0.len_eq]; exact hidx)).kind.lDelta +
              (if 0 < idx then (steps0[idx - 1]'(by have := hv0.len_eq; omega)).gNext else 0) := by
            have hS := (hSpec0 ⟨idx, by rw [hbEqAct]; exact hidx⟩).2
            rw [List.getD_eq_getElem _ _ hidx0] at hS
            simpa [trRaw, he1] using hS
          have hciRaw : ci < trRaw.cs.size := by rw [hCsSz]; exact hci
          have hElemEq : sec0Path[idx]'hidx' = liftTr trRaw := by simp [sec0Path, trRaw]
          have hCGet : (liftTr trRaw).cutOpts.getD ci ⟨0, 0, 0, 0⟩ =
              shiftCutOption fOff boOff bcOff
                ⟨rmF (trRaw.cs[ci]'hciRaw).ordFaceIdx, rmBO (trRaw.cs[ci]'hciRaw).ordBndIdx,
                 rmF (trRaw.cs[ci]'hciRaw).cutFaceIdx, rmBC (trRaw.cs[ci]'hciRaw).cutBndIdx⟩ := by
            have hlt : ci < (liftTr trRaw).cutOpts.size := by simpa [liftTr, shiftSectorTrans] using hciRaw
            rw [array_getD_eq_getElem _ hlt]
            simp [liftTr, shiftSectorTrans]
          rw [hElemEq, hCGet]
          simpa [liftTr, shiftSectorTrans] using hLiftCutValid htrWF.atoms_wf hciRaw
        | sec1 idx ci =>
          simp only [he1, hc] at hCutOk
          obtain ⟨hidx, hci⟩ := hCutOk
          have hidx' : idx < sec1Path.length := by rw [hSec1Len]; exact hidx
          have hidx1 : idx < path1.length := by rw [hLen1, hbEqAct]; exact hidx
          have hCutLoc : cutLoc = some (.sec1 idx ((sec1Path[idx]'hidx').cutOpts.getD ci ⟨0, 0, 0, 0⟩)) := by
            simp [cutLoc, he1, hc, hidx']
          rw [hCutLoc]
          refine ⟨hidx', ?_⟩
          set trRaw := path1[idx]'hidx1
          have htrMem : trRaw ∈ bb.sec1Trans.toList := isSubseq_mem hSub1 (List.getElem_mem hidx1)
          have htrWF := hbbWF.sec1_wf trRaw htrMem
          have hCsSz : trRaw.cs.size =
              (steps1[idx]'(by rw [hv1.len_eq]; exact hidx)).kind.lDelta +
              (if 0 < idx then (steps1[idx - 1]'(by have := hv1.len_eq; omega)).gNext else 0) := by
            have hS := (hSpec1 ⟨idx, by rw [hbEqAct]; exact hidx⟩).2
            rw [List.getD_eq_getElem _ _ hidx1] at hS
            simpa [trRaw, he1] using hS
          have hciRaw : ci < trRaw.cs.size := by rw [hCsSz]; exact hci
          have hElemEq : sec1Path[idx]'hidx' = liftTr trRaw := by simp [sec1Path, trRaw]
          have hCGet : (liftTr trRaw).cutOpts.getD ci ⟨0, 0, 0, 0⟩ =
              shiftCutOption fOff boOff bcOff
                ⟨rmF (trRaw.cs[ci]'hciRaw).ordFaceIdx, rmBO (trRaw.cs[ci]'hciRaw).ordBndIdx,
                 rmF (trRaw.cs[ci]'hciRaw).cutFaceIdx, rmBC (trRaw.cs[ci]'hciRaw).cutBndIdx⟩ := by
            have hlt : ci < (liftTr trRaw).cutOpts.size := by simpa [liftTr, shiftSectorTrans] using hciRaw
            rw [array_getD_eq_getElem _ hlt]
            simp [liftTr, shiftSectorTrans]
          rw [hElemEq, hCGet]
          simpa [liftTr, shiftSectorTrans] using hLiftCutValid htrWF.atoms_wf hciRaw
        | portX ci =>
          simp only [he1, hc] at hCutOk
          simp only [cutLoc, he1, hc, hDPFX]
          set fxRaw := bb.fansX.getD jn.fanXIdx default
          have hfxMem : fxRaw ∈ bb.fansX.toList := by
            dsimp only [fxRaw]; rw [array_getD_eq_getElem _ hJnVal.2.2.1]
            exact Array.getElem_mem_toList hJnVal.2.2.1
          have hfxWF := hbbWF.fansX_wf fxRaw hfxMem
          have hciRaw : ci < fxRaw.cs.size := by
            rw [hFXCs, he1, hbEqAct]; simpa [PhysicalD2SectorLayout.toBucket] using hCutOk
          have hCGet : (liftFan fxRaw).cutOpts.getD ci ⟨0, 0, 0, 0⟩ =
              shiftCutOption fOff boOff bcOff
                ⟨rmF (fxRaw.cs[ci]'hciRaw).ordFaceIdx, rmBO (fxRaw.cs[ci]'hciRaw).ordBndIdx,
                 rmF (fxRaw.cs[ci]'hciRaw).cutFaceIdx, rmBC (fxRaw.cs[ci]'hciRaw).cutBndIdx⟩ := by
            have hlt : ci < (liftFan fxRaw).cutOpts.size := by simpa [liftFan, shiftEndpointFan] using hciRaw
            rw [array_getD_eq_getElem _ hlt]
            simp [liftFan, shiftEndpointFan]
          rw [hCGet]
          simpa [liftFan, shiftEndpointFan] using hLiftCutValid hfxWF hciRaw
        | portY ci =>
          simp only [he1, hc] at hCutOk
          simp only [cutLoc, he1, hc, hDPFY]
          set fyRaw := bb.fansY.getD jn.fanYIdx default
          have hfyMem : fyRaw ∈ bb.fansY.toList := by
            dsimp only [fyRaw]; rw [array_getD_eq_getElem _ hJnVal.2.2.2]
            exact Array.getElem_mem_toList hJnVal.2.2.2
          have hfyWF := hbbWF.fansY_wf fyRaw hfyMem
          have hciRaw : ci < fyRaw.cs.size := by
            rw [hFYCs, he1, hbEqAct]; simpa [PhysicalD2SectorLayout.toBucket] using hCutOk
          have hCGet : (liftFan fyRaw).cutOpts.getD ci ⟨0, 0, 0, 0⟩ =
              shiftCutOption fOff boOff bcOff
                ⟨rmF (fyRaw.cs[ci]'hciRaw).ordFaceIdx, rmBO (fyRaw.cs[ci]'hciRaw).ordBndIdx,
                 rmF (fyRaw.cs[ci]'hciRaw).cutFaceIdx, rmBC (fyRaw.cs[ci]'hciRaw).cutBndIdx⟩ := by
            have hlt : ci < (liftFan fyRaw).cutOpts.size := by simpa [liftFan, shiftEndpointFan] using hciRaw
            rw [array_getD_eq_getElem _ hlt]
            simp [liftFan, shiftEndpointFan]
          rw [hCGet]
          simpa [liftFan, shiftEndpointFan] using hLiftCutValid hfyWF hciRaw
  }

/-- **Direct `D2OracleMatchesPhysical` Constructor from `K302VerifiedBundle.oracle`**
(handles BOTH `gam = 0` and `gam > 0` via `d2_k2Oracle302_of_cover`). -/
noncomputable def k302_oracleMatchesPhysical_of_alignment
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {bridge : TwoDeepBridge D} {S : TwoDeepSectorData D bridge} {e1Flag : Bool}
    {cert : K302FullCert} (vb : K302VerifiedBundle cert)
    {bktDP : D2BucketDP} (trace : D2PhysicalSectorTrace D bridge S e1Flag)
    (auto : D2GeneratedTransitionsContain vb.unifiedCert bktDP trace)
    (W : GlobalDualWeights D)
    (hpsi : ∀ k : Fin D.B, W.wL k + W.wR (ownerPrev D k) ≤ 0)
    (survFaces : Finset D.Face) (faceIdxOf : D.Face → Nat)
    (hFaceAlign : ∀ f ∈ survFaces, FaceVertexAlignment D W f (vb.oracle.faceSpec (faceIdxOf f)))
    (ordBnds : Finset (Fin D.B)) (bndOrdIdxOf : Fin D.B → Nat)
    (hOrdAlign : ∀ k ∈ ordBnds,
      BoundaryWeightAlignment D W k 1 (W.wL k) (W.wR k) (vb.oracle.bndOrdSpec (bndOrdIdxOf k)))
    (optCut : Option (D2PhysicalEarCut302 D W vb.unifiedCert vb.oracle))
    (delaunaySlack eq78Slack : ℝ)
    (hDel : 0 ≤ delaunaySlack) (hEq78 : 0 ≤ eq78Slack)
    (hPart :
      let oc := d2_k2Oracle302_of_cover D hT W vb.oracle survFaces faceIdxOf hFaceAlign
        ordBnds bndOrdIdxOf hOrdAlign optCut
      let sec0Steps := attachCutAt auto.sec0Path (D2CutPlacement.optSec0 auto.cutLoc)
      let sec1Steps := attachCutAt auto.sec1Path (D2CutPlacement.optSec1 auto.cutLoc)
      let fanXCut := D2CutPlacement.optPortX auto.cutLoc
      let fanYCut := D2CutPlacement.optPortY auto.cutLoc
      let fanX := bktDP.fansX.getD auto.jn.fanXIdx ⟨#[], #[], #[], #[]⟩
      let fanY := bktDP.fansY.getD auto.jn.fanYIdx ⟨#[], #[], #[], #[]⟩
      (∑ f : D.Face, dualFaceWeight W f) + (∑ k : Fin D.B, dualBoundaryWeight W k) -
        2 * Real.pi * W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) +
        delaunaySlack + eq78Slack ≤
      (bktDP.baseFaceIdxs.toList.map oc.faceVal).sum +
        (if bktDP.basePiAngleNum == 0 then 0
         else ((bktDP.basePiAngleNum : ℝ) / (vb.unifiedCert.den : ℝ)) * Real.pi) +
        (bktDP.baseB0Raw : ℝ) / (DiskCovering.N30.Lower.Exact.FixedInterval.S : ℝ) +
        (sec0Steps.map fun s => evalD2StepReal vb.unifiedCert oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum +
        (sec1Steps.map fun s => evalD2StepReal vb.unifiedCert oc.faceVal oc.bndOrdVal oc.bndCutVal s.1 s.2).sum +
        evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal fanX fanXCut +
        evalD2EndpointFanReal oc.faceVal oc.bndOrdVal oc.bndCutVal fanY fanYCut) :
    D2OracleMatchesPhysical D vb.unifiedCert bktDP trace auto where
  W := W
  hpsi := hpsi
  oracleCert := d2_k2Oracle302_of_cover D hT W vb.oracle survFaces faceIdxOf hFaceAlign
    ordBnds bndOrdIdxOf hOrdAlign optCut
  delaunaySlack := delaunaySlack
  eq78Slack := eq78Slack
  delaunaySlack_nonneg := hDel
  eq78Slack_nonneg := hEq78
  partition_atom_le := hPart

/-- **`CompactStream.Payload`-Parameterized Adjacent `d = 2` Exclusion Theorem
(`d2_adjacent_payload_excluded_of_cover`)**:
universally over ANY `oracle: OnlineK2Oracle` and `payload: CompactStream.Payload`, if
`checkK302OnlineFromPayload oracle payload = true` and `D` falls into the decoded
bundle's `(aPairs, B, gMaxCore, gMaxTip, gMinMax, allowC4, allowC6, e1Flag)` slice,
then `False` — connecting directly to
`D2LayoutExtraction.d2_adjacent_excluded_of_generated_complement_bundles`. -/
theorem d2_adjacent_payload_excluded_of_cover
    {oracle : OnlineK2Oracle} {payload : Payload}
    (hPayload : checkK302OnlineFromPayload oracle payload = true)
    {data : Array Int} (hDec : payload.decode = some data)
    {cert : K302FullCert} (hCert : decodeK302FullCert data = some cert)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hReg : RegimeD2 D)
    (bridge : TwoDeepBridge D)
    (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag)
    (hN : cert.hd.nTarget = 30)
    (hB : cert.hd.B = D.B)
    (hE1 : cert.hd.e1f = if e1Flag then 1 else 0)
    (hPairMem :
      let S := TwoDeepSectorData.ofBridge D bridge
      (min S.a0 S.a1, max S.a0 S.a1) ∈ cert.aPairs.toList)
    (hgMaxCore : ∀ s ∈ deepShellSites D,
      fanDegree D s + (if e1Flag then 1 else 0) ≤ cert.hd.gmc)
    (hgMaxTip : ∀ s ∈ pureShellSites D,
      fanDegree D s + (if e1Flag then 1 else 0) ≤ cert.hd.gmt)
    (hC4 : cert.hd.ac4 = false → singlePocketCount D = 0)
    (hC6 : cert.hd.ac6 = false → doublePocketCount D = 0)
    (hMinMax :
      let S := TwoDeepSectorData.ofBridge D bridge
      let L := physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd
      cert.hd.gmm = 0 ∨ cert.hd.gmm ≤ L.gXEff ∨ cert.hd.gmm ≤ L.gYEff ∨
      (2 ≤ S.a0 ∧ cert.hd.gmm ≤ L.L0 ∧ cert.hd.gmm ≤ cert.hd.gmc) ∨
      (2 ≤ S.a1 ∧ cert.hd.gmm ≤ L.L1 ∧ cert.hd.gmm ≤ cert.hd.gmc) ∨
      (1 ≤ L.pockets0.card ∧ cert.hd.gmm ≤ L.L0 ∧ cert.hd.gmm ≤ cert.hd.gmt) ∨
      (1 ≤ L.pockets1.card ∧ cert.hd.gmm ≤ L.L1 ∧ cert.hd.gmm ≤ cert.hd.gmt))
    (hGenOracle : ∀ (vb : K302VerifiedBundle cert)
      (bridge' : TwoDeepBridge D) (S' : TwoDeepSectorData D bridge'),
      let trace' := extractD2PhysicalSectorTrace_of_data D hT hReg S' hCore hPockets hBnd
      trace'.layout.toBucket.isCanonical = true →
      (∀ bi < cert.activeBkts.size,
        (vb.unifiedCert.bucketDPs.getD bi defaultBucketDP).bucket = trace'.layout.toBucket →
        ∃ (auto : D2GeneratedTransitionsContain vb.unifiedCert
            (vb.unifiedCert.bucketDPs.getD bi defaultBucketDP) trace'),
          Nonempty (D2OracleMatchesPhysical D vb.unifiedCert
            (vb.unifiedCert.bucketDPs.getD bi defaultBucketDP) trace' auto)) ∧
      (trace'.layout.toBucket ∈ cert.exclBkts → False)) :
    False := by
  obtain ⟨data', cert', hDec', hCert', ⟨vb⟩⟩ := checkK302OnlineFromPayload_sound hPayload
  rcases Option.some.inj (hDec.symm.trans hDec') with rfl
  rcases Option.some.inj (hCert.symm.trans hCert') with rfl
  have hEnum : enumerateD2Buckets cert.aPairs 30 D.B cert.hd.gmc cert.hd.gmt cert.hd.gmm
      cert.hd.ac4 cert.hd.ac6 (if e1Flag then 1 else 0) 1 = some vb.enumBkts := by
    simpa [hN, hB, hE1, vb.header_zm] using vb.enum_eq
  refine d2_adjacent_excluded_of_generated_complement_bundles D hT hReg bridge hCore hPockets hBnd
    hEnum vb.family_complement (by simp [vb.check_bundle]) hPairMem hgMaxCore hgMaxTip hC4 hC6 hMinMax ?_
  intro bridge' S' trace' hCan
  obtain ⟨hAct, hExcl⟩ := hGenOracle vb bridge' S' hCan
  refine ⟨fun c hc bktDP hbktMem hbktEq => ?_, hExcl⟩
  simp only [List.mem_singleton] at hc
  subst hc
  obtain ⟨bi, hbi, hget⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hbktMem)
  have hbiA : bi < cert.activeBkts.size := by rw [← vb.bucketDPs_size]; exact hbi
  have hbDP : vb.unifiedCert.bucketDPs.getD bi defaultBucketDP = bktDP := by
    rw [array_getD_eq_getElem _ hbi, hget]
  rw [← hbDP] at hbktEq ⊢
  exact hAct bi hbiA hbktEq

/-- **Multi-Payload Family Adjacent `d = 2` Exclusion Theorem
(`d2_adjacent_payload_family_excluded_of_cover`)**:
discharges a multi-bundle `k302` payload family (`payloads: List Payload`) plus explicit
complement bucket list `excl: List D2Bucket` via
`D2LayoutExtraction.d2_adjacent_excluded_of_generated_complement_bundles`. -/
theorem d2_adjacent_payload_family_excluded_of_cover
    {oracle : OnlineK2Oracle} {payloads : List Payload}
    (hPayloads : ∀ p ∈ payloads, checkK302OnlineFromPayload oracle p = true)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hReg : RegimeD2 D)
    (bridge : TwoDeepBridge D)
    (hCore : CoreBlockCover D)
    (hPockets : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card)
    {e1Flag : Bool} (hBnd : D2OuterBoundaryRegime D e1Flag)
    {aPairs : Array (Nat × Nat)} {gMaxCore gMaxTip gMinMax : Nat}
    {allowC4 allowC6 : Bool} {bkts : Array D2Bucket} {excl : List D2Bucket}
    (hEnum : enumerateD2Buckets aPairs 30 D.B gMaxCore gMaxTip gMinMax allowC4 allowC6
      (if e1Flag then 1 else 0) 1 = some bkts)
    (hPairMem :
      let S := TwoDeepSectorData.ofBridge D bridge
      (min S.a0 S.a1, max S.a0 S.a1) ∈ aPairs.toList)
    (hgMaxCore : ∀ s ∈ deepShellSites D,
      fanDegree D s + (if e1Flag then 1 else 0) ≤ gMaxCore)
    (hgMaxTip : ∀ s ∈ pureShellSites D,
      fanDegree D s + (if e1Flag then 1 else 0) ≤ gMaxTip)
    (hC4 : allowC4 = false → singlePocketCount D = 0)
    (hC6 : allowC6 = false → doublePocketCount D = 0)
    (hMinMax :
      let S := TwoDeepSectorData.ofBridge D bridge
      let L := physicalD2SectorLayout_of_data D hT hReg S hCore hPockets hBnd
      gMinMax = 0 ∨ gMinMax ≤ L.gXEff ∨ gMinMax ≤ L.gYEff ∨
      (2 ≤ S.a0 ∧ gMinMax ≤ L.L0 ∧ gMinMax ≤ gMaxCore) ∨
      (2 ≤ S.a1 ∧ gMinMax ≤ L.L1 ∧ gMinMax ≤ gMaxCore) ∨
      (1 ≤ L.pockets0.card ∧ gMinMax ≤ L.L0 ∧ gMinMax ≤ gMaxTip) ∨
      (1 ≤ L.pockets1.card ∧ gMinMax ≤ L.L1 ∧ gMinMax ≤ gMaxTip))
    (hFamily : ∀ (bundles : List D2BundleCert) (hLenB : bundles.length = payloads.length),
      (∀ i (hi : i < payloads.length),
        ∃ (data : Array Int) (cert : K302FullCert) (vb : K302VerifiedBundle cert),
          (payloads[i]'hi).decode = some data ∧
          decodeK302FullCert data = some cert ∧
          bundles[i]'(by rw [hLenB]; exact hi) = vb.unifiedCert) →
      checkD2FamilyComplement bkts.toList bundles excl = true ∧
      ∀ (bridge' : TwoDeepBridge D) (S' : TwoDeepSectorData D bridge'),
        let trace' := extractD2PhysicalSectorTrace_of_data D hT hReg S' hCore hPockets hBnd
        trace'.layout.toBucket.isCanonical = true →
        (∀ c ∈ bundles, ∀ bktDP ∈ c.bucketDPs.toList,
          bktDP.bucket = trace'.layout.toBucket →
          ∃ (auto : D2GeneratedTransitionsContain c bktDP trace'),
            Nonempty (D2OracleMatchesPhysical D c bktDP trace' auto)) ∧
        (trace'.layout.toBucket ∈ excl → False)) :
    False := by
  classical
  have hBuild : ∀ (ps : List Payload),
      (∀ p ∈ ps, checkK302OnlineFromPayload oracle p = true) →
      ∃ bundles : List D2BundleCert,
        ∃ hLenB : bundles.length = ps.length,
        bundles.all DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.checkD2Bundle = true ∧
        ∀ i (hi : i < ps.length),
          ∃ (data : Array Int) (cert : K302FullCert) (vb : K302VerifiedBundle cert),
            (ps[i]'hi).decode = some data ∧
            decodeK302FullCert data = some cert ∧
            bundles[i]'(by rw [hLenB]; exact hi) = vb.unifiedCert := by
    intro ps
    induction ps with
    | nil => intro _; exact ⟨[], rfl, rfl, fun _ hi => by cases hi⟩
    | cons p rest ih =>
      intro hps
      obtain ⟨data, cert, hDec, hCert, ⟨vb⟩⟩ :=
        checkK302OnlineFromPayload_sound (hps p List.mem_cons_self)
      obtain ⟨restB, hLenR, hAllR, hSpecR⟩ := ih (fun q hq => hps q (List.mem_cons_of_mem p hq))
      refine ⟨vb.unifiedCert :: restB, by simp [hLenR], by simp [vb.check_bundle, hAllR], ?_⟩
      intro i hi
      cases i with
      | zero => exact ⟨data, cert, vb, hDec, hCert, rfl⟩
      | succ j =>
        obtain ⟨dj, cj, vbj, hdj, hcj, hbj⟩ := hSpecR j (by simp at hi; omega)
        exact ⟨dj, cj, vbj, hdj, hcj, hbj⟩
  obtain ⟨bundles, hLenB, hAllB, hSpecB⟩ := hBuild payloads hPayloads
  obtain ⟨hCov, hGen⟩ := hFamily bundles hLenB hSpecB
  exact d2_adjacent_excluded_of_generated_complement_bundles D hT hReg bridge hCore hPockets hBnd
    hEnum hCov hAllB hPairMem hgMaxCore hgMaxTip hC4 hC6 hMinMax hGen

end DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline
