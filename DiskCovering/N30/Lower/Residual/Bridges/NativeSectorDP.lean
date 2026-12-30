module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N30.Lower.NativeKernel
public import DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline
public import DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec
public import DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
import Mathlib.Tactic

@[expose] public section

/-!
Direct kernel-proved equivalence and soundness bridge between the compiled
online-K2 two-sector DP checker
`DiskCovering.N30.Lower.NativeKernel.VoronoiK3B.checkK302FullFromArray`
(invoked by all 8 `DiskCovering.N30.Lower.Certificates.SectorDP.Part00..07`
certificate shards) and the formal two-sector DP stack
(`Bridges.SectorDPOnline`, `TwoDeep.AutomatonSpec`, and `OuterShellDecomposition`).

All theorems are parameterized universally over `CompactStream.Payload` (zero
inlined shard data) and over the single K2 hypothesis record `VoronoiK2SectorSound`
(matching `Bridges.NativeCyclicDP.VoronoiK2OnlineUbSound` + `Oracles.FastOnlineSoundness.native_checkEq8_sound`),
using `Array.mergeSort` directly with zero extra sorting assumptions.
-/

namespace DiskCovering.N30.Lower.Residual.Bridges.NativeSectorDP

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Residual.Interface (Q0 ResidualTarget)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (ShellSites pureShellSites deepShellSites fanDegree attachedLeafCount
   singlePocketCount doublePocketCount RegimeD2)
open DiskCovering.N30.Lower.Exact.FixedInterval (S FixedIv)
open DiskCovering.N30.Lower.Exact.CoordinateMVT (Box1 sinHalfSq)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
  (BoundarySpec BoundaryDomain boundaryObj betaOfS)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (FaceSpec FaceDomain faceObj)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (AtScaleU30)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
  (K2Eq8Cert D2CertifiedK2Oracle)
open DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier
  (D2Bucket D2Eq8Row D2GamEntry D2BlockKind D2NodeFlux D2CutOption
   D2SectorTrans D2EndpointFan D2JoinSpec D2BucketDP D2BundleCert D2TableEntry)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (TwoDeepBridge checkD2FamilyComplement)
open DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization
  (TwoDeepSectorData enumerateD2Buckets)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward (CoreBlockCover)
open DiskCovering.N30.Lower.Residual.TwoDeep.LayoutExtraction
  (D2OuterBoundaryRegime physicalD2SectorLayout_of_data
   extractD2PhysicalSectorTrace_of_data D2GeneratedTransitionsContain
   D2OracleMatchesPhysical)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
  (K2Key LawfulK2Key K2Map FaceKey K2Stats OnlineK2Oracle
   K2MapFullWF k2Map_empty_fullWF k2Map_find?_eq_some_iff k2Map_insert_fullWF
   array_getD_eq_getElem)
open DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline
  (BndKeyRat K2Memo302 K2Memo302Sound k2Memo302_empty_sound
   V302 E302 IE302 Corner302 FSpecKey302 BSpecKey302
   K302FullHdr K302FullMother K302FullTE K302FullCert
   GamMeta302 Sig302 D2NdKey2 D2RawTrans D2RawFan D2BuiltBkt D2BuilderState
   ResolvedTid302 RoleIdxMaps302 TidChecked302 D2CertifiedK2Oracle302
   K302VerifiedBundle defaultBucketDP decodeK302FullCert)
open DiskCovering.N30.Lower.Residual.TwoDeep.AutomatonSpec
  (D2BundleGeneratorComplete D2OracleMatchesGenerator physicalEffFan)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (coreBlockCover_of_cover)

/-! ## Section 1: `VoronoiK2SectorSound` & `OnlineK2Oracle` -/

/-- Convert a formal `FaceSpec` to `NativeKernel.VoronoiK2.FaceSpec`. -/
@[inline] def toNKFaceSpec (sp : FaceSpec) : NativeKernel.VoronoiK2.FaceSpec :=
  { p0 := sp.p0, p1 := sp.p1, p2 := sp.p2
    l0 := sp.l0, l1 := sp.l1, l2 := sp.l2
    m0 := sp.m0, m1 := sp.m1, m2 := sp.m2
    ordered := sp.ordered }

/-- Convert a `NativeKernel.VoronoiK2.FaceSpec` to a formal `FaceSpec`. -/
@[inline] def ofNKFaceSpec (sp : NativeKernel.VoronoiK2.FaceSpec) : FaceSpec :=
  { p0 := sp.p0, p1 := sp.p1, p2 := sp.p2
    l0 := sp.l0, l1 := sp.l1, l2 := sp.l2
    m0 := sp.m0, m1 := sp.m1, m2 := sp.m2
    ordered := sp.ordered }

/-- Convert a formal `BoundarySpec` to `NativeKernel.VoronoiK2.BoundarySpec`. -/
@[inline] def toNKBoundarySpec (sp : BoundarySpec) : NativeKernel.VoronoiK2.BoundarySpec :=
  { qNum := sp.qNum, qDen := sp.qDen
    L := sp.L, pi := sp.pi, pj := sp.pj, lx := sp.lx, le := sp.le
    p1i := sp.p1i, p1j := sp.p1j, p2i := sp.p2i, p2j := sp.p2j
    wi := sp.wi, wj := sp.wj
    enforceLo := sp.enforceLo, cutMult := sp.cutMult, lMaxSq := sp.lMaxSq }

/-- Convert a `NativeKernel.VoronoiK2.BoundarySpec` to a formal `BoundarySpec`. -/
@[inline] def ofNKBoundarySpec (sp : NativeKernel.VoronoiK2.BoundarySpec) : BoundarySpec :=
  { qNum := sp.qNum, qDen := sp.qDen
    L := sp.L, pi := sp.pi, pj := sp.pj, lx := sp.lx, le := sp.le
    p1i := sp.p1i, p1j := sp.p1j, p2i := sp.p2i, p2j := sp.p2j
    wi := sp.wi, wj := sp.wj
    enforceLo := sp.enforceLo, cutMult := sp.cutMult, lMaxSq := sp.lMaxSq }

/-- Convert a `NativeKernel.VoronoiK2.FixedIv` to a formal `FixedInterval.FixedIv`. -/
@[inline] def ofNKFixedIv (x : NativeKernel.VoronoiK2.FixedIv) : FixedIv :=
  { lo := x.lo, hi := x.hi }

/-- Convert a `NativeKernel.VoronoiK2.Box1` to a formal `CoordinateMVT.Box1`. -/
@[inline] def ofNKBox1 (b : NativeKernel.VoronoiK2.Box1) : Box1 :=
  ⟨ofNKFixedIv b.x⟩

/-- Soundness contract for the concrete online K2 evaluators called by
`NativeKernel.VoronoiK3B.checkK302FullFromArray`:
`evalFaceUpperOnline`, `evalBoundaryUpperOnline`, and `checkEq8Interval`
(at scale `S = 2^64`). Matches `Bridges.NativeCyclicDP.VoronoiK2OnlineUbSound`
plus `Oracles.FastOnlineSoundness.native_checkEq8_sound` so `Oracles.FastOnlineSoundness`
discharges all three fields in one line. -/
structure VoronoiK2SectorSound : Prop where
  face_sound :
    ∀ (sp : NativeKernel.VoronoiK2.FaceSpec)
      (tolRaw v : Int) (fb : Bool),
      NativeKernel.VoronoiK2.evalFaceUpperOnline sp tolRaw = some (v, fb) →
      ∀ {ρ t0 t1 t2 : ℝ}, FaceDomain (ofNKFaceSpec sp).ordered ρ t0 t1 t2 →
        faceObj (ofNKFaceSpec sp) ρ t0 t1 t2 ≤ (v : ℝ) / (S : ℝ)
  bnd_sound :
    ∀ (sp : NativeKernel.VoronoiK2.BoundarySpec)
      (tolRaw v : Int) (fb : Bool),
      AtScaleU30 (ofNKBoundarySpec sp) →
      NativeKernel.VoronoiK2.evalBoundaryUpperOnline sp tolRaw = some (v, fb) →
      ∀ {si sj d etaI : ℝ}, BoundaryDomain (ofNKBoundarySpec sp) si sj d etaI →
        boundaryObj (ofNKBoundarySpec sp) si sj (betaOfS Q0 si) (betaOfS Q0 sj) d etaI ≤
          (v : ℝ) / (S : ℝ)
  eq8_sound :
    ∀ {aIv b0Iv cIv : NativeKernel.VoronoiK2.FixedIv} {A B0 c : ℝ},
      (ofNKFixedIv aIv).Contains A →
      (ofNKFixedIv b0Iv).Contains B0 →
      (ofNKFixedIv cIv).Contains c →
      ∀ {depth : Nat} {seg : NativeKernel.VoronoiK2.Box1},
        NativeKernel.VoronoiK2.checkEq8Interval aIv b0Iv cIv depth seg = true →
        ∀ {d : ℝ}, (ofNKBox1 seg).Contains d →
          A * d + B0 ≤ sinHalfSq d ∧ c ≤ sinHalfSq d

/-- Instantiate `Bridges.CyclicDPOnline.OnlineK2Oracle` directly from
`VoronoiK2SectorSound`. -/
def toOnlineK2Oracle (hSound : VoronoiK2SectorSound) : OnlineK2Oracle where
  evalFaceUpper := fun sp tolRaw =>
    NativeKernel.VoronoiK2.evalFaceUpperOnline (toNKFaceSpec sp) tolRaw
  evalBndUpper := fun sp tolRaw =>
    NativeKernel.VoronoiK2.evalBoundaryUpperOnline (toNKBoundarySpec sp) tolRaw
  face_sound := fun sp tolRaw v fb hEval _ _ _ _ hDom =>
    hSound.face_sound (toNKFaceSpec sp) tolRaw v fb hEval hDom
  bnd_sound := fun sp tolRaw v fb hU hEval _ _ _ _ hDom =>
    hSound.bnd_sound (toNKBoundarySpec sp) tolRaw v fb hU hEval hDom

private theorem nk_ofFrac_eq (num den : Int) :
    ofNKFixedIv (NativeKernel.VoronoiK2.FixedIv.ofFrac num den) = FixedIv.ofFrac num den := by
  unfold ofNKFixedIv NativeKernel.VoronoiK2.FixedIv.ofFrac FixedIv.ofFrac
  split_ifs <;> rfl

/-- Direct soundness of `NativeKernel.VoronoiK3B.checkD2Eq8Row` under `VoronoiK2SectorSound`:
produces a full `Oracles.OracleAdapter.K2Eq8Cert` for every passing `Eq. (8)` row. -/
theorem nk_checkD2Eq8Row_sound (hSound : VoronoiK2SectorSound)
    {B0 : Nat} {eqDen : Int} {row : NativeKernel.VoronoiK3B.D2Eq8Row}
    (hchk : NativeKernel.VoronoiK3B.checkD2Eq8Row B0 eqDen row = true) :
    0 < eqDen ∧ 1 ≤ row.k ∧ 2 * row.k ≤ B0 ∧
    0 ≤ row.cNum ∧ 0 ≤ row.dLoRaw ∧ row.dLoRaw ≤ row.dHiRaw ∧
    K2Eq8Cert row.dLoRaw row.dHiRaw
      ((row.aNum : ℝ) / (eqDen : ℝ))
      ((row.b0Num : ℝ) / (eqDen : ℝ))
      ((row.cNum : ℝ) / (eqDen : ℝ)) := by
  unfold NativeKernel.VoronoiK3B.checkD2Eq8Row at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hden, hk1⟩, hk2⟩, hc0⟩, hdLo0⟩, hdOrd⟩, hBody⟩
  refine ⟨hden, hk1, hk2, hc0, hdLo0, hdOrd,
    div_nonneg (by exact_mod_cast hc0) (by exact_mod_cast hden.le), ?_⟩
  intro d hdLo hdHi
  by_cases h0 : (row.dLoRaw == 0) = true
  · simp only [h0, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBody
    rcases hBody with ⟨⟨ha0, hb0⟩, hcZ⟩
    rw [ha0, hcZ]
    have hsq : 0 ≤ sinHalfSq d := by unfold sinHalfSq; positivity
    have hb0R : (row.b0Num : ℝ) / (eqDen : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hb0) (by exact_mod_cast hden.le)
    simp only [Int.cast_zero, zero_div, zero_mul, zero_add]
    exact ⟨hb0R.trans hsq, hsq⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hBody
    have hA : (ofNKFixedIv (NativeKernel.VoronoiK2.FixedIv.ofFrac row.aNum eqDen)).Contains
        ((row.aNum : ℝ) / (eqDen : ℝ)) := by
      rw [nk_ofFrac_eq]; exact FixedIv.ofFrac_contains (ne_of_gt hden)
    have hB0 : (ofNKFixedIv (NativeKernel.VoronoiK2.FixedIv.ofFrac row.b0Num eqDen)).Contains
        ((row.b0Num : ℝ) / (eqDen : ℝ)) := by
      rw [nk_ofFrac_eq]; exact FixedIv.ofFrac_contains (ne_of_gt hden)
    have hC : (ofNKFixedIv (NativeKernel.VoronoiK2.FixedIv.ofFrac row.cNum eqDen)).Contains
        ((row.cNum : ℝ) / (eqDen : ℝ)) := by
      rw [nk_ofFrac_eq]; exact FixedIv.ofFrac_contains (ne_of_gt hden)
    exact hSound.eq8_sound hA hB0 hC hBody ⟨hdLo, hdHi⟩

/-! ## Section 2: `IntStream`, Arithmetic Helpers, `K2Map`, & `K2Memo` Transport -/

private theorem nk_allIdxAux_eq (n i : Nat) (f : Nat → Bool) :
    NativeKernel.IntStream.allIdxAux n i f = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allIdxAux n i f := by
  induction hn : n - i generalizing i with
  | zero =>
    have hge : ¬(i < n) := by omega
    rw [NativeKernel.IntStream.allIdxAux, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allIdxAux]; simp [hge]
  | succ k ih =>
    have hlt : i < n := by omega
    rw [NativeKernel.IntStream.allIdxAux, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allIdxAux]
    simp only [hlt, ↓reduceIte]
    cases f i
    · rfl
    · exact ih (i + 1) (by omega)

theorem nk_allIdx_eq (n : Nat) (f : Nat → Bool) :
    NativeKernel.IntStream.allIdx n f = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allIdx n f :=
  nk_allIdxAux_eq n 0 f

private theorem nk_anyIdxAux_eq (n i : Nat) (f : Nat → Bool) :
    NativeKernel.IntStream.anyIdxAux n i f = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.anyIdxAux n i f := by
  induction hn : n - i generalizing i with
  | zero =>
    have hge : ¬(i < n) := by omega
    rw [NativeKernel.IntStream.anyIdxAux, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.anyIdxAux]; simp [hge]
  | succ k ih =>
    have hlt : i < n := by omega
    rw [NativeKernel.IntStream.anyIdxAux, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.anyIdxAux]
    simp only [hlt, ↓reduceIte]
    cases f i
    · exact ih (i + 1) (by omega)
    · rfl

private theorem nk_anyIdx_eq (n : Nat) (f : Nat → Bool) :
    NativeKernel.IntStream.anyIdx n f = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.anyIdx n f :=
  nk_anyIdxAux_eq n 0 f

private theorem nk_allArrayAux_eq {α : Type} (a : Array α) (i : Nat) (f : α → Bool) :
    NativeKernel.IntStream.allArrayAux a i f = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArrayAux a i f := by
  induction hn : a.size - i generalizing i with
  | zero =>
    have hge : ¬(i < a.size) := by omega
    rw [NativeKernel.IntStream.allArrayAux, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArrayAux]; simp [hge]
  | succ k ih =>
    have hlt : i < a.size := by omega
    rw [NativeKernel.IntStream.allArrayAux, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArrayAux]
    simp only [hlt, ↓reduceDIte]
    cases f a[i]
    · rfl
    · exact ih (i + 1) (by omega)

theorem nk_allArray_eq {α : Type} (a : Array α) (f : α → Bool) :
    NativeKernel.IntStream.allArray a f = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray a f :=
  nk_allArrayAux_eq a 0 f

private theorem nk_anyArrayAux_eq {α : Type} (a : Array α) (i : Nat) (f : α → Bool) :
    NativeKernel.IntStream.anyArrayAux a i f = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.anyArrayAux a i f := by
  induction hn : a.size - i generalizing i with
  | zero =>
    have hge : ¬(i < a.size) := by omega
    rw [NativeKernel.IntStream.anyArrayAux, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.anyArrayAux]; simp [hge]
  | succ k ih =>
    have hlt : i < a.size := by omega
    rw [NativeKernel.IntStream.anyArrayAux, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.anyArrayAux]
    simp only [hlt, ↓reduceDIte]
    cases f a[i]
    · exact ih (i + 1) (by omega)
    · rfl

private theorem nk_anyArray_eq {α : Type} (a : Array α) (f : α → Bool) :
    NativeKernel.IntStream.anyArray a f = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.anyArray a f :=
  nk_anyArrayAux_eq a 0 f

private theorem nk_sumBoundIdxsAux_eq (bounds : Array Int) (idxs : Array Nat)
    (pos : Nat) (acc : Int) :
    NativeKernel.IntStream.sumBoundIdxsAux bounds idxs pos acc =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsAux bounds idxs pos acc := by
  induction hn : idxs.size - pos generalizing pos acc with
  | zero =>
    have hge : ¬(pos < idxs.size) := by omega
    rw [NativeKernel.IntStream.sumBoundIdxsAux, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsAux]; simp [hge]
  | succ k ih =>
    have hlt : pos < idxs.size := by omega
    rw [NativeKernel.IntStream.sumBoundIdxsAux, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsAux]
    simp only [hlt, ↓reduceDIte]
    split_ifs
    · rfl
    · exact ih (pos + 1) _ (by omega)

theorem nk_sumBoundIdxsArr_eq (bounds : Array Int) (idxs : Array Nat) :
    NativeKernel.IntStream.sumBoundIdxsArr bounds idxs =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsArr bounds idxs :=
  nk_sumBoundIdxsAux_eq bounds idxs 0 0

private theorem nk_readNat_eq (data : Array Int) (pos : Nat) :
    NativeKernel.IntStream.readNat data pos = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNat data pos := rfl

private theorem nk_readInt_eq (data : Array Int) (pos : Nat) :
    NativeKernel.IntStream.readInt data pos = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readInt data pos := rfl

private theorem nk_readBool_eq (data : Array Int) (pos : Nat) :
    NativeKernel.IntStream.readBool data pos = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readBool data pos := rfl

private theorem nk_readArrayAux_map {α β : Type} (f : α → β)
    (r1 : Array Int → Nat → Option (α × Nat))
    (r2 : Array Int → Nat → Option (β × Nat))
    (hr : ∀ (d : Array Int) (p : Nat), r2 d p = (r1 d p).map (fun (x, p') => (f x, p')))
    (data : Array Int) (rem pos : Nat) (acc : Array α) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readArrayAux r2 data rem pos (acc.map f) =
      (NativeKernel.IntStream.readArrayAux r1 data rem pos acc).map
        (fun (arr, p') => (arr.map f, p')) := by
  induction rem generalizing pos acc with
  | zero => rfl
  | succ k ih =>
    unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readArrayAux NativeKernel.IntStream.readArrayAux
    rw [hr data pos]
    cases r1 data pos with
    | none => rfl
    | some xp =>
      rcases xp with ⟨x, p1⟩
      dsimp only [Option.map]
      have hpush : (acc.map f).push (f x) = (acc.push x).map f := by simp [Array.map_push]
      rw [hpush]
      exact ih p1 (acc.push x)

private theorem nk_readArray_map {α β : Type} (f : α → β)
    (r1 : Array Int → Nat → Option (α × Nat))
    (r2 : Array Int → Nat → Option (β × Nat))
    (hr : ∀ (d : Array Int) (p : Nat), r2 d p = (r1 d p).map (fun (x, p') => (f x, p')))
    (data : Array Int) (pos : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readArray r2 data pos =
      (NativeKernel.IntStream.readArray r1 data pos).map
        (fun (arr, p') => (arr.map f, p')) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readArray NativeKernel.IntStream.readArray
  rw [nk_readNat_eq]
  cases DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNat data pos with
  | none => rfl
  | some np =>
    rcases np with ⟨n, p1⟩
    dsimp only
    have hemp : (Array.emptyWithCapacity (α := β) n) = (Array.emptyWithCapacity (α := α) n).map f := by
      apply Array.ext
      · simp
      · intro i hi _; simp at hi
    rw [hemp]
    exact nk_readArrayAux_map f r1 r2 hr data n p1 (Array.emptyWithCapacity n)

private theorem nk_readList_map {α β : Type} (f : α → β)
    (r1 : Array Int → Nat → Option (α × Nat))
    (r2 : Array Int → Nat → Option (β × Nat))
    (hr : ∀ (d : Array Int) (p : Nat), r2 d p = (r1 d p).map (fun (x, p') => (f x, p')))
    (data : Array Int) (pos : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readList r2 data pos =
      (NativeKernel.IntStream.readList r1 data pos).map
        (fun (xs, p') => (xs.map f, p')) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readList NativeKernel.IntStream.readList
  rw [nk_readArray_map f r1 r2 hr]
  cases NativeKernel.IntStream.readArray r1 data pos with
  | none => rfl
  | some ap =>
    rcases ap with ⟨arr, p'⟩
    simp [Array.toList_map]

private theorem nk_readArray_eq {α : Type}
    (r1 r2 : Array Int → Nat → Option (α × Nat))
    (hr : ∀ (d : Array Int) (p : Nat), r2 d p = r1 d p)
    (data : Array Int) (pos : Nat) :
    NativeKernel.IntStream.readArray r1 data pos =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readArray r2 data pos := by
  have h := nk_readArray_map (id : α → α) r1 r2
    (fun d p => by rw [hr]; cases r1 d p <;> rfl) data pos
  rw [h]
  cases NativeKernel.IntStream.readArray r1 data pos with
  | none => rfl
  | some ap => rcases ap with ⟨arr, p'⟩; simp

private theorem nk_readList_eq {α : Type}
    (r1 r2 : Array Int → Nat → Option (α × Nat))
    (hr : ∀ (d : Array Int) (p : Nat), r2 d p = r1 d p)
    (data : Array Int) (pos : Nat) :
    NativeKernel.IntStream.readList r1 data pos =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readList r2 data pos := by
  unfold NativeKernel.IntStream.readList DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readList
  rw [nk_readArray_eq r1 r2 hr]; rfl

theorem nk_fdivS_eq (a : Int) :
    NativeKernel.VoronoiK2.fdivS a = DiskCovering.N30.Lower.Exact.FixedInterval.fdivPos a S := by
  unfold NativeKernel.VoronoiK2.fdivS DiskCovering.N30.Lower.Exact.FixedInterval.fdivPos S
  have hpow : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have hshift : ∀ n : Nat, n >>> 64 = n / 18446744073709551616 := by
    intro n; rw [Nat.shiftRight_eq_div_pow, hpow]
  cases a with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, hshift]
    exact (Int.natCast_ediv n 18446744073709551616).symm
  | negSucc n =>
    have hneg : ¬((0 : Int) ≤ Int.negSucc n) := by omega
    simp only [hneg, ↓reduceIte, hshift]
    have hto : (-Int.negSucc n).toNat = n + 1 := by omega
    rw [hto, Nat.add_sub_cancel]
    have hmul : (18446744073709551616 : Int) * (Int.negSucc n / (18446744073709551616 : Int)) +
        Int.negSucc n % (18446744073709551616 : Int) = Int.negSucc n :=
      Int.mul_ediv_add_emod (Int.negSucc n) 18446744073709551616
    have hrem0 : (0 : Int) ≤ Int.negSucc n % (18446744073709551616 : Int) :=
      Int.emod_nonneg _ (by decide)
    have hrem1 : Int.negSucc n % (18446744073709551616 : Int) < 18446744073709551616 :=
      Int.emod_lt_of_pos _ (by decide)
    have hnat : (n : Int) = 18446744073709551616 * ↑(n / 18446744073709551616) +
        ↑(n % 18446744073709551616) := by
      exact_mod_cast (Nat.div_add_mod n 18446744073709551616).symm
    have hnrem : n % 18446744073709551616 < 18446744073709551616 :=
      Nat.mod_lt n (by decide)
    have hns : Int.negSucc n = -(n : Int) - 1 := by omega
    simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one]
    omega

theorem nk_cdivS_eq (a : Int) :
    NativeKernel.VoronoiK2.cdivS a = DiskCovering.N30.Lower.Exact.FixedInterval.cdivPos a S := by
  unfold NativeKernel.VoronoiK2.cdivS DiskCovering.N30.Lower.Exact.FixedInterval.cdivPos
  rw [nk_fdivS_eq]; rfl

private theorem fdivPos_le_cdivPos (a d : Int) (hd : 0 < d) :
    a / d ≤ -((-a) / d) := by
  have h1 := Int.mul_ediv_add_emod a d
  have h2 := Int.mul_ediv_add_emod (-a) d
  have h3 := Int.emod_nonneg a (by omega : d ≠ 0)
  have h4 := Int.emod_nonneg (-a) (by omega : d ≠ 0)
  have h5 := Int.emod_lt_of_pos a hd
  have h6 := Int.emod_lt_of_pos (-a) hd
  nlinarith

theorem nk_upperPiRat_eq (num den : Int) :
    NativeKernel.VoronoiK2.upperPiRat num den = DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.upperPiRat num den := by
  unfold NativeKernel.VoronoiK2.upperPiRat DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.upperPiRat
  unfold NativeKernel.VoronoiK2.FixedIv.mul DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.mul
  have hofLo :
      (NativeKernel.VoronoiK2.FixedIv.ofFrac num den).lo = (FixedIv.ofFrac num den).lo :=
    congrArg FixedIv.lo (nk_ofFrac_eq num den)
  have hofHi :
      (NativeKernel.VoronoiK2.FixedIv.ofFrac num den).hi = (FixedIv.ofFrac num den).hi :=
    congrArg FixedIv.hi (nk_ofFrac_eq num den)
  have hofOrd :
      (NativeKernel.VoronoiK2.FixedIv.ofFrac num den).lo ≤
        (NativeKernel.VoronoiK2.FixedIv.ofFrac num den).hi := by
    unfold NativeKernel.VoronoiK2.FixedIv.ofFrac NativeKernel.VoronoiK2.fdivPos
      NativeKernel.VoronoiK2.cdivPos NativeKernel.VoronoiK2.FixedIv.zero
    split_ifs with h1 h2
    · exact fdivPos_le_cdivPos _ _ h1
    · exact fdivPos_le_cdivPos _ _ (by omega)
    · exact le_rfl
  set a := NativeKernel.VoronoiK2.FixedIv.ofFrac num den
  set b := NativeKernel.VoronoiK2.FixedIv.pi
  have hbLo : (0 : Int) ≤ b.lo := by decide
  have hbHi : (0 : Int) ≤ b.hi := by decide
  have hbOrd : b.lo ≤ b.hi := by decide
  have hpiLo : b.lo = DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.pi.lo := rfl
  have hpiHi : b.hi = DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.pi.hi := rfl
  rw [← hofLo, ← hofHi, ← hpiLo, ← hpiHi]
  by_cases h1 : 0 ≤ a.lo
  · simp only [h1, ↓reduceIte, hbHi, nk_cdivS_eq]
    congr 1
    have h12 : a.lo * b.lo ≤ a.hi * b.hi := by nlinarith
    have h13 : a.lo * b.hi ≤ a.hi * b.hi := by nlinarith
    have h14 : a.hi * b.lo ≤ a.hi * b.hi := by nlinarith
    omega
  · by_cases h2 : a.hi ≤ 0
    · simp only [h1, h2, ↓reduceIte, hbLo, nk_cdivS_eq]
      congr 1
      have h21 : a.lo * b.lo ≤ a.hi * b.lo := by nlinarith
      have h22 : a.lo * b.hi ≤ a.hi * b.lo := by nlinarith
      have h23 : a.hi * b.hi ≤ a.hi * b.lo := by nlinarith
      omega
    · simp only [h1, h2, ↓reduceIte, hbLo, nk_cdivS_eq]
      congr 1
      have h31 : a.lo * b.lo ≤ a.hi * b.hi := by nlinarith
      have h32 : a.lo * b.hi ≤ a.hi * b.hi := by nlinarith
      have h33 : a.hi * b.lo ≤ a.hi * b.hi := by nlinarith
      omega

private theorem nk_applySparseDeltaAux_eq (seen : List Nat) (cur : Array Int)
    (delta : List (Nat × Int)) :
    NativeKernel.VoronoiK3.applySparseDeltaAux seen cur delta =
      DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.applySparseDeltaAux seen cur delta := by
  induction delta generalizing seen cur with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨idx, dv⟩
    unfold NativeKernel.VoronoiK3.applySparseDeltaAux DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.applySparseDeltaAux
    split_ifs
    · rfl
    · exact ih (idx :: seen) _

private theorem nk_applySparseDelta_eq (base : Array Int) (delta : List (Nat × Int)) :
    NativeKernel.VoronoiK3.applySparseDelta base delta =
      DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.applySparseDelta base delta :=
  nk_applySparseDeltaAux_eq [] base delta

private theorem nk_cmpIntList_eq (xs ys : List Int) :
    NativeKernel.VoronoiK3.cmpIntList xs ys = DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.cmpIntList xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      unfold NativeKernel.VoronoiK3.cmpIntList DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.cmpIntList
      cases compare x y <;> simp [ih]

private theorem nk_mergeOrdAux_map {α β : Type} [Ord α] [Ord β] (f : α → β)
    (hcmp : ∀ x y : α, compare (f x) (f y) = compare x y)
    (fuel : Nat) (xs ys acc : List α) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.mergeOrdAux fuel (xs.map f) (ys.map f) (acc.map f) =
      (NativeKernel.VoronoiK3.mergeOrdAux fuel xs ys acc).map f := by
  induction fuel generalizing xs ys acc with
  | zero =>
    simp [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.mergeOrdAux, NativeKernel.VoronoiK3.mergeOrdAux, List.map_reverse]
  | succ n ih =>
    cases xs with
    | nil =>
      simp [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.mergeOrdAux, NativeKernel.VoronoiK3.mergeOrdAux, List.map_reverse]
    | cons x xs' =>
      cases ys with
      | nil =>
        simp [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.mergeOrdAux, NativeKernel.VoronoiK3.mergeOrdAux, List.map_reverse]
      | cons y ys' =>
        simp only [List.map_cons, DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.mergeOrdAux,
          NativeKernel.VoronoiK3.mergeOrdAux, hcmp]
        cases compare x y with
        | lt => simpa using ih xs' (y :: ys') (x :: acc)
        | gt => simpa using ih (x :: xs') ys' (y :: acc)
        | eq => simpa using ih xs' ys' (x :: acc)

private theorem nk_sortDedupAux_map {α β : Type} [Ord α] [Ord β] (f : α → β)
    (hcmp : ∀ x y : α, compare (f x) (f y) = compare x y)
    (fuel : Nat) (xs : List α) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sortDedupAux fuel (xs.map f) =
      (NativeKernel.VoronoiK3.sortDedupAux fuel xs).map f := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ n ih =>
    match xs with
    | [] => rfl
    | [x] => rfl
    | x :: y :: rest =>
      simp only [List.map_cons, DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sortDedupAux,
        NativeKernel.VoronoiK3.sortDedupAux, List.length_cons, List.length_map]
      have htake : ((x :: y :: rest).map f).take ((rest.length + 1 + 1) / 2) =
          ((x :: y :: rest).take ((rest.length + 1 + 1) / 2)).map f := by
        rw [List.map_take]
      have hdrop : ((x :: y :: rest).map f).drop ((rest.length + 1 + 1) / 2) =
          ((x :: y :: rest).drop ((rest.length + 1 + 1) / 2)).map f := by
        rw [List.map_drop]
      have h1 := ih ((x :: y :: rest).take ((rest.length + 1 + 1) / 2))
      have h2 := ih ((x :: y :: rest).drop ((rest.length + 1 + 1) / 2))
      rw [← List.map_cons, ← List.map_cons]
      change DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.mergeOrdAux
        ((DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sortDedupAux n (((x :: y :: rest).map f).take ((rest.length + 1 + 1) / 2))).length +
         (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sortDedupAux n (((x :: y :: rest).map f).drop ((rest.length + 1 + 1) / 2))).length + 1)
        (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sortDedupAux n (((x :: y :: rest).map f).take ((rest.length + 1 + 1) / 2)))
        (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sortDedupAux n (((x :: y :: rest).map f).drop ((rest.length + 1 + 1) / 2))) [] = _
      rw [htake, hdrop, h1, h2, List.length_map, List.length_map]
      exact nk_mergeOrdAux_map f hcmp _ _ _ []

private theorem nk_sortDedupOrd_map {α β : Type} [Ord α] [Ord β] (f : α → β)
    (hcmp : ∀ x y : α, compare (f x) (f y) = compare x y)
    (xs : List α) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sortDedupOrd (xs.map f) =
      (NativeKernel.VoronoiK3.sortDedupOrd xs).map f := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sortDedupOrd NativeKernel.VoronoiK3.sortDedupOrd
  rw [List.length_map, nk_sortDedupAux_map f hcmp]
  exact Array.ext' (by simp)

private theorem array_map_getD {α β : Type} (f : α → β) (a : Array α) (i : Nat) (d : α) :
    (a.map f).getD i (f d) = f (a.getD i d) := by
  by_cases hi : i < a.size
  · have hi' : i < (a.map f).size := by simpa using hi
    rw [array_getD_eq_getElem (a.map f) hi', array_getD_eq_getElem a hi, Array.getElem_map]
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hi)]

private theorem array_map_set! {α β : Type} (f : α → β) (a : Array α) (i : Nat) (x : α) :
    (a.set! i x).map f = (a.map f).set! i (f x) := by
  by_cases hi : i < a.size
  · have hi' : i < (a.map f).size := by simpa using hi
    apply Array.ext
    · simp [Array.set!, Array.setIfInBounds, hi]
    · intro j hj1 hj2
      simp only [Array.set!, Array.setIfInBounds, hi, hi', ↓reduceDIte, Array.getElem_map]
      by_cases hji : i = j
      · subst hji; simp
      · simp [Array.getElem_set, hji]
  · simp [Array.set!, Array.setIfInBounds, hi]

def mapK2Map {α₁ α₂ β₁ β₂ : Type} (f : α₁ → α₂) (g : β₁ → β₂)
    (m : NativeKernel.VoronoiK2.K2Map α₁ β₁) : K2Map α₂ β₂ :=
  ⟨m.buckets.map (Option.map fun (k, v) => (f k, g v)), m.size⟩

private theorem mapK2Map_empty {α₁ α₂ β₁ β₂ : Type} (f : α₁ → α₂) (g : β₁ → β₂) (cap : Nat) :
    mapK2Map f g (NativeKernel.VoronoiK2.K2Map.empty cap) = K2Map.empty cap := by
  unfold mapK2Map NativeKernel.VoronoiK2.K2Map.empty K2Map.empty
  simp [Array.map_replicate]

private theorem mapK2Map_findAux {α₁ α₂ β₁ β₂ : Type}
    [NativeKernel.VoronoiK2.K2Key α₁] [K2Key α₂]
    (f : α₁ → α₂) (g : β₁ → β₂)
    (hbeq : ∀ a b : α₁, K2Key.beqK (f a) (f b) = NativeKernel.VoronoiK2.K2Key.beqK a b)
    (bkts : Array (Option (α₁ × β₁))) (k : α₁) (rem idx : Nat) :
    K2Map.findAux (bkts.map (Option.map fun (x, v) => (f x, g v))) (f k) rem idx =
      (NativeKernel.VoronoiK2.K2Map.findAux bkts k rem idx).map g := by
  induction rem generalizing idx with
  | zero => rfl
  | succ r ih =>
    unfold K2Map.findAux NativeKernel.VoronoiK2.K2Map.findAux
    have hget := array_map_getD (Option.map fun (x, v) => (f x, g v)) bkts idx none
    dsimp only [Option.map] at hget
    rw [hget]
    cases bkts.getD idx none with
    | none => rfl
    | some kv =>
      rcases kv with ⟨k', v⟩
      dsimp only [Option.map]
      rw [hbeq]
      cases NativeKernel.VoronoiK2.K2Key.beqK k' k with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Array.size_map]
        exact ih _

private theorem mapK2Map_find? {α₁ α₂ β₁ β₂ : Type}
    [NativeKernel.VoronoiK2.K2Key α₁] [K2Key α₂]
    (f : α₁ → α₂) (g : β₁ → β₂)
    (hhash : ∀ a : α₁, K2Key.hashK (f a) = NativeKernel.VoronoiK2.K2Key.hashK a)
    (hbeq : ∀ a b : α₁, K2Key.beqK (f a) (f b) = NativeKernel.VoronoiK2.K2Key.beqK a b)
    (m : NativeKernel.VoronoiK2.K2Map α₁ β₁) (k : α₁) :
    (mapK2Map f g m).find? (f k) = (m.find? k).map g := by
  unfold K2Map.find? NativeKernel.VoronoiK2.K2Map.find? mapK2Map
  simp only [Array.size_map, hhash]
  split_ifs
  · rfl
  · exact mapK2Map_findAux f g hbeq m.buckets k _ _

private theorem mapK2Map_putRawAux {α₁ α₂ β₁ β₂ : Type}
    [NativeKernel.VoronoiK2.K2Key α₁] [K2Key α₂]
    (f : α₁ → α₂) (g : β₁ → β₂)
    (hbeq : ∀ a b : α₁, K2Key.beqK (f a) (f b) = NativeKernel.VoronoiK2.K2Key.beqK a b)
    (bkts : Array (Option (α₁ × β₁))) (k : α₁) (v : β₁) (rem idx : Nat) :
    K2Map.putRawAux (bkts.map (Option.map fun (x, y) => (f x, g y))) (f k) (g v) rem idx =
      let res := NativeKernel.VoronoiK2.K2Map.putRawAux bkts k v rem idx
      (res.1.map (Option.map fun (x, y) => (f x, g y)), res.2) := by
  induction rem generalizing idx with
  | zero => rfl
  | succ r ih =>
    unfold K2Map.putRawAux NativeKernel.VoronoiK2.K2Map.putRawAux
    have hget := array_map_getD (Option.map fun (x, y) => (f x, g y)) bkts idx none
    dsimp only [Option.map] at hget
    rw [hget]
    cases bkts.getD idx none with
    | none =>
      dsimp only [Option.map]
      congr 1
      exact (array_map_set! (Option.map fun (x, y) => (f x, g y)) bkts idx (some (k, v))).symm
    | some kv =>
      rcases kv with ⟨k', v'⟩
      dsimp only [Option.map]
      rw [hbeq]
      cases NativeKernel.VoronoiK2.K2Key.beqK k' k with
      | true =>
        simp only [↓reduceIte]
        congr 1
        exact (array_map_set! (Option.map fun (x, y) => (f x, g y)) bkts idx (some (k, v))).symm
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Array.size_map]
        exact ih _

private theorem mapK2Map_rehash {α₁ α₂ β₁ β₂ : Type}
    [NativeKernel.VoronoiK2.K2Key α₁] [K2Key α₂]
    (f : α₁ → α₂) (g : β₁ → β₂)
    (hhash : ∀ a : α₁, K2Key.hashK (f a) = NativeKernel.VoronoiK2.K2Key.hashK a)
    (hbeq : ∀ a b : α₁, K2Key.beqK (f a) (f b) = NativeKernel.VoronoiK2.K2Key.beqK a b)
    (m : NativeKernel.VoronoiK2.K2Map α₁ β₁) (newCap : Nat) :
    (mapK2Map f g m).rehash newCap = mapK2Map f g (m.rehash newCap) := by
  unfold K2Map.rehash NativeKernel.VoronoiK2.K2Map.rehash mapK2Map
  dsimp only
  have hfold : ∀ (xs : List (Option (α₁ × β₁)))
      (acc : Array (Option (α₁ × β₁))) (cnt : Nat),
      (xs.map (Option.map fun (x, y) => (f x, g y))).foldl
        (fun (a, c) ent =>
          match ent with
          | none => (a, c)
          | some (k, v) =>
            let idx := (K2Key.hashK k % newCap.toUInt64).toNat
            let (a', added) := K2Map.putRawAux a k v newCap idx
            (a', if added then c + 1 else c))
        (acc.map (Option.map fun (x, y) => (f x, g y)), cnt) =
      let res := xs.foldl
        (fun (a, c) ent =>
          match ent with
          | none => (a, c)
          | some (k, v) =>
            let idx := (NativeKernel.VoronoiK2.K2Key.hashK k % newCap.toUInt64).toNat
            let (a', added) := NativeKernel.VoronoiK2.K2Map.putRawAux a k v newCap idx
            (a', if added then c + 1 else c))
        (acc, cnt)
      (res.1.map (Option.map fun (x, y) => (f x, g y)), res.2) := by
    intro xs
    induction xs with
    | nil => intro acc cnt; rfl
    | cons hd tl ih =>
      intro acc cnt
      cases hd with
      | none => exact ih acc cnt
      | some kv =>
        rcases kv with ⟨k, v⟩
        simp only [List.map_cons, Option.map, List.foldl_cons, hhash]
        rw [mapK2Map_putRawAux f g hbeq]
        exact ih _ _
  have h0 : (Array.replicate newCap (none : Option (α₂ × β₂))) =
      (Array.replicate newCap (none : Option (α₁ × β₁))).map
        (Option.map fun (x, y) => (f x, g y)) := by
    simp [Array.map_replicate]
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, h0]
  have hres := hfold m.buckets.toList (Array.replicate newCap none) 0
  have h1 : (congrArg Prod.fst hres) = congrArg Prod.fst hres := rfl
  exact congrArg (fun p : Array (Option (α₂ × β₂)) × Nat => (⟨p.1, p.2⟩ : K2Map α₂ β₂)) hres

private theorem mapK2Map_insert {α₁ α₂ β₁ β₂ : Type}
    [NativeKernel.VoronoiK2.K2Key α₁] [K2Key α₂]
    (f : α₁ → α₂) (g : β₁ → β₂)
    (hhash : ∀ a : α₁, K2Key.hashK (f a) = NativeKernel.VoronoiK2.K2Key.hashK a)
    (hbeq : ∀ a b : α₁, K2Key.beqK (f a) (f b) = NativeKernel.VoronoiK2.K2Key.beqK a b)
    (m : NativeKernel.VoronoiK2.K2Map α₁ β₁) (k : α₁) (v : β₁) :
    (mapK2Map f g m).insert (f k) (g v) = mapK2Map f g (m.insert k v) := by
  unfold K2Map.insert NativeKernel.VoronoiK2.K2Map.insert
  have hsz : (mapK2Map f g m).size = m.size := rfl
  have hbsz : (mapK2Map f g m).buckets.size = m.buckets.size := Array.size_map ..
  rw [hsz, hbsz]
  by_cases hre : m.size * 2 + 1 ≥ m.buckets.size
  · simp only [hre, ↓reduceIte]
    rw [mapK2Map_rehash f g hhash hbeq]
    dsimp only [mapK2Map]
    simp only [Array.size_map, hhash]
    rw [mapK2Map_putRawAux f g hbeq]
  · simp only [hre, ↓reduceIte]
    dsimp only [mapK2Map]
    simp only [Array.size_map, hhash]
    rw [mapK2Map_putRawAux f g hbeq]

private theorem nk_collectKeys301_map {α₁ α₂ : Type} (f : α₁ → α₂)
    (m : NativeKernel.VoronoiK2.K2Map α₁ Unit) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.collectKeys302 (mapK2Map f id m) =
      (NativeKernel.VoronoiK3.collectKeys301 m).map f := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.collectKeys302 NativeKernel.VoronoiK3.collectKeys301 mapK2Map
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map]
  have aux : ∀ (xs : List (Option (α₁ × Unit))) (acc : List α₁),
      (xs.map (Option.map fun (k, v) => (f k, id v))).foldl
        (fun a ent => match ent with | some (k, _) => k :: a | none => a) (acc.map f) =
      (xs.foldl (fun a ent => match ent with | some (k, _) => k :: a | none => a) acc).map f := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons hd tl ih =>
      intro acc
      cases hd with
      | none => exact ih acc
      | some ku =>
        rcases ku with ⟨k, u⟩
        simpa [Option.map] using ih (k :: acc)
  exact aux m.buckets.toList []

private theorem nk_arrayInt_hash (a : Array Int) :
    K2Key.hashK a = NativeKernel.VoronoiK2.K2Key.hashK a := rfl

private theorem nk_arrayInt_beq (a b : Array Int) :
    K2Key.beqK a b = NativeKernel.VoronoiK2.K2Key.beqK a b := by
  change (a.size == b.size && DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allIdx a.size _) =
         (a.size == b.size && NativeKernel.IntStream.allIdx a.size _)
  rw [nk_allIdx_eq]

private theorem nk_nat_hash (n : Nat) :
    K2Key.hashK n = NativeKernel.VoronoiK2.K2Key.hashK n := rfl

private theorem nk_nat_beq (a b : Nat) :
    K2Key.beqK a b = NativeKernel.VoronoiK2.K2Key.beqK a b := rfl

/-- Exact bijection `NativeKernel.VoronoiK2.FaceKey` → `Bridges.CyclicDPOnline.FaceKey`. -/
@[inline] def trFaceKey (k : NativeKernel.VoronoiK2.FaceKey) : FaceKey :=
  ⟨k.den, k.p0, k.l0, k.m0, k.p1, k.l1, k.m1, k.p2, k.l2, k.m2⟩

/-- Exact bijection `NativeKernel.VoronoiK2.BndKeyRat` → `Bridges.SectorDPOnline.BndKeyRat`. -/
@[inline] def trBndKeyRat (k : NativeKernel.VoronoiK2.BndKeyRat) : BndKeyRat :=
  ⟨k.L, k.pi, k.pj, k.lx, k.le, k.p1i, k.p1j, k.p2i, k.p2j, k.isCut⟩

/-- Exact bijection `NativeKernel.VoronoiK2.K2Stats` → `Bridges.CyclicDPOnline.K2Stats`. -/
@[inline] def trK2Stats (s : NativeKernel.VoronoiK2.K2Stats) : K2Stats :=
  ⟨s.faceTot, s.faceMiss, s.ordTot, s.ordMiss, s.adjTot, s.adjMiss,
   s.cutTot, s.cutMiss, s.s64Fallbacks⟩

/-- Projection `NativeKernel.VoronoiK2.K2Memo` → `Bridges.SectorDPOnline.K2Memo302`
(forgetting the `bndsInt` map unused by two-sector DP). -/
@[inline] def trK2Memo (m : NativeKernel.VoronoiK2.K2Memo) : K2Memo302 :=
  ⟨mapK2Map trFaceKey id m.faces, mapK2Map trBndKeyRat id m.bndsRat, trK2Stats m.stats⟩

private theorem nk_hashInt64Mix_eq (h : UInt64) (x : Int) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix h x = NativeKernel.VoronoiK2.hashInt64Mix h x := rfl

private theorem nk_hashRatMix_eq (h : UInt64) (q : Rat) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.hashRatMix h q = NativeKernel.VoronoiK2.hashRatMix h q := rfl

private theorem trFaceKey_hash (k : NativeKernel.VoronoiK2.FaceKey) :
    K2Key.hashK (trFaceKey k) = NativeKernel.VoronoiK2.K2Key.hashK k := by
  simp only [K2Key.hashK, NativeKernel.VoronoiK2.K2Key.hashK, trFaceKey, nk_hashInt64Mix_eq]

private theorem trFaceKey_beq (a b : NativeKernel.VoronoiK2.FaceKey) :
    K2Key.beqK (trFaceKey a) (trFaceKey b) = NativeKernel.VoronoiK2.K2Key.beqK a b := rfl

private theorem trBndKeyRat_hash (k : NativeKernel.VoronoiK2.BndKeyRat) :
    K2Key.hashK (trBndKeyRat k) = NativeKernel.VoronoiK2.K2Key.hashK k := by
  simp only [K2Key.hashK, NativeKernel.VoronoiK2.K2Key.hashK, trBndKeyRat, nk_hashRatMix_eq]
  rfl

private theorem trBndKeyRat_beq (a b : NativeKernel.VoronoiK2.BndKeyRat) :
    K2Key.beqK (trBndKeyRat a) (trBndKeyRat b) = NativeKernel.VoronoiK2.K2Key.beqK a b := rfl

private theorem trK2Memo_empty (fCap bCap : Nat) :
    trK2Memo (NativeKernel.VoronoiK2.K2Memo.empty fCap bCap) = K2Memo302.empty fCap bCap := by
  unfold trK2Memo NativeKernel.VoronoiK2.K2Memo.empty K2Memo302.empty
  rw [mapK2Map_empty, mapK2Map_empty]; rfl

theorem nk_getOrEvalFace_eq (hSound : VoronoiK2SectorSound)
    (memo : NativeKernel.VoronoiK2.K2Memo) (k : NativeKernel.VoronoiK2.FaceKey) (tolRaw : Int) :
    (trK2Memo memo).getOrEvalFace (toOnlineK2Oracle hSound) (trFaceKey k) tolRaw =
      (memo.getOrEvalFace k tolRaw).map (fun (v, m') => (v, trK2Memo m')) := by
  unfold K2Memo302.getOrEvalFace NativeKernel.VoronoiK2.K2Memo.getOrEvalFace
  dsimp only [trK2Memo]
  rw [mapK2Map_find? trFaceKey id trFaceKey_hash trFaceKey_beq]
  cases hf : memo.faces.find? k with
  | some v => rfl
  | none =>
    dsimp only [Option.map, toOnlineK2Oracle]
    have hsp : toNKFaceSpec (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.faceSpecOfKey (trFaceKey k)) =
        NativeKernel.VoronoiK2.faceSpecOfKey k := rfl
    rw [hsp]
    cases he : NativeKernel.VoronoiK2.evalFaceUpperOnline (NativeKernel.VoronoiK2.faceSpecOfKey k) tolRaw with
    | none => rfl
    | some p =>
      rcases p with ⟨v, fb⟩
      dsimp only [Option.map, trK2Memo]
      have hins : (mapK2Map trFaceKey id memo.faces).insert (trFaceKey k) v =
          mapK2Map trFaceKey id (memo.faces.insert k v) :=
        mapK2Map_insert trFaceKey id trFaceKey_hash trFaceKey_beq memo.faces k v
      rw [hins]; rfl

theorem nk_getOrEvalBndRat_eq (hSound : VoronoiK2SectorSound)
    (memo : NativeKernel.VoronoiK2.K2Memo) (uNum uDen : Int)
    (k : NativeKernel.VoronoiK2.BndKeyRat) (tolOrd tolCut : Int) :
    (trK2Memo memo).getOrEvalBndRat (toOnlineK2Oracle hSound) uNum uDen (trBndKeyRat k) tolOrd tolCut =
      (memo.getOrEvalBndRat uNum uDen k tolOrd tolCut).map (fun (v, m') => (v, trK2Memo m')) := by
  unfold K2Memo302.getOrEvalBndRat NativeKernel.VoronoiK2.K2Memo.getOrEvalBndRat
  dsimp only [trK2Memo]
  rw [mapK2Map_find? trBndKeyRat id trBndKeyRat_hash trBndKeyRat_beq]
  cases hf : memo.bndsRat.find? k with
  | some v =>
    cases hk : k.isCut <;> simp [trBndKeyRat, hk, trK2Stats]
  | none =>
    dsimp only [Option.map, toOnlineK2Oracle]
    have hsp : toNKBoundarySpec (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.bndSpecOfRatKey uNum uDen (trBndKeyRat k)) =
        NativeKernel.VoronoiK2.bndSpecOfRatKey uNum uDen k := rfl
    have hcut : (trBndKeyRat k).isCut = k.isCut := rfl
    rw [hsp, hcut]
    cases he : NativeKernel.VoronoiK2.evalBoundaryUpperOnline
        (NativeKernel.VoronoiK2.bndSpecOfRatKey uNum uDen k) (if k.isCut then tolCut else tolOrd) with
    | none => rfl
    | some p =>
      rcases p with ⟨v, fb⟩
      dsimp only [Option.map, trK2Memo]
      have hins : (mapK2Map trBndKeyRat id memo.bndsRat).insert (trBndKeyRat k) v =
          mapK2Map trBndKeyRat id (memo.bndsRat.insert k v) :=
        mapK2Map_insert trBndKeyRat id trBndKeyRat_hash trBndKeyRat_beq memo.bndsRat k v
      rw [hins]
      cases hk : k.isCut <;> simp [trK2Stats]

/-! ## Section 3: Exact `VoronoiK3B` Struct Bijections, Decoders, & `checkD2BucketDP` Parity -/

@[inline] def trD2Bucket (b : NativeKernel.VoronoiK3B.D2Bucket) : D2Bucket :=
  ⟨b.a0, b.a1, b.L0, b.L1, b.gX, b.gY⟩

@[inline] def ofD2Bucket (b : D2Bucket) : NativeKernel.VoronoiK3B.D2Bucket :=
  ⟨b.a0, b.a1, b.L0, b.L1, b.gX, b.gY⟩

@[inline] def trD2Eq8Row (r : NativeKernel.VoronoiK3B.D2Eq8Row) : D2Eq8Row :=
  ⟨r.k, r.aNum, r.b0Num, r.cNum, r.dLoRaw, r.dHiRaw, r.depth⟩

@[inline] def ofD2Eq8Row (r : D2Eq8Row) : NativeKernel.VoronoiK3B.D2Eq8Row :=
  ⟨r.k, r.aNum, r.b0Num, r.cNum, r.dLoRaw, r.dHiRaw, r.depth⟩

@[inline] def trD2GamEntry (g : NativeKernel.VoronoiK3B.D2GamEntry) : D2GamEntry :=
  ⟨g.bktIdx, g.uX, g.uY, g.side, g.k, g.wa100, g.wb100, g.wc100, g.wd100, g.gInt⟩

@[inline] def trD2BlockKind : NativeKernel.VoronoiK3B.D2BlockKind → D2BlockKind
  | .c2 => .c2
  | .c4 => .c4
  | .c6 d => .c6 d

@[inline] def trD2NodeFlux (n : NativeKernel.VoronoiK3B.D2NodeFlux) : D2NodeFlux :=
  ⟨n.eCur, n.hasH3, n.fluxVec⟩

@[inline] def trD2CutOption (c : NativeKernel.VoronoiK3B.D2CutOption) : D2CutOption :=
  ⟨c.ordFaceIdx, c.ordBndIdx, c.cutFaceIdx, c.cutBndIdx⟩

@[inline] def trD2SectorTrans (t : NativeKernel.VoronoiK3B.D2SectorTrans) : D2SectorTrans :=
  ⟨t.src, t.dst, trD2BlockKind t.blockKind, t.faceIdxs, t.bndIdxs,
   t.cutOpts.map trD2CutOption, t.piAngleNum, t.fluxDelta⟩

@[inline] def trD2EndpointFan (f : NativeKernel.VoronoiK3B.D2EndpointFan) : D2EndpointFan :=
  ⟨f.faceIdxs, f.bndIdxs, f.cutOpts.map trD2CutOption, f.fluxDelta⟩

@[inline] def trD2JoinSpec (j : NativeKernel.VoronoiK3B.D2JoinSpec) : D2JoinSpec :=
  ⟨j.end0, j.end1, j.fanXIdx, j.fanYIdx⟩

@[inline] def trD2TableEntry (t : NativeKernel.VoronoiK3B.D2TableEntry) : D2TableEntry :=
  ⟨t.motherId, t.delta⟩

@[inline] def trD2BucketDP (b : NativeKernel.VoronoiK3B.D2BucketDP) : D2BucketDP :=
  ⟨trD2Bucket b.bucket, b.eTot, b.portGe3, b.tableEntryId, b.baseFaceIdxs,
   b.basePiAngleNum, b.baseB0Raw, b.baseFlux,
   b.sec0Nodes.map trD2NodeFlux, b.sec0Trans.map trD2SectorTrans,
   b.sec1Nodes.map trD2NodeFlux, b.sec1Trans.map trD2SectorTrans,
   b.fansX.map trD2EndpointFan, b.fansY.map trD2EndpointFan,
   b.joins.map trD2JoinSpec⟩

@[inline] def trD2BundleCert (c : NativeKernel.VoronoiK3B.D2BundleCert) : D2BundleCert :=
  ⟨c.nTarget, c.B, c.K, c.den, c.eqDen, c.gMaxCore, c.gMaxTip, c.gMinMax,
   c.allowC4, c.allowC6, c.e1Flag, c.flags, c.exclBkts.map trD2Bucket,
   c.eq8Rows.map trD2Eq8Row, c.gamEntries.map trD2GamEntry,
   c.motherTables, c.tableEntries.map trD2TableEntry,
   c.faceBounds, c.bndOrdBounds, c.bndCutBounds, c.bucketDPs.map trD2BucketDP⟩

@[inline] def trV302 (v : NativeKernel.VoronoiK3B.V302) : V302 := ⟨v.tag, v.a⟩
@[inline] def trE302 (e : NativeKernel.VoronoiK3B.E302) : E302 := ⟨e.tag, e.sub, trV302 e.v0, trV302 e.v1⟩
@[inline] def trIE302 (k : NativeKernel.VoronoiK3B.IE302) : IE302 :=
  ⟨k.tag, k.isSec, k.sjt, k.vs.map trV302, k.gs, k.diag, k.suf⟩
@[inline] def trCorner302 (c : NativeKernel.VoronoiK3B.Corner302) : Corner302 :=
  ⟨trV302 c.v, c.ek.map trE302, c.sgn, c.ie, c.ies⟩
@[inline] def trFSpecKey302 (f : NativeKernel.VoronoiK3B.FSpecKey302) : FSpecKey302 :=
  ⟨f.ft, trCorner302 f.c0, trCorner302 f.c1, trCorner302 f.c2, f.gl⟩
@[inline] def trBSpecKey302 (b : NativeKernel.VoronoiK3B.BSpecKey302) : BSpecKey302 :=
  ⟨trV302 b.ou, trV302 b.ov, trE302 b.ekOO, b.gL, b.gf1i, b.gf1j, b.isCut⟩

@[inline] def trK302FullHdr (h : NativeKernel.VoronoiK3B.K302FullHdr) : K302FullHdr :=
  ⟨h.tag, h.nTarget, h.B, h.K, h.d, h.uNum, h.uDen, h.den, h.eqDen,
   h.gmc, h.gmt, h.gmm, h.ac4, h.ac6, h.e1f, h.zm, h.fc200, h.flags⟩

@[inline] def trK302FullMother (m : NativeKernel.VoronoiK3B.K302FullMother) : K302FullMother :=
  ⟨m.L, m.p, m.lx, m.le, m.f1, m.f2, m.ilx, m.ile, m.ilam⟩

@[inline] def trK302FullTE (t : NativeKernel.VoronoiK3B.K302FullTE) : K302FullTE :=
  ⟨t.mid, t.dL, t.dp, t.dlx, t.dle, t.df1, t.df2, t.dilx, t.dile, t.dilam⟩

@[inline] def trK302FullCert (c : NativeKernel.VoronoiK3B.K302FullCert) : K302FullCert :=
  ⟨trK302FullHdr c.hd, c.aPairs, c.activeBkts.map trD2Bucket, c.exclBkts.map trD2Bucket,
   c.eq8Rows.map trD2Eq8Row, c.gamEntries.map trD2GamEntry,
   c.mothers.map trK302FullMother, c.tEnts.map trK302FullTE, c.bktTid⟩

@[inline] def trGamMeta302 (g : NativeKernel.VoronoiK3B.GamMeta302) : GamMeta302 :=
  ⟨g.bi, g.uX, g.uY, g.side, g.k, g.Ak, g.B0k, g.ck, g.wa, g.wb, g.wc, g.wd, g.gInt⟩

@[inline] def trSig302 (s : NativeKernel.VoronoiK3B.Sig302) : Sig302 :=
  ⟨s.xb, s.g, s.tp, s.sjt, s.pt⟩

@[inline] def trD2NdKey2 (k : NativeKernel.VoronoiK3B.D2NdKey2) : D2NdKey2 :=
  ⟨k.stepT, k.kind, k.lCur, k.eCur, trSig302 k.sig, k.prevOId, k.prevG,
   k.foG, k.foT, k.oLeftG, k.oLeftT, k.h3⟩

@[inline] def trD2RawTrans (t : NativeKernel.VoronoiK3B.D2RawTrans) : D2RawTrans :=
  ⟨t.src, t.dst, trD2BlockKind t.bk, t.fs, t.bs, t.cs.map trD2CutOption,
   t.ies, t.svsP.map trV302, t.de⟩

@[inline] def trD2RawFan (f : NativeKernel.VoronoiK3B.D2RawFan) : D2RawFan :=
  ⟨f.fs, f.bs, f.cs.map trD2CutOption⟩

@[inline] def trD2BuiltBkt (b : NativeKernel.VoronoiK3B.D2BuiltBkt) : D2BuiltBkt :=
  ⟨b.bi, trD2Bucket b.bkt, b.eTot, b.portGe3, trV302 b.d0, trV302 b.d1,
   trV302 b.svX, trV302 b.svY, b.fSddX, b.fSddY,
   b.sec0Nodes.map trD2NdKey2, b.sec0Trans.map trD2RawTrans,
   b.sec1Nodes.map trD2NdKey2, b.sec1Trans.map trD2RawTrans,
   b.sec0Ends, b.sec1Ends, b.fansX.map trD2RawFan, b.fansY.map trD2RawFan,
   b.joins.map trD2JoinSpec⟩

@[inline] def trD2BuilderState (s : NativeKernel.VoronoiK3B.D2BuilderState) : D2BuilderState :=
  ⟨mapK2Map trIE302 id s.ieMap, s.ieList.map trIE302,
   mapK2Map trFSpecKey302 id s.fMap, s.fList.map trFSpecKey302,
   mapK2Map trBSpecKey302 id s.bMap, s.bList.map trBSpecKey302,
   s.secTag, s.xySplitReq, s.tieC6Ie, s.keepO3Gb, s.hasH3, s.e1Flag, s.forbidC200, s.mFrac⟩

private theorem trV302_inj : Function.Injective trV302 := by
  intro a b h; cases a; cases b; simp [trV302] at h; rcases h with ⟨rfl, rfl⟩; rfl

private theorem trE302_inj : Function.Injective trE302 := by
  intro a b h; cases a; cases b; simp [trE302] at h
  rcases h with ⟨rfl, rfl, h1, h2⟩
  rw [trV302_inj h1, trV302_inj h2]

private theorem trIE302_inj : Function.Injective trIE302 := by
  intro a b h; cases a; cases b; simp [trIE302] at h
  rcases h with ⟨rfl, rfl, rfl, hv, rfl, rfl, rfl⟩
  rw [List.map_injective_iff.mpr trV302_inj hv]

private theorem trCorner302_inj : Function.Injective trCorner302 := by
  intro a b h; cases a; cases b; simp [trCorner302] at h
  rcases h with ⟨hv, hek, rfl, rfl, rfl⟩
  rw [trV302_inj hv, Option.map_injective trE302_inj hek]

private theorem trFSpecKey302_inj : Function.Injective trFSpecKey302 := by
  intro a b h; cases a; cases b; simp [trFSpecKey302] at h
  rcases h with ⟨rfl, h0, h1, h2, rfl⟩
  rw [trCorner302_inj h0, trCorner302_inj h1, trCorner302_inj h2]

private theorem trBSpecKey302_inj : Function.Injective trBSpecKey302 := by
  intro a b h; cases a; cases b; simp [trBSpecKey302] at h
  rcases h with ⟨h0, h1, h2, rfl, rfl, rfl, rfl⟩
  rw [trV302_inj h0, trV302_inj h1, trE302_inj h2]

private theorem trSig302_inj : Function.Injective trSig302 := by
  intro a b h; cases a; cases b; simp [trSig302] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl

private theorem trD2NdKey2_inj : Function.Injective trD2NdKey2 := by
  intro a b h; cases a; cases b; simp [trD2NdKey2] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [trSig302_inj hs]

private theorem trV302_cmp (u v : NativeKernel.VoronoiK3B.V302) :
    V302.cmp (trV302 u) (trV302 v) = NativeKernel.VoronoiK3B.V302.cmp u v := by
  unfold V302.cmp NativeKernel.VoronoiK3B.V302.cmp trV302
  dsimp only
  rw [nk_cmpIntList_eq]; rfl

private theorem trE302_cmp (x y : NativeKernel.VoronoiK3B.E302) :
    E302.cmp (trE302 x) (trE302 y) = NativeKernel.VoronoiK3B.E302.cmp x y := by
  unfold E302.cmp NativeKernel.VoronoiK3B.E302.cmp trE302
  dsimp only
  rw [trV302_cmp, trV302_cmp]; rfl

private theorem trCorner302_cmp (a b : NativeKernel.VoronoiK3B.Corner302) :
    Corner302.cmp (trCorner302 a) (trCorner302 b) = NativeKernel.VoronoiK3B.Corner302.cmp a b := by
  unfold Corner302.cmp NativeKernel.VoronoiK3B.Corner302.cmp trCorner302
  dsimp only
  rw [trV302_cmp]
  have hopt : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.cmpOptE302 (a.ek.map trE302) (b.ek.map trE302) =
      NativeKernel.VoronoiK3B.cmpOptE302 a.ek b.ek := by
    cases a.ek <;> cases b.ek <;> simp [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.cmpOptE302,
      NativeKernel.VoronoiK3B.cmpOptE302, trE302_cmp]
  rw [hopt]; rfl

private theorem trV302_hashV (h : UInt64) (v : NativeKernel.VoronoiK3B.V302) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.hashV302 h (trV302 v) = NativeKernel.VoronoiK3B.hashV302 h v := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.hashV302 NativeKernel.VoronoiK3B.hashV302 trV302
  dsimp only
  have hfn : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix = NativeKernel.VoronoiK2.hashInt64Mix :=
    funext fun a => funext fun b => nk_hashInt64Mix_eq a b
  rw [hfn]

private theorem trV302_hash (v : NativeKernel.VoronoiK3B.V302) :
    K2Key.hashK (trV302 v) = NativeKernel.VoronoiK2.K2Key.hashK v :=
  trV302_hashV 14695981039346656037 v

private theorem trV302_beq (a b : NativeKernel.VoronoiK3B.V302) :
    K2Key.beqK (trV302 a) (trV302 b) = NativeKernel.VoronoiK2.K2Key.beqK a b := by
  change (trV302 a == trV302 b) = (a == b)
  rw [Bool.eq_iff_iff]; simp [trV302_inj.eq_iff]

private theorem trE302_hash (e : NativeKernel.VoronoiK3B.E302) :
    K2Key.hashK (trE302 e) = NativeKernel.VoronoiK2.K2Key.hashK e := by
  change DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.hashV302 (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.hashV302 _ (trV302 e.v0)) (trV302 e.v1) =
    NativeKernel.VoronoiK3B.hashV302 (NativeKernel.VoronoiK3B.hashV302 _ e.v0) e.v1
  rw [trV302_hashV, trV302_hashV]; rfl

private theorem trE302_beq (a b : NativeKernel.VoronoiK3B.E302) :
    K2Key.beqK (trE302 a) (trE302 b) = NativeKernel.VoronoiK2.K2Key.beqK a b := by
  change (trE302 a == trE302 b) = (a == b)
  rw [Bool.eq_iff_iff]; simp [trE302_inj.eq_iff]

private theorem trIE302_hash (k : NativeKernel.VoronoiK3B.IE302) :
    K2Key.hashK (trIE302 k) = NativeKernel.VoronoiK2.K2Key.hashK k := by
  have hf : ∀ (vs : List NativeKernel.VoronoiK3B.V302) (h : UInt64),
      (vs.map trV302).foldl DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.hashV302 h =
        vs.foldl NativeKernel.VoronoiK3B.hashV302 h := by
    intro vs; induction vs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro h; simp only [List.map_cons, List.foldl_cons, trV302_hashV]; exact ih _
  have hfn : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix = NativeKernel.VoronoiK2.hashInt64Mix :=
    funext fun a => funext fun b => nk_hashInt64Mix_eq a b
  dsimp only [K2Key.hashK, NativeKernel.VoronoiK2.K2Key.hashK, trIE302]
  rw [hf, hfn]

private theorem trIE302_beq (a b : NativeKernel.VoronoiK3B.IE302) :
    K2Key.beqK (trIE302 a) (trIE302 b) = NativeKernel.VoronoiK2.K2Key.beqK a b := by
  change (trIE302 a == trIE302 b) = (a == b)
  rw [Bool.eq_iff_iff]; simp [trIE302_inj.eq_iff]

private theorem trFSpecKey302_hash (f : NativeKernel.VoronoiK3B.FSpecKey302) :
    K2Key.hashK (trFSpecKey302 f) = NativeKernel.VoronoiK2.K2Key.hashK f := by
  have hc : ∀ (h : UInt64) (c : NativeKernel.VoronoiK3B.Corner302),
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.hashCorner302 h (trCorner302 c) =
        NativeKernel.VoronoiK3B.hashCorner302 h c := by
    intro h c
    unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.hashCorner302 NativeKernel.VoronoiK3B.hashCorner302 trCorner302
    dsimp only
    rw [trV302_hashV]
    cases c.ek with
    | none => rfl
    | some e =>
      dsimp only [Option.map, trE302]
      rw [trV302_hashV, trV302_hashV]; rfl
  have hfn1 : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix = NativeKernel.VoronoiK2.hashInt64Mix :=
    funext fun a => funext fun b => nk_hashInt64Mix_eq a b
  have hfn2 : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.hashRatMix = NativeKernel.VoronoiK2.hashRatMix :=
    funext fun a => funext fun b => nk_hashRatMix_eq a b
  dsimp only [K2Key.hashK, NativeKernel.VoronoiK2.K2Key.hashK, trFSpecKey302]
  rw [hc, hc, hc, hfn1, hfn2]

private theorem trFSpecKey302_beq (a b : NativeKernel.VoronoiK3B.FSpecKey302) :
    K2Key.beqK (trFSpecKey302 a) (trFSpecKey302 b) = NativeKernel.VoronoiK2.K2Key.beqK a b := by
  change (trFSpecKey302 a == trFSpecKey302 b) = (a == b)
  rw [Bool.eq_iff_iff]; simp [trFSpecKey302_inj.eq_iff]

private theorem trBSpecKey302_hash (b : NativeKernel.VoronoiK3B.BSpecKey302) :
    K2Key.hashK (trBSpecKey302 b) = NativeKernel.VoronoiK2.K2Key.hashK b := by
  have hfn1 : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix = NativeKernel.VoronoiK2.hashInt64Mix :=
    funext fun a => funext fun b => nk_hashInt64Mix_eq a b
  have hfn2 : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.hashRatMix = NativeKernel.VoronoiK2.hashRatMix :=
    funext fun a => funext fun b => nk_hashRatMix_eq a b
  dsimp only [K2Key.hashK, NativeKernel.VoronoiK2.K2Key.hashK, trBSpecKey302, trE302]
  rw [trV302_hashV, trV302_hashV, trV302_hashV, trV302_hashV, hfn1, hfn2]; rfl

private theorem trBSpecKey302_beq (a b : NativeKernel.VoronoiK3B.BSpecKey302) :
    K2Key.beqK (trBSpecKey302 a) (trBSpecKey302 b) = NativeKernel.VoronoiK2.K2Key.beqK a b := by
  change (trBSpecKey302 a == trBSpecKey302 b) = (a == b)
  rw [Bool.eq_iff_iff]; simp [trBSpecKey302_inj.eq_iff]

private theorem trD2NdKey2_hash (k : NativeKernel.VoronoiK3B.D2NdKey2) :
    K2Key.hashK (trD2NdKey2 k) = NativeKernel.VoronoiK2.K2Key.hashK k := by
  have hfn1 : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix = NativeKernel.VoronoiK2.hashInt64Mix :=
    funext fun a => funext fun b => nk_hashInt64Mix_eq a b
  dsimp only [K2Key.hashK, NativeKernel.VoronoiK2.K2Key.hashK, trD2NdKey2, trSig302]
  rw [hfn1]; rfl

private theorem trD2NdKey2_beq (a b : NativeKernel.VoronoiK3B.D2NdKey2) :
    K2Key.beqK (trD2NdKey2 a) (trD2NdKey2 b) = NativeKernel.VoronoiK2.K2Key.beqK a b := by
  change (trD2NdKey2 a == trD2NdKey2 b) = (a == b)
  rw [Bool.eq_iff_iff]; simp [trD2NdKey2_inj.eq_iff]

/-! ### Decoder & Enumerator Parity -/

private theorem option_bind_map {α β γ : Type} (o : Option α) (f : α → Option β) (g : β → γ) :
    (o.bind f).map g = o.bind (fun x => (f x).map g) := by
  cases o <;> rfl

private theorem nk_decodeD2Bucket_eq (data : Array Int) (pos : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.decodeD2Bucket data pos =
      (NativeKernel.VoronoiK3B.decodeD2Bucket data pos).map (fun (b, p) => (trD2Bucket b, p)) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.decodeD2Bucket NativeKernel.VoronoiK3B.decodeD2Bucket
  simp only [nk_readNat_eq, Bind.bind, option_bind_map, Option.map_some]; rfl

private theorem nk_decodeD2Eq8Row_eq (data : Array Int) (pos : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.decodeD2Eq8Row data pos =
      (NativeKernel.VoronoiK3B.decodeD2Eq8Row data pos).map (fun (r, p) => (trD2Eq8Row r, p)) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.decodeD2Eq8Row NativeKernel.VoronoiK3B.decodeD2Eq8Row
  simp only [nk_readNat_eq, nk_readInt_eq, Bind.bind, option_bind_map, Option.map_some]; rfl

private theorem option_bind_map_eq {α β γ : Type} (o : Option α)
    (f1 : α → Option β) (f2 : α → Option γ) (g : β → γ)
    (h : ∀ x, f2 x = (f1 x).map g) :
    o.bind f2 = (o.bind f1).map g := by
  cases o with
  | none => rfl
  | some x => exact h x

private theorem option_map_bind_eq {α α' β γ : Type} (o : Option α) (h : α → α')
    (f1 : α → Option β) (f2 : α' → Option γ) (g : β → γ)
    (hf : ∀ x, f2 (h x) = (f1 x).map g) :
    (o.map h).bind f2 = (o.bind f1).map g := by
  cases o with
  | none => rfl
  | some x => exact hf x

private theorem nk_decodeD2GamEntry_eq (data : Array Int) (pos : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.decodeD2GamEntry data pos =
      (NativeKernel.VoronoiK3B.decodeD2GamEntry data pos).map (fun (g, p) => (trD2GamEntry g, p)) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.decodeD2GamEntry NativeKernel.VoronoiK3B.decodeD2GamEntry
  simp only [nk_readNat_eq, nk_readInt_eq, Bind.bind]
  repeat (apply option_bind_map_eq; intro _)
  rfl

private theorem nk_decodeK302FullHdr_eq (data : Array Int) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.decodeK302FullHdr data =
      (NativeKernel.VoronoiK3B.decodeK302FullHdr data).map (fun (h, p) => (trK302FullHdr h, p)) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.decodeK302FullHdr NativeKernel.VoronoiK3B.decodeK302FullHdr
  have hn : NativeKernel.IntStream.readNat = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNat :=
    funext fun _ => funext fun _ => rfl
  have hi : NativeKernel.IntStream.readInt = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readInt :=
    funext fun _ => funext fun _ => rfl
  have hb : NativeKernel.IntStream.readBool = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readBool :=
    funext fun _ => funext fun _ => rfl
  rw [hn, hi, hb]
  change (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNat data 0).bind _ =
    Option.map _ ((DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNat data 0).bind _)
  repeat (apply option_bind_map_eq; intro _)
  rfl

private theorem nk_decodeK302FullMother_eq (data : Array Int) (pos : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.decodeK302FullMother data pos =
      (NativeKernel.VoronoiK3B.decodeK302FullMother data pos).map
        (fun (m, p) => (trK302FullMother m, p)) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.decodeK302FullMother NativeKernel.VoronoiK3B.decodeK302FullMother
  have hri : ∀ d p, NativeKernel.IntStream.readIntArray d p = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readIntArray d p :=
    nk_readArray_eq _ _ (fun _ _ => rfl)
  simp only [nk_readInt_eq, hri, Bind.bind]
  repeat (apply option_bind_map_eq; intro _)
  rfl

private theorem nk_decodeK302FullTE_eq (data : Array Int) (pos : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.decodeK302FullTE data pos =
      (NativeKernel.VoronoiK3B.decodeK302FullTE data pos).map
        (fun (t, p) => (trK302FullTE t, p)) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.decodeK302FullTE NativeKernel.VoronoiK3B.decodeK302FullTE
  have hrl : ∀ d p, NativeKernel.IntStream.readList NativeKernel.IntStream.readNatIntPair d p =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readList DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNatIntPair d p :=
    nk_readList_eq _ _ (fun _ _ => rfl)
  simp only [nk_readNat_eq, nk_readInt_eq, hrl, Bind.bind]
  repeat (apply option_bind_map_eq; intro _)
  rfl

theorem nk_decodeK302FullCert_eq (data : Array Int) :
    decodeK302FullCert data =
      (NativeKernel.VoronoiK3B.decodeK302FullCert data).map trK302FullCert := by
  unfold decodeK302FullCert NativeKernel.VoronoiK3B.decodeK302FullCert
  rw [nk_decodeK302FullHdr_eq]
  simp only [Bind.bind]
  apply option_map_bind_eq; intro ⟨hd, p0⟩
  dsimp only [trK302FullHdr]
  by_cases htag : (hd.tag != 302) = true
  · simp [htag]
  · simp only [htag, Bool.false_eq_true, ↓reduceIte]
    have hap : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readArray DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNatPair data p0 =
        NativeKernel.IntStream.readArray NativeKernel.IntStream.readNatPair data p0 :=
      (nk_readArray_eq NativeKernel.IntStream.readNatPair
        DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNatPair (fun _ _ => rfl) data p0).symm
    rw [hap]; apply option_bind_map_eq; intro ⟨aPairs, p1⟩
    rw [nk_readArray_map trD2Bucket _ _ nk_decodeD2Bucket_eq data p1]
    apply option_map_bind_eq; intro ⟨activeBkts, p2⟩
    rw [nk_readList_map trD2Bucket _ _ nk_decodeD2Bucket_eq data p2]
    apply option_map_bind_eq; intro ⟨exclBkts, p3⟩
    rw [nk_readArray_map trD2Eq8Row _ _ nk_decodeD2Eq8Row_eq data p3]
    apply option_map_bind_eq; intro ⟨eq8Rows, p4⟩
    rw [nk_readArray_map trD2GamEntry _ _ nk_decodeD2GamEntry_eq data p4]
    apply option_map_bind_eq; intro ⟨gamEntries, p5⟩
    rw [nk_readArray_map trK302FullMother _ _ nk_decodeK302FullMother_eq data p5]
    apply option_map_bind_eq; intro ⟨mothers, p6⟩
    rw [nk_readArray_map trK302FullTE _ _ nk_decodeK302FullTE_eq data p6]
    apply option_map_bind_eq; intro ⟨tEnts, p7⟩
    have hrn : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNatArray data p7 =
        NativeKernel.IntStream.readNatArray data p7 :=
      (nk_readArray_eq NativeKernel.IntStream.readNat
        DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNat (fun _ _ => rfl) data p7).symm
    rw [hrn]; apply option_bind_map_eq; intro ⟨bktTid, p8⟩
    split_ifs <;> rfl

private theorem nk_eFeasibleOnSector_eq (e a : Nat) (ac4 ac6 : Bool) :
    NativeKernel.VoronoiK3B.eFeasibleOnSector e a ac4 ac6 =
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.eFeasibleOnSectorArr e a ac4 ac6 := by
  unfold NativeKernel.VoronoiK3B.eFeasibleOnSector DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.eFeasibleOnSectorArr
  rw [nk_anyIdx_eq]

private theorem nk_bucketFeasibleE_eq (a0 a1 L0 L1 gX gY eTot gmc gmt gmm : Nat) (ac4 ac6 : Bool) :
    NativeKernel.VoronoiK3B.bucketFeasibleE a0 a1 L0 L1 gX gY eTot gmc gmt gmm ac4 ac6 =
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.bucketFeasibleEArr a0 a1 L0 L1 gX gY eTot gmc gmt gmm ac4 ac6 := by
  unfold NativeKernel.VoronoiK3B.bucketFeasibleE DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.bucketFeasibleEArr
  rw [nk_anyIdx_eq]
  congr 1; funext e0
  dsimp only
  rw [nk_eFeasibleOnSector_eq, nk_eFeasibleOnSector_eq]

private theorem nk_enumL0Loop_eq (a0 a1 gX gY rem eTot gmc gmt gmm : Nat) (ac4 ac6 : Bool)
    (L0 : Nat) (acc : Array NativeKernel.VoronoiK3B.D2Bucket) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumL0LoopArr a0 a1 gX gY rem eTot gmc gmt gmm ac4 ac6 L0 (acc.map trD2Bucket) =
      (NativeKernel.VoronoiK3B.enumL0Loop a0 a1 gX gY rem eTot gmc gmt gmm ac4 ac6 L0 acc).map trD2Bucket := by
  induction hn : rem + 1 - L0 generalizing L0 acc with
  | zero =>
    have hgt : ¬(L0 ≤ rem) := by omega
    rw [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumL0LoopArr, NativeKernel.VoronoiK3B.enumL0Loop]
    simp [hgt]
  | succ k ih =>
    have hle : L0 ≤ rem := by omega
    rw [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumL0LoopArr, NativeKernel.VoronoiK3B.enumL0Loop]
    simp only [hle, ↓reduceIte]
    have hbf : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.bucketFeasibleEArr a0 a1 L0 (rem - L0) gX gY eTot gmc gmt gmm ac4 ac6 =
        NativeKernel.VoronoiK3B.bucketFeasibleE a0 a1 L0 (rem - L0) gX gY eTot gmc gmt gmm ac4 ac6 :=
      (nk_bucketFeasibleE_eq a0 a1 L0 (rem - L0) gX gY eTot gmc gmt gmm ac4 ac6).symm
    by_cases h1 : (a0 == a1 && gX == gY && L0 > rem - L0) = true
    · simp only [h1, ↓reduceIte]; exact ih (L0 + 1) acc (by omega)
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      rw [hbf]
      by_cases h2 : NativeKernel.VoronoiK3B.bucketFeasibleE a0 a1 L0 (rem - L0) gX gY eTot gmc gmt gmm ac4 ac6 = true
      · simp only [h2, ↓reduceIte]
        have hp : (acc.map trD2Bucket).push ⟨a0, a1, L0, rem - L0, gX, gY⟩ =
            (acc.push ⟨a0, a1, L0, rem - L0, gX, gY⟩).map trD2Bucket := by simp [trD2Bucket]
        rw [hp]; exact ih (L0 + 1) _ (by omega)
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact ih (L0 + 1) acc (by omega)

private theorem nk_enumGYLoop_eq (a0 a1 gX B0 eTot gmc gmt gmm : Nat) (ac4 ac6 : Bool)
    (gY : Nat) (acc : Array NativeKernel.VoronoiK3B.D2Bucket) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumGYLoopArr a0 a1 gX B0 eTot gmc gmt gmm ac4 ac6 gY (acc.map trD2Bucket) =
      (NativeKernel.VoronoiK3B.enumGYLoop a0 a1 gX B0 eTot gmc gmt gmm ac4 ac6 gY acc).map trD2Bucket := by
  induction hn : gmc + 1 - gY generalizing gY acc with
  | zero =>
    have hgt : ¬(gY ≤ gmc) := by omega
    rw [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumGYLoopArr, NativeKernel.VoronoiK3B.enumGYLoop]; simp [hgt]
  | succ k ih =>
    have hle : gY ≤ gmc := by omega
    rw [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumGYLoopArr, NativeKernel.VoronoiK3B.enumGYLoop]
    simp only [hle, ↓reduceIte]
    by_cases h1 : ((gX > gY && a0 == a1) || gX + gY > B0) = true
    · simp only [h1, ↓reduceIte]; exact ih (gY + 1) acc (by omega)
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have hl0 := nk_enumL0Loop_eq a0 a1 gX gY (B0 - gX - gY) eTot gmc gmt gmm ac4 ac6 0 acc
      rw [hl0]
      exact ih (gY + 1) _ (by omega)

private theorem nk_enumGXLoop_eq (a0 a1 B0 eTot gmc gmt gmm : Nat) (ac4 ac6 : Bool)
    (gX : Nat) (acc : Array NativeKernel.VoronoiK3B.D2Bucket) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumGXLoopArr a0 a1 B0 eTot gmc gmt gmm ac4 ac6 gX (acc.map trD2Bucket) =
      (NativeKernel.VoronoiK3B.enumGXLoop a0 a1 B0 eTot gmc gmt gmm ac4 ac6 gX acc).map trD2Bucket := by
  induction hn : gmc + 1 - gX generalizing gX acc with
  | zero =>
    have hgt : ¬(gX ≤ gmc) := by omega
    rw [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumGXLoopArr, NativeKernel.VoronoiK3B.enumGXLoop]; simp [hgt]
  | succ k ih =>
    have hle : gX ≤ gmc := by omega
    rw [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumGXLoopArr, NativeKernel.VoronoiK3B.enumGXLoop]
    simp only [hle, ↓reduceIte]
    rw [nk_enumGYLoop_eq]
    exact ih (gX + 1) _ (by omega)

private theorem nk_enumAPairsLoop_eq (aPairs : Array (Nat × Nat)) (B0 kTot gmc gmt gmm : Nat)
    (ac4 ac6 : Bool) (i : Nat) (acc : Array NativeKernel.VoronoiK3B.D2Bucket) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumAPairsLoopArr aPairs B0 kTot gmc gmt gmm ac4 ac6 i (acc.map trD2Bucket) =
      (NativeKernel.VoronoiK3B.enumAPairsLoop aPairs B0 kTot gmc gmt gmm ac4 ac6 i acc).map
        (Array.map trD2Bucket) := by
  induction hn : aPairs.size - i generalizing i acc with
  | zero =>
    have hge : ¬(i < aPairs.size) := by omega
    rw [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumAPairsLoopArr, NativeKernel.VoronoiK3B.enumAPairsLoop]; simp [hge]
  | succ k ih =>
    have hlt : i < aPairs.size := by omega
    rw [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumAPairsLoopArr, NativeKernel.VoronoiK3B.enumAPairsLoop]
    simp only [hlt, ↓reduceDIte]
    split_ifs
    · rfl
    · rw [nk_enumGXLoop_eq]; exact ih (i + 1) _ (by omega)

private theorem nk_enumerateD2Buckets_eq (aPairs : Array (Nat × Nat)) (N B gmc gmt gmm : Nat)
    (ac4 ac6 : Bool) (e1f zm : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumerateD2BucketsArr aPairs N B gmc gmt gmm ac4 ac6 e1f zm =
      (NativeKernel.VoronoiK3B.enumerateD2Buckets aPairs N B gmc gmt gmm ac4 ac6 e1f zm).map
        (Array.map trD2Bucket) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.enumerateD2BucketsArr NativeKernel.VoronoiK3B.enumerateD2Buckets
  split_ifs
  · rfl
  · have hemp : (#[] : Array D2Bucket) = (#[] : Array NativeKernel.VoronoiK3B.D2Bucket).map trD2Bucket := by simp
    rw [hemp]
    exact nk_enumAPairsLoop_eq aPairs (B - e1f) (N - B - 2) gmc gmt gmm ac4 ac6 0 #[]

private theorem nk_allUniqueBuckets_eq (bkts : List NativeKernel.VoronoiK3B.D2Bucket) :
    NativeKernel.VoronoiK3B.allUniqueBuckets bkts =
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.allUniqueBuckets (bkts.map trD2Bucket) := by
  unfold NativeKernel.VoronoiK3B.allUniqueBuckets DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.allUniqueBuckets
  rw [List.length_map]
  let nkKey (b : NativeKernel.VoronoiK3B.D2Bucket) : Array Int :=
    #[Int.ofNat b.a0, Int.ofNat b.a1, Int.ofNat b.L0, Int.ofNat b.L1,
      Int.ofNat b.gX, Int.ofNat b.gY]
  have aux : ∀ (mp : NativeKernel.VoronoiK2.K2Map (Array Int) Unit)
      (xs : List NativeKernel.VoronoiK3B.D2Bucket),
      NativeKernel.VoronoiK3B.allUniqueBuckets.go nkKey mp xs =
        DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.allUniqueBuckets.go (mapK2Map id id mp) (xs.map trD2Bucket) := by
    intro mp xs
    induction xs generalizing mp with
    | nil => rfl
    | cons b rest ih =>
      rw [List.map_cons]
      unfold NativeKernel.VoronoiK3B.allUniqueBuckets.go DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.allUniqueBuckets.go
      have hk : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.bucketKey302 (trD2Bucket b) = nkKey b := rfl
      rw [hk]
      dsimp only
      have hf := mapK2Map_find? id id nk_arrayInt_hash nk_arrayInt_beq mp (nkKey b)
      dsimp only [id] at hf
      rw [hf]
      cases mp.find? (nkKey b) with
      | some _ => rfl
      | none =>
        dsimp only [Option.map]
        have hins : (mapK2Map id id mp).insert (nkKey b) () =
            mapK2Map id id (mp.insert (nkKey b) ()) :=
          mapK2Map_insert id id nk_arrayInt_hash nk_arrayInt_beq mp (nkKey b) ()
        rw [hins]
        exact ih _
  rw [← mapK2Map_empty id id]
  exact aux _ bkts

theorem nk_checkD2GamEntry_eq (bkts : Array NativeKernel.VoronoiK3B.D2Bucket)
    (eq8Rows : Array NativeKernel.VoronoiK3B.D2Eq8Row)
    (g : NativeKernel.VoronoiK3B.D2GamEntry) :
    NativeKernel.VoronoiK3B.checkD2GamEntry bkts eq8Rows g =
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkD2GamEntryArr (bkts.map trD2Bucket) (eq8Rows.map trD2Eq8Row)
        (trD2GamEntry g) := by
  unfold NativeKernel.VoronoiK3B.checkD2GamEntry DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkD2GamEntryArr
  have hget : (bkts.map trD2Bucket).getD g.bktIdx ⟨0, 0, 0, 0, 0, 0⟩ =
      trD2Bucket (bkts.getD g.bktIdx ⟨0, 0, 0, 0, 0, 0⟩) :=
    array_map_getD trD2Bucket bkts g.bktIdx ⟨0, 0, 0, 0, 0, 0⟩
  simp only [Array.size_map, trD2GamEntry, hget, nk_anyArray_eq,
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.anyArray_eq_toList_any, Array.toList_map, List.any_map]
  rfl

/-! ### `checkD2BucketDP` Parity -/

private theorem nk_vecAdd_eq (a b : Array Int) :
    NativeKernel.VoronoiK3B.vecAdd a b = DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.vecAdd a b := rfl

private theorem nk_vecZero_eq (n : Nat) :
    NativeKernel.VoronoiK3B.vecZero n = DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.vecZero n := rfl

private theorem nk_vecEq_eq (a b : Array Int) :
    NativeKernel.VoronoiK3B.vecEq a b = DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.vecEqArr a b := by
  unfold NativeKernel.VoronoiK3B.vecEq DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.vecEqArr
  rw [nk_allIdx_eq]

private theorem nk_maxCutUpgradeAux_eq (fb bo bc : Array Int)
    (opts : Array NativeKernel.VoronoiK3B.D2CutOption) (i : Nat) (best : Int) :
    NativeKernel.VoronoiK3B.maxCutUpgradeAux fb bo bc opts i best =
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.maxCutUpgradeAuxArr fb bo bc (opts.map trD2CutOption) i best := by
  induction hn : opts.size - i generalizing i best with
  | zero =>
    have hge : ¬(i < opts.size) := by omega
    rw [NativeKernel.VoronoiK3B.maxCutUpgradeAux, DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.maxCutUpgradeAuxArr]
    simp [hge]
  | succ k ih =>
    have hlt : i < opts.size := by omega
    rw [NativeKernel.VoronoiK3B.maxCutUpgradeAux, DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.maxCutUpgradeAuxArr]
    simp only [Array.size_map, hlt, ↓reduceDIte, Array.getElem_map, trD2CutOption]
    split_ifs
    · rfl
    · exact ih (i + 1) _ (by omega)

private theorem nk_maxCutUpgrade_eq (fb bo bc : Array Int)
    (opts : Array NativeKernel.VoronoiK3B.D2CutOption) :
    NativeKernel.VoronoiK3B.maxCutUpgrade fb bo bc opts =
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.maxCutUpgradeArr fb bo bc (opts.map trD2CutOption) := by
  unfold NativeKernel.VoronoiK3B.maxCutUpgrade DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.maxCutUpgradeArr
  by_cases h0 : 0 < opts.size
  · simp only [Array.size_map, h0, ↓reduceDIte, Array.getElem_map, trD2CutOption]
    split_ifs
    · rfl
    · exact nk_maxCutUpgradeAux_eq fb bo bc opts 1 _
  · simp [h0]

private theorem nk_evalD2TransWeight_eq (cert : NativeKernel.VoronoiK3B.D2BundleCert)
    (tr : NativeKernel.VoronoiK3B.D2SectorTrans) :
    NativeKernel.VoronoiK3B.evalD2TransWeight cert tr =
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.evalD2TransWeightArr (trD2BundleCert cert) (trD2SectorTrans tr) := by
  unfold NativeKernel.VoronoiK3B.evalD2TransWeight DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.evalD2TransWeightArr
  dsimp only [trD2BundleCert, trD2SectorTrans]
  rw [nk_sumBoundIdxsArr_eq, nk_sumBoundIdxsArr_eq]
  cases DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsArr cert.faceBounds tr.faceIdxs with
  | none => rfl
  | some fSum =>
    cases DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsArr cert.bndOrdBounds tr.bndIdxs with
    | none => rfl
    | some bSum =>
      dsimp only
      have hup : NativeKernel.VoronoiK2.upperPiRat tr.piAngleNum cert.den =
          DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.upperPiRat tr.piAngleNum cert.den := nk_upperPiRat_eq _ _
      have hemp : (tr.cutOpts.map trD2CutOption).isEmpty = tr.cutOpts.isEmpty := by
        simp [Array.isEmpty]
      have hmc := nk_maxCutUpgrade_eq cert.faceBounds cert.bndOrdBounds cert.bndCutBounds tr.cutOpts
      simp only [hup, hemp, hmc]; rfl

private theorem nk_evalD2FanWeight_eq (cert : NativeKernel.VoronoiK3B.D2BundleCert)
    (fan : NativeKernel.VoronoiK3B.D2EndpointFan) :
    NativeKernel.VoronoiK3B.evalD2FanWeight cert fan =
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.evalD2FanWeightArr (trD2BundleCert cert) (trD2EndpointFan fan) := by
  unfold NativeKernel.VoronoiK3B.evalD2FanWeight DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.evalD2FanWeightArr
  dsimp only [trD2BundleCert, trD2EndpointFan]
  rw [nk_sumBoundIdxsArr_eq, nk_sumBoundIdxsArr_eq]
  cases DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsArr cert.faceBounds fan.faceIdxs with
  | none => rfl
  | some fSum =>
    cases DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsArr cert.bndOrdBounds fan.bndIdxs with
    | none => rfl
    | some bSum =>
      dsimp only
      have hemp : (fan.cutOpts.map trD2CutOption).isEmpty = fan.cutOpts.isEmpty := by
        simp [Array.isEmpty]
      have hmc := nk_maxCutUpgrade_eq cert.faceBounds cert.bndOrdBounds cert.bndCutBounds fan.cutOpts
      simp only [hemp, hmc]; rfl

private theorem nk_relaxD2Trans_eq (cert : NativeKernel.VoronoiK3B.D2BundleCert)
    (st : Array (Option Int) × Array (Option Int)) (tr : NativeKernel.VoronoiK3B.D2SectorTrans) :
    NativeKernel.VoronoiK3B.relaxD2Trans cert st tr =
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.relaxD2TransArr (trD2BundleCert cert) st (trD2SectorTrans tr) := by
  rcases st with ⟨dp0, dp1⟩
  unfold NativeKernel.VoronoiK3B.relaxD2Trans DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.relaxD2TransArr
  dsimp only [trD2BundleCert, trD2SectorTrans]
  rw [nk_evalD2TransWeight_eq]
  rfl

private theorem nk_runD2SectorDPAux_eq (cert : NativeKernel.VoronoiK3B.D2BundleCert)
    (trans : Array NativeKernel.VoronoiK3B.D2SectorTrans) (i : Nat)
    (st : Array (Option Int) × Array (Option Int)) :
    NativeKernel.VoronoiK3B.runD2SectorDPAux cert trans i st =
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.runD2SectorDPAuxArr (trD2BundleCert cert)
        (trans.map trD2SectorTrans) i st := by
  induction hn : trans.size - i generalizing i st with
  | zero =>
    have hge : ¬(i < trans.size) := by omega
    rw [NativeKernel.VoronoiK3B.runD2SectorDPAux, DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.runD2SectorDPAuxArr]
    simp [hge]
  | succ k ih =>
    have hlt : i < trans.size := by omega
    rw [NativeKernel.VoronoiK3B.runD2SectorDPAux, DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.runD2SectorDPAuxArr]
    simp only [Array.size_map, hlt, ↓reduceDIte, Array.getElem_map]
    rw [nk_relaxD2Trans_eq]
    cases DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.relaxD2TransArr (trD2BundleCert cert) st (trD2SectorTrans trans[i]) with
    | none => rfl
    | some st' => exact ih (i + 1) st' (by omega)

private theorem nk_runD2SectorDP_eq (cert : NativeKernel.VoronoiK3B.D2BundleCert)
    (nNodes : Nat) (trans : Array NativeKernel.VoronoiK3B.D2SectorTrans) :
    NativeKernel.VoronoiK3B.runD2SectorDP cert nNodes trans =
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.runD2SectorDPArr (trD2BundleCert cert) nNodes
        (trans.map trD2SectorTrans) := by
  unfold NativeKernel.VoronoiK3B.runD2SectorDP DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.runD2SectorDPArr
  split_ifs
  · rfl
  · exact nk_runD2SectorDPAux_eq cert trans 0 _

private theorem nk_checkD2SectorConservation_eq (ac4 ac6 : Bool) (fluxDim : Nat)
    (nodes : Array NativeKernel.VoronoiK3B.D2NodeFlux)
    (trans : Array NativeKernel.VoronoiK3B.D2SectorTrans) :
    NativeKernel.VoronoiK3B.checkD2SectorConservation ac4 ac6 fluxDim nodes trans =
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkD2SectorConservationArr ac4 ac6 fluxDim
        (nodes.map trD2NodeFlux) (trans.map trD2SectorTrans) := by
  unfold NativeKernel.VoronoiK3B.checkD2SectorConservation
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkD2SectorConservationArr
  have hget0 : (nodes.map trD2NodeFlux).getD 0 ⟨0, false, #[]⟩ =
      trD2NodeFlux (nodes.getD 0 ⟨0, false, #[]⟩) :=
    array_map_getD trD2NodeFlux nodes 0 ⟨0, false, #[]⟩
  simp only [Array.size_map, nk_vecZero_eq, nk_vecAdd_eq, hget0, nk_vecEq_eq, nk_allArray_eq]
  rw [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray_eq_toList_all, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray_eq_toList_all,
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray_eq_toList_all, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray_eq_toList_all,
      Array.toList_map, Array.toList_map, List.all_map, List.all_map]
  congr 1
  congr 1
  funext tr
  dsimp only [Function.comp, trD2SectorTrans]
  have hgs : (nodes.map trD2NodeFlux).getD tr.src ⟨0, false, #[]⟩ =
      trD2NodeFlux (nodes.getD tr.src ⟨0, false, #[]⟩) :=
    array_map_getD trD2NodeFlux nodes tr.src ⟨0, false, #[]⟩
  have hgd : (nodes.map trD2NodeFlux).getD tr.dst ⟨0, false, #[]⟩ =
      trD2NodeFlux (nodes.getD tr.dst ⟨0, false, #[]⟩) :=
    array_map_getD trD2NodeFlux nodes tr.dst ⟨0, false, #[]⟩
  cases tr.blockKind <;> simp only [hgs, hgd] <;> rfl

theorem nk_checkD2BucketDP_eq (cert : NativeKernel.VoronoiK3B.D2BundleCert)
    (bktDP : NativeKernel.VoronoiK3B.D2BucketDP) :
    NativeKernel.VoronoiK3B.checkD2BucketDP cert bktDP =
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkD2BucketDPArr (trD2BundleCert cert) (trD2BucketDP bktDP) := by
  unfold NativeKernel.VoronoiK3B.checkD2BucketDP DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.checkD2BucketDPArr
  have hc0 := nk_checkD2SectorConservation_eq cert.allowC4 cert.allowC6 bktDP.baseFlux.size
    bktDP.sec0Nodes bktDP.sec0Trans
  have hc1 := nk_checkD2SectorConservation_eq cert.allowC4 cert.allowC6 bktDP.baseFlux.size
    bktDP.sec1Nodes bktDP.sec1Trans
  have hr0 := nk_runD2SectorDP_eq cert bktDP.sec0Nodes.size bktDP.sec0Trans
  have hr1 := nk_runD2SectorDP_eq cert bktDP.sec1Nodes.size bktDP.sec1Trans
  dsimp only [trD2BucketDP]
  simp only [Array.size_map, nk_allArray_eq]
  rw [hc0, hc1, hr0, hr1, nk_sumBoundIdxsArr_eq]
  have hden : (trD2BundleCert cert).den = cert.den := rfl
  have hgmm : (trD2BundleCert cert).gMinMax = cert.gMinMax := rfl
  have he1 : (trD2BundleCert cert).e1Flag = cert.e1Flag := rfl
  have hte : (trD2BundleCert cert).tableEntries.size = cert.tableEntries.size := by
    simp [trD2BundleCert]
  have hfb : (trD2BundleCert cert).faceBounds = cert.faceBounds := rfl
  have hac4 : (trD2BundleCert cert).allowC4 = cert.allowC4 := rfl
  have hac6 : (trD2BundleCert cert).allowC6 = cert.allowC6 := rfl
  simp only [hte, hfb, hac4, hac6, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray_eq_toList_all,
    Array.toList_map, List.all_map]
  congr 1
  cases DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsArr cert.faceBounds bktDP.baseFaceIdxs with
  | none => rfl
  | some baseF =>
    cases DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.runD2SectorDPArr (trD2BundleCert cert)
        bktDP.sec0Nodes.size (bktDP.sec0Trans.map trD2SectorTrans) with
    | none =>
      cases DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.runD2SectorDPArr (trD2BundleCert cert)
          bktDP.sec1Nodes.size (bktDP.sec1Trans.map trD2SectorTrans) <;> rfl
    | some p0 =>
      rcases p0 with ⟨dp0_0, dp0_1⟩
      cases DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.runD2SectorDPArr (trD2BundleCert cert)
          bktDP.sec1Nodes.size (bktDP.sec1Trans.map trD2SectorTrans) with
      | none => rfl
      | some p1 =>
        rcases p1 with ⟨dp1_0, dp1_1⟩
        dsimp only
        have hup : NativeKernel.VoronoiK2.upperPiRat bktDP.basePiAngleNum cert.den =
            DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.upperPiRat bktDP.basePiAngleNum cert.den := nk_upperPiRat_eq _ _
        simp only [hden, hgmm, he1, hup]
        apply congrArg (List.all bktDP.joins.toList)
        funext jn
        dsimp only [Function.comp, trD2JoinSpec]
        have hg0 : (bktDP.sec0Nodes.map trD2NodeFlux).getD jn.end0 ⟨0, false, #[]⟩ =
            trD2NodeFlux (bktDP.sec0Nodes.getD jn.end0 ⟨0, false, #[]⟩) :=
          array_map_getD trD2NodeFlux bktDP.sec0Nodes jn.end0 ⟨0, false, #[]⟩
        have hg1 : (bktDP.sec1Nodes.map trD2NodeFlux).getD jn.end1 ⟨0, false, #[]⟩ =
            trD2NodeFlux (bktDP.sec1Nodes.getD jn.end1 ⟨0, false, #[]⟩) :=
          array_map_getD trD2NodeFlux bktDP.sec1Nodes jn.end1 ⟨0, false, #[]⟩
        have hgx : (bktDP.fansX.map trD2EndpointFan).getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩ =
            trD2EndpointFan (bktDP.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩) := by
          simpa [trD2EndpointFan] using
            array_map_getD trD2EndpointFan bktDP.fansX jn.fanXIdx ⟨#[], #[], #[], #[]⟩
        have hgy : (bktDP.fansY.map trD2EndpointFan).getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩ =
            trD2EndpointFan (bktDP.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩) := by
          simpa [trD2EndpointFan] using
            array_map_getD trD2EndpointFan bktDP.fansY jn.fanYIdx ⟨#[], #[], #[], #[]⟩
        have hfx := nk_evalD2FanWeight_eq cert (bktDP.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩)
        have hfy := nk_evalD2FanWeight_eq cert (bktDP.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩)
        simp only [hg0, hg1, hgx, hgy, nk_vecEq_eq, nk_vecAdd_eq, nk_vecZero_eq, hfx, hfy]
        rfl

/-! ## Section 4: `cmpD2Nd2` Strict Total Order & Builder Parity -/

/-! ### Strict Total Order Proof for `V302.cmp` & `cmpD2Nd2` -/

private theorem cmpIntList_eq_eq_iff (xs ys : List Int) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.cmpIntList xs ys = .eq ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.cmpIntList]
  | cons x xs ih =>
    cases ys with
    | nil => simp [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.cmpIntList]
    | cons y ys =>
      unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.cmpIntList
      cases hc : compare x y with
      | lt =>
        have hlt : x < y := Int.compare_eq_lt.mp hc
        simp; intro h; omega
      | gt =>
        have hgt : y < x := Int.compare_eq_gt.mp hc
        simp; intro h; omega
      | eq =>
        have heq : x = y := Int.compare_eq_eq.mp hc
        subst heq; simp [ih]

private theorem cmpIntList_swap (xs ys : List Int) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.cmpIntList xs ys = (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.cmpIntList ys xs).swap := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.cmpIntList
      have hsw : compare x y = (compare y x).swap := by
        cases h : compare y x with
        | lt => exact Int.compare_eq_gt.mpr (Int.compare_eq_lt.mp h)
        | eq => exact Int.compare_eq_eq.mpr (Int.compare_eq_eq.mp h).symm
        | gt => exact Int.compare_eq_lt.mpr (Int.compare_eq_gt.mp h)
      rw [hsw]
      cases compare y x <;> simp [ih]

private theorem cmpIntList_trans {xs ys zs : List Int}
    (h1 : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.cmpIntList xs ys = .lt)
    (h2 : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.cmpIntList ys zs = .lt) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.cmpIntList xs zs = .lt := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => cases h1
    | cons y ys =>
      cases zs with
      | nil => cases h2
      | cons z zs => rfl
  | cons x xs ih =>
    cases ys with
    | nil => cases h1
    | cons y ys =>
      cases zs with
      | nil => cases h2
      | cons z zs =>
        unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.cmpIntList at h1 h2 ⊢
        cases hxy : compare x y with
        | gt => rw [hxy] at h1; cases h1
        | lt =>
          have hxy' : x < y := Int.compare_eq_lt.mp hxy
          cases hyz : compare y z with
          | gt => rw [hyz] at h2; cases h2
          | lt =>
            have hyz' : y < z := Int.compare_eq_lt.mp hyz
            rw [Int.compare_eq_lt.mpr (lt_trans hxy' hyz')]
          | eq =>
            have hyz' : y = z := Int.compare_eq_eq.mp hyz
            subst hyz'; rw [hxy]
        | eq =>
          have hxy' : x = y := Int.compare_eq_eq.mp hxy
          subst hxy'; rw [hxy] at h1
          cases hyz : compare x z with
          | gt => rw [hyz] at h2; cases h2
          | lt => rfl
          | eq =>
            rw [hyz] at h2
            exact ih h1 h2

private theorem v302_cmp_eq_eq_iff (u v : V302) : V302.cmp u v = .eq ↔ u = v := by
  cases u with | mk tu au =>
  cases v with | mk tv av =>
  unfold V302.cmp
  cases hc : compare tu tv with
  | lt =>
    have hlt : tu < tv := Nat.compare_eq_lt.mp hc
    simp; intro h; omega
  | gt =>
    have hgt : tv < tu := Nat.compare_eq_gt.mp hc
    simp; intro h; omega
  | eq =>
    have heq : tu = tv := Nat.compare_eq_eq.mp hc
    subst heq; simp [cmpIntList_eq_eq_iff]

private theorem v302_cmp_swap (u v : V302) : V302.cmp u v = (V302.cmp v u).swap := by
  unfold V302.cmp
  have hsw : compare u.tag v.tag = (compare v.tag u.tag).swap := by
    cases h : compare v.tag u.tag with
    | lt => exact Nat.compare_eq_gt.mpr (Nat.compare_eq_lt.mp h)
    | eq => exact Nat.compare_eq_eq.mpr (Nat.compare_eq_eq.mp h).symm
    | gt => exact Nat.compare_eq_lt.mpr (Nat.compare_eq_gt.mp h)
  rw [hsw]
  cases compare v.tag u.tag with
  | lt => rfl
  | gt => rfl
  | eq => exact cmpIntList_swap u.a v.a

private theorem v302_cmp_trans {u v w : V302}
    (h1 : V302.cmp u v = .lt) (h2 : V302.cmp v w = .lt) : V302.cmp u w = .lt := by
  unfold V302.cmp at h1 h2 ⊢
  cases huv : compare u.tag v.tag with
  | gt => rw [huv] at h1; cases h1
  | lt =>
    have huv' : u.tag < v.tag := Nat.compare_eq_lt.mp huv
    cases hvw : compare v.tag w.tag with
    | gt => rw [hvw] at h2; cases h2
    | lt =>
      have hvw' : v.tag < w.tag := Nat.compare_eq_lt.mp hvw
      rw [Nat.compare_eq_lt.mpr (lt_trans huv' hvw')]
    | eq =>
      have hvw' : v.tag = w.tag := Nat.compare_eq_eq.mp hvw
      rw [← hvw', huv]
  | eq =>
    have huv' : u.tag = v.tag := Nat.compare_eq_eq.mp huv
    rw [huv] at h1; rw [huv']
    cases hvw : compare v.tag w.tag with
    | gt => rw [hvw] at h2; cases h2
    | lt => rfl
    | eq => rw [hvw] at h2; exact cmpIntList_trans h1 h2

/-- Lexicographic tuple key extracted from `nds[a]` and `vlist[nds[a].prevOId]`
for `cmpD2Nd2`. -/
private def ndOrdKey (nds : Array D2NdKey2) (vlist : Array V302) (a : Nat) :
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × V302 × Nat × Nat × Nat × Nat :=
  let na := nds.getD a default
  (na.lCur, na.eCur, na.sig.xb, na.sig.g, na.sig.tp, na.sig.sjt, na.sig.pt,
   vlist.getD na.prevOId default, na.prevG, na.foG, na.foT, if na.h3 then 1 else 0)

private def lexOrdKey
    (x y : Nat × Nat × Nat × Nat × Nat × Nat × Nat × V302 × Nat × Nat × Nat × Nat) : Ordering :=
  match compare x.1 y.1 with
  | .eq =>
    match compare x.2.1 y.2.1 with
    | .eq =>
      match compare x.2.2.1 y.2.2.1, compare x.2.2.2.1 y.2.2.2.1,
            compare x.2.2.2.2.1 y.2.2.2.2.1, compare x.2.2.2.2.2.1 y.2.2.2.2.2.1,
            compare x.2.2.2.2.2.2.1 y.2.2.2.2.2.2.1 with
      | .eq, .eq, .eq, .eq, .eq =>
        match V302.cmp x.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.1 with
        | .eq =>
          match compare x.2.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.1,
                compare x.2.2.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.2.1,
                compare x.2.2.2.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.2.2.1 with
          | .eq, .eq, .eq => compare x.2.2.2.2.2.2.2.2.2.2.2 y.2.2.2.2.2.2.2.2.2.2.2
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

private theorem cmpD2Nd2_eq_lexOrdKey (nds : Array D2NdKey2) (vlist : Array V302) (a b : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.cmpD2Nd2 nds vlist a b =
      (lexOrdKey (ndOrdKey nds vlist a) (ndOrdKey nds vlist b) == .lt) := rfl

private theorem ord_then_eq {o₁ o₂ : Ordering} :
    (match o₁ with | .eq => o₂ | o => o) = .eq ↔ o₁ = .eq ∧ o₂ = .eq := by
  cases o₁ <;> simp

private theorem ord_then_lt {o₁ o₂ : Ordering} :
    (match o₁ with | .eq => o₂ | o => o) = .lt ↔ o₁ = .lt ∨ (o₁ = .eq ∧ o₂ = .lt) := by
  cases o₁ <;> simp

private theorem ord_then_swap (o₁ o₂ : Ordering) :
    (match o₁.swap with | .eq => o₂.swap | o => o) =
      (match o₁ with | .eq => o₂ | o => o).swap := by
  cases o₁ <;> cases o₂ <;> rfl

private theorem nat_cmp_swap (a b : Nat) : compare a b = (compare b a).swap := by
  cases h : compare b a with
  | lt => exact Nat.compare_eq_gt.mpr (Nat.compare_eq_lt.mp h)
  | eq => exact Nat.compare_eq_eq.mpr (Nat.compare_eq_eq.mp h).symm
  | gt => exact Nat.compare_eq_lt.mpr (Nat.compare_eq_gt.mp h)

private theorem match_ord1 (o₁ o₂ : Ordering) :
    (match o₁ with | .eq => o₂ | o => o) = o₁.then o₂ := by
  cases o₁ <;> rfl

private theorem match_ord3 (o₁ o₂ o₃ o₄ : Ordering) :
    (match o₁, o₂, o₃ with | .eq, .eq, .eq => o₄ | .eq, .eq, o => o | .eq, o, _ => o | o, _, _ => o) =
      o₁.then (o₂.then (o₃.then o₄)) := by
  cases o₁ <;> cases o₂ <;> cases o₃ <;> rfl

private theorem match_ord5 (o₁ o₂ o₃ o₄ o₅ o₆ : Ordering) :
    (match o₁, o₂, o₃, o₄, o₅ with
     | .eq, .eq, .eq, .eq, .eq => o₆
     | .eq, .eq, .eq, .eq, o => o
     | .eq, .eq, .eq, o, _ => o
     | .eq, .eq, o, _, _ => o
     | .eq, o, _, _, _ => o
     | o, _, _, _, _ => o) =
      o₁.then (o₂.then (o₃.then (o₄.then (o₅.then o₆)))) := by
  cases o₁ <;> cases o₂ <;> cases o₃ <;> cases o₄ <;> cases o₅ <;> rfl

private theorem lexOrdKey_eq_chain
    (x y : Nat × Nat × Nat × Nat × Nat × Nat × Nat × V302 × Nat × Nat × Nat × Nat) :
    lexOrdKey x y =
      (compare x.1 y.1).then
      ((compare x.2.1 y.2.1).then
      ((compare x.2.2.1 y.2.2.1).then
      ((compare x.2.2.2.1 y.2.2.2.1).then
      ((compare x.2.2.2.2.1 y.2.2.2.2.1).then
      ((compare x.2.2.2.2.2.1 y.2.2.2.2.2.1).then
      ((compare x.2.2.2.2.2.2.1 y.2.2.2.2.2.2.1).then
      ((V302.cmp x.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.1).then
      ((compare x.2.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.1).then
      ((compare x.2.2.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.2.1).then
      ((compare x.2.2.2.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2.2.2.1).then
       (compare x.2.2.2.2.2.2.2.2.2.2.2 y.2.2.2.2.2.2.2.2.2.2.2))))))))))) := by
  unfold lexOrdKey
  rw [match_ord1, match_ord1, match_ord5, match_ord1, match_ord3]

private theorem ordering_then_trans {α β : Type} (c1 : α → α → Ordering) (c2 : β → β → Ordering)
    (heq1 : ∀ x y, c1 x y = .eq ↔ x = y)
    (htr1 : ∀ x y z, c1 x y = .lt → c1 y z = .lt → c1 x z = .lt)
    (htr2 : ∀ x y z, c2 x y = .lt → c2 y z = .lt → c2 x z = .lt)
    {x y z : α × β}
    (h1 : (c1 x.1 y.1).then (c2 x.2 y.2) = .lt)
    (h2 : (c1 y.1 z.1).then (c2 y.2 z.2) = .lt) :
    (c1 x.1 z.1).then (c2 x.2 z.2) = .lt := by
  cases hxy : c1 x.1 y.1 <;> cases hyz : c1 y.1 z.1 <;>
    simp [Ordering.then, hxy, hyz] at h1 h2 ⊢
  · rw [htr1 _ _ _ hxy hyz]
  · have := (heq1 _ _).mp hyz; rw [← this, hxy]
  · have := (heq1 _ _).mp hxy; rw [this, hyz]
  · have hxy' := (heq1 _ _).mp hxy
    have hyz' := (heq1 _ _).mp hyz
    have hxz : c1 x.1 z.1 = .eq := (heq1 _ _).mpr (hxy'.trans hyz')
    rw [hxz]; exact htr2 _ _ _ h1 h2

private theorem ordering_then_eq_iff {α β : Type} (c1 : α → α → Ordering) (c2 : β → β → Ordering)
    (heq1 : ∀ x y, c1 x y = .eq ↔ x = y) (heq2 : ∀ x y, c2 x y = .eq ↔ x = y)
    (x y : α × β) :
    (c1 x.1 y.1).then (c2 x.2 y.2) = .eq ↔ x = y := by
  cases x; cases y
  simp only [Ordering.then, Prod.mk.injEq]
  cases h : c1 _ _ with
  | lt =>
    simp; intro h1; rw [h1, (heq1 _ _).mpr rfl] at h; cases h
  | gt =>
    simp; intro h1; rw [h1, (heq1 _ _).mpr rfl] at h; cases h
  | eq =>
    simp [(heq1 _ _).mp h, heq2]

private theorem ordering_then_swap_fn {α β : Type} (c1 : α → α → Ordering) (c2 : β → β → Ordering)
    (hsw1 : ∀ x y, c1 x y = (c1 y x).swap) (hsw2 : ∀ x y, c2 x y = (c2 y x).swap)
    (x y : α × β) :
    (c1 x.1 y.1).then (c2 x.2 y.2) = ((c1 y.1 x.1).then (c2 y.2 x.2)).swap := by
  rw [hsw1 x.1 y.1, hsw2 x.2 y.2]
  cases c1 y.1 x.1 <;> cases c2 y.2 x.2 <;> rfl

private theorem lexOrdKey_props :
    (∀ x y, lexOrdKey x y = .eq ↔ x = y) ∧
    (∀ x y, lexOrdKey x y = (lexOrdKey y x).swap) ∧
    (∀ x y z, lexOrdKey x y = .lt → lexOrdKey y z = .lt → lexOrdKey x z = .lt) := by
  have hNatEq : ∀ a b : Nat, compare a b = .eq ↔ a = b := fun a b => Nat.compare_eq_eq
  have hNatTr : ∀ a b c : Nat, compare a b = .lt → compare b c = .lt → compare a c = .lt :=
    fun a b c h1 h2 => Nat.compare_eq_lt.mpr (lt_trans (Nat.compare_eq_lt.mp h1) (Nat.compare_eq_lt.mp h2))
  -- Build bottom-up by pairing
  have step : ∀ {α β : Type} (c1 : α → α → Ordering) (c2 : β → β → Ordering),
      ((∀ x y, c1 x y = .eq ↔ x = y) ∧ (∀ x y, c1 x y = (c1 y x).swap) ∧
       (∀ x y z, c1 x y = .lt → c1 y z = .lt → c1 x z = .lt)) →
      ((∀ x y, c2 x y = .eq ↔ x = y) ∧ (∀ x y, c2 x y = (c2 y x).swap) ∧
       (∀ x y z, c2 x y = .lt → c2 y z = .lt → c2 x z = .lt)) →
      ((∀ x y : α × β, (c1 x.1 y.1).then (c2 x.2 y.2) = .eq ↔ x = y) ∧
       (∀ x y : α × β, (c1 x.1 y.1).then (c2 x.2 y.2) = ((c1 y.1 x.1).then (c2 y.2 x.2)).swap) ∧
       (∀ x y z : α × β, (c1 x.1 y.1).then (c2 x.2 y.2) = .lt →
         (c1 y.1 z.1).then (c2 y.2 z.2) = .lt → (c1 x.1 z.1).then (c2 x.2 z.2) = .lt)) :=
    fun c1 c2 p1 p2 =>
      ⟨ordering_then_eq_iff c1 c2 p1.1 p2.1,
       ordering_then_swap_fn c1 c2 p1.2.1 p2.2.1,
       fun _ _ _ => ordering_then_trans c1 c2 p1.1 p1.2.2 p2.2.2⟩
  have pNat : (∀ a b : Nat, compare a b = .eq ↔ a = b) ∧
      (∀ a b : Nat, compare a b = (compare b a).swap) ∧
      (∀ a b c : Nat, compare a b = .lt → compare b c = .lt → compare a c = .lt) :=
    ⟨hNatEq, nat_cmp_swap, hNatTr⟩
  have pV : (∀ x y, V302.cmp x y = .eq ↔ x = y) ∧ (∀ x y, V302.cmp x y = (V302.cmp y x).swap) ∧
      (∀ x y z, V302.cmp x y = .lt → V302.cmp y z = .lt → V302.cmp x z = .lt) :=
    ⟨v302_cmp_eq_eq_iff, v302_cmp_swap, fun _ _ _ => v302_cmp_trans⟩
  have pAll := step compare _ pNat (step compare _ pNat (step compare _ pNat
    (step compare _ pNat (step compare _ pNat (step compare _ pNat
    (step compare _ pNat (step V302.cmp _ pV (step compare _ pNat
    (step compare _ pNat (step compare compare pNat pNat))))))))))
  refine ⟨fun x y => by rw [lexOrdKey_eq_chain]; exact pAll.1 x y,
          fun x y => by rw [lexOrdKey_eq_chain, lexOrdKey_eq_chain]; exact pAll.2.1 x y,
          fun x y z h1 h2 => by
            rw [lexOrdKey_eq_chain] at h1 h2 ⊢
            exact pAll.2.2 x y z h1 h2⟩

/-- Layer invariant ensuring `curIds` is duplicate-free and `cmpD2Nd2 nds vlist`
is a strict total order on `curIds` at every layer `0 < t < aj` of `buildOneSector302Exact`. -/
private structure SectorSortInv (t aj : Nat) (acc : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.SectorBuildAcc) : Prop where
  mp_wf : K2MapFullWF acc.2.2.1
  mp_bij : ∀ k id, acc.2.2.1.find? k = some id ↔ id < acc.1.size ∧ acc.1.getD id default = k
  vmp_wf : K2MapFullWF acc.2.2.2.1
  vmp_bij : ∀ v id, acc.2.2.2.1.find? v = some id ↔
    id < acc.2.2.2.2.1.size ∧ acc.2.2.2.2.1.getD id default = v
  cur_nodup : acc.2.2.2.2.2.1.toList.Nodup
  cur_lt : ∀ id ∈ acc.2.2.2.2.2.1.toList, id < acc.1.size
  cur_mid : 0 < t → t < aj → ∀ id ∈ acc.2.2.2.2.2.1.toList,
    let nd := acc.1.getD id default
    nd.stepT = t ∧ nd.kind = 1 ∧ nd.oLeftG = 0 ∧ nd.oLeftT = 0 ∧
    nd.prevOId < acc.2.2.2.2.1.size

private theorem sectorSortInv_cmp_strict {t aj : Nat} (ht : 0 < t) (htlt : t < aj)
    {acc : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.SectorBuildAcc} (hInv : SectorSortInv t aj acc) :
    let nds := acc.1
    let vlist := acc.2.2.2.2.1
    let curIds := acc.2.2.2.2.2.1
    let lt := DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.cmpD2Nd2 nds vlist
    curIds.toList.Nodup ∧
    (∀ a ∈ curIds.toList, lt a a = false) ∧
    (∀ a ∈ curIds.toList, ∀ b ∈ curIds.toList, ∀ c ∈ curIds.toList,
      lt a b = true → lt b c = true → lt a c = true) ∧
    (∀ a ∈ curIds.toList, ∀ b ∈ curIds.toList, a ≠ b → lt a b = true ∨ lt b a = true) := by
  intro nds vlist curIds lt
  obtain ⟨hEq, hSw, hTr⟩ := lexOrdKey_props
  refine ⟨hInv.cur_nodup, ?_, ?_, ?_⟩
  · intro a _
    simp only [lt, cmpD2Nd2_eq_lexOrdKey]
    have hself : lexOrdKey (ndOrdKey nds vlist a) (ndOrdKey nds vlist a) = .eq :=
      (hEq _ _).mpr rfl
    rw [hself]; rfl
  · intro a _ b _ c _ hab hbc
    simp only [lt, cmpD2Nd2_eq_lexOrdKey, beq_iff_eq] at hab hbc ⊢
    exact hTr _ _ _ hab hbc
  · intro a ha b hb hne
    simp only [lt, cmpD2Nd2_eq_lexOrdKey, beq_iff_eq]
    cases hc : lexOrdKey (ndOrdKey nds vlist a) (ndOrdKey nds vlist b) with
    | lt => exact Or.inl rfl
    | gt =>
      right
      rw [hSw, hc]; rfl
    | eq =>
      exfalso; apply hne
      have hkey := (hEq _ _).mp hc
      obtain ⟨hTa, hKa, hGa, hTa', hOa⟩ := hInv.cur_mid ht htlt a ha
      obtain ⟨hTb, hKb, hGb, hTb', hOb⟩ := hInv.cur_mid ht htlt b hb
      have hltA : a < nds.size := hInv.cur_lt a ha
      have hltB : b < nds.size := hInv.cur_lt b hb
      have hprevEq : (nds.getD a default).prevOId = (nds.getD b default).prevOId := by
        have hvEq : vlist.getD (nds.getD a default).prevOId default =
            vlist.getD (nds.getD b default).prevOId default := by
          simpa [ndOrdKey] using congrArg (fun p => p.2.2.2.2.2.2.2.1) hkey
        have hfA := (hInv.vmp_bij _ (nds.getD a default).prevOId).mpr ⟨hOa, rfl⟩
        have hfB := (hInv.vmp_bij _ (nds.getD b default).prevOId).mpr ⟨hOb, rfl⟩
        rw [hvEq] at hfA
        exact Option.some.inj (hfA.symm.trans hfB)
      have hndEq : nds.getD a default = nds.getD b default := by
        rcases hda : nds.getD a default with ⟨stA, kA, lA, eA, ⟨xbA, gA, tpA, sjA, ptA⟩, poA, pgA, fgA, ftA, lgA, ltA, h3A⟩
        rcases hdb : nds.getD b default with ⟨stB, kB, lB, eB, ⟨xbB, gB, tpB, sjB, ptB⟩, poB, pgB, fgB, ftB, lgB, ltB, h3B⟩
        change (nds.getD a default).stepT = t at hTa
        change (nds.getD a default).kind = 1 at hKa
        change (nds.getD a default).oLeftG = 0 at hGa
        change (nds.getD a default).oLeftT = 0 at hTa'
        change (nds.getD b default).stepT = t at hTb
        change (nds.getD b default).kind = 1 at hKb
        change (nds.getD b default).oLeftG = 0 at hGb
        change (nds.getD b default).oLeftT = 0 at hTb'
        rw [hda] at hTa hKa hGa hTa' hprevEq
        rw [hdb] at hTb hKb hGb hTb' hprevEq
        dsimp only [ndOrdKey] at hkey
        rw [hda, hdb] at hkey
        dsimp only at hkey hTa hKa hGa hTa' hTb hKb hGb hTb' hprevEq
        simp only [Prod.mk.injEq] at hkey
        rcases hkey with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl, rfl, hh3⟩
        have hh3Eq : h3A = h3B := by cases h3A <;> cases h3B <;> simp at hh3 ⊢
        subst hTa; subst hKa; subst hGa; subst hTa'; subst hTb; subst hKb; subst hGb; subst hTb'
        subst hprevEq; subst hh3Eq; rfl
      have hfa := (hInv.mp_bij _ a).mpr ⟨hltA, rfl⟩
      have hfb := (hInv.mp_bij _ b).mpr ⟨hltB, rfl⟩
      rw [hndEq] at hfa
      exact Option.some.inj (hfa.symm.trans hfb)

/-- Accumulator invariant preserved inside a single layer `t` sweep of `buildOneSector302Exact`. -/
private structure SectorStepInv (t aj : Nat) (acc : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.SectorBuildAcc) : Prop where
  mp_wf : K2MapFullWF acc.2.2.1
  mp_bij : ∀ k id, acc.2.2.1.find? k = some id ↔ id < acc.1.size ∧ acc.1.getD id default = k
  vmp_wf : K2MapFullWF acc.2.2.2.1
  vmp_bij : ∀ v id, acc.2.2.2.1.find? v = some id ↔
    id < acc.2.2.2.2.1.size ∧ acc.2.2.2.2.1.getD id default = v
  nx_nodup : acc.2.2.2.2.2.1.toList.Nodup
  nx_lt : ∀ id ∈ acc.2.2.2.2.2.1.toList, id < acc.1.size
  nx_mid : t < aj - 1 → ∀ id ∈ acc.2.2.2.2.2.1.toList,
    let nd := acc.1.getD id default
    nd.stepT = t + 1 ∧ nd.kind = 1 ∧ nd.oLeftG = 0 ∧ nd.oLeftT = 0 ∧
    nd.prevOId < acc.2.2.2.2.1.size

private theorem array_getD_push_lt {α : Type} [Inhabited α] (a : Array α) (x : α)
    {i : Nat} (hi : i < a.size) : (a.push x).getD i default = a.getD i default := by
  rw [array_getD_eq_getElem _ (by simp; omega), array_getD_eq_getElem _ hi, Array.getElem_push_lt hi]

private theorem array_getD_push_eq {α : Type} [Inhabited α] (a : Array α) (x : α) :
    (a.push x).getD a.size default = x := by
  rw [array_getD_eq_getElem _ (by simp), Array.getElem_push_eq]

private theorem internV302_inv {vm : K2Map V302 Nat} {vl : Array V302}
    (hwf : K2MapFullWF vm)
    (hbij : ∀ v id, vm.find? v = some id ↔ id < vl.size ∧ vl.getD id default = v)
    (v : V302) :
    let res := DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.internV302 vm vl v
    res.1 < res.2.2.size ∧
    vl.size ≤ res.2.2.size ∧
    K2MapFullWF res.2.1 ∧
    (∀ w id, res.2.1.find? w = some id ↔ id < res.2.2.size ∧ res.2.2.getD id default = w) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.internV302
  cases hf : vm.find? v with
  | some id =>
    exact ⟨((hbij v id).mp hf).1, le_rfl, hwf, hbij⟩
  | none =>
    obtain ⟨hwf', hself, hne⟩ := k2Map_insert_fullWF hwf v vl.size
    refine ⟨by simp, by simp, hwf', fun w id => ?_⟩
    by_cases hwv : w = v
    · subst hwv
      rw [hself]
      constructor
      · intro h; rcases Option.some.inj h with rfl
        exact ⟨by simp, array_getD_push_eq vl w⟩
      · rintro ⟨hlt, hget⟩
        by_cases heq : id = vl.size
        · subst heq; rfl
        · have hlt' : id < vl.size := by simp at hlt; omega
          rw [array_getD_push_lt vl w hlt'] at hget
          have hsome := (hbij w id).mpr ⟨hlt', hget⟩
          rw [hf] at hsome; cases hsome
    · rw [hne w hwv, hbij w id]
      constructor
      · rintro ⟨hlt, hget⟩
        exact ⟨by simp; omega, by rw [array_getD_push_lt vl v hlt]; exact hget⟩
      · rintro ⟨hlt, hget⟩
        by_cases heq : id = vl.size
        · subst heq; rw [array_getD_push_eq] at hget; exact absurd hget.symm hwv
        · have hlt' : id < vl.size := by simp at hlt; omega
          rw [array_getD_push_lt vl v hlt'] at hget
          exact ⟨hlt', hget⟩

private theorem internN302_inv {mp : K2Map D2NdKey2 Nat} {nds : Array D2NdKey2}
    (hwf : K2MapFullWF mp)
    (hbij : ∀ k id, mp.find? k = some id ↔ id < nds.size ∧ nds.getD id default = k)
    (k : D2NdKey2) :
    let res := DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.internN302 mp nds k
    res.1 < res.2.2.2.size ∧
    nds.size ≤ res.2.2.2.size ∧
    (res.2.1 = true → res.1 = nds.size ∧ res.2.2.2.getD res.1 default = k) ∧
    (∀ i < nds.size, res.2.2.2.getD i default = nds.getD i default) ∧
    K2MapFullWF res.2.2.1 ∧
    (∀ w id, res.2.2.1.find? w = some id ↔ id < res.2.2.2.size ∧ res.2.2.2.getD id default = w) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.internN302
  cases hf : mp.find? k with
  | some id =>
    exact ⟨((hbij k id).mp hf).1, le_rfl, (fun h => by cases h), (fun _ _ => rfl), hwf, hbij⟩
  | none =>
    obtain ⟨hwf', hself, hne⟩ := k2Map_insert_fullWF hwf k nds.size
    refine ⟨by simp, by simp, fun _ => ⟨rfl, array_getD_push_eq nds k⟩,
      fun i hi => array_getD_push_lt nds k hi, hwf', fun w id => ?_⟩
    by_cases hwk : w = k
    · subst hwk
      rw [hself]
      constructor
      · intro h; rcases Option.some.inj h with rfl
        exact ⟨by simp, array_getD_push_eq nds w⟩
      · rintro ⟨hlt, hget⟩
        by_cases heq : id = nds.size
        · subst heq; rfl
        · have hlt' : id < nds.size := by simp at hlt; omega
          rw [array_getD_push_lt nds w hlt'] at hget
          have hsome := (hbij w id).mpr ⟨hlt', hget⟩
          rw [hf] at hsome; cases hsome
    · rw [hne w hwk, hbij w id]
      constructor
      · rintro ⟨hlt, hget⟩
        exact ⟨by simp; omega, by rw [array_getD_push_lt nds k hlt]; exact hget⟩
      · rintro ⟨hlt, hget⟩
        by_cases heq : id = nds.size
        · subst heq; rw [array_getD_push_eq] at hget; exact absurd hget.symm hwk
        · have hlt' : id < nds.size := by simp at hlt; omega
          rw [array_getD_push_lt nds k hlt'] at hget
          exact ⟨hlt', hget⟩

private theorem array_toList_push_nodup {a : Array Nat} {x : Nat}
    (hnd : a.toList.Nodup) (hnot : x ∉ a.toList) : (a.push x).toList.Nodup := by
  rw [Array.toList_push, List.nodup_append]
  exact ⟨hnd, List.nodup_singleton x, fun y hy z hz => by
    simp only [List.mem_singleton] at hz; subst hz; intro heq; subst heq; exact hnot hy⟩

private theorem emitCand302_inv {gamMeta : Array GamMeta302} {bktGams : List Nat} {bkt : D2Bucket}
    {aj t srcId lCur eCur : Nat} {nd : D2NdKey2} {sCur sNxt : Sig302} {prevOV : V302}
    {xyOn : Bool} {gLC radScur : List (Nat × Rat)} {gAddV : Nat} {h3V : Bool}
    {acc : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.SectorBuildAcc}
    {bk : D2BlockKind} {de dl : Nat} {oBlkL oBlkR : V302}
    {oRG oRT oLG oLT : Nat} {fb bb : List Nat} {cb : List D2CutOption}
    {ieb : List Nat} {svb : List V302} {h3B : Bool}
    (hInv : SectorStepInv t aj acc) :
    SectorStepInv t aj
      (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.emitCand302 gamMeta bktGams bkt aj t srcId lCur eCur nd sCur sNxt prevOV
        xyOn gLC radScur gAddV h3V acc bk de dl oBlkL oBlkR oRG oRT oLG oLT fb bb cb ieb svb h3B) := by
  rcases acc with ⟨nX, tX, mX, vmX, vlX, nxX, stX⟩
  rcases hInv with ⟨hMpWf0, hMpBij0, hVmpWf0, hVmpBij0, hNxNodup0, hNxLt0, hNxMid0⟩
  dsimp only at hMpWf0 hMpBij0 hVmpWf0 hVmpBij0 hNxNodup0 hNxLt0 hNxMid0
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.emitCand302
  dsimp only
  by_cases hlast : (t == aj - 1) = true
  · simp only [hlast, ↓reduceIte]
    set endK : D2NdKey2 :=
      ⟨aj, 2, 0, eCur + de, ⟨0, 0, 0, 0, 0⟩, 0, 0,
       if t == 0 then oRG else nd.foG, if t == 0 then oRT else nd.foT, oLG, oLT,
       stX.hasH3 && (nd.h3 || h3V || h3B)⟩
    have hN := internN302_inv hMpWf0 hMpBij0 endK
    rcases hN with ⟨hIdLt, hSzLe, hNew, hOld, hMpWf, hMpBij⟩
    have hnotLt : ¬(t < aj - 1) := by
      have heq : t = aj - 1 := beq_iff_eq.mp hlast
      omega
    refine ⟨hMpWf, hMpBij, hVmpWf0, hVmpBij0, ?_, ?_, fun h => absurd h hnotLt⟩
    · dsimp only
      by_cases hisNew : (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.internN302 mX nX endK).2.1 = true
      · simp only [hisNew, ↓reduceIte]
        apply array_toList_push_nodup hNxNodup0
        intro hmem
        have hlt := hNxLt0 _ hmem
        have heq := (hNew hisNew).1
        omega
      · simp only [hisNew, Bool.false_eq_true, ↓reduceIte]
        exact hNxNodup0
    · intro id hid
      dsimp only at hid ⊢
      by_cases hisNew : (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.internN302 mX nX endK).2.1 = true
      · simp only [hisNew, ↓reduceIte] at hid
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hid
        rcases hid with h1 | rfl
        · exact lt_of_lt_of_le (hNxLt0 id h1) hSzLe
        · exact hIdLt
      · simp only [hisNew, Bool.false_eq_true, ↓reduceIte] at hid
        exact lt_of_lt_of_le (hNxLt0 id hid) hSzLe
  · simp only [hlast, Bool.false_eq_true, ↓reduceIte]
    have hV := internV302_inv hVmpWf0 hVmpBij0 oBlkR
    rcases hV with ⟨hOidLt, hVlLe, hVmpWf, hVmpBij⟩
    set resV := DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.internV302 vmX vlX oBlkR
    set midK : D2NdKey2 :=
      ⟨t + 1, 1, lCur + gAddV + dl, eCur + de, sNxt, resV.1, oLG,
       if t == 0 then oRG else nd.foG, if t == 0 then oRT else nd.foT, 0, 0,
       nd.h3 || h3V || h3B⟩
    have hN := internN302_inv hMpWf0 hMpBij0 midK
    rcases hN with ⟨hIdLt, hSzLe, hNew, hOld, hMpWf, hMpBij⟩
    refine ⟨hMpWf, hMpBij, hVmpWf, hVmpBij, ?_, ?_, ?_⟩
    · dsimp only
      by_cases hisNew : (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.internN302 mX nX midK).2.1 = true
      · simp only [hisNew, ↓reduceIte]
        apply array_toList_push_nodup hNxNodup0
        intro hmem
        have hlt := hNxLt0 _ hmem
        have heq := (hNew hisNew).1
        omega
      · simp only [hisNew, Bool.false_eq_true, ↓reduceIte]
        exact hNxNodup0
    · intro id hid
      dsimp only at hid ⊢
      by_cases hisNew : (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.internN302 mX nX midK).2.1 = true
      · simp only [hisNew, ↓reduceIte] at hid
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hid
        rcases hid with h1 | rfl
        · exact lt_of_lt_of_le (hNxLt0 id h1) hSzLe
        · exact hIdLt
      · simp only [hisNew, Bool.false_eq_true, ↓reduceIte] at hid
        exact lt_of_lt_of_le (hNxLt0 id hid) hSzLe
    · intro htlt id hid
      dsimp only at hid ⊢
      by_cases hisNew : (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.internN302 mX nX midK).2.1 = true
      · simp only [hisNew, ↓reduceIte] at hid
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hid
        rcases hid with h1 | rfl
        · have hlt := hNxLt0 id h1
          have hget := hOld id hlt
          obtain ⟨h1', h2', h3', h4', h5'⟩ := hNxMid0 htlt id h1
          rw [hget]
          exact ⟨h1', h2', h3', h4', lt_of_lt_of_le h5' hVlLe⟩
        · have hget := (hNew hisNew).2
          rw [hget]
          exact ⟨rfl, rfl, rfl, rfl, hOidLt⟩
      · simp only [hisNew, Bool.false_eq_true, ↓reduceIte] at hid
        have hlt := hNxLt0 id hid
        have hget := hOld id hlt
        obtain ⟨h1', h2', h3', h4', h5'⟩ := hNxMid0 htlt id hid
        rw [hget]
        exact ⟨h1', h2', h3', h4', lt_of_lt_of_le h5' hVlLe⟩

private theorem sectorStepInv_updSt {t aj : Nat} {acc : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.SectorBuildAcc}
    (hInv : SectorStepInv t aj acc) (s' : D2BuilderState) :
    SectorStepInv t aj (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2.1, acc.2.2.2.2.1, acc.2.2.2.2.2.1, s') :=
  ⟨hInv.mp_wf, hInv.mp_bij, hInv.vmp_wf, hInv.vmp_bij, hInv.nx_nodup, hInv.nx_lt, hInv.nx_mid⟩

private theorem list_foldl_inv {α β : Type} {P : β → Prop} {f : β → α → β}
    (hf : ∀ b a, P b → P (f b a)) (xs : List α) {b : β} (hb : P b) :
    P (xs.foldl f b) := by
  induction xs generalizing b with
  | nil => exact hb
  | cons x xs ih => exact ih (hf b x hb)

private theorem sectorStepSNxt_302_inv {cert : K302FullCert} {gamMeta : Array GamMeta302}
    {bktGams : List Nat} {bkt : D2Bucket} {eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur : Nat}
    {tau : V302} {nd : D2NdKey2} {sCur : Sig302} {prevOV : V302} {xyOn : Bool}
    {gLC glSo1 glSo2 radScur radBlk : List (Nat × Rat)}
    {acc : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.SectorBuildAcc} (hInv : SectorStepInv t aj acc) (sNxt : Sig302) :
    SectorStepInv t aj
      (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepSNxt_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff
        t remVerts remEdges srcId lCur eCur tau nd sCur prevOV xyOn gLC glSo1 glSo2 radScur radBlk acc sNxt) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepSNxt_302
  have hC2 : SectorStepInv t aj
      (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepC2_302 cert gamMeta bktGams bkt eTot sj aj Lj sMaxEff
        t remVerts remEdges srcId lCur eCur tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur
        (if t < aj - 1 then sNxt.g else 0) (acc.2.2.2.2.2.2.hasH3 && decide (t < aj - 1) && decide (sNxt.g ≥ cert.hd.gmm)) acc) := by
    unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepC2_302
    by_cases h1 : (acc.2.2.2.2.2.2.forbidC200 && sCur.xb == 0 && sNxt.xb == 0 && sCur.g == 0 && sNxt.g == 0) = true
    · simp only [h1, ↓reduceIte]; exact hInv
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (!(if t < aj - 1 then decide (lCur + (if t < aj - 1 then sNxt.g else 0) ≤ Lj) &&
          decide (Lj - (lCur + (if t < aj - 1 then sNxt.g else 0)) ≤ remVerts * cert.hd.gmc + min (eTot - eCur) (remEdges * sMaxEff) * cert.hd.gmt)
          else (lCur + (if t < aj - 1 then sNxt.g else 0)) == Lj)) = true
      · simp only [h2, ↓reduceIte]; exact hInv
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        exact emitCand302_inv (sectorStepInv_updSt hInv _)
  have hC4 : ∀ a, SectorStepInv t aj a → SectorStepInv t aj
      (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepC4_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff
        t remVerts remEdges srcId lCur eCur tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur radBlk
        (if t < aj - 1 then sNxt.g else 0) (acc.2.2.2.2.2.2.hasH3 && decide (t < aj - 1) && decide (sNxt.g ≥ cert.hd.gmm)) a) := by
    intro a ha
    unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepC4_302
    by_cases h1 : (!cert.hd.ac4 || decide (eCur + 1 > eTot)) = true
    · simp only [h1, ↓reduceIte]; exact ha
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      refine list_foldl_inv (fun b gT0 hb => ?_) _ ha
      unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepC4Body_302
      by_cases h2 : (!(if t < aj - 1 then decide (lCur + (if t < aj - 1 then sNxt.g else 0) + (gT0 + 1) ≤ Lj) &&
          decide (Lj - (lCur + (if t < aj - 1 then sNxt.g else 0) + (gT0 + 1)) ≤ remVerts * cert.hd.gmc + min (eTot - (eCur + 1)) (remEdges * sMaxEff) * cert.hd.gmt)
          else (lCur + (if t < aj - 1 then sNxt.g else 0) + (gT0 + 1)) == Lj)) = true
      · simp only [h2, ↓reduceIte]; exact hb
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        exact emitCand302_inv (sectorStepInv_updSt hb _)
  have hC6 : ∀ a, SectorStepInv t aj a → SectorStepInv t aj
      (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepC6_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff
        t remVerts remEdges srcId lCur eCur tau nd sCur sNxt prevOV xyOn gLC glSo1 glSo2 radScur radBlk
        (if t < aj - 1 then sNxt.g else 0) (acc.2.2.2.2.2.2.hasH3 && decide (t < aj - 1) && decide (sNxt.g ≥ cert.hd.gmm)) a) := by
    intro a ha
    unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepC6_302
    by_cases h1 : (!cert.hd.ac6 || decide (eCur + 2 > eTot)) = true
    · simp only [h1, ↓reduceIte]; exact ha
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      refine list_foldl_inv (fun b gA hb => list_foldl_inv (fun c gB hc => ?_) _ hb) _ ha
      unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepC6B_302
      by_cases h2 : (!(if t < aj - 1 then decide (lCur + (if t < aj - 1 then sNxt.g else 0) + gA + gB ≤ Lj) &&
          decide (Lj - (lCur + (if t < aj - 1 then sNxt.g else 0) + gA + gB) ≤ remVerts * cert.hd.gmc + min (eTot - (eCur + 2)) (remEdges * sMaxEff) * cert.hd.gmt)
          else (lCur + (if t < aj - 1 then sNxt.g else 0) + gA + gB) == Lj)) = true
      · simp only [h2, ↓reduceIte]; exact hc
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        refine list_foldl_inv (fun d dg hd => ?_) _ hc
        unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepC6Dg_302
        exact emitCand302_inv (sectorStepInv_updSt hd _)
  exact hC6 _ (hC4 _ hC2)

private theorem sectorLayer302_inv {cert : K302FullCert} {gamMeta : Array GamMeta302}
    {bktGams : List Nat} {bkt : D2Bucket} {eTot sj aj Lj sjt sMaxEff : Nat}
    {tau : V302} {sStart sEnd : Sig302} {xyOn : Bool}
    {gLC gx0Gl gy0Gl radX radY : List (Nat × Rat)}
    {t : Nat} {acc : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.SectorBuildAcc}
    (hInv : SectorSortInv t aj acc) :
    SectorSortInv (t + 1) aj
      (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorLayer302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff
        tau sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY acc t) := by
  rcases acc with ⟨nds, trs, mp, vmp, vlist, curIds, s⟩
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorLayer302
  dsimp only
  have hStep0 : SectorStepInv t aj (nds, trs, mp, vmp, vlist, #[], s) :=
    ⟨hInv.mp_wf, hInv.mp_bij, hInv.vmp_wf, hInv.vmp_bij,
     by simp, fun _ h => by simp at h, fun _ _ h => by simp at h⟩
  have hFold : SectorStepInv t aj
      ((if t == 0 || curIds.size ≤ 1 then curIds
        else curIds.mergeSort (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.cmpD2Nd2 nds vlist)).foldl
        (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepSrc_302 cert gamMeta bktGams bkt eTot sj aj Lj sjt sMaxEff t
          (if aj ≥ t + 2 then aj - 2 - t else 0) (aj - 1 - t) tau sStart xyOn gLC
          (if sj == 0 && t == 0 then gx0Gl else []) (if sj == 0 && t == aj - 1 then gy0Gl else [])
          radX radY (if t == aj - 1 then [sEnd] else (List.range (cert.hd.gmc + 1)).map (fun g => ⟨0, g, 0, sjt, 0⟩)))
        (nds, trs, mp, vmp, vlist, #[], s)) := by
    rw [← Array.foldl_toList]
    refine list_foldl_inv (P := SectorStepInv t aj) (fun b srcId hb => ?_) _ hStep0
    unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepSrc_302
    dsimp +zetaHave only
    exact list_foldl_inv (P := SectorStepInv t aj) (fun c sNxt hc => sectorStepSNxt_302_inv hc sNxt) _ hb
  exact ⟨hFold.mp_wf, hFold.mp_bij, hFold.vmp_wf, hFold.vmp_bij,
    hFold.nx_nodup, hFold.nx_lt, fun _ htlt => hFold.nx_mid (by omega)⟩

private theorem sectorSortInv_init (aj : Nat) (st0 : D2BuilderState) :
    let rootKey : D2NdKey2 := ⟨0, 0, 0, 0, ⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, false⟩
    SectorSortInv 0 aj
      (#[rootKey], #[], (K2Map.empty 64).insert rootKey 0, K2Map.empty 32, #[], #[0], st0) := by
  intro rootKey
  have hE : K2MapFullWF (K2Map.empty 64 : K2Map D2NdKey2 Nat) := k2Map_empty_fullWF 64
  obtain ⟨hWf, hSelf, hNe⟩ := k2Map_insert_fullWF hE rootKey 0
  have hEmptyFind : ∀ {α β : Type} [K2Key α] [LawfulK2Key α] (c : Nat) (k : α),
      (K2Map.empty c : K2Map α β).find? k = none := by
    intro α β _ _ c k
    cases hf : (K2Map.empty c : K2Map α β).find? k with
    | none => rfl
    | some v =>
      rcases (k2Map_find?_eq_some_iff (k2Map_empty_fullWF c) k v).mp hf with ⟨i, hi, hg⟩
      simp [K2Map.empty] at hg
  refine ⟨hWf, fun k id => ?_, k2Map_empty_fullWF 32, fun v id => ?_,
    by simp, fun id hid => by simp at hid; subst hid; simp, fun h0 => by omega⟩
  · by_cases hk : k = rootKey
    · subst hk; rw [hSelf]
      constructor
      · intro h; rcases Option.some.inj h with rfl; exact ⟨by simp, rfl⟩
      · rintro ⟨hlt, _⟩; simp at hlt; subst hlt; rfl
    · rw [hNe k hk, hEmptyFind 64 k]
      constructor
      · intro h; cases h
      · rintro ⟨hlt, hget⟩; simp at hlt; subst hlt
        change rootKey = k at hget; exact absurd hget.symm hk
  · rw [hEmptyFind 32 v]
    constructor
    · intro h; cases h
    · rintro ⟨hlt, _⟩; simp at hlt

/-! ### Exact Parity of `D2BuilderState`, `buildSooCost302`, `getC2/C4/C6`, `buildOneSector302Exact`, `buildOneBucket302`, `auditBucketCons302`, `buildAllBucketsByBi302` -/

private theorem nk_ratDiv_eq (a b : Rat) :
    NativeKernel.VoronoiK2.ratDiv a b = DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.ratDiv a b := rfl

private theorem nk_ratMin_eq (a b : Rat) :
    NativeKernel.VoronoiK2.ratMin a b = DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.ratMin a b := rfl

private theorem nk_getIE_eq (st : NativeKernel.VoronoiK3B.D2BuilderState)
    (k : NativeKernel.VoronoiK3B.IE302) :
    let r1 := st.getIE k
    let r2 := (trD2BuilderState st).getIE (trIE302 k)
    r2.1 = r1.1 ∧ r2.2 = trD2BuilderState r1.2 := by
  unfold NativeKernel.VoronoiK3B.D2BuilderState.getIE D2BuilderState.getIE
  dsimp only [trD2BuilderState]
  rw [mapK2Map_find? trIE302 id trIE302_hash trIE302_beq]
  cases st.ieMap.find? k with
  | some id => exact ⟨rfl, rfl⟩
  | none =>
    dsimp only [Option.map]
    refine ⟨by simp, ?_⟩
    simp only [Array.size_map, Array.map_push]
    congr 1
    exact mapK2Map_insert trIE302 id trIE302_hash trIE302_beq st.ieMap k st.ieList.size

private theorem nk_sortCorners3_eq (c0 c1 c2 : NativeKernel.VoronoiK3B.Corner302) :
    let r1 := NativeKernel.VoronoiK3B.sortCorners3 c0 c1 c2
    let r2 := DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sortCorners3 (trCorner302 c0) (trCorner302 c1) (trCorner302 c2)
    r2 = (trCorner302 r1.1, trCorner302 r1.2.1, trCorner302 r1.2.2.1,
          r1.2.2.2.1, r1.2.2.2.2.1, r1.2.2.2.2.2) := by
  unfold NativeKernel.VoronoiK3B.sortCorners3 DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sortCorners3
  simp only [← trCorner302_cmp]
  split_ifs <;> rfl

private theorem nk_regFace_eq (st : NativeKernel.VoronoiK3B.D2BuilderState) (ft : Nat)
    (c0 c1 c2 : NativeKernel.VoronoiK3B.Corner302) (gl0 : List (Nat × Nat × Rat) := []) :
    let r1 := st.regFace ft c0 c1 c2 gl0
    let r2 := (trD2BuilderState st).regFace ft (trCorner302 c0) (trCorner302 c1) (trCorner302 c2) gl0
    r2.1 = r1.1 ∧ r2.2 = trD2BuilderState r1.2 := by
  unfold NativeKernel.VoronoiK3B.D2BuilderState.regFace D2BuilderState.regFace
  rw [nk_sortCorners3_eq]
  dsimp only [trD2BuilderState]
  set r := NativeKernel.VoronoiK3B.sortCorners3 c0 c1 c2
  let leFn : (Nat × Nat × Rat) → (Nat × Nat × Rat) → Bool :=
    fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 ≤ b.2.1)
  have hgo : ∀ (x : Nat × Nat × Rat) (acc : List (Nat × Nat × Rat)),
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.D2BuilderState.regFace.go x leFn acc =
        NativeKernel.VoronoiK3B.D2BuilderState.regFace.go x leFn acc := by
    intro x acc
    induction acc with
    | nil => rfl
    | cons y ys ih =>
      unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.D2BuilderState.regFace.go
        NativeKernel.VoronoiK3B.D2BuilderState.regFace.go
      split_ifs <;> simp [ih]
  set gl : Array (Nat × Nat × Rat) :=
    if gl0.isEmpty then #[]
    else
      let remap (oi : Nat) : Nat := if oi == r.2.2.2.1 then 0 else if oi == r.2.2.2.2.1 then 1 else 2
      let mapped := gl0.filterMap fun (oi, gi, cf) =>
        if cf.num == 0 then none else some (remap oi, gi, cf)
      (mapped.foldl (fun acc x =>
        NativeKernel.VoronoiK3B.D2BuilderState.regFace.go x leFn acc) []).toArray
  have hgl :
      (if gl0.isEmpty = true then #[]
       else
         let remap (oi : Nat) : Nat := if oi == r.2.2.2.1 then 0 else if oi == r.2.2.2.2.1 then 1 else 2
         let mapped := gl0.filterMap fun (oi, gi, cf) =>
           if cf.num == 0 then none else some (remap oi, gi, cf)
         (mapped.foldl (fun acc x =>
           DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.D2BuilderState.regFace.go x leFn acc) []).toArray) = gl := by
    dsimp only [gl]
    split_ifs
    · rfl
    · congr 1; congr 1; funext acc x; exact hgo x acc
  set key : NativeKernel.VoronoiK3B.FSpecKey302 := ⟨ft, r.1, r.2.1, r.2.2.1, gl⟩
  have hk : (⟨ft, trCorner302 r.1, trCorner302 r.2.1, trCorner302 r.2.2.1, gl⟩ : FSpecKey302) =
      trFSpecKey302 key := rfl
  have hfind : (mapK2Map trFSpecKey302 id st.fMap).find? (trFSpecKey302 key) =
      (st.fMap.find? key).map id :=
    mapK2Map_find? trFSpecKey302 id trFSpecKey302_hash trFSpecKey302_beq st.fMap key
  rw [hgl, hk, hfind]
  cases st.fMap.find? key with
  | some id => exact ⟨rfl, rfl⟩
  | none =>
    dsimp only [Option.map]
    refine ⟨by simp, ?_⟩
    simp only [Array.size_map, Array.map_push]
    congr 1
    exact mapK2Map_insert trFSpecKey302 id trFSpecKey302_hash trFSpecKey302_beq st.fMap key st.fList.size

private theorem nk_sortRatPairs_eq (xs : List (Nat × Rat)) :
    NativeKernel.VoronoiK3B.sortRatPairs xs = DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sortRatPairs xs := by
  unfold NativeKernel.VoronoiK3B.sortRatPairs DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sortRatPairs
  dsimp only
  congr 1; congr 1
  funext acc x
  induction acc with
  | nil => rfl
  | cons y ys ih =>
    unfold NativeKernel.VoronoiK3B.sortRatPairs.go DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sortRatPairs.go
    split_ifs <;> simp [ih]

private theorem nk_regBnd_eq (st : NativeKernel.VoronoiK3B.D2BuilderState)
    (ou ov : NativeKernel.VoronoiK3B.V302) (ekOO : NativeKernel.VoronoiK3B.E302)
    (gL gf1i gf1j : List (Nat × Rat)) (isCut : Bool) :
    let r1 := st.regBnd ou ov ekOO gL gf1i gf1j isCut
    let r2 := (trD2BuilderState st).regBnd (trV302 ou) (trV302 ov) (trE302 ekOO) gL gf1i gf1j isCut
    r2.1 = r1.1 ∧ r2.2 = trD2BuilderState r1.2 := by
  unfold NativeKernel.VoronoiK3B.D2BuilderState.regBnd D2BuilderState.regBnd
  dsimp only [trD2BuilderState]
  simp only [← nk_sortRatPairs_eq]
  set key : NativeKernel.VoronoiK3B.BSpecKey302 :=
    ⟨ou, ov, ekOO, NativeKernel.VoronoiK3B.sortRatPairs gL,
     NativeKernel.VoronoiK3B.sortRatPairs gf1i, NativeKernel.VoronoiK3B.sortRatPairs gf1j, isCut⟩
  have hk : (⟨trV302 ou, trV302 ov, trE302 ekOO, NativeKernel.VoronoiK3B.sortRatPairs gL,
      NativeKernel.VoronoiK3B.sortRatPairs gf1i, NativeKernel.VoronoiK3B.sortRatPairs gf1j, isCut⟩ : BSpecKey302) =
      trBSpecKey302 key := rfl
  rw [hk, mapK2Map_find? trBSpecKey302 id trBSpecKey302_hash trBSpecKey302_beq]
  cases st.bMap.find? key with
  | some id => exact ⟨rfl, rfl⟩
  | none =>
    dsimp only [Option.map]
    refine ⟨by simp, ?_⟩
    simp only [Array.size_map, Array.map_push]
    congr 1
    exact mapK2Map_insert trBSpecKey302 id trBSpecKey302_hash trBSpecKey302_beq st.bMap key st.bList.size

private theorem tr_getIE (st : NativeKernel.VoronoiK3B.D2BuilderState)
    (k : NativeKernel.VoronoiK3B.IE302) :
    (trD2BuilderState st).getIE (trIE302 k) = ((st.getIE k).1, trD2BuilderState (st.getIE k).2) :=
  Prod.ext (nk_getIE_eq st k).1 (nk_getIE_eq st k).2

private theorem tr_regFace (st : NativeKernel.VoronoiK3B.D2BuilderState) (ft : Nat)
    (c0 c1 c2 : NativeKernel.VoronoiK3B.Corner302) (gl0 : List (Nat × Nat × Rat) := []) :
    (trD2BuilderState st).regFace ft (trCorner302 c0) (trCorner302 c1) (trCorner302 c2) gl0 =
      ((st.regFace ft c0 c1 c2 gl0).1, trD2BuilderState (st.regFace ft c0 c1 c2 gl0).2) :=
  Prod.ext (nk_regFace_eq st ft c0 c1 c2 gl0).1 (nk_regFace_eq st ft c0 c1 c2 gl0).2

private theorem tr_regBnd (st : NativeKernel.VoronoiK3B.D2BuilderState)
    (ou ov : NativeKernel.VoronoiK3B.V302) (ekOO : NativeKernel.VoronoiK3B.E302)
    (gL gf1i gf1j : List (Nat × Rat)) (isCut : Bool) :
    (trD2BuilderState st).regBnd (trV302 ou) (trV302 ov) (trE302 ekOO) gL gf1i gf1j isCut =
      ((st.regBnd ou ov ekOO gL gf1i gf1j isCut).1,
       trD2BuilderState (st.regBnd ou ov ekOO gL gf1i gf1j isCut).2) :=
  Prod.ext (nk_regBnd_eq st ou ov ekOO gL gf1i gf1j isCut).1 (nk_regBnd_eq st ou ov ekOO gL gf1i gf1j isCut).2

private theorem nk_svOf302_eq (secTag xyOn : Bool) (s : NativeKernel.VoronoiK3B.Sig302) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.svOf302 secTag xyOn (trSig302 s) =
      trV302 (NativeKernel.VoronoiK3B.svOf302 secTag xyOn s) := by
  rcases s with ⟨xb, g, tp, sjt, pt⟩
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.svOf302 NativeKernel.VoronoiK3B.svOf302 trSig302
  split_ifs <;> rfl

private theorem nk_oBetween302_eq (secTag xyOn : Bool) (s1 s2 : NativeKernel.VoronoiK3B.Sig302)
    (sj lOff Lj gX gY : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.oBetween302 secTag xyOn (trSig302 s1) (trSig302 s2) sj lOff Lj gX gY =
      trV302 (NativeKernel.VoronoiK3B.oBetween302 secTag xyOn s1 s2 sj lOff Lj gX gY) := by
  rcases s1 with ⟨xb1, g1, tp1, sjt1, pt1⟩
  rcases s2 with ⟨xb2, g2, tp2, sjt2, pt2⟩
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.oBetween302 NativeKernel.VoronoiK3B.oBetween302 trSig302
  dsimp +zetaHave only
  split_ifs <;> rfl

private theorem nk_o3Label302_eq (secTag keepO3Gb : Bool) (g pos tp gbp gbn sjt pt : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.o3Label302 secTag keepO3Gb g pos tp gbp gbn sjt pt =
      trV302 (NativeKernel.VoronoiK3B.o3Label302 secTag keepO3Gb g pos tp gbp gbn sjt pt) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.o3Label302 NativeKernel.VoronoiK3B.o3Label302
  split_ifs <;> rfl

private theorem nk_soKey302_eq (sub : Nat) (sv o : NativeKernel.VoronoiK3B.V302) (gVal : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.soKey302 sub (trV302 sv) (trV302 o) gVal =
      trE302 (NativeKernel.VoronoiK3B.soKey302 sub sv o gVal) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.soKey302 NativeKernel.VoronoiK3B.soKey302
  split_ifs <;> rfl

private theorem nk_sdKey302_eq (sub : Nat) (tau : NativeKernel.VoronoiK3B.V302) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sdKey302 sub (trV302 tau) =
      trE302 (NativeKernel.VoronoiK3B.sdKey302 sub tau) := rfl

private theorem list_map_getD {α β : Type} (f : α → β) (xs : List α) (i : Nat) (d : α) :
    (xs.map f).getD i (f d) = f (xs.getD i d) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem trD2BuilderState_secTag (st : NativeKernel.VoronoiK3B.D2BuilderState) :
    (trD2BuilderState st).secTag = st.secTag := rfl
private theorem trD2BuilderState_keepO3Gb (st : NativeKernel.VoronoiK3B.D2BuilderState) :
    (trD2BuilderState st).keepO3Gb = st.keepO3Gb := rfl
private theorem trD2BuilderState_tieC6Ie (st : NativeKernel.VoronoiK3B.D2BuilderState) :
    (trD2BuilderState st).tieC6Ie = st.tieC6Ie := rfl
private theorem trD2BuilderState_e1Flag (st : NativeKernel.VoronoiK3B.D2BuilderState) :
    (trD2BuilderState st).e1Flag = st.e1Flag := rfl
private theorem trD2BuilderState_mFrac (st : NativeKernel.VoronoiK3B.D2BuilderState) :
    (trD2BuilderState st).mFrac = st.mFrac := rfl
private theorem trD2BuilderState_hasH3 (st : NativeKernel.VoronoiK3B.D2BuilderState) :
    (trD2BuilderState st).hasH3 = st.hasH3 := rfl
private theorem trD2BuilderState_forbidC200 (st : NativeKernel.VoronoiK3B.D2BuilderState) :
    (trD2BuilderState st).forbidC200 = st.forbidC200 := rfl
private theorem trD2BuilderState_xySplitReq (st : NativeKernel.VoronoiK3B.D2BuilderState) :
    (trD2BuilderState st).xySplitReq = st.xySplitReq := rfl

private theorem trSig302_xb (s : NativeKernel.VoronoiK3B.Sig302) : (trSig302 s).xb = s.xb := rfl
private theorem trSig302_g (s : NativeKernel.VoronoiK3B.Sig302) : (trSig302 s).g = s.g := rfl
private theorem trSig302_tp (s : NativeKernel.VoronoiK3B.Sig302) : (trSig302 s).tp = s.tp := rfl
private theorem trSig302_sjt (s : NativeKernel.VoronoiK3B.Sig302) : (trSig302 s).sjt = s.sjt := rfl
private theorem trSig302_pt (s : NativeKernel.VoronoiK3B.Sig302) : (trSig302 s).pt = s.pt := rfl

private def trSooFoldRes
    (r : List Nat × List Nat × List NativeKernel.VoronoiK3B.D2CutOption × NativeKernel.VoronoiK3B.D2BuilderState) :
    List Nat × List Nat × List D2CutOption × D2BuilderState :=
  (r.1, r.2.1, r.2.2.1.map trD2CutOption, trD2BuilderState r.2.2.2)

private def trSooRes
    (r : NativeKernel.VoronoiK3B.V302 × List Nat × List Nat × List NativeKernel.VoronoiK3B.D2CutOption × NativeKernel.VoronoiK3B.D2BuilderState) :
    V302 × List Nat × List Nat × List D2CutOption × D2BuilderState :=
  (trV302 r.1, r.2.1, r.2.2.1, r.2.2.2.1.map trD2CutOption, trD2BuilderState r.2.2.2.2)

private def trC2Res
    (r : List Nat × List Nat × NativeKernel.VoronoiK3B.D2BuilderState) :
    List Nat × List Nat × D2BuilderState :=
  (r.1, r.2.1, trD2BuilderState r.2.2)

private def trC46Res
    (r : List Nat × List Nat × List NativeKernel.VoronoiK3B.D2CutOption × List Nat × List NativeKernel.VoronoiK3B.V302 × NativeKernel.VoronoiK3B.D2BuilderState) :
    List Nat × List Nat × List D2CutOption × List Nat × List V302 × D2BuilderState :=
  (r.1, r.2.1, r.2.2.1.map trD2CutOption, r.2.2.2.1, r.2.2.2.2.1.map trV302, trD2BuilderState r.2.2.2.2.2)

private theorem nk_soo_some_step_eq (fA bA : List Nat)
    (cA : List NativeKernel.VoronoiK3B.D2CutOption)
    (fi : Nat) (s1 : NativeKernel.VoronoiK3B.D2BuilderState)
    (sv1 oA oB : NativeKernel.VoronoiK3B.V302) (g ai : Nat)
    (glL : List (Nat × Nat × Rat))
    (gTri : List (Nat × Rat) × List (Nat × Rat) × List (Nat × Rat)) :
    (match gTri with
     | (gLB, gf1iB, gf1jB) =>
       let (biO, s2) := (trD2BuilderState s1).regBnd (trV302 oA) (trV302 oB)
         ⟨0, 0, trV302 oA, trV302 oB⟩ gLB gf1iB gf1jB false
       if !s2.e1Flag then (fA ++ [fi], bA ++ [biO], cA.map trD2CutOption, s2)
       else
         let (fiC, s3) := s2.regFace 2
           ⟨trV302 sv1, some ⟨1, 0, trV302 oA, trV302 oB⟩, 1, none, 0⟩
           ⟨trV302 oA, some (trE302 (NativeKernel.VoronoiK3B.soKey302 (if ai == g - 1 then 1 else 2) sv1 oB g)), -1, none, 0⟩
           ⟨trV302 oB, some (trE302 (NativeKernel.VoronoiK3B.soKey302 (if ai == 0 then 0 else 2) sv1 oA g)), 1, none, 0⟩ glL
         let (biC, s4) := s3.regBnd (trV302 oA) (trV302 oB)
           ⟨1, 0, trV302 oA, trV302 oB⟩ gLB gf1iB gf1jB true
         (fA ++ [fi], bA ++ [biO], cA.map trD2CutOption ++ [⟨fi, biO, fiC, biC⟩], s4)) =
    trSooFoldRes (match gTri with
     | (gLB, gf1iB, gf1jB) =>
       let (biO, s2) := s1.regBnd oA oB ⟨0, 0, oA, oB⟩ gLB gf1iB gf1jB false
       if !s2.e1Flag then (fA ++ [fi], bA ++ [biO], cA, s2)
       else
         let (fiC, s3) := s2.regFace 2
           ⟨sv1, some ⟨1, 0, oA, oB⟩, 1, none, 0⟩
           ⟨oA, some (NativeKernel.VoronoiK3B.soKey302 (if ai == g - 1 then 1 else 2) sv1 oB g), -1, none, 0⟩
           ⟨oB, some (NativeKernel.VoronoiK3B.soKey302 (if ai == 0 then 0 else 2) sv1 oA g), 1, none, 0⟩ glL
         let (biC, s4) := s3.regBnd oA oB ⟨1, 0, oA, oB⟩ gLB gf1iB gf1jB true
         (fA ++ [fi], bA ++ [biO], cA ++ [⟨fi, biO, fiC, biC⟩], s4)) := by
  rcases gTri with ⟨gLB, gf1iB, gf1jB⟩
  dsimp only
  have hRB0 := tr_regBnd s1 oA oB ⟨0, 0, oA, oB⟩ gLB gf1iB gf1jB false
  dsimp only [trE302] at hRB0
  rw [hRB0]
  rcases hR2 : s1.regBnd oA oB ⟨0, 0, oA, oB⟩ gLB gf1iB gf1jB false with ⟨biO, s2⟩
  dsimp (config := { zeta := false, etaStruct := .none }) only
  rw [trD2BuilderState_e1Flag]
  cases s2.e1Flag with
  | false => simp [trSooFoldRes]
  | true =>
    simp (config := { zeta := false, etaStruct := .none }) only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hRF1 := tr_regFace s2 2
      ⟨sv1, some ⟨1, 0, oA, oB⟩, 1, none, 0⟩
      ⟨oA, some (NativeKernel.VoronoiK3B.soKey302 (if ai == g - 1 then 1 else 2) sv1 oB g), -1, none, 0⟩
      ⟨oB, some (NativeKernel.VoronoiK3B.soKey302 (if ai == 0 then 0 else 2) sv1 oA g), 1, none, 0⟩ glL
    change (trD2BuilderState s2).regFace 2
      ⟨trV302 sv1, some ⟨1, 0, trV302 oA, trV302 oB⟩, 1, none, 0⟩
      ⟨trV302 oA, some (trE302 (NativeKernel.VoronoiK3B.soKey302 (if ai == g - 1 then 1 else 2) sv1 oB g)), -1, none, 0⟩
      ⟨trV302 oB, some (trE302 (NativeKernel.VoronoiK3B.soKey302 (if ai == 0 then 0 else 2) sv1 oA g)), 1, none, 0⟩ glL = _ at hRF1
    rw [hRF1]
    rcases hR3 : s2.regFace 2 _ _ _ _ with ⟨fiC, s3⟩
    dsimp (config := { zeta := false, etaStruct := .none }) only
    have hRB1 := tr_regBnd s3 oA oB ⟨1, 0, oA, oB⟩ gLB gf1iB gf1jB true
    dsimp only [trE302] at hRB1
    rw [hRB1]
    rcases hR4 : s3.regBnd oA oB ⟨1, 0, oA, oB⟩ gLB gf1iB gf1jB true with ⟨biC, s4⟩
    simp [trSooFoldRes, trD2CutOption]

private theorem nk_buildSooCost302_eq (st0 : NativeKernel.VoronoiK3B.D2BuilderState)
    (gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302) (bktGams : List Nat)
    (bkt : NativeKernel.VoronoiK3B.D2Bucket) (sig : NativeKernel.VoronoiK3B.Sig302)
    (oL oR : NativeKernel.VoronoiK3B.V302) (gbp gbn : Nat) (xyOn : Bool)
    (gLC : List (Nat × Rat)) (endRole : Option Nat) (firstRadGf1i : List (Nat × Rat)) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.buildSooCost302 (trD2BuilderState st0) (gamMeta.map trGamMeta302)
      bktGams (trD2Bucket bkt) (trSig302 sig) (trV302 oL) (trV302 oR) gbp gbn xyOn gLC endRole firstRadGf1i =
    trSooRes (NativeKernel.VoronoiK3B.buildSooCost302 st0 gamMeta bktGams bkt sig oL oR gbp gbn xyOn
      gLC endRole firstRadGf1i) := by
  have hTrRF : ∀ (tag : Nat) (st : NativeKernel.VoronoiK3B.D2BuilderState)
      (sv oa ob : NativeKernel.VoronoiK3B.V302) (eka ekb : NativeKernel.VoronoiK3B.E302)
      (gl : List (Nat × Nat × Rat)),
      (trD2BuilderState st).regFace 2
        ⟨trV302 sv, some ⟨tag, 0, trV302 oa, trV302 ob⟩, 1, none, 0⟩
        ⟨trV302 oa, some (trE302 ekb), -1, none, 0⟩
        ⟨trV302 ob, some (trE302 eka), 1, none, 0⟩ gl =
      (let (fi, st') := st.regFace 2
        ⟨sv, some ⟨tag, 0, oa, ob⟩, 1, none, 0⟩
        ⟨oa, some ekb, -1, none, 0⟩ ⟨ob, some eka, 1, none, 0⟩ gl
       (fi, trD2BuilderState st')) := by
    intro tag st sv oa ob eka ekb gl
    exact tr_regFace st 2 ⟨sv, some ⟨tag, 0, oa, ob⟩, 1, none, 0⟩
      ⟨oa, some ekb, -1, none, 0⟩ ⟨ob, some eka, 1, none, 0⟩ gl
  have hTrRB : ∀ (tag : Nat) (st : NativeKernel.VoronoiK3B.D2BuilderState)
      (oa ob : NativeKernel.VoronoiK3B.V302) (gLB gf1iB gf1jB : List (Nat × Rat)) (isCut : Bool),
      (trD2BuilderState st).regBnd (trV302 oa) (trV302 ob)
        ⟨tag, 0, trV302 oa, trV302 ob⟩ gLB gf1iB gf1jB isCut =
      (let (bi, st') := st.regBnd oa ob ⟨tag, 0, oa, ob⟩ gLB gf1iB gf1jB isCut
       (bi, trD2BuilderState st')) := by
    intro tag st oa ob gLB gf1iB gf1jB isCut
    exact tr_regBnd st oa ob ⟨tag, 0, oa, ob⟩ gLB gf1iB gf1jB isCut
  have hgm : ∀ gi, (gamMeta.map trGamMeta302).getD gi default = trGamMeta302 (gamMeta.getD gi default) :=
    fun gi => array_map_getD trGamMeta302 gamMeta gi default
  unfold NativeKernel.VoronoiK3B.buildSooCost302 DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.buildSooCost302
  have hsv : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.svOf302 st0.secTag xyOn (trSig302 sig) =
      trV302 (NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn sig) := nk_svOf302_eq st0.secTag xyOn sig
  rw [trD2BuilderState_secTag, trD2BuilderState_keepO3Gb, trD2BuilderState_mFrac,
    trSig302_g, trSig302_tp, trSig302_sjt, trSig302_pt, hsv]
  by_cases hg0 : (sig.g == 0) = true
  · simp (config := { zeta := false }) only [hg0, ↓reduceIte]; rfl
  · simp (config := { zeta := false }) only [hg0, Bool.false_eq_true, ↓reduceIte]
    set sv1 := NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn sig
    set oSeq1 := (oL :: (List.range (sig.g - 1)).map (fun p =>
      NativeKernel.VoronoiK3B.o3Label302 st0.secTag st0.keepO3Gb sig.g p sig.tp gbp gbn sig.sjt sig.pt)) ++ [oR]
    have hoSeq : ((trV302 oL :: (List.range (sig.g - 1)).map (fun p =>
        DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.o3Label302 st0.secTag st0.keepO3Gb sig.g p sig.tp gbp gbn sig.sjt sig.pt)) ++ [trV302 oR]) =
        oSeq1.map trV302 := by
      simp only [oSeq1, List.map_append, List.map_cons, List.map_nil, List.map_map]
      congr 1; congr 1; congr 1; funext p; exact nk_o3Label302_eq _ _ _ _ _ _ _ _ _
    have hFold : ∀ (xs : List Nat)
        (stepNK : (List Nat × List Nat × List NativeKernel.VoronoiK3B.D2CutOption × NativeKernel.VoronoiK3B.D2BuilderState) →
          Nat → List Nat × List Nat × List NativeKernel.VoronoiK3B.D2CutOption × NativeKernel.VoronoiK3B.D2BuilderState),
        (∀ fA bA cA s ai,
          DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.buildSooCost302Step (gamMeta.map trGamMeta302) bktGams
            (trD2Bucket bkt) (trV302 sv1) sig.g (oSeq1.map trV302) st0.mFrac (st0.mFrac * st0.mFrac)
            gLC endRole firstRadGf1i (fA, bA, cA.map trD2CutOption, trD2BuilderState s) ai =
          trSooFoldRes (stepNK (fA, bA, cA, s) ai)) →
        ∀ (fA bA : List Nat) (cA : List NativeKernel.VoronoiK3B.D2CutOption)
          (s : NativeKernel.VoronoiK3B.D2BuilderState),
          xs.foldl (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.buildSooCost302Step (gamMeta.map trGamMeta302) bktGams
            (trD2Bucket bkt) (trV302 sv1) sig.g (oSeq1.map trV302) st0.mFrac (st0.mFrac * st0.mFrac)
            gLC endRole firstRadGf1i) (fA, bA, cA.map trD2CutOption, trD2BuilderState s) =
          trSooFoldRes (xs.foldl stepNK (fA, bA, cA, s)) := by
      intro xs stepNK hStep
      induction xs with
      | nil => intro fA bA cA s; rfl
      | cons ai rest ih =>
        intro fA bA cA s
        simp only [List.foldl_cons]
        rw [hStep fA bA cA s ai]
        dsimp only [trSooFoldRes]
        exact ih _ _ _ _
    have hMain : ∀ (p2 : List Nat × List Nat × List D2CutOption × D2BuilderState)
        (p1 : List Nat × List Nat × List NativeKernel.VoronoiK3B.D2CutOption × NativeKernel.VoronoiK3B.D2BuilderState),
        p2 = trSooFoldRes p1 →
        (match p2 with | (fs, bs, cs, stF) => (trV302 sv1, fs, bs, cs, stF)) =
        trSooRes (match p1 with | (fs, bs, cs, stF) => (sv1, fs, bs, cs, stF)) := by
      intro p2 p1 hp; subst hp; rcases p1 with ⟨fs, bs, cs, stF⟩; rfl
    apply hMain
    rw [hoSeq]
    refine hFold (List.range sig.g) _ ?_ [] [] [] st0
    intro fA bA cA s ai
    generalize hsTr : trD2BuilderState s = sTr
    have hoa : (oSeq1.map trV302).getD ai default = trV302 (oSeq1.getD ai default) :=
      list_map_getD trV302 oSeq1 ai default
    have hob : (oSeq1.map trV302).getD (ai + 1) default = trV302 (oSeq1.getD (ai + 1) default) :=
      list_map_getD trV302 oSeq1 (ai + 1) default
    have hEka : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.soKey302 (if ai == 0 then 0 else 2) (trV302 sv1)
        (trV302 (oSeq1.getD ai default)) sig.g =
        trE302 (NativeKernel.VoronoiK3B.soKey302 (if ai == 0 then 0 else 2) sv1 (oSeq1.getD ai default) sig.g) :=
      nk_soKey302_eq _ _ _ _
    have hEkb : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.soKey302 (if ai == sig.g - 1 then 1 else 2) (trV302 sv1)
        (trV302 (oSeq1.getD (ai + 1) default)) sig.g =
        trE302 (NativeKernel.VoronoiK3B.soKey302 (if ai == sig.g - 1 then 1 else 2) sv1 (oSeq1.getD (ai + 1) default) sig.g) :=
      nk_soKey302_eq _ _ _ _
    have hbGX : (trD2Bucket bkt).gX = bkt.gX := rfl
    have hbL0 : (trD2Bucket bkt).L0 = bkt.L0 := rfl
    have hbGY : (trD2Bucket bkt).gY = bkt.gY := rfl
    have hbL1 : (trD2Bucket bkt).L1 = bkt.L1 := rfl
    have hGlRole : ∀ (role : Nat) (decLt : ∀ u : Nat, Decidable (u < sig.g)),
        bktGams.foldl (fun acc gi =>
          let gm := (gamMeta.map trGamMeta302).getD gi default
          let uHere := if role == 0 then gm.uX else gm.uY
          let cw := DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.ratDiv (mkRat 4 1) (if role == 0 then gm.wa else gm.wd)
          if @decide (uHere < sig.g) (decLt uHere) && ai == uHere then (2, gi, cw) :: acc
          else if uHere == sig.g && ai == sig.g - 1 then (1, gi, cw) :: acc
          else acc) [] =
        bktGams.foldl (fun acc gi =>
          let gm := gamMeta.getD gi default
          let uHere := if role == 0 then gm.uX else gm.uY
          let cw := NativeKernel.VoronoiK2.ratDiv (mkRat 4 1) (if role == 0 then gm.wa else gm.wd)
          if @decide (uHere < sig.g) (decLt uHere) && ai == uHere then (2, gi, cw) :: acc
          else if uHere == sig.g && ai == sig.g - 1 then (1, gi, cw) :: acc
          else acc) [] := by
      intro role decLt
      refine congrFun (congrFun (congrArg List.foldl ?_) []) bktGams
      funext acc gi; dsimp +zetaHave only; rw [hgm gi]; rfl
    have hGTriRole : ∀ (role : Nat)
        (decIn : ∀ side uHere : Nat, Decidable
          (if (role == 0) = true then (if (side == 0) = true then ai ≥ uHere else ai < uHere)
           else (if (side == 0) = true then ai < uHere else ai ≥ uHere)))
        (decLt : ∀ u : Nat, Decidable (u < sig.g)),
        bktGams.foldl (fun (glA, giA, gjA) gi =>
          let gm := (gamMeta.map trGamMeta302).getD gi default
          let uHere := if role == 0 then gm.uX else gm.uY
          let glA' := if @decide _ (decIn gm.side uHere) && gm.Ak.num != 0 then (gi, (mkRat (-4) 1) * (st0.mFrac * st0.mFrac) * gm.Ak) :: glA else glA
          if gm.ck.num == 0 then (glA', giA, gjA)
          else
            let giA1 := if @decide (uHere < sig.g) (decLt uHere) && ai == uHere then (gi, (mkRat (-4) 1) * st0.mFrac * gm.ck) :: giA else giA
            let gjA1 := if uHere == sig.g && ai == sig.g - 1 then (gi, (mkRat 4 1) * st0.mFrac * gm.ck) :: gjA else gjA
            let giA2 := if (trD2Bucket bkt).gX == 0 && (trD2Bucket bkt).L0 == 0 && role == 1 && ai == 0 then
              (gi, (mkRat (-4) 1) * st0.mFrac * gm.ck) :: giA1 else giA1
            let giA3 := if (trD2Bucket bkt).gY == 0 && (trD2Bucket bkt).L1 == 0 && role == 0 && ai == 0 then
              (gi, (mkRat (-4) 1) * st0.mFrac * gm.ck) :: giA2 else giA2
            (glA', giA3, gjA1)) ([], [], []) =
        bktGams.foldl (fun (glA, giA, gjA) gi =>
          let gm := gamMeta.getD gi default
          let uHere := if role == 0 then gm.uX else gm.uY
          let glA' := if @decide _ (decIn gm.side uHere) && gm.Ak.num != 0 then (gi, (mkRat (-4) 1) * (st0.mFrac * st0.mFrac) * gm.Ak) :: glA else glA
          if gm.ck.num == 0 then (glA', giA, gjA)
          else
            let giA1 := if @decide (uHere < sig.g) (decLt uHere) && ai == uHere then (gi, (mkRat (-4) 1) * st0.mFrac * gm.ck) :: giA else giA
            let gjA1 := if uHere == sig.g && ai == sig.g - 1 then (gi, (mkRat 4 1) * st0.mFrac * gm.ck) :: gjA else gjA
            let giA2 := if bkt.gX == 0 && bkt.L0 == 0 && role == 1 && ai == 0 then
              (gi, (mkRat (-4) 1) * st0.mFrac * gm.ck) :: giA1 else giA1
            let giA3 := if bkt.gY == 0 && bkt.L1 == 0 && role == 0 && ai == 0 then
              (gi, (mkRat (-4) 1) * st0.mFrac * gm.ck) :: giA2 else giA2
            (glA', giA3, gjA1)) ([], [], []) := by
      intro role decIn decLt
      refine congrFun (congrFun (congrArg List.foldl ?_) ([], [], [])) bktGams
      funext acc gi; rcases acc with ⟨glA, giA, gjA⟩; dsimp +zetaHave only; rw [hgm gi, hbGX, hbL0, hbGY, hbL1]; rfl
    unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.buildSooCost302Step
    dsimp (config := { zeta := false, etaStruct := .none }) only
    rw [← hsTr]
    conv_lhs => dsimp +zetaHave -iota -proj only
    conv_lhs => rw [hoa, hob, hEka, hEkb]
    conv_rhs => dsimp +zetaHave -iota -proj only
    cases endRole with
    | none =>
      dsimp (config := { zeta := false, etaStruct := .none }) only
      conv_lhs => rw [hTrRF 0 s]
      rcases hR1 : s.regFace 2 _ _ _ _ with ⟨fi, s1⟩
      dsimp (config := { zeta := false, etaStruct := .none }) only
      conv_lhs => rw [hTrRB 0 s1]
      rcases hR2 : s1.regBnd _ _ _ _ _ _ false with ⟨biO, s2⟩
      dsimp (config := { zeta := false, etaStruct := .none }) only
      rw [trD2BuilderState_e1Flag]
      cases hE : s2.e1Flag with
      | false => simp [trSooFoldRes]
      | true =>
        simp (config := { zeta := false, etaStruct := .none }) only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        conv_lhs => rw [hTrRF 1 s2]
        rcases hR3 : s2.regFace 2 _ _ _ _ with ⟨fiC, s3⟩
        dsimp (config := { zeta := false, etaStruct := .none }) only
        conv_lhs => rw [hTrRB 1 s3]
        rcases hR4 : s3.regBnd _ _ _ _ _ _ true with ⟨biC, s4⟩
        simp [trSooFoldRes, trD2CutOption]
    | some role =>
      dsimp (config := { zeta := false, etaStruct := .none }) only
      have hoSeq1 : ((oL :: (List.range (sig.g - 1)).map (fun p =>
          NativeKernel.VoronoiK3B.o3Label302 st0.secTag st0.keepO3Gb sig.g p sig.tp gbp gbn sig.sjt sig.pt)) ++ [oR]) = oSeq1 := rfl
      conv_lhs => rw [hGlRole role, hGTriRole role, hTrRF 0 s]
      conv_rhs => simp only [hoSeq1]
      rcases hR1 : s.regFace 2 _ _ _ _ with ⟨fi, s1⟩
      dsimp (config := { zeta := false, etaStruct := .none }) only
      let gTriV : List (Nat × Rat) × List (Nat × Rat) × List (Nat × Rat) :=
        bktGams.foldl (fun (glA, giA, gjA) gi =>
          let gm := gamMeta.getD gi default
          let uHere := if role == 0 then gm.uX else gm.uY
          let inArc :=
            if role == 0 then (if gm.side == 0 then ai ≥ uHere else ai < uHere)
            else (if gm.side == 0 then ai < uHere else ai ≥ uHere)
          let glA' := if inArc && gm.Ak.num != 0 then (gi, (mkRat (-4) 1) * (st0.mFrac * st0.mFrac) * gm.Ak) :: glA else glA
          if gm.ck.num == 0 then (glA', giA, gjA)
          else
            let giA1 := if uHere < sig.g && ai == uHere then (gi, (mkRat (-4) 1) * st0.mFrac * gm.ck) :: giA else giA
            let gjA1 := if uHere == sig.g && ai == sig.g - 1 then (gi, (mkRat 4 1) * st0.mFrac * gm.ck) :: gjA else gjA
            let giA2 := if bkt.gX == 0 && bkt.L0 == 0 && role == 1 && ai == 0 then
              (gi, (mkRat (-4) 1) * st0.mFrac * gm.ck) :: giA1 else giA1
            let giA3 := if bkt.gY == 0 && bkt.L1 == 0 && role == 0 && ai == 0 then
              (gi, (mkRat (-4) 1) * st0.mFrac * gm.ck) :: giA2 else giA2
            (glA', giA3, gjA1)) ([], [], [])
      let glV : List (Nat × Nat × Rat) :=
        bktGams.foldl (fun acc gi =>
          let gm := gamMeta.getD gi default
          let uHere := if role == 0 then gm.uX else gm.uY
          let cw := NativeKernel.VoronoiK2.ratDiv (mkRat 4 1) (if role == 0 then gm.wa else gm.wd)
          if uHere < sig.g && ai == uHere then (2, gi, cw) :: acc
          else if uHere == sig.g && ai == sig.g - 1 then (1, gi, cw) :: acc
          else acc) []
      have hS := nk_soo_some_step_eq fA bA cA fi s1 sv1 (oSeq1.getD ai default) (oSeq1.getD (ai + 1) default) sig.g ai glV gTriV
      refine Eq.trans ?_ (hS.trans (congrArg trSooFoldRes ?_))
      · have hGlEq : bktGams.foldl _ [] = glV := rfl
        have hGtEq : bktGams.foldl _ ([], [], []) = gTriV := rfl
        rw [hGtEq]
      · have hGlEq : bktGams.foldl _ [] = glV := rfl
        have hGtEq : bktGams.foldl _ ([], [], []) = gTriV := rfl
        rw [hGlEq, hGtEq]

private theorem nk_getC2_302_eq (st0 : NativeKernel.VoronoiK3B.D2BuilderState)
    (s1 s2 : NativeKernel.VoronoiK3B.Sig302) (oR tau : NativeKernel.VoronoiK3B.V302)
    (sj : Nat) (xyOn : Bool) (glSo1 glSo2 : List (Nat × Rat)) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.getC2_302 (trD2BuilderState st0) (trSig302 s1) (trSig302 s2)
      (trV302 oR) (trV302 tau) sj xyOn glSo1 glSo2 =
    trC2Res (NativeKernel.VoronoiK3B.getC2_302 st0 s1 s2 oR tau sj xyOn glSo1 glSo2) := by
  have hCore : ∀ (sv1 sv2 : NativeKernel.VoronoiK3B.V302) (ekSd1 ekSd2 : NativeKernel.VoronoiK3B.E302)
      (ieKey : NativeKernel.VoronoiK3B.IE302),
      (let (eid, st1) := (trD2BuilderState st0).getIE (trIE302 ieKey)
       let (f1, st2) := st1.regFace 0 (trCorner302 ⟨sv1, some ekSd2, 1, none, 0⟩)
         (trCorner302 ⟨sv2, some ekSd1, -1, none, 0⟩) (trCorner302 ⟨tau, none, 0, some eid, 1⟩)
       let glF2 := glSo1.map (fun (gi, cf) => (2, gi, cf)) ++ glSo2.map (fun (gi, cf) => (0, gi, cf))
       let (f2, st3) := st2.regFace 3
         (trCorner302 ⟨sv1, some (NativeKernel.VoronoiK3B.soKey302 0 sv2 oR s2.g), -1, none, 0⟩)
         (trCorner302 ⟨oR, none, 0, some eid, -1⟩)
         (trCorner302 ⟨sv2, some (NativeKernel.VoronoiK3B.soKey302 1 sv1 oR s1.g), 1, none, 0⟩) glF2
       ([f1, f2], [eid], st3)) =
      trC2Res (
        let (eid, st1) := st0.getIE ieKey
        let (f1, st2) := st1.regFace 0 ⟨sv1, some ekSd2, 1, none, 0⟩ ⟨sv2, some ekSd1, -1, none, 0⟩ ⟨tau, none, 0, some eid, 1⟩
        let glF2 := glSo1.map (fun (gi, cf) => (2, gi, cf)) ++ glSo2.map (fun (gi, cf) => (0, gi, cf))
        let (f2, st3) := st2.regFace 3 ⟨sv1, some (NativeKernel.VoronoiK3B.soKey302 0 sv2 oR s2.g), -1, none, 0⟩
          ⟨oR, none, 0, some eid, -1⟩ ⟨sv2, some (NativeKernel.VoronoiK3B.soKey302 1 sv1 oR s1.g), 1, none, 0⟩ glF2
        ([f1, f2], [eid], st3)) := by
    intro sv1 sv2 ekSd1 ekSd2 ieKey
    rcases h1 : st0.getIE ieKey with ⟨eid, st1⟩
    rw [tr_getIE st0 ieKey, h1]; dsimp only
    rcases h2 : st1.regFace 0 ⟨sv1, some ekSd2, 1, none, 0⟩ ⟨sv2, some ekSd1, -1, none, 0⟩ ⟨tau, none, 0, some eid, 1⟩ with ⟨f1, st2⟩
    rw [tr_regFace st1 0 _ _ _ [], h2]; dsimp only
    rcases h3 : st2.regFace 3 ⟨sv1, some (NativeKernel.VoronoiK3B.soKey302 0 sv2 oR s2.g), -1, none, 0⟩
        ⟨oR, none, 0, some eid, -1⟩ ⟨sv2, some (NativeKernel.VoronoiK3B.soKey302 1 sv1 oR s1.g), 1, none, 0⟩
        (glSo1.map (fun (gi, cf) => (2, gi, cf)) ++ glSo2.map (fun (gi, cf) => (0, gi, cf))) with ⟨f2, st3⟩
    rw [tr_regFace st2 3 _ _ _ _, h3]; rfl
  unfold NativeKernel.VoronoiK3B.getC2_302 DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.getC2_302
  dsimp +zetaHave -iota -proj only
  have hsv1 := nk_svOf302_eq st0.secTag xyOn s1
  have hsv2 := nk_svOf302_eq st0.secTag xyOn s2
  have hie :
      (if st0.secTag || xyOn then
        (⟨0, true, if st0.secTag then Int.ofNat sj else 0,
          [trV302 (NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn s1),
           trV302 (NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn s2)], [], 0, 0⟩ : IE302)
      else ⟨0, false, 0, [],
        [(trV302 (NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn s1)).a.getD 1 0,
         (trV302 (NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn s2)).a.getD 1 0], 0, 0⟩) =
      trIE302 (if st0.secTag || xyOn then
        ⟨0, true, if st0.secTag then Int.ofNat sj else 0,
          [NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn s1,
           NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn s2], [], 0, 0⟩
      else ⟨0, false, 0, [],
        [(NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn s1).a.getD 1 0,
         (NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn s2).a.getD 1 0], 0, 0⟩) := by
    cases h1 : st0.secTag <;> cases xyOn <;> simp [trIE302, trV302]
  rw [trD2BuilderState_secTag, trSig302_xb, trSig302_xb, trSig302_g, trSig302_g,
    hsv1, hsv2, nk_sdKey302_eq, nk_sdKey302_eq, nk_soKey302_eq, nk_soKey302_eq, hie]
  exact hCore _ _ _ _ _

private theorem nk_getC4_302_eq (st0 : NativeKernel.VoronoiK3B.D2BuilderState)
    (gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302) (bktGams : List Nat)
    (bkt : NativeKernel.VoronoiK3B.D2Bucket) (s1 s2 : NativeKernel.VoronoiK3B.Sig302)
    (gT : Nat) (oL oR tau : NativeKernel.VoronoiK3B.V302) (sj : Nat) (xyOn : Bool)
    (gLC glSo1 glSo2 firstRad : List (Nat × Rat)) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.getC4_302 (trD2BuilderState st0) (gamMeta.map trGamMeta302) bktGams
      (trD2Bucket bkt) (trSig302 s1) (trSig302 s2) gT (trV302 oL) (trV302 oR) (trV302 tau) sj xyOn
      gLC glSo1 glSo2 firstRad =
    trC46Res (NativeKernel.VoronoiK3B.getC4_302 st0 gamMeta bktGams bkt s1 s2 gT oL oR tau sj xyOn gLC glSo1 glSo2 firstRad) := by
  let sjt := if st0.secTag then sj else 0
  let sT : NativeKernel.VoronoiK3B.Sig302 := ⟨0, gT, 1, sjt, 0⟩
  unfold NativeKernel.VoronoiK3B.getC4_302 DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.getC4_302
  dsimp +zetaHave -iota -proj only
  have hsv1 := nk_svOf302_eq st0.secTag xyOn s1
  have hsv2 := nk_svOf302_eq st0.secTag xyOn s2
  have hsvT := nk_svOf302_eq st0.secTag xyOn sT
  have hmk : ∀ tg,
      (if st0.secTag || xyOn then
        (⟨tg, true, Int.ofNat sjt,
          [trV302 (NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn s1),
           trV302 (NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn s2),
           trV302 (NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn sT)], [], 0, 0⟩ : IE302)
      else ⟨tg, false, 0, [],
        [(trV302 (NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn s1)).a.getD 1 0,
         (trV302 (NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn s2)).a.getD 1 0,
         (trV302 (NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn sT)).a.getD 1 0], 0, 0⟩) =
      trIE302 (if st0.secTag || xyOn then
        ⟨tg, true, Int.ofNat sjt,
          [NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn s1,
           NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn s2,
           NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn sT], [], 0, 0⟩
      else ⟨tg, false, 0, [],
        [(NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn s1).a.getD 1 0,
         (NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn s2).a.getD 1 0,
         (NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn sT).a.getD 1 0], 0, 0⟩) := by
    intro tg; cases h1 : st0.secTag <;> cases xyOn <;> simp [trIE302, trV302]
  dsimp only [trSig302] at hsvT
  rw [trD2BuilderState_secTag, trSig302_xb, trSig302_xb, trSig302_g, trSig302_g,
    hsv1, hsv2, hsvT, hmk 3, hmk 2, hmk 1, nk_sdKey302_eq, nk_sdKey302_eq,
    nk_soKey302_eq, nk_soKey302_eq, nk_soKey302_eq, nk_soKey302_eq]
  set sv1 := NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn s1
  set sv2 := NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn s2
  set svT := NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn sT
  set ekSd1 := NativeKernel.VoronoiK3B.sdKey302 (if s1.xb == 0 then 0 else 2) tau
  set ekSd2 := NativeKernel.VoronoiK3B.sdKey302 (if s2.xb == 0 then 0 else 1) tau
  let mk (tg : Nat) : NativeKernel.VoronoiK3B.IE302 :=
    if st0.secTag || xyOn then ⟨tg, true, Int.ofNat sjt, [sv1, sv2, svT], [], 0, 0⟩
    else ⟨tg, false, 0, [], [sv1.a.getD 1 0, sv2.a.getD 1 0, svT.a.getD 1 0], 0, 0⟩
  rcases h1 : st0.getIE (mk 3) with ⟨eR, st1⟩
  rw [tr_getIE st0 (mk 3), h1]; dsimp (config := { etaStruct := .none }) only
  rcases h2 : st1.getIE (mk 2) with ⟨eL, st2⟩
  rw [tr_getIE st1 (mk 2), h2]; dsimp (config := { etaStruct := .none }) only
  rcases h3 : st2.getIE (mk 1) with ⟨e2, st3⟩
  rw [tr_getIE st2 (mk 1), h3]; dsimp (config := { etaStruct := .none }) only
  have hRF4 := tr_regFace st3 0 ⟨sv1, some ekSd2, 1, none, 0⟩ ⟨sv2, some ekSd1, -1, none, 0⟩ ⟨tau, none, 0, some eR, 1⟩ []
  dsimp only [trCorner302, Option.map] at hRF4
  rcases h4 : st3.regFace 0 ⟨sv1, some ekSd2, 1, none, 0⟩ ⟨sv2, some ekSd1, -1, none, 0⟩ ⟨tau, none, 0, some eR, 1⟩ with ⟨fDss, st4⟩
  rw [hRF4, h4]; dsimp (config := { etaStruct := .none }) only
  have hRF5 := tr_regFace st4 4 ⟨sv1, none, 0, some e2, 1⟩ ⟨svT, none, 0, some eR, -1⟩ ⟨sv2, none, 0, some eL, 1⟩ []
  dsimp only [trCorner302, Option.map] at hRF5
  rcases h5 : st4.regFace 4 ⟨sv1, none, 0, some e2, 1⟩ ⟨svT, none, 0, some eR, -1⟩ ⟨sv2, none, 0, some eL, 1⟩ with ⟨fSss, st5⟩
  rw [hRF5, h5]; dsimp (config := { etaStruct := .none }) only
  have hRF6 := tr_regFace st5 3 ⟨sv1, some (NativeKernel.VoronoiK3B.soKey302 0 svT oL gT), -1, none, 0⟩
      ⟨oL, none, 0, some eL, -1⟩ ⟨svT, some (NativeKernel.VoronoiK3B.soKey302 1 sv1 oL s1.g), 1, none, 0⟩
      (glSo1.map fun (gi, cf) => (2, gi, cf))
  dsimp only [trCorner302, Option.map] at hRF6
  rcases h6 : st5.regFace 3 ⟨sv1, some (NativeKernel.VoronoiK3B.soKey302 0 svT oL gT), -1, none, 0⟩
      ⟨oL, none, 0, some eL, -1⟩ ⟨svT, some (NativeKernel.VoronoiK3B.soKey302 1 sv1 oL s1.g), 1, none, 0⟩
      (glSo1.map fun (gi, cf) => (2, gi, cf)) with ⟨fOL, st6⟩
  rw [hRF6, h6]; dsimp (config := { etaStruct := .none }) only
  have hRF7 := tr_regFace st6 3 ⟨svT, some (NativeKernel.VoronoiK3B.soKey302 0 sv2 oR s2.g), -1, none, 0⟩
      ⟨oR, none, 0, some e2, -1⟩ ⟨sv2, some (NativeKernel.VoronoiK3B.soKey302 1 svT oR gT), 1, none, 0⟩
      (glSo2.map fun (gi, cf) => (0, gi, cf))
  dsimp only [trCorner302, Option.map] at hRF7
  rcases h7 : st6.regFace 3 ⟨svT, some (NativeKernel.VoronoiK3B.soKey302 0 sv2 oR s2.g), -1, none, 0⟩
      ⟨oR, none, 0, some e2, -1⟩ ⟨sv2, some (NativeKernel.VoronoiK3B.soKey302 1 svT oR gT), 1, none, 0⟩
      (glSo2.map fun (gi, cf) => (0, gi, cf)) with ⟨fOR, st7⟩
  rw [hRF7, h7]; dsimp (config := { etaStruct := .none }) only
  have hS8 := nk_buildSooCost302_eq st7 gamMeta bktGams bkt sT oL oR (max 1 (min s1.g 2)) (max 1 (min s2.g 2)) xyOn gLC none firstRad
  dsimp only [trSig302] at hS8
  rcases h8 : NativeKernel.VoronoiK3B.buildSooCost302 st7 gamMeta bktGams bkt sT oL oR
      (max 1 (min s1.g 2)) (max 1 (min s2.g 2)) xyOn gLC none firstRad with ⟨v8, fSoo, bSoo, cSoo, st8⟩
  rw [hS8, h8]; rfl

private theorem nk_getC6_302_eq (st0 : NativeKernel.VoronoiK3B.D2BuilderState)
    (gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302) (bktGams : List Nat)
    (bkt : NativeKernel.VoronoiK3B.D2Bucket) (s1 s2 : NativeKernel.VoronoiK3B.Sig302)
    (gA gB diag : Nat) (oL oM oR tau : NativeKernel.VoronoiK3B.V302) (sj : Nat) (xyOn : Bool)
    (gLC glSo1 glSo2 firstRad : List (Nat × Rat)) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.getC6_302 (trD2BuilderState st0) (gamMeta.map trGamMeta302) bktGams
      (trD2Bucket bkt) (trSig302 s1) (trSig302 s2) gA gB diag (trV302 oL) (trV302 oM) (trV302 oR)
      (trV302 tau) sj xyOn gLC glSo1 glSo2 firstRad =
    trC46Res (NativeKernel.VoronoiK3B.getC6_302 st0 gamMeta bktGams bkt s1 s2 gA gB diag oL oM oR tau sj xyOn gLC glSo1 glSo2 firstRad) := by
  let sjt := if st0.secTag then sj else 0
  let sA : NativeKernel.VoronoiK3B.Sig302 := ⟨0, gA, 1, sjt, if st0.secTag then 1 else 0⟩
  let sB : NativeKernel.VoronoiK3B.Sig302 := ⟨0, gB, 1, sjt, if st0.secTag then 2 else 0⟩
  unfold NativeKernel.VoronoiK3B.getC6_302 DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.getC6_302
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.getC6_302_ies DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.getC6_302_diag
  dsimp +zetaHave -iota -proj only
  have hsv1 := nk_svOf302_eq st0.secTag xyOn s1
  have hsv2 := nk_svOf302_eq st0.secTag xyOn s2
  have hsvA := nk_svOf302_eq st0.secTag xyOn sA
  have hsvB := nk_svOf302_eq st0.secTag xyOn sB
  dsimp only [trSig302] at hsvA hsvB
  rw [trD2BuilderState_secTag, trD2BuilderState_tieC6Ie, trSig302_xb, trSig302_xb,
    trSig302_g, trSig302_g, hsv1, hsv2, hsvA, hsvB, nk_sdKey302_eq, nk_sdKey302_eq,
    nk_soKey302_eq, nk_soKey302_eq, nk_soKey302_eq, nk_soKey302_eq, nk_soKey302_eq, nk_soKey302_eq]
  set sv1 := NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn s1
  set sv2 := NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn s2
  set svA := NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn sA
  set svB := NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn sB
  set ekSd1 := NativeKernel.VoronoiK3B.sdKey302 (if s1.xb == 0 then 0 else 2) tau
  set ekSd2 := NativeKernel.VoronoiK3B.sdKey302 (if s2.xb == 0 then 0 else 1) tau
  have hPeelAll :
      (if st0.tieC6Ie then
        let mk (tg : Nat) (u v : V302) : IE302 := ⟨tg, true, if st0.secTag || xyOn then Int.ofNat sjt else 0, [u, v], [], 0, 0⟩
        let (a, s1_) := (trD2BuilderState st0).getIE (mk 5 (trV302 sv1) (trV302 sv2))
        let (b, s2_) := s1_.getIE (mk 6 (trV302 sv1) (trV302 svA))
        let (c, s3_) := s2_.getIE (mk 7 (trV302 svA) (trV302 svB))
        let (d, s4_) := s3_.getIE (mk 8 (trV302 svB) (trV302 sv2))
        let (e, s5_) := s4_.getIE (if diag == 0 then mk 9 (trV302 sv1) (trV302 svB) else mk 10 (trV302 svA) (trV302 sv2))
        (a, b, c, d, e, s5_)
      else
        let mk (suf : Nat) : IE302 :=
          if st0.secTag || xyOn then ⟨4, true, Int.ofNat sjt, [trV302 sv1, trV302 sv2, trV302 svA, trV302 svB], [], Int.ofNat diag, suf⟩
          else ⟨4, false, 0, [], [(trV302 sv1).a.getD 1 0, (trV302 sv2).a.getD 1 0, (trV302 svA).a.getD 1 0, (trV302 svB).a.getD 1 0], Int.ofNat diag, suf⟩
        let (a, s1_) := (trD2BuilderState st0).getIE (mk 0)
        let (b, s2_) := s1_.getIE (mk 1)
        let (c, s3_) := s2_.getIE (mk 2)
        let (d, s4_) := s3_.getIE (mk 3)
        let (e, s5_) := s4_.getIE (mk 4)
        (a, b, c, d, e, s5_)) =
      (let r1 :=
         if st0.tieC6Ie then
           let mk (tg : Nat) (u v : NativeKernel.VoronoiK3B.V302) : NativeKernel.VoronoiK3B.IE302 :=
             ⟨tg, true, if st0.secTag || xyOn then Int.ofNat sjt else 0, [u, v], [], 0, 0⟩
           let (a, s1_) := st0.getIE (mk 5 sv1 sv2)
           let (b, s2_) := s1_.getIE (mk 6 sv1 svA)
           let (c, s3_) := s2_.getIE (mk 7 svA svB)
           let (d, s4_) := s3_.getIE (mk 8 svB sv2)
           let (e, s5_) := s4_.getIE (if diag == 0 then mk 9 sv1 svB else mk 10 svA sv2)
           (a, b, c, d, e, s5_)
         else
           let mk (suf : Nat) : NativeKernel.VoronoiK3B.IE302 :=
             if st0.secTag || xyOn then ⟨4, true, Int.ofNat sjt, [sv1, sv2, svA, svB], [], Int.ofNat diag, suf⟩
             else ⟨4, false, 0, [], [sv1.a.getD 1 0, sv2.a.getD 1 0, svA.a.getD 1 0, svB.a.getD 1 0], Int.ofNat diag, suf⟩
           let (a, s1_) := st0.getIE (mk 0)
           let (b, s2_) := s1_.getIE (mk 1)
           let (c, s3_) := s2_.getIE (mk 2)
           let (d, s4_) := s3_.getIE (mk 3)
           let (e, s5_) := s4_.getIE (mk 4)
           (a, b, c, d, e, s5_)
       (r1.1, r1.2.1, r1.2.2.1, r1.2.2.2.1, r1.2.2.2.2.1, trD2BuilderState r1.2.2.2.2.2)) := by
    cases htie : st0.tieC6Ie with
    | true =>
      simp (config := { etaStruct := .none }) only [↓reduceIte]
      have hmk : ∀ tg u v,
          (⟨tg, true, if st0.secTag || xyOn then Int.ofNat sjt else 0, [trV302 u, trV302 v], [], 0, 0⟩ : IE302) =
          trIE302 ⟨tg, true, if st0.secTag || xyOn then Int.ofNat sjt else 0, [u, v], [], 0, 0⟩ := by
        intro tg u v; cases h1 : st0.secTag <;> cases xyOn <;> simp [trIE302]
      have hmk5 :
          (if diag == 0 then
            (⟨9, true, if st0.secTag || xyOn then Int.ofNat sjt else 0, [trV302 sv1, trV302 svB], [], 0, 0⟩ : IE302)
           else ⟨10, true, if st0.secTag || xyOn then Int.ofNat sjt else 0, [trV302 svA, trV302 sv2], [], 0, 0⟩) =
          trIE302 (if diag == 0 then
            ⟨9, true, if st0.secTag || xyOn then Int.ofNat sjt else 0, [sv1, svB], [], 0, 0⟩
           else ⟨10, true, if st0.secTag || xyOn then Int.ofNat sjt else 0, [svA, sv2], [], 0, 0⟩) := by
        by_cases hdg : (diag == 0) = true <;> simp only [hdg, ↓reduceIte, Bool.false_eq_true, hmk]
      rw [hmk 5, hmk 6, hmk 7, hmk 8, hmk5]
      rcases h1 : st0.getIE _ with ⟨a, s1_⟩; rw [tr_getIE st0, h1]; dsimp (config := { etaStruct := .none }) only
      rcases h2 : s1_.getIE _ with ⟨b, s2_⟩; rw [tr_getIE s1_, h2]; dsimp (config := { etaStruct := .none }) only
      rcases h3 : s2_.getIE _ with ⟨c, s3_⟩; rw [tr_getIE s2_, h3]; dsimp (config := { etaStruct := .none }) only
      rcases h4 : s3_.getIE _ with ⟨d, s4_⟩; rw [tr_getIE s3_, h4]; dsimp (config := { etaStruct := .none }) only
      rcases h5 : s4_.getIE _ with ⟨e, s5_⟩; rw [tr_getIE s4_, h5]
    | false =>
      simp (config := { etaStruct := .none }) only [Bool.false_eq_true, ↓reduceIte]
      have hmk : ∀ suf,
          (if st0.secTag || xyOn then
             (⟨4, true, Int.ofNat sjt, [trV302 sv1, trV302 sv2, trV302 svA, trV302 svB], [], Int.ofNat diag, suf⟩ : IE302)
           else ⟨4, false, 0, [], [(trV302 sv1).a.getD 1 0, (trV302 sv2).a.getD 1 0, (trV302 svA).a.getD 1 0, (trV302 svB).a.getD 1 0], Int.ofNat diag, suf⟩) =
          trIE302 (if st0.secTag || xyOn then
             ⟨4, true, Int.ofNat sjt, [sv1, sv2, svA, svB], [], Int.ofNat diag, suf⟩
           else ⟨4, false, 0, [], [sv1.a.getD 1 0, sv2.a.getD 1 0, svA.a.getD 1 0, svB.a.getD 1 0], Int.ofNat diag, suf⟩) := by
        intro suf; cases h1 : st0.secTag <;> cases xyOn <;> simp [trIE302, trV302]
      rw [hmk 0, hmk 1, hmk 2, hmk 3, hmk 4]
      rcases h1 : st0.getIE _ with ⟨a, s1_⟩; rw [tr_getIE st0, h1]; dsimp (config := { etaStruct := .none }) only
      rcases h2 : s1_.getIE _ with ⟨b, s2_⟩; rw [tr_getIE s1_, h2]; dsimp (config := { etaStruct := .none }) only
      rcases h3 : s2_.getIE _ with ⟨c, s3_⟩; rw [tr_getIE s2_, h3]; dsimp (config := { etaStruct := .none }) only
      rcases h4 : s3_.getIE _ with ⟨d, s4_⟩; rw [tr_getIE s3_, h4]; dsimp (config := { etaStruct := .none }) only
      rcases h5 : s4_.getIE _ with ⟨e, s5_⟩; rw [tr_getIE s4_, h5]
  dsimp +zetaHave -iota -proj only at hPeelAll
  rw [hPeelAll]
  generalize h5all : (if st0.tieC6Ie then
      let (a, s1_) := st0.getIE ⟨5, true, if st0.secTag || xyOn then Int.ofNat sjt else 0, [sv1, sv2], [], 0, 0⟩
      let (b, s2_) := s1_.getIE ⟨6, true, if st0.secTag || xyOn then Int.ofNat sjt else 0, [sv1, svA], [], 0, 0⟩
      let (c, s3_) := s2_.getIE ⟨7, true, if st0.secTag || xyOn then Int.ofNat sjt else 0, [svA, svB], [], 0, 0⟩
      let (d, s4_) := s3_.getIE ⟨8, true, if st0.secTag || xyOn then Int.ofNat sjt else 0, [svB, sv2], [], 0, 0⟩
      let (e, s5_) := s4_.getIE (if diag == 0 then ⟨9, true, if st0.secTag || xyOn then Int.ofNat sjt else 0, [sv1, svB], [], 0, 0⟩
        else ⟨10, true, if st0.secTag || xyOn then Int.ofNat sjt else 0, [svA, sv2], [], 0, 0⟩)
      (a, b, c, d, e, s5_)
    else
      let (a, s1_) := st0.getIE (if st0.secTag || xyOn then ⟨4, true, Int.ofNat sjt, [sv1, sv2, svA, svB], [], Int.ofNat diag, 0⟩
        else ⟨4, false, 0, [], [sv1.a.getD 1 0, sv2.a.getD 1 0, svA.a.getD 1 0, svB.a.getD 1 0], Int.ofNat diag, 0⟩)
      let (b, s2_) := s1_.getIE (if st0.secTag || xyOn then ⟨4, true, Int.ofNat sjt, [sv1, sv2, svA, svB], [], Int.ofNat diag, 1⟩
        else ⟨4, false, 0, [], [sv1.a.getD 1 0, sv2.a.getD 1 0, svA.a.getD 1 0, svB.a.getD 1 0], Int.ofNat diag, 1⟩)
      let (c, s3_) := s2_.getIE (if st0.secTag || xyOn then ⟨4, true, Int.ofNat sjt, [sv1, sv2, svA, svB], [], Int.ofNat diag, 2⟩
        else ⟨4, false, 0, [], [sv1.a.getD 1 0, sv2.a.getD 1 0, svA.a.getD 1 0, svB.a.getD 1 0], Int.ofNat diag, 2⟩)
      let (d, s4_) := s3_.getIE (if st0.secTag || xyOn then ⟨4, true, Int.ofNat sjt, [sv1, sv2, svA, svB], [], Int.ofNat diag, 3⟩
        else ⟨4, false, 0, [], [sv1.a.getD 1 0, sv2.a.getD 1 0, svA.a.getD 1 0, svB.a.getD 1 0], Int.ofNat diag, 3⟩)
      let (e, s5_) := s4_.getIE (if st0.secTag || xyOn then ⟨4, true, Int.ofNat sjt, [sv1, sv2, svA, svB], [], Int.ofNat diag, 4⟩
        else ⟨4, false, 0, [], [sv1.a.getD 1 0, sv2.a.getD 1 0, svA.a.getD 1 0, svB.a.getD 1 0], Int.ofNat diag, 4⟩)
      (a, b, c, d, e, s5_)) = p5
  rcases p5 with ⟨e12, e1A, eAB, eB2, eDg, st5⟩
  dsimp (config := { etaStruct := .none }) only
  have hRF6 := tr_regFace st5 0 ⟨sv1, some ekSd2, 1, none, 0⟩ ⟨sv2, some ekSd1, -1, none, 0⟩ ⟨tau, none, 0, some e12, 1⟩ []
  dsimp only [trCorner302, Option.map] at hRF6
  rcases h6 : st5.regFace 0 ⟨sv1, some ekSd2, 1, none, 0⟩ ⟨sv2, some ekSd1, -1, none, 0⟩ ⟨tau, none, 0, some e12, 1⟩ with ⟨fDss, st6⟩
  rw [hRF6, h6]; dsimp (config := { etaStruct := .none }) only
  have hDiag :
      (if diag == 0 then
         let (fa, s7) := (trD2BuilderState st6).regFace 4 ⟨trV302 sv1, none, 0, some eB2, 1⟩ ⟨trV302 svB, none, 0, some e12, -1⟩ ⟨trV302 sv2, none, 0, some eDg, 1⟩
         let (fb, s8) := s7.regFace 4 ⟨trV302 sv1, none, 0, some eAB, 1⟩ ⟨trV302 svA, none, 0, some eDg, -1⟩ ⟨trV302 svB, none, 0, some e1A, 1⟩
         (fa, fb, s8)
       else
         let (fa, s7) := (trD2BuilderState st6).regFace 4 ⟨trV302 sv1, none, 0, some eDg, 1⟩ ⟨trV302 svA, none, 0, some e12, -1⟩ ⟨trV302 sv2, none, 0, some e1A, 1⟩
         let (fb, s8) := s7.regFace 4 ⟨trV302 svA, none, 0, some eB2, 1⟩ ⟨trV302 svB, none, 0, some eDg, -1⟩ ⟨trV302 sv2, none, 0, some eAB, 1⟩
         (fa, fb, s8)) =
      (let r :=
         if diag == 0 then
           let (fa, s7) := st6.regFace 4 ⟨sv1, none, 0, some eB2, 1⟩ ⟨svB, none, 0, some e12, -1⟩ ⟨sv2, none, 0, some eDg, 1⟩
           let (fb, s8) := s7.regFace 4 ⟨sv1, none, 0, some eAB, 1⟩ ⟨svA, none, 0, some eDg, -1⟩ ⟨svB, none, 0, some e1A, 1⟩
           (fa, fb, s8)
         else
           let (fa, s7) := st6.regFace 4 ⟨sv1, none, 0, some eDg, 1⟩ ⟨svA, none, 0, some e12, -1⟩ ⟨sv2, none, 0, some e1A, 1⟩
           let (fb, s8) := s7.regFace 4 ⟨svA, none, 0, some eB2, 1⟩ ⟨svB, none, 0, some eDg, -1⟩ ⟨sv2, none, 0, some eAB, 1⟩
           (fa, fb, s8)
       (r.1, r.2.1, trD2BuilderState r.2.2)) := by
    by_cases hdg : (diag == 0) = true
    · simp only [hdg, ↓reduceIte]
      have hRF7 := tr_regFace st6 4 ⟨sv1, none, 0, some eB2, 1⟩ ⟨svB, none, 0, some e12, -1⟩ ⟨sv2, none, 0, some eDg, 1⟩ []
      dsimp only [trCorner302, Option.map] at hRF7
      rcases h7 : st6.regFace 4 ⟨sv1, none, 0, some eB2, 1⟩ ⟨svB, none, 0, some e12, -1⟩ ⟨sv2, none, 0, some eDg, 1⟩ with ⟨fa, s7⟩
      rw [hRF7, h7]; dsimp (config := { etaStruct := .none }) only
      have hRF8 := tr_regFace s7 4 ⟨sv1, none, 0, some eAB, 1⟩ ⟨svA, none, 0, some eDg, -1⟩ ⟨svB, none, 0, some e1A, 1⟩ []
      dsimp only [trCorner302, Option.map] at hRF8
      rcases h8 : s7.regFace 4 ⟨sv1, none, 0, some eAB, 1⟩ ⟨svA, none, 0, some eDg, -1⟩ ⟨svB, none, 0, some e1A, 1⟩ with ⟨fb, s8⟩
      rw [hRF8, h8]
    · simp only [hdg, Bool.false_eq_true, ↓reduceIte]
      have hRF7 := tr_regFace st6 4 ⟨sv1, none, 0, some eDg, 1⟩ ⟨svA, none, 0, some e12, -1⟩ ⟨sv2, none, 0, some e1A, 1⟩ []
      dsimp only [trCorner302, Option.map] at hRF7
      rcases h7 : st6.regFace 4 ⟨sv1, none, 0, some eDg, 1⟩ ⟨svA, none, 0, some e12, -1⟩ ⟨sv2, none, 0, some e1A, 1⟩ with ⟨fa, s7⟩
      rw [hRF7, h7]; dsimp (config := { etaStruct := .none }) only
      have hRF8 := tr_regFace s7 4 ⟨svA, none, 0, some eB2, 1⟩ ⟨svB, none, 0, some eDg, -1⟩ ⟨sv2, none, 0, some eAB, 1⟩ []
      dsimp only [trCorner302, Option.map] at hRF8
      rcases h8 : s7.regFace 4 ⟨svA, none, 0, some eB2, 1⟩ ⟨svB, none, 0, some eDg, -1⟩ ⟨sv2, none, 0, some eAB, 1⟩ with ⟨fb, s8⟩
      rw [hRF8, h8]
  rw [hDiag]
  generalize h8d : (if diag == 0 then
      let (fa, s7) := st6.regFace 4 ⟨sv1, none, 0, some eB2, 1⟩ ⟨svB, none, 0, some e12, -1⟩ ⟨sv2, none, 0, some eDg, 1⟩
      let (fb, s8) := s7.regFace 4 ⟨sv1, none, 0, some eAB, 1⟩ ⟨svA, none, 0, some eDg, -1⟩ ⟨svB, none, 0, some e1A, 1⟩
      (fa, fb, s8)
    else
      let (fa, s7) := st6.regFace 4 ⟨sv1, none, 0, some eDg, 1⟩ ⟨svA, none, 0, some e12, -1⟩ ⟨sv2, none, 0, some e1A, 1⟩
      let (fb, s8) := s7.regFace 4 ⟨svA, none, 0, some eB2, 1⟩ ⟨svB, none, 0, some eDg, -1⟩ ⟨sv2, none, 0, some eAB, 1⟩
      (fa, fb, s8)) = p8
  rcases p8 with ⟨fa, fb, st8⟩
  dsimp (config := { etaStruct := .none }) only
  have hRF9 := tr_regFace st8 3 ⟨sv1, some (NativeKernel.VoronoiK3B.soKey302 0 svA oL gA), -1, none, 0⟩
      ⟨oL, none, 0, some e1A, -1⟩ ⟨svA, some (NativeKernel.VoronoiK3B.soKey302 1 sv1 oL s1.g), 1, none, 0⟩
      (glSo1.map fun (gi, cf) => (2, gi, cf))
  dsimp only [trCorner302, Option.map] at hRF9
  rcases h9 : st8.regFace 3 ⟨sv1, some (NativeKernel.VoronoiK3B.soKey302 0 svA oL gA), -1, none, 0⟩
      ⟨oL, none, 0, some e1A, -1⟩ ⟨svA, some (NativeKernel.VoronoiK3B.soKey302 1 sv1 oL s1.g), 1, none, 0⟩
      (glSo1.map fun (gi, cf) => (2, gi, cf)) with ⟨fOL, st9⟩
  rw [hRF9, h9]; dsimp (config := { etaStruct := .none }) only
  have hRF10 := tr_regFace st9 3 ⟨svA, some (NativeKernel.VoronoiK3B.soKey302 0 svB oM gB), -1, none, 0⟩
      ⟨oM, none, 0, some eAB, -1⟩ ⟨svB, some (NativeKernel.VoronoiK3B.soKey302 1 svA oM gA), 1, none, 0⟩ []
  dsimp only [trCorner302, Option.map] at hRF10
  rcases h10 : st9.regFace 3 ⟨svA, some (NativeKernel.VoronoiK3B.soKey302 0 svB oM gB), -1, none, 0⟩
      ⟨oM, none, 0, some eAB, -1⟩ ⟨svB, some (NativeKernel.VoronoiK3B.soKey302 1 svA oM gA), 1, none, 0⟩ with ⟨fOM, st10⟩
  rw [hRF10, h10]; dsimp (config := { etaStruct := .none }) only
  have hRF11 := tr_regFace st10 3 ⟨svB, some (NativeKernel.VoronoiK3B.soKey302 0 sv2 oR s2.g), -1, none, 0⟩
      ⟨oR, none, 0, some eB2, -1⟩ ⟨sv2, some (NativeKernel.VoronoiK3B.soKey302 1 svB oR gB), 1, none, 0⟩
      (glSo2.map fun (gi, cf) => (0, gi, cf))
  dsimp only [trCorner302, Option.map] at hRF11
  rcases h11 : st10.regFace 3 ⟨svB, some (NativeKernel.VoronoiK3B.soKey302 0 sv2 oR s2.g), -1, none, 0⟩
      ⟨oR, none, 0, some eB2, -1⟩ ⟨sv2, some (NativeKernel.VoronoiK3B.soKey302 1 svB oR gB), 1, none, 0⟩
      (glSo2.map fun (gi, cf) => (0, gi, cf)) with ⟨fOR, st11⟩
  rw [hRF11, h11]; dsimp (config := { etaStruct := .none }) only
  have hS12 := nk_buildSooCost302_eq st11 gamMeta bktGams bkt sA oL oM (max 1 (min s1.g 2)) (max 1 (min gB 2)) xyOn gLC none (if gA ≥ 1 then firstRad else [])
  dsimp only [trSig302] at hS12
  rcases h12 : NativeKernel.VoronoiK3B.buildSooCost302 st11 gamMeta bktGams bkt sA oL oM
      (max 1 (min s1.g 2)) (max 1 (min gB 2)) xyOn gLC none (if gA ≥ 1 then firstRad else []) with ⟨vA, fA, bA, cA, st12⟩
  rw [hS12, h12]; dsimp (config := { etaStruct := .none }) only [trSooRes]
  have hS13 := nk_buildSooCost302_eq st12 gamMeta bktGams bkt sB oM oR (max 1 (min gA 2)) (max 1 (min s2.g 2)) xyOn gLC none (if gA == 0 && gB ≥ 1 then firstRad else [])
  dsimp only [trSig302] at hS13
  rcases h13 : NativeKernel.VoronoiK3B.buildSooCost302 st12 gamMeta bktGams bkt sB oM oR
      (max 1 (min gA 2)) (max 1 (min s2.g 2)) xyOn gLC none (if gA == 0 && gB ≥ 1 then firstRad else []) with ⟨vB, fB, bB, cB, st13⟩
  rw [hS13, h13]; dsimp (config := { etaStruct := .none }) only [trSooRes]
  simp [trC46Res, List.map_append]

private theorem nk_cmpD2Nd2_eq (nds : Array NativeKernel.VoronoiK3B.D2NdKey2)
    (vlist : Array NativeKernel.VoronoiK3B.V302) (a b : Nat) :
    NativeKernel.VoronoiK3B.cmpD2Nd2 nds vlist a b =
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.cmpD2Nd2 (nds.map trD2NdKey2) (vlist.map trV302) a b := by
  unfold NativeKernel.VoronoiK3B.cmpD2Nd2 DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.cmpD2Nd2
  dsimp +zetaHave only
  have ha : (nds.map trD2NdKey2).getD a default = trD2NdKey2 (nds.getD a default) :=
    array_map_getD trD2NdKey2 nds a default
  have hb : (nds.map trD2NdKey2).getD b default = trD2NdKey2 (nds.getD b default) :=
    array_map_getD trD2NdKey2 nds b default
  have hva : (vlist.map trV302).getD (nds.getD a default).prevOId default =
      trV302 (vlist.getD (nds.getD a default).prevOId default) :=
    array_map_getD trV302 vlist (nds.getD a default).prevOId default
  have hvb : (vlist.map trV302).getD (nds.getD b default).prevOId default =
      trV302 (vlist.getD (nds.getD b default).prevOId default) :=
    array_map_getD trV302 vlist (nds.getD b default).prevOId default
  rw [ha, hb]
  dsimp only [trD2NdKey2, trSig302]
  rw [hva, hvb, trV302_cmp]
  rfl

/-! ### Imperative `Id.run` / `for` Loop Transport Helpers -/

private theorem forIn_list_id_eq_foldl {α β : Type} (xs : List α) (init : β) (f : β → α → β) :
    (Id.run (forIn xs init (fun a b => pure (ForInStep.yield (f b a))))) = xs.foldl f init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    exact ih (f init x)

private theorem forIn_array_id_eq_foldl {α β : Type} (xs : Array α) (init : β) (f : β → α → β) :
    (Id.run (forIn xs init (fun a b => pure (ForInStep.yield (f b a))))) = xs.foldl f init := by
  rw [← Array.forIn_toList, ← Array.foldl_toList]
  exact forIn_list_id_eq_foldl xs.toList init f

private theorem forIn'_range'_id_eq_foldl {β : Type} (start len : Nat) (init : β) (f : β → Nat → β) :
    (Id.run (forIn' (List.range' start len 1) init (fun a _ b => pure (ForInStep.yield (f b a))))) =
      (List.range' start len 1).foldl f init := by
  induction len generalizing start init with
  | zero => rfl
  | succ k ih =>
    rw [List.range'_succ, List.forIn'_cons]
    exact ih (start + 1) (f init start)

private theorem forIn_range_id_eq_foldl_range {β : Type} (n : Nat) (init : β) (f : β → Nat → β) :
    (Id.run (forIn ([0:n] : Std.Legacy.Range) init (fun i b => pure (ForInStep.yield (f b i))))) =
      (List.range n).foldl f init := by
  change (Id.run (forIn' ([0:n] : Std.Legacy.Range) init (fun i _ b => pure (ForInStep.yield (f b i))))) = _
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range', forIn'_range'_id_eq_foldl]
  have hsz : ([0:n] : Std.Legacy.Range).size = n := by
    simp [Std.Legacy.Range.size]
  rw [hsz, ← List.range_eq_range']

private theorem foldl_range_reverse_eq {α β : Type} [Inhabited α] (xs : Array α) (init : β)
    (f : β → α → β) :
    (List.range xs.size).foldl (fun acc k => f acc (xs.getD (xs.size - 1 - k) default)) init =
      xs.toList.reverse.foldl f init := by
  have hL : (List.range xs.size).map (fun k => xs.getD (xs.size - 1 - k) default) = xs.toList.reverse := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, Array.getElem_toList]
      have hidx : xs.size - 1 - i < xs.size := by omega
      rw [array_getD_eq_getElem _ hidx]
      simp only [Array.length_toList]
  rw [← hL, List.foldl_map]

private theorem nk_pruneSector302_eq (ndsRaw : Array NativeKernel.VoronoiK3B.D2NdKey2)
    (trsRaw : Array NativeKernel.VoronoiK3B.D2RawTrans) (endIdsRaw : Array Nat) :
    let res1 := Id.run do
      let mut canEnd := Array.replicate ndsRaw.size false
      for eid in endIdsRaw do
        canEnd := canEnd.set! eid true
      for k in [0:trsRaw.size] do
        let tr := trsRaw.getD (trsRaw.size - 1 - k) default
        if canEnd.getD tr.dst false then
          canEnd := canEnd.set! tr.src true
      let mut oldToNew := Array.replicate ndsRaw.size 0
      let mut keepNds : Array NativeKernel.VoronoiK3B.D2NdKey2 := #[]
      for i in [0:ndsRaw.size] do
        if canEnd.getD i false then
          oldToNew := oldToNew.set! i keepNds.size
          keepNds := keepNds.push (ndsRaw.getD i default)
      let keepTrs := trsRaw.foldl (fun acc tr =>
        if canEnd.getD tr.src false && canEnd.getD tr.dst false then
          acc.push { tr with src := oldToNew.getD tr.src 0, dst := oldToNew.getD tr.dst 0 }
        else acc) #[]
      let keepEnds := endIdsRaw.foldl (fun acc eid =>
        if canEnd.getD eid false then acc.push (oldToNew.getD eid 0) else acc) #[]
      return (keepNds, keepTrs, keepEnds)
    let res2 := DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.pruneSector302 (ndsRaw.map trD2NdKey2) (trsRaw.map trD2RawTrans) endIdsRaw
    res2 = (res1.1.map trD2NdKey2, res1.2.1.map trD2RawTrans, res1.2.2) := by
  dsimp only
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.pruneSector302
  have h1 : (Id.run (forIn endIdsRaw (Array.replicate ndsRaw.size false)
      (fun eid ce => pure (ForInStep.yield (ce.set! eid true))))) =
      endIdsRaw.foldl (fun ce eid => ce.set! eid true) (Array.replicate ndsRaw.size false) :=
    forIn_array_id_eq_foldl _ _ _
  set ce0 := endIdsRaw.foldl (fun ce eid => ce.set! eid true) (Array.replicate ndsRaw.size false)
  have h2 : (Id.run (forIn ([0:trsRaw.size] : Std.Legacy.Range) ce0
      (fun k ce => pure (ForInStep.yield (
        let tr := trsRaw.getD (trsRaw.size - 1 - k) default
        if ce.getD tr.dst false then ce.set! tr.src true else ce))))) =
      trsRaw.toList.reverse.foldl (fun ce tr => if ce.getD tr.dst false then ce.set! tr.src true else ce) ce0 := by
    rw [forIn_range_id_eq_foldl_range]
    exact foldl_range_reverse_eq trsRaw ce0 (fun ce tr => if ce.getD tr.dst false then ce.set! tr.src true else ce)
  set ce1 := trsRaw.toList.reverse.foldl (fun ce tr => if ce.getD tr.dst false then ce.set! tr.src true else ce) ce0
  have hceEq : (trsRaw.map trD2RawTrans).toList.reverse.foldl
      (fun ce tr => if ce.getD tr.dst false then ce.set! tr.src true else ce) ce0 = ce1 := by
    rw [Array.toList_map, ← List.map_reverse, List.foldl_map]; rfl
  have h3 : (Id.run (forIn ([0:ndsRaw.size] : Std.Legacy.Range) (Array.replicate ndsRaw.size 0, (#[] : Array NativeKernel.VoronoiK3B.D2NdKey2))
      (fun i st => pure (ForInStep.yield (
        if ce1.getD i false then
          (st.1.set! i st.2.size, st.2.push (ndsRaw.getD i default))
        else st))))) =
      (List.range ndsRaw.size).foldl (fun (o2n, knds) i =>
        if ce1.getD i false then
          (o2n.set! i knds.size, knds.push (ndsRaw.getD i default))
        else (o2n, knds)) (Array.replicate ndsRaw.size 0, #[]) :=
    forIn_range_id_eq_foldl_range _ _ _
  have hComp : ∀ (xs : List Nat) (o2n : Array Nat) (knds : Array NativeKernel.VoronoiK3B.D2NdKey2),
      let r1 := xs.foldl (fun (p : Array Nat × Array NativeKernel.VoronoiK3B.D2NdKey2) i =>
        if ce1.getD i false then (p.1.set! i p.2.size, p.2.push (ndsRaw.getD i default)) else p) (o2n, knds)
      xs.foldl (fun (p : Array Nat × Array D2NdKey2) i =>
        if ce1.getD i false then (p.1.set! i p.2.size, p.2.push ((ndsRaw.map trD2NdKey2).getD i default)) else p)
        (o2n, knds.map trD2NdKey2) = (r1.1, r1.2.map trD2NdKey2) := by
    intro xs
    induction xs with
    | nil => intro o2n knds; rfl
    | cons i rest ih =>
      intro o2n knds
      dsimp only [List.foldl_cons]
      split_ifs
      · have hg : (ndsRaw.map trD2NdKey2).getD i default = trD2NdKey2 (ndsRaw.getD i default) :=
          array_map_getD trD2NdKey2 ndsRaw i default
        have hp : (knds.map trD2NdKey2).push (trD2NdKey2 (ndsRaw.getD i default)) =
            (knds.push (ndsRaw.getD i default)).map trD2NdKey2 := by simp
        rw [hg, hp, Array.size_map]
        exact ih _ _
      · exact ih _ _
  have hTrs : ∀ (o2n : Array Nat) (xs : List NativeKernel.VoronoiK3B.D2RawTrans)
      (acc : Array NativeKernel.VoronoiK3B.D2RawTrans),
      (xs.map trD2RawTrans).foldl (fun a tr =>
        if ce1.getD tr.src false && ce1.getD tr.dst false then
          a.push { tr with src := o2n.getD tr.src 0, dst := o2n.getD tr.dst 0 }
        else a) (acc.map trD2RawTrans) =
      (xs.foldl (fun a tr =>
        if ce1.getD tr.src false && ce1.getD tr.dst false then
          a.push { tr with src := o2n.getD tr.src 0, dst := o2n.getD tr.dst 0 }
        else a) acc).map trD2RawTrans := by
    intro o2n xs
    induction xs with
    | nil => intro acc; rfl
    | cons tr rest ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons]
      have hsrc : (trD2RawTrans tr).src = tr.src := rfl
      have hdst : (trD2RawTrans tr).dst = tr.dst := rfl
      rw [hsrc, hdst]
      split_ifs
      · have hp : (acc.map trD2RawTrans).push
            { trD2RawTrans tr with src := o2n.getD tr.src 0, dst := o2n.getD tr.dst 0 } =
            (acc.push { tr with src := o2n.getD tr.src 0, dst := o2n.getD tr.dst 0 }).map trD2RawTrans := by
          simp [trD2RawTrans]
        rw [hp]; exact ih _
      · exact ih _
  have hIfYield : ∀ {γ : Type} (c : Bool) (a b : γ),
      (if c = true then ForInStep.yield a else ForInStep.yield b) =
        ForInStep.yield (if c = true then a else b) := by
    intro γ c a b; cases c <;> rfl
  have h1' : (forIn (m := Id) endIdsRaw (Array.replicate ndsRaw.size false)
      (fun eid ce => ForInStep.yield (ce.set! eid true))) = ce0 := h1
  have h2' : (forIn (m := Id) ([0:trsRaw.size] : Std.Legacy.Range) ce0
      (fun k ce => ForInStep.yield (
        if ce.getD (trsRaw.getD (trsRaw.size - 1 - k) default).dst false then
          ce.set! (trsRaw.getD (trsRaw.size - 1 - k) default).src true
        else ce))) = ce1 := h2
  have h3' : (forIn (m := Id) ([0:ndsRaw.size] : Std.Legacy.Range)
      (Array.replicate ndsRaw.size 0, (#[] : Array NativeKernel.VoronoiK3B.D2NdKey2))
      (fun i st => ForInStep.yield (
        if ce1.getD i false then
          (st.1.set! i st.2.size, st.2.push (ndsRaw.getD i default))
        else (st.1, st.2)))) =
      (List.range ndsRaw.size).foldl (fun (o2n, knds) i =>
        if ce1.getD i false then
          (o2n.set! i knds.size, knds.push (ndsRaw.getD i default))
        else (o2n, knds)) (Array.replicate ndsRaw.size 0, #[]) := h3
  have hId : (Id.run do
      let mut canEnd := Array.replicate ndsRaw.size false
      for eid in endIdsRaw do
        canEnd := canEnd.set! eid true
      for k in [0:trsRaw.size] do
        let tr := trsRaw.getD (trsRaw.size - 1 - k) default
        if canEnd.getD tr.dst false then
          canEnd := canEnd.set! tr.src true
      let mut oldToNew := Array.replicate ndsRaw.size 0
      let mut keepNds : Array NativeKernel.VoronoiK3B.D2NdKey2 := #[]
      for i in [0:ndsRaw.size] do
        if canEnd.getD i false then
          oldToNew := oldToNew.set! i keepNds.size
          keepNds := keepNds.push (ndsRaw.getD i default)
      let keepTrs := trsRaw.foldl (fun acc tr =>
        if canEnd.getD tr.src false && canEnd.getD tr.dst false then
          acc.push { tr with src := oldToNew.getD tr.src 0, dst := oldToNew.getD tr.dst 0 }
        else acc) #[]
      let keepEnds := endIdsRaw.foldl (fun acc eid =>
        if canEnd.getD eid false then acc.push (oldToNew.getD eid 0) else acc) #[]
      return (keepNds, keepTrs, keepEnds)) =
      (let p := (List.range ndsRaw.size).foldl (fun (p : Array Nat × Array NativeKernel.VoronoiK3B.D2NdKey2) i =>
         if ce1.getD i false then (p.1.set! i p.2.size, p.2.push (ndsRaw.getD i default)) else p)
         (Array.replicate ndsRaw.size 0, #[])
       (p.2,
        trsRaw.foldl (fun acc tr =>
         if ce1.getD tr.src false && ce1.getD tr.dst false then
           acc.push { tr with src := p.1.getD tr.src 0, dst := p.1.getD tr.dst 0 }
         else acc) #[],
        endIdsRaw.foldl (fun acc eid =>
         if ce1.getD eid false then acc.push (p.1.getD eid 0) else acc) #[])) := by
    simp only [bind, pure, Id.run, hIfYield]
    rw [h1', h2', h3']
  rw [hId]
  dsimp only
  simp only [Array.size_map]
  rw [hceEq]
  have hC := hComp (List.range ndsRaw.size) (Array.replicate ndsRaw.size 0) #[]
  simp only [Array.map_empty] at hC
  rw [hC]
  set p1 := (List.range ndsRaw.size).foldl (fun (p : Array Nat × Array NativeKernel.VoronoiK3B.D2NdKey2) i =>
    if ce1.getD i false then (p.1.set! i p.2.size, p.2.push (ndsRaw.getD i default)) else p)
    (Array.replicate ndsRaw.size 0, #[])
  have hT := hTrs p1.1 trsRaw.toList #[]
  simp only [Array.map_empty, ← Array.toList_map, Array.foldl_toList, Array.size_map] at hT
  exact Prod.ext rfl (Prod.ext hT rfl)

/-! ### Section 4c: Sector, Bucket, Conservation Audit, and All-Buckets Parity -/

private theorem nk_getIE_hasH3 (st : NativeKernel.VoronoiK3B.D2BuilderState)
    (k : NativeKernel.VoronoiK3B.IE302) : (st.getIE k).2.hasH3 = st.hasH3 := by
  unfold NativeKernel.VoronoiK3B.D2BuilderState.getIE
  cases st.ieMap.find? k <;> rfl

private theorem nk_regFace_hasH3 (st : NativeKernel.VoronoiK3B.D2BuilderState) (ft : Nat)
    (c0 c1 c2 : NativeKernel.VoronoiK3B.Corner302) (gl0 : List (Nat × Nat × Rat) := []) :
    (st.regFace ft c0 c1 c2 gl0).2.hasH3 = st.hasH3 := by
  unfold NativeKernel.VoronoiK3B.D2BuilderState.regFace
  dsimp +zetaHave only
  cases st.fMap.find? _ <;> rfl

private theorem nk_regBnd_hasH3 (st : NativeKernel.VoronoiK3B.D2BuilderState)
    (ou ov : NativeKernel.VoronoiK3B.V302) (ekOO : NativeKernel.VoronoiK3B.E302)
    (gL gf1i gf1j : List (Nat × Rat)) (isCut : Bool) :
    (st.regBnd ou ov ekOO gL gf1i gf1j isCut).2.hasH3 = st.hasH3 := by
  unfold NativeKernel.VoronoiK3B.D2BuilderState.regBnd
  dsimp +zetaHave only
  cases st.bMap.find? _ <;> rfl

private theorem nk_buildSooCost302_hasH3 (st0 : NativeKernel.VoronoiK3B.D2BuilderState)
    (gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302) (bktGams : List Nat)
    (bkt : NativeKernel.VoronoiK3B.D2Bucket) (sig : NativeKernel.VoronoiK3B.Sig302)
    (oL oR : NativeKernel.VoronoiK3B.V302) (gbp gbn : Nat) (xyOn : Bool)
    (gLC : List (Nat × Rat)) (endRole : Option Nat) (firstRadGf1i : List (Nat × Rat)) :
    (NativeKernel.VoronoiK3B.buildSooCost302 st0 gamMeta bktGams bkt sig oL oR gbp gbn xyOn
      gLC endRole firstRadGf1i).2.2.2.2.hasH3 = st0.hasH3 := by
  have hMatch : ∀ (sv : NativeKernel.VoronoiK3B.V302)
      (p : List Nat × List Nat × List NativeKernel.VoronoiK3B.D2CutOption × NativeKernel.VoronoiK3B.D2BuilderState),
      p.2.2.2.hasH3 = st0.hasH3 →
      (match p with | (fs, bs, cs, stF) => (sv, fs, bs, cs, stF)).2.2.2.2.hasH3 = st0.hasH3 := by
    intro sv ⟨_, _, _, _⟩ h; exact h
  unfold NativeKernel.VoronoiK3B.buildSooCost302
  by_cases hg : (sig.g == 0) = true
  · simp (config := { zeta := false }) only [hg, ↓reduceIte]; rfl
  · simp (config := { zeta := false }) only [hg, Bool.false_eq_true, ↓reduceIte]
    apply hMatch
    let P302 : List Nat × List Nat × List NativeKernel.VoronoiK3B.D2CutOption × NativeKernel.VoronoiK3B.D2BuilderState → Prop :=
      fun q => q.2.2.2.hasH3 = st0.hasH3
    refine list_foldl_inv (P := P302) (fun p ai hp => ?_) _ rfl
    rcases p with ⟨fAcc, bAcc, cAcc, s⟩
    dsimp +zetaHave -iota -proj only [P302]
    rcases h1 : s.regFace 2 _ _ _ _ with ⟨fi, s1⟩
    dsimp (config := { zeta := false, etaStruct := .none }) only
    have hs1 : s1.hasH3 = s.hasH3 :=
      (congrArg (fun q => q.2.hasH3) h1).symm.trans (nk_regFace_hasH3 s 2 _ _ _ _)
    rcases h2 : s1.regBnd _ _ _ _ _ _ false with ⟨biO, s2⟩
    have hs2 : s2.hasH3 = s1.hasH3 :=
      (congrArg (fun q => q.2.hasH3) h2).symm.trans (nk_regBnd_hasH3 s1 _ _ _ _ _ _ false)
    cases hE : s2.e1Flag with
    | false => exact (hs2.trans hs1).trans hp
    | true =>
      dsimp (config := { zeta := false, etaStruct := .none }) only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rcases h3 : s2.regFace 2 _ _ _ _ with ⟨fiC, s3⟩
      rcases h4 : s3.regBnd _ _ _ _ _ _ true with ⟨biC, s4⟩
      have hs3 : s3.hasH3 = s2.hasH3 :=
        (congrArg (fun q => q.2.hasH3) h3).symm.trans (nk_regFace_hasH3 s2 2 _ _ _ _)
      have hs4 : s4.hasH3 = s3.hasH3 :=
        (congrArg (fun q => q.2.hasH3) h4).symm.trans (nk_regBnd_hasH3 s3 _ _ _ _ _ _ true)
      exact (hs4.trans (hs3.trans (hs2.trans hs1))).trans hp

private theorem nk_getC2_302_hasH3 (st0 : NativeKernel.VoronoiK3B.D2BuilderState)
    (s1 s2 : NativeKernel.VoronoiK3B.Sig302) (oR tau : NativeKernel.VoronoiK3B.V302)
    (sj : Nat) (xyOn : Bool) (glSo1 glSo2 : List (Nat × Rat)) :
    (NativeKernel.VoronoiK3B.getC2_302 st0 s1 s2 oR tau sj xyOn glSo1 glSo2).2.2.hasH3 = st0.hasH3 := by
  unfold NativeKernel.VoronoiK3B.getC2_302
  dsimp +zetaHave -iota -proj only
  rcases h1 : st0.getIE _ with ⟨eid, st1⟩; dsimp (config := { etaStruct := .none }) only
  rcases h2 : st1.regFace 0 _ _ _ with ⟨f1, st2⟩; dsimp (config := { etaStruct := .none }) only
  rcases h3 : st2.regFace 3 _ _ _ _ with ⟨f2, st3⟩; dsimp (config := { etaStruct := .none }) only
  have e1 : st1.hasH3 = st0.hasH3 := (congrArg (fun q => q.2.hasH3) h1).symm.trans (nk_getIE_hasH3 st0 _)
  have e2 : st2.hasH3 = st1.hasH3 := (congrArg (fun q => q.2.hasH3) h2).symm.trans (nk_regFace_hasH3 st1 0 _ _ _)
  have e3 : st3.hasH3 = st2.hasH3 := (congrArg (fun q => q.2.hasH3) h3).symm.trans (nk_regFace_hasH3 st2 3 _ _ _ _)
  exact e3.trans (e2.trans e1)

private theorem nk_getC4_302_hasH3 (st0 : NativeKernel.VoronoiK3B.D2BuilderState)
    (gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302) (bktGams : List Nat)
    (bkt : NativeKernel.VoronoiK3B.D2Bucket) (s1 s2 : NativeKernel.VoronoiK3B.Sig302)
    (gT : Nat) (oL oR tau : NativeKernel.VoronoiK3B.V302) (sj : Nat) (xyOn : Bool)
    (gLC glSo1 glSo2 firstRad : List (Nat × Rat)) :
    (NativeKernel.VoronoiK3B.getC4_302 st0 gamMeta bktGams bkt s1 s2 gT oL oR tau sj xyOn
      gLC glSo1 glSo2 firstRad).2.2.2.2.2.hasH3 = st0.hasH3 := by
  unfold NativeKernel.VoronoiK3B.getC4_302
  dsimp +zetaHave -iota -proj only
  rcases h1 : st0.getIE _ with ⟨eR, st1⟩; dsimp (config := { etaStruct := .none }) only
  rcases h2 : st1.getIE _ with ⟨eL, st2⟩; dsimp (config := { etaStruct := .none }) only
  rcases h3 : st2.getIE _ with ⟨e2, st3⟩; dsimp (config := { etaStruct := .none }) only
  rcases h4 : st3.regFace 0 _ _ _ with ⟨fDss, st4⟩; dsimp (config := { etaStruct := .none }) only
  rcases h5 : st4.regFace 4 _ _ _ with ⟨fSss, st5⟩; dsimp (config := { etaStruct := .none }) only
  rcases h6 : st5.regFace 3 _ _ _ _ with ⟨fOL, st6⟩; dsimp (config := { etaStruct := .none }) only
  rcases h7 : st6.regFace 3 _ _ _ _ with ⟨fOR, st7⟩; dsimp (config := { etaStruct := .none }) only
  rcases h8 : NativeKernel.VoronoiK3B.buildSooCost302 st7 _ _ _ _ _ _ _ _ _ _ _ _ with ⟨_, _, _, _, st8⟩
  dsimp (config := { etaStruct := .none }) only
  have e1 : st1.hasH3 = st0.hasH3 := (congrArg (fun q => q.2.hasH3) h1).symm.trans (nk_getIE_hasH3 st0 _)
  have e2' : st2.hasH3 = st1.hasH3 := (congrArg (fun q => q.2.hasH3) h2).symm.trans (nk_getIE_hasH3 st1 _)
  have e3 : st3.hasH3 = st2.hasH3 := (congrArg (fun q => q.2.hasH3) h3).symm.trans (nk_getIE_hasH3 st2 _)
  have e4 : st4.hasH3 = st3.hasH3 := (congrArg (fun q => q.2.hasH3) h4).symm.trans (nk_regFace_hasH3 st3 0 _ _ _)
  have e5 : st5.hasH3 = st4.hasH3 := (congrArg (fun q => q.2.hasH3) h5).symm.trans (nk_regFace_hasH3 st4 4 _ _ _)
  have e6 : st6.hasH3 = st5.hasH3 := (congrArg (fun q => q.2.hasH3) h6).symm.trans (nk_regFace_hasH3 st5 3 _ _ _ _)
  have e7 : st7.hasH3 = st6.hasH3 := (congrArg (fun q => q.2.hasH3) h7).symm.trans (nk_regFace_hasH3 st6 3 _ _ _ _)
  have e8 : st8.hasH3 = st7.hasH3 :=
    (congrArg (fun q => q.2.2.2.2.hasH3) h8).symm.trans
      (nk_buildSooCost302_hasH3 st7 gamMeta bktGams bkt _ oL oR _ _ xyOn gLC none firstRad)
  exact e8.trans (e7.trans (e6.trans (e5.trans (e4.trans (e3.trans (e2'.trans e1))))))

private theorem nk_getC6_302_hasH3 (st0 : NativeKernel.VoronoiK3B.D2BuilderState)
    (gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302) (bktGams : List Nat)
    (bkt : NativeKernel.VoronoiK3B.D2Bucket) (s1 s2 : NativeKernel.VoronoiK3B.Sig302)
    (gA gB diag : Nat) (oL oM oR tau : NativeKernel.VoronoiK3B.V302) (sj : Nat) (xyOn : Bool)
    (gLC glSo1 glSo2 firstRad : List (Nat × Rat)) :
    (NativeKernel.VoronoiK3B.getC6_302 st0 gamMeta bktGams bkt s1 s2 gA gB diag oL oM oR tau sj xyOn
      gLC glSo1 glSo2 firstRad).2.2.2.2.2.hasH3 = st0.hasH3 := by
  unfold NativeKernel.VoronoiK3B.getC6_302
  dsimp +zetaHave -iota -proj only
  have h5 : (if st0.tieC6Ie then
      let sjt := if st0.secTag then sj else 0
      let sv1 := NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn s1
      let sv2 := NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn s2
      let svA := NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn ⟨0, gA, 1, sjt, if st0.secTag then 1 else 0⟩
      let svB := NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn ⟨0, gB, 1, sjt, if st0.secTag then 2 else 0⟩
      let mk (tg : Nat) (u v : NativeKernel.VoronoiK3B.V302) : NativeKernel.VoronoiK3B.IE302 :=
        ⟨tg, true, if st0.secTag || xyOn then Int.ofNat sjt else 0, [u, v], [], 0, 0⟩
      let (a, s1_) := st0.getIE (mk 5 sv1 sv2)
      let (b, s2_) := s1_.getIE (mk 6 sv1 svA)
      let (c, s3_) := s2_.getIE (mk 7 svA svB)
      let (d, s4_) := s3_.getIE (mk 8 svB sv2)
      let (e, s5_) := s4_.getIE (if diag == 0 then mk 9 sv1 svB else mk 10 svA sv2)
      (a, b, c, d, e, s5_)
    else
      let sjt := if st0.secTag then sj else 0
      let sv1 := NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn s1
      let sv2 := NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn s2
      let svA := NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn ⟨0, gA, 1, sjt, if st0.secTag then 1 else 0⟩
      let svB := NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn ⟨0, gB, 1, sjt, if st0.secTag then 2 else 0⟩
      let mk (suf : Nat) : NativeKernel.VoronoiK3B.IE302 :=
        if st0.secTag || xyOn then ⟨4, true, Int.ofNat sjt, [sv1, sv2, svA, svB], [], Int.ofNat diag, suf⟩
        else ⟨4, false, 0, [], [sv1.a.getD 1 0, sv2.a.getD 1 0, svA.a.getD 1 0, svB.a.getD 1 0], Int.ofNat diag, suf⟩
      let (a, s1_) := st0.getIE (mk 0)
      let (b, s2_) := s1_.getIE (mk 1)
      let (c, s3_) := s2_.getIE (mk 2)
      let (d, s4_) := s3_.getIE (mk 3)
      let (e, s5_) := s4_.getIE (mk 4)
      (a, b, c, d, e, s5_)).2.2.2.2.2.hasH3 = st0.hasH3 := by
    cases st0.tieC6Ie with
    | true =>
      simp (config := { etaStruct := .none }) only [↓reduceIte]
      rcases ha : st0.getIE _ with ⟨a, s1_⟩; dsimp (config := { etaStruct := .none }) only
      rcases hb : s1_.getIE _ with ⟨b, s2_⟩; dsimp (config := { etaStruct := .none }) only
      rcases hc : s2_.getIE _ with ⟨c, s3_⟩; dsimp (config := { etaStruct := .none }) only
      rcases hd : s3_.getIE _ with ⟨d, s4_⟩; dsimp (config := { etaStruct := .none }) only
      rcases he : s4_.getIE _ with ⟨e, s5_⟩; dsimp (config := { etaStruct := .none }) only
      have e1 : s1_.hasH3 = st0.hasH3 := (congrArg (fun q => q.2.hasH3) ha).symm.trans (nk_getIE_hasH3 st0 _)
      have e2 : s2_.hasH3 = s1_.hasH3 := (congrArg (fun q => q.2.hasH3) hb).symm.trans (nk_getIE_hasH3 s1_ _)
      have e3 : s3_.hasH3 = s2_.hasH3 := (congrArg (fun q => q.2.hasH3) hc).symm.trans (nk_getIE_hasH3 s2_ _)
      have e4 : s4_.hasH3 = s3_.hasH3 := (congrArg (fun q => q.2.hasH3) hd).symm.trans (nk_getIE_hasH3 s3_ _)
      have e5 : s5_.hasH3 = s4_.hasH3 := (congrArg (fun q => q.2.hasH3) he).symm.trans (nk_getIE_hasH3 s4_ _)
      exact e5.trans (e4.trans (e3.trans (e2.trans e1)))
    | false =>
      simp (config := { etaStruct := .none }) only [Bool.false_eq_true, ↓reduceIte]
      rcases ha : st0.getIE _ with ⟨a, s1_⟩; dsimp (config := { etaStruct := .none }) only
      rcases hb : s1_.getIE _ with ⟨b, s2_⟩; dsimp (config := { etaStruct := .none }) only
      rcases hc : s2_.getIE _ with ⟨c, s3_⟩; dsimp (config := { etaStruct := .none }) only
      rcases hd : s3_.getIE _ with ⟨d, s4_⟩; dsimp (config := { etaStruct := .none }) only
      rcases he : s4_.getIE _ with ⟨e, s5_⟩; dsimp (config := { etaStruct := .none }) only
      have e1 : s1_.hasH3 = st0.hasH3 := (congrArg (fun q => q.2.hasH3) ha).symm.trans (nk_getIE_hasH3 st0 _)
      have e2 : s2_.hasH3 = s1_.hasH3 := (congrArg (fun q => q.2.hasH3) hb).symm.trans (nk_getIE_hasH3 s1_ _)
      have e3 : s3_.hasH3 = s2_.hasH3 := (congrArg (fun q => q.2.hasH3) hc).symm.trans (nk_getIE_hasH3 s2_ _)
      have e4 : s4_.hasH3 = s3_.hasH3 := (congrArg (fun q => q.2.hasH3) hd).symm.trans (nk_getIE_hasH3 s3_ _)
      have e5 : s5_.hasH3 = s4_.hasH3 := (congrArg (fun q => q.2.hasH3) he).symm.trans (nk_getIE_hasH3 s4_ _)
      exact e5.trans (e4.trans (e3.trans (e2.trans e1)))
  dsimp +zetaHave -iota -proj only at h5
  generalize hp5 : (if st0.tieC6Ie then _ else _) = p5 at h5 ⊢
  rcases p5 with ⟨e12, e1A, eAB, eB2, eDg, st5⟩
  dsimp (config := { etaStruct := .none }) only at h5 ⊢
  rcases h6 : st5.regFace 0 _ _ _ with ⟨fDss, st6⟩; dsimp (config := { etaStruct := .none }) only
  have e6 : st6.hasH3 = st5.hasH3 := (congrArg (fun q => q.2.hasH3) h6).symm.trans (nk_regFace_hasH3 st5 0 _ _ _)
  generalize hp8 : (if diag == 0 then _ else _) = p8
  have h8 : p8.2.2.hasH3 = st6.hasH3 := by
    rw [← hp8]
    by_cases hdg : (diag == 0) = true
    · simp (config := { etaStruct := .none }) only [hdg, ↓reduceIte]
      rcases ha : st6.regFace 4 _ _ _ with ⟨fa, s7⟩; dsimp (config := { etaStruct := .none }) only
      rcases hb : s7.regFace 4 _ _ _ with ⟨fb, s8⟩; dsimp (config := { etaStruct := .none }) only
      have ea : s7.hasH3 = st6.hasH3 := (congrArg (fun q => q.2.hasH3) ha).symm.trans (nk_regFace_hasH3 st6 4 _ _ _)
      have eb : s8.hasH3 = s7.hasH3 := (congrArg (fun q => q.2.hasH3) hb).symm.trans (nk_regFace_hasH3 s7 4 _ _ _)
      exact eb.trans ea
    · simp (config := { etaStruct := .none }) only [hdg, Bool.false_eq_true, ↓reduceIte]
      rcases ha : st6.regFace 4 _ _ _ with ⟨fa, s7⟩; dsimp (config := { etaStruct := .none }) only
      rcases hb : s7.regFace 4 _ _ _ with ⟨fb, s8⟩; dsimp (config := { etaStruct := .none }) only
      have ea : s7.hasH3 = st6.hasH3 := (congrArg (fun q => q.2.hasH3) ha).symm.trans (nk_regFace_hasH3 st6 4 _ _ _)
      have eb : s8.hasH3 = s7.hasH3 := (congrArg (fun q => q.2.hasH3) hb).symm.trans (nk_regFace_hasH3 s7 4 _ _ _)
      exact eb.trans ea
  rcases p8 with ⟨fS1, fS2, st8⟩
  dsimp (config := { etaStruct := .none }) only at h8 ⊢
  rcases h9 : st8.regFace 3 _ _ _ _ with ⟨fOL, st9⟩; dsimp (config := { etaStruct := .none }) only
  rcases h10 : st9.regFace 3 _ _ _ with ⟨fOM, st10⟩; dsimp (config := { etaStruct := .none }) only
  rcases h11 : st10.regFace 3 _ _ _ _ with ⟨fOR, st11⟩; dsimp (config := { etaStruct := .none }) only
  rcases h12 : NativeKernel.VoronoiK3B.buildSooCost302 st11 _ _ _ _ _ _ _ _ _ _ _ _ with ⟨_, _, _, _, st12⟩
  dsimp (config := { etaStruct := .none }) only
  rcases h13 : NativeKernel.VoronoiK3B.buildSooCost302 st12 _ _ _ _ _ _ _ _ _ _ _ _ with ⟨_, _, _, _, st13⟩
  dsimp (config := { etaStruct := .none }) only
  have e9 : st9.hasH3 = st8.hasH3 := (congrArg (fun q => q.2.hasH3) h9).symm.trans (nk_regFace_hasH3 st8 3 _ _ _ _)
  have e10 : st10.hasH3 = st9.hasH3 := (congrArg (fun q => q.2.hasH3) h10).symm.trans (nk_regFace_hasH3 st9 3 _ _ _)
  have e11 : st11.hasH3 = st10.hasH3 := (congrArg (fun q => q.2.hasH3) h11).symm.trans (nk_regFace_hasH3 st10 3 _ _ _ _)
  have e12 : st12.hasH3 = st11.hasH3 :=
    (congrArg (fun q => q.2.2.2.2.hasH3) h12).symm.trans
      (nk_buildSooCost302_hasH3 st11 gamMeta bktGams bkt _ oL oM _ _ xyOn gLC none _)
  have e13 : st13.hasH3 = st12.hasH3 :=
    (congrArg (fun q => q.2.2.2.2.hasH3) h13).symm.trans
      (nk_buildSooCost302_hasH3 st12 gamMeta bktGams bkt _ oM oR _ _ xyOn gLC none _)
  exact e13.trans (e12.trans (e11.trans (e10.trans (e9.trans (h8.trans (e6.trans h5))))))

private abbrev NKSectorBuildAcc :=
  Array NativeKernel.VoronoiK3B.D2NdKey2 × Array NativeKernel.VoronoiK3B.D2RawTrans ×
    NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.D2NdKey2 Nat ×
    NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat ×
    Array NativeKernel.VoronoiK3B.V302 × Array Nat × NativeKernel.VoronoiK3B.D2BuilderState

private def trSectorBuildAcc (a : NKSectorBuildAcc) : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.SectorBuildAcc :=
  (a.1.map trD2NdKey2, a.2.1.map trD2RawTrans,
   mapK2Map trD2NdKey2 id a.2.2.1, mapK2Map trV302 id a.2.2.2.1,
   a.2.2.2.2.1.map trV302, a.2.2.2.2.2.1, trD2BuilderState a.2.2.2.2.2.2)

private theorem nk_internV302_eq (vm : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat)
    (vl : Array NativeKernel.VoronoiK3B.V302) (v : NativeKernel.VoronoiK3B.V302) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.internV302 (mapK2Map trV302 id vm) (vl.map trV302) (trV302 v) =
      (let r := match vm.find? v with
        | some id => (id, vm, vl)
        | none => let id := vl.size; (id, vm.insert v id, vl.push v)
       (r.1, mapK2Map trV302 id r.2.1, r.2.2.map trV302)) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.internV302
  rw [mapK2Map_find? trV302 id trV302_hash trV302_beq]
  cases vm.find? v with
  | some id => rfl
  | none =>
    dsimp only [Option.map]
    simp only [Array.size_map, Array.map_push]
    rw [← mapK2Map_insert trV302 id trV302_hash trV302_beq]
    rfl

private theorem nk_internN302_eq (mp : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.D2NdKey2 Nat)
    (nds : Array NativeKernel.VoronoiK3B.D2NdKey2) (k : NativeKernel.VoronoiK3B.D2NdKey2) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.internN302 (mapK2Map trD2NdKey2 id mp) (nds.map trD2NdKey2) (trD2NdKey2 k) =
      (let r := match mp.find? k with
        | some id => (id, false, mp, nds)
        | none => let id := nds.size; (id, true, mp.insert k id, nds.push k)
       (r.1, r.2.1, mapK2Map trD2NdKey2 id r.2.2.1, r.2.2.2.map trD2NdKey2)) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.internN302
  rw [mapK2Map_find? trD2NdKey2 id trD2NdKey2_hash trD2NdKey2_beq]
  cases mp.find? k with
  | some id => rfl
  | none =>
    dsimp only [Option.map]
    simp only [Array.size_map, Array.map_push]
    rw [← mapK2Map_insert trD2NdKey2 id trD2NdKey2_hash trD2NdKey2_beq]
    rfl

private theorem nk_emitCand302_eq
    (gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302) (bktGams : List Nat)
    (bkt : NativeKernel.VoronoiK3B.D2Bucket) (aj t srcId lCur eCur : Nat)
    (nd : NativeKernel.VoronoiK3B.D2NdKey2) (sCur sNxt : NativeKernel.VoronoiK3B.Sig302)
    (prevOV : NativeKernel.VoronoiK3B.V302) (xyOn : Bool)
    (gLC radScur : List (Nat × Rat)) (gAddV : Nat) (h3V sBHasH3 : Bool)
    (acc : NKSectorBuildAcc)
    (hHasH3 : sBHasH3 = acc.2.2.2.2.2.2.hasH3)
    (bk : NativeKernel.VoronoiK3B.D2BlockKind) (de dl : Nat)
    (oBlkL oBlkR : NativeKernel.VoronoiK3B.V302) (oRG oRT oLG oLT : Nat)
    (fb bb : List Nat) (cb : List NativeKernel.VoronoiK3B.D2CutOption)
    (ieb : List Nat) (svb : List NativeKernel.VoronoiK3B.V302) (h3B : Bool) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.emitCand302 (gamMeta.map trGamMeta302) bktGams (trD2Bucket bkt)
      aj t srcId lCur eCur (trD2NdKey2 nd) (trSig302 sCur) (trSig302 sNxt) (trV302 prevOV)
      xyOn gLC radScur gAddV h3V (trSectorBuildAcc acc) (trD2BlockKind bk) de dl
      (trV302 oBlkL) (trV302 oBlkR) oRG oRT oLG oLT fb bb (cb.map trD2CutOption) ieb
      (svb.map trV302) h3B =
    trSectorBuildAcc (
      let (nX, tX, mX, vmX, vlX, nxX, stX) := acc
      let lN := lCur + gAddV + dl
      let eN := eCur + de
      let h3N := nd.h3 || h3V || h3B
      let (svsP, fsAll, bsAll, csAll, stY) :=
        if t > 0 then
          let (_, fsC, bsC, csC, stC) := NativeKernel.VoronoiK3B.buildSooCost302 stX gamMeta bktGams bkt
            sCur prevOV oBlkL (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur
          (svb ++ [NativeKernel.VoronoiK3B.svOf302 stX.secTag xyOn sCur], fb ++ fsC, bb ++ bsC, cb ++ csC, stC)
        else (svb, fb, bb, cb, stX)
      let foG := if t == 0 then oRG else nd.foG
      let foT := if t == 0 then oRT else nd.foT
      if t == aj - 1 then
        let endK : NativeKernel.VoronoiK3B.D2NdKey2 := ⟨aj, 2, 0, eN, ⟨0, 0, 0, 0, 0⟩, 0, 0, foG, foT, oLG, oLT, sBHasH3 && h3N⟩
        let (dstId, isNew, mY, nY) :=
          match mX.find? endK with
          | some id => (id, false, mX, nX)
          | none => let id := nX.size; (id, true, mX.insert endK id, nX.push endK)
        let tr : NativeKernel.VoronoiK3B.D2RawTrans := ⟨srcId, dstId, bk, fsAll.toArray, bsAll.toArray, csAll.toArray, ieb.toArray, svsP.toArray, de⟩
        (nY, tX.push tr, mY, vmX, vlX, if isNew then nxX.push dstId else nxX, stY)
      else
        let (oid, vmY, vlY) :=
          match vmX.find? oBlkR with
          | some id => (id, vmX, vlX)
          | none => let id := vlX.size; (id, vmX.insert oBlkR id, vlX.push oBlkR)
        let midK : NativeKernel.VoronoiK3B.D2NdKey2 := ⟨t + 1, 1, lN, eN, sNxt, oid, oLG, foG, foT, 0, 0, h3N⟩
        let (dstId, isNew, mY, nY) :=
          match mX.find? midK with
          | some id => (id, false, mX, nX)
          | none => let id := nX.size; (id, true, mX.insert midK id, nX.push midK)
        let tr : NativeKernel.VoronoiK3B.D2RawTrans := ⟨srcId, dstId, bk, fsAll.toArray, bsAll.toArray, csAll.toArray, ieb.toArray, svsP.toArray, de⟩
        (nY, tX.push tr, mY, vmY, vlY, if isNew then nxX.push dstId else nxX, stY)) := by
  rcases acc with ⟨nX, tX, mX, vmX, vlX, nxX, stX⟩
  dsimp only at hHasH3
  subst hHasH3
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.emitCand302
  dsimp only [trSectorBuildAcc, trD2NdKey2]
  have hSooBranch :
      (if t > 0 then
        let (_, fsC, bsC, csC, stC) := DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.buildSooCost302 (trD2BuilderState stX)
          (gamMeta.map trGamMeta302) bktGams (trD2Bucket bkt) (trSig302 sCur) (trV302 prevOV) (trV302 oBlkL)
          (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur
        (svb.map trV302 ++ [DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.svOf302 (trD2BuilderState stX).secTag xyOn (trSig302 sCur)],
         fb ++ fsC, bb ++ bsC, cb.map trD2CutOption ++ csC, stC)
      else (svb.map trV302, fb, bb, cb.map trD2CutOption, trD2BuilderState stX)) =
      (let r :=
         if t > 0 then
           let (_, fsC, bsC, csC, stC) := NativeKernel.VoronoiK3B.buildSooCost302 stX gamMeta bktGams bkt
             sCur prevOV oBlkL (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur
           (svb ++ [NativeKernel.VoronoiK3B.svOf302 stX.secTag xyOn sCur], fb ++ fsC, bb ++ bsC, cb ++ csC, stC)
         else (svb, fb, bb, cb, stX)
       (r.1.map trV302, r.2.1, r.2.2.1, r.2.2.2.1.map trD2CutOption, trD2BuilderState r.2.2.2.2)) := by
    by_cases ht : t > 0
    · simp (config := { etaStruct := .none }) only [ht, ↓reduceIte]
      rw [trD2BuilderState_secTag, nk_svOf302_eq]
      rcases hS : NativeKernel.VoronoiK3B.buildSooCost302 stX gamMeta bktGams bkt
          sCur prevOV oBlkL (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur with ⟨vC, fsC, bsC, csC, stC⟩
      rw [nk_buildSooCost302_eq, hS]; simp [trSooRes, List.map_append]
    · simp [ht]
  dsimp +zetaHave -iota -proj only at hSooBranch
  rw [hSooBranch]
  generalize hpS : (if t > 0 then
      let (_, fsC, bsC, csC, stC) := NativeKernel.VoronoiK3B.buildSooCost302 stX gamMeta bktGams bkt
        sCur prevOV oBlkL (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur
      (svb ++ [NativeKernel.VoronoiK3B.svOf302 stX.secTag xyOn sCur], fb ++ fsC, bb ++ bsC, cb ++ csC, stC)
    else (svb, fb, bb, cb, stX)) = pS
  rcases pS with ⟨svsP, fsAll, bsAll, csAll, stY⟩
  dsimp (config := { etaStruct := .none }) only
  by_cases hEnd : (t == aj - 1) = true
  · simp (config := { etaStruct := .none }) only [hEnd, ↓reduceIte]
    rw [trD2BuilderState_hasH3]
    set endK : NativeKernel.VoronoiK3B.D2NdKey2 :=
      ⟨aj, 2, 0, eCur + de, ⟨0, 0, 0, 0, 0⟩, 0, 0, if t == 0 then oRG else nd.foG,
       if t == 0 then oRT else nd.foT, oLG, oLT, stX.hasH3 && (nd.h3 || h3V || h3B)⟩
    have hN := nk_internN302_eq mX nX endK
    dsimp only [trD2NdKey2, trSig302] at hN
    rw [hN]
    generalize (match mX.find? endK with | some id => (id, false, mX, nX) | none => (nX.size, true, mX.insert endK nX.size, nX.push endK)) = pN
    rcases pN with ⟨dstId, isNew, mY, nY⟩
    simp [trD2RawTrans]
  · simp (config := { etaStruct := .none }) only [hEnd, Bool.false_eq_true, ↓reduceIte]
    rw [nk_internV302_eq vmX vlX oBlkR]
    generalize (match vmX.find? oBlkR with | some id => (id, vmX, vlX) | none => (vlX.size, vmX.insert oBlkR vlX.size, vlX.push oBlkR)) = pV
    rcases pV with ⟨oid, vmY, vlY⟩
    dsimp (config := { etaStruct := .none }) only
    set midK : NativeKernel.VoronoiK3B.D2NdKey2 :=
      ⟨t + 1, 1, lCur + gAddV + dl, eCur + de, sNxt, oid, oLG,
       if t == 0 then oRG else nd.foG, if t == 0 then oRT else nd.foT, 0, 0, nd.h3 || h3V || h3B⟩
    have hN := nk_internN302_eq mX nX midK
    dsimp only [trD2NdKey2] at hN
    rw [hN]
    generalize (match mX.find? midK with | some id => (id, false, mX, nX) | none => (nX.size, true, mX.insert midK nX.size, nX.push midK)) = pN
    rcases pN with ⟨dstId, isNew, mY, nY⟩
    simp [trD2RawTrans]

private theorem if_bool_tr_and_h3 {c2 c1 : Bool} (hc : c2 = c1)
    (a2 b2 : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.SectorBuildAcc) (a1 b1 : NKSectorBuildAcc) (h3 : Bool)
    (ha : a2 = trSectorBuildAcc a1 ∧ a1.2.2.2.2.2.2.hasH3 = h3)
    (hb : b2 = trSectorBuildAcc b1 ∧ b1.2.2.2.2.2.2.hasH3 = h3) :
    (if c2 then a2 else b2) = trSectorBuildAcc (if c1 then a1 else b1) ∧
    (if c1 then a1 else b1).2.2.2.2.2.2.hasH3 = h3 := by
  subst hc; cases c2 <;> simp [ha, hb]

private theorem nk_buildOneSector302Exact_eq
    (st0 : NativeKernel.VoronoiK3B.D2BuilderState) (cert : NativeKernel.VoronoiK3B.K302FullCert)
    (gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302) (bktGams : List Nat)
    (bkt : NativeKernel.VoronoiK3B.D2Bucket) (eTot sj aj Lj : Nat)
    (tau : NativeKernel.VoronoiK3B.V302) (sStart sEnd : NativeKernel.VoronoiK3B.Sig302)
    (xyOn : Bool) (gLC gx0Gl gy0Gl radX radY : List (Nat × Rat)) :
    let r1 := NativeKernel.VoronoiK3B.buildOneSector302Exact st0 cert gamMeta bktGams bkt
      eTot sj aj Lj tau sStart sEnd xyOn gLC gx0Gl gy0Gl radX radY
    let r2 := DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.buildOneSector302Exact (trD2BuilderState st0) (trK302FullCert cert)
      (gamMeta.map trGamMeta302) bktGams (trD2Bucket bkt) eTot sj aj Lj (trV302 tau)
      (trSig302 sStart) (trSig302 sEnd) xyOn gLC gx0Gl gy0Gl radX radY
    r2 = (r1.1.map trD2NdKey2, r1.2.1.map trD2RawTrans, r1.2.2.1, trD2BuilderState r1.2.2.2) := by
  let sMaxEff := if cert.hd.ac6 then 2 else if cert.hd.ac4 then 1 else 0
  let sjt := if st0.secTag then sj else 0
  have hEmitInv : ∀ (t remVerts remEdges srcId lCur eCur : Nat) (nd : NativeKernel.VoronoiK3B.D2NdKey2)
      (sCur sNxt : NativeKernel.VoronoiK3B.Sig302) (prevOV : NativeKernel.VoronoiK3B.V302)
      (glSo1 glSo2 radScur radBlk : List (Nat × Rat)) (accB : NKSectorBuildAcc),
      let gAddV := if t < aj - 1 then sNxt.g else 0
      let h3V := accB.2.2.2.2.2.2.hasH3 && t < aj - 1 && sNxt.g ≥ cert.hd.gmm
      let emitNK (stX : NativeKernel.VoronoiK3B.D2BuilderState) (nX : Array NativeKernel.VoronoiK3B.D2NdKey2)
          (tX : Array NativeKernel.VoronoiK3B.D2RawTrans)
          (mX : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.D2NdKey2 Nat)
          (vmX : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat)
          (vlX : Array NativeKernel.VoronoiK3B.V302) (nxX : Array Nat)
          (bk : NativeKernel.VoronoiK3B.D2BlockKind) (de dl : Nat) (oBlkL oBlkR : NativeKernel.VoronoiK3B.V302)
          (oRG oRT oLG oLT : Nat) (fb bb : List Nat) (cb : List NativeKernel.VoronoiK3B.D2CutOption)
          (ieb : List Nat) (svb : List NativeKernel.VoronoiK3B.V302) (h3B : Bool) : NKSectorBuildAcc :=
        let lN := lCur + gAddV + dl
        let eN := eCur + de
        let h3N := nd.h3 || h3V || h3B
        let (svsP, fsAll, bsAll, csAll, stY) :=
          if t > 0 then
            let (_, fsC, bsC, csC, stC) := NativeKernel.VoronoiK3B.buildSooCost302 stX gamMeta bktGams bkt
              sCur prevOV oBlkL (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur
            (svb ++ [NativeKernel.VoronoiK3B.svOf302 stX.secTag xyOn sCur], fb ++ fsC, bb ++ bsC, cb ++ csC, stC)
          else (svb, fb, bb, cb, stX)
        let foG := if t == 0 then oRG else nd.foG
        let foT := if t == 0 then oRT else nd.foT
        if t == aj - 1 then
          let endK : NativeKernel.VoronoiK3B.D2NdKey2 := ⟨aj, 2, 0, eN, ⟨0, 0, 0, 0, 0⟩, 0, 0, foG, foT, oLG, oLT, accB.2.2.2.2.2.2.hasH3 && h3N⟩
          let (dstId, isNew, mY, nY) :=
            match mX.find? endK with
            | some id => (id, false, mX, nX)
            | none => let id := nX.size; (id, true, mX.insert endK id, nX.push endK)
          let tr : NativeKernel.VoronoiK3B.D2RawTrans := ⟨srcId, dstId, bk, fsAll.toArray, bsAll.toArray, csAll.toArray, ieb.toArray, svsP.toArray, de⟩
          (nY, tX.push tr, mY, vmX, vlX, if isNew then nxX.push dstId else nxX, stY)
        else
          let (oid, vmY, vlY) :=
            match vmX.find? oBlkR with
            | some id => (id, vmX, vlX)
            | none => let id := vlX.size; (id, vmX.insert oBlkR id, vlX.push oBlkR)
          let midK : NativeKernel.VoronoiK3B.D2NdKey2 := ⟨t + 1, 1, lN, eN, sNxt, oid, oLG, foG, foT, 0, 0, h3N⟩
          let (dstId, isNew, mY, nY) :=
            match mX.find? midK with
            | some id => (id, false, mX, nX)
            | none => let id := nX.size; (id, true, mX.insert midK id, nX.push midK)
          let tr : NativeKernel.VoronoiK3B.D2RawTrans := ⟨srcId, dstId, bk, fsAll.toArray, bsAll.toArray, csAll.toArray, ieb.toArray, svsP.toArray, de⟩
          (nY, tX.push tr, mY, vmY, vlY, if isNew then nxX.push dstId else nxX, stY)
      let accC :=
        let (nB, tB, mB, vmB, vlB, nxB, sB) := accB
        if sB.forbidC200 && sCur.xb == 0 && sNxt.xb == 0 && sCur.g == 0 && sNxt.g == 0 then accB
        else
          let lN := lCur + gAddV
          let maxERem := min (eTot - eCur) (remEdges * sMaxEff)
          let okL := if t < aj - 1 then lN ≤ Lj && Lj - lN ≤ remVerts * cert.hd.gmc + maxERem * cert.hd.gmt else lN == Lj
          if !okL then accB
          else
            let oR := NativeKernel.VoronoiK3B.oBetween302 sB.secTag xyOn sCur sNxt sj lCur Lj bkt.gX bkt.gY
            let (f2, ie2, s2) := NativeKernel.VoronoiK3B.getC2_302 sB sCur sNxt oR tau sj xyOn glSo1 glSo2
            emitNK s2 nB tB mB vmB vlB nxB .c2 0 0 oR oR (min sNxt.g 2) sNxt.tp (min sCur.g 2) sCur.tp f2 [] [] ie2 [] false
      let accD :=
        if !cert.hd.ac4 || eCur + 1 > eTot then accC
        else
          (List.range cert.hd.gmt).foldl (fun (nx, tx, mx, vmx, vlx, nxx, sx) gT0 =>
            let gT := gT0 + 1
            let lN := lCur + gAddV + gT
            let maxERem := min (eTot - (eCur + 1)) (remEdges * sMaxEff)
            let okL := if t < aj - 1 then lN ≤ Lj && Lj - lN ≤ remVerts * cert.hd.gmc + maxERem * cert.hd.gmt else lN == Lj
            if !okL then (nx, tx, mx, vmx, vlx, nxx, sx)
            else
              let sT : NativeKernel.VoronoiK3B.Sig302 := ⟨0, gT, 1, sjt, 0⟩
              let oL := NativeKernel.VoronoiK3B.oBetween302 sx.secTag xyOn sCur sT sj lCur Lj bkt.gX bkt.gY
              let oR := NativeKernel.VoronoiK3B.oBetween302 sx.secTag xyOn sT sNxt sj (lCur + gT) Lj bkt.gX bkt.gY
              let (f4, b4, c4, ie4, sv4, sx') := NativeKernel.VoronoiK3B.getC4_302 sx gamMeta bktGams bkt sCur sNxt gT oL oR tau sj xyOn gLC glSo1 glSo2 radBlk
              emitNK sx' nx tx mx vmx vlx nxx .c4 1 gT oL oR (min gT 2) 1 (min gT 2) 1 f4 b4 c4 ie4 sv4 (sx'.hasH3 && gT ≥ cert.hd.gmm)) accC
      let accE :=
        if !cert.hd.ac6 || eCur + 2 > eTot then accD
        else
          (List.range (cert.hd.gmt + 1)).foldl (fun accA gA =>
            (List.range (cert.hd.gmt + 1)).foldl (fun (nx, tx, mx, vmx, vlx, nxx, sx) gB =>
              let lN := lCur + gAddV + gA + gB
              let maxERem := min (eTot - (eCur + 2)) (remEdges * sMaxEff)
              let okL := if t < aj - 1 then lN ≤ Lj && Lj - lN ≤ remVerts * cert.hd.gmc + maxERem * cert.hd.gmt else lN == Lj
              if !okL then (nx, tx, mx, vmx, vlx, nxx, sx)
              else
                let sA : NativeKernel.VoronoiK3B.Sig302 := ⟨0, gA, 1, sjt, if sx.secTag then 1 else 0⟩
                let sB : NativeKernel.VoronoiK3B.Sig302 := ⟨0, gB, 1, sjt, if sx.secTag then 2 else 0⟩
                let oL := NativeKernel.VoronoiK3B.oBetween302 sx.secTag xyOn sCur sA sj lCur Lj bkt.gX bkt.gY
                let oM := NativeKernel.VoronoiK3B.oBetween302 sx.secTag xyOn sA sB sj (lCur + gA) Lj bkt.gX bkt.gY
                let oR := NativeKernel.VoronoiK3B.oBetween302 sx.secTag xyOn sB sNxt sj (lCur + gA + gB) Lj bkt.gX bkt.gY
                let h3C6 := sx.hasH3 && (gA ≥ cert.hd.gmm || gB ≥ cert.hd.gmm)
                [0, 1].foldl (fun (ny, ty, my, vmy, vly, nxy, sy) dg =>
                  let (f6, b6, c6, ie6, sv6, sy') := NativeKernel.VoronoiK3B.getC6_302 sy gamMeta bktGams bkt sCur sNxt gA gB dg oL oM oR tau sj xyOn gLC glSo1 glSo2 radBlk
                  emitNK sy' ny ty my vmy vly nxy (.c6 (dg != 0)) 2 (gA + gB) oL oR
                    (min gA 2) (if gA == 0 then 0 else 1) (min gB 2) (if gB == 0 then 0 else 1) f6 b6 c6 ie6 sv6 h3C6)
                  (nx, tx, mx, vmx, vlx, nxx, sx)) accA) accD
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepSNxt_302 (trK302FullCert cert) (gamMeta.map trGamMeta302) bktGams
        (trD2Bucket bkt) eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur (trV302 tau)
        (trD2NdKey2 nd) (trSig302 sCur) (trV302 prevOV) xyOn gLC glSo1 glSo2 radScur radBlk
        (trSectorBuildAcc accB) (trSig302 sNxt) = trSectorBuildAcc accE := by
    intro t remVerts remEdges srcId lCur eCur nd sCur sNxt prevOV glSo1 glSo2 radScur radBlk accB
    rcases accB with ⟨nB, tB, mB, vmB, vlB, nxB, sB⟩
    intro gAddV h3V emitNK accC accD accE
    have hEmitH3 : ∀ (stX : NativeKernel.VoronoiK3B.D2BuilderState)
        (nX : Array NativeKernel.VoronoiK3B.D2NdKey2) (tX : Array NativeKernel.VoronoiK3B.D2RawTrans)
        (mX : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.D2NdKey2 Nat)
        (vmX : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat)
        (vlX : Array NativeKernel.VoronoiK3B.V302) (nxX : Array Nat)
        (bk : NativeKernel.VoronoiK3B.D2BlockKind) (de dl : Nat)
        (oBlkL oBlkR : NativeKernel.VoronoiK3B.V302) (oRG oRT oLG oLT : Nat)
        (fb bb : List Nat) (cb : List NativeKernel.VoronoiK3B.D2CutOption)
        (ieb : List Nat) (svb : List NativeKernel.VoronoiK3B.V302) (h3B : Bool),
        (emitNK stX nX tX mX vmX vlX nxX bk de dl oBlkL oBlkR oRG oRT oLG oLT fb bb cb ieb svb h3B).2.2.2.2.2.2.hasH3 = stX.hasH3 := by
      intro stX nX tX mX vmX vlX nxX bk de dl oBlkL oBlkR oRG oRT oLG oLT fb bb cb ieb svb h3B
      dsimp +zetaHave -iota -proj only [emitNK]
      have hY : (if t > 0 then
          let (_, fsC, bsC, csC, stC) := NativeKernel.VoronoiK3B.buildSooCost302 stX gamMeta bktGams bkt
            sCur prevOV oBlkL (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur
          (svb ++ [NativeKernel.VoronoiK3B.svOf302 stX.secTag xyOn sCur], fb ++ fsC, bb ++ bsC, cb ++ csC, stC)
        else (svb, fb, bb, cb, stX)).2.2.2.2.hasH3 = stX.hasH3 := by
        by_cases ht : t > 0
        · simp (config := { etaStruct := .none }) only [ht, ↓reduceIte]
          rcases hS : NativeKernel.VoronoiK3B.buildSooCost302 stX gamMeta bktGams bkt
              sCur prevOV oBlkL (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur with ⟨_, _, _, _, stC⟩
          have := nk_buildSooCost302_hasH3 stX gamMeta bktGams bkt sCur prevOV oBlkL (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur
          rw [hS] at this; exact this
        · simp [ht]
      generalize (if t > 0 then _ else _) = pY at hY ⊢
      rcases pY with ⟨svsP, fsAll, bsAll, csAll, stY⟩
      dsimp (config := { etaStruct := .none }) only at hY ⊢
      split_ifs <;> exact hY
    -- Step C2
    have hC2 :
        DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepC2_302 (trK302FullCert cert) (gamMeta.map trGamMeta302) bktGams
          (trD2Bucket bkt) eTot sj aj Lj sMaxEff t remVerts remEdges srcId lCur eCur (trV302 tau)
          (trD2NdKey2 nd) (trSig302 sCur) (trSig302 sNxt) (trV302 prevOV) xyOn gLC glSo1 glSo2 radScur
          gAddV h3V (trSectorBuildAcc (nB, tB, mB, vmB, vlB, nxB, sB)) = trSectorBuildAcc accC ∧
        accC.2.2.2.2.2.2.hasH3 = sB.hasH3 := by
      unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepC2_302
      dsimp only [accC, trSectorBuildAcc, trK302FullCert, trK302FullHdr, trSig302]
      refine if_bool_tr_and_h3 rfl _ _ _ _ sB.hasH3 ⟨rfl, rfl⟩ ?_
      refine if_bool_tr_and_h3 (by by_cases ht : t < aj - 1 <;> simp [ht]) _ _ _ _ sB.hasH3 ⟨rfl, rfl⟩ ?_
      rw [trD2BuilderState_secTag]
      have hbGX : (trD2Bucket bkt).gX = bkt.gX := rfl
      have hbGY : (trD2Bucket bkt).gY = bkt.gY := rfl
      rw [hbGX, hbGY]
      have hoR := nk_oBetween302_eq sB.secTag xyOn sCur sNxt sj lCur Lj bkt.gX bkt.gY
      dsimp only [trSig302] at hoR
      rw [hoR]
      set oR := NativeKernel.VoronoiK3B.oBetween302 sB.secTag xyOn sCur sNxt sj lCur Lj bkt.gX bkt.gY
      rcases hC2r : NativeKernel.VoronoiK3B.getC2_302 sB sCur sNxt oR tau sj xyOn glSo1 glSo2 with ⟨f2, ie2, s2⟩
      have hC2eq := nk_getC2_302_eq sB sCur sNxt oR tau sj xyOn glSo1 glSo2
      dsimp only [trSig302] at hC2eq
      rw [hC2eq, hC2r]; dsimp (config := { etaStruct := .none }) only [trC2Res]
      have hs2 : s2.hasH3 = sB.hasH3 :=
        (congrArg (fun q => q.2.2.hasH3) hC2r).symm.trans (nk_getC2_302_hasH3 sB sCur sNxt oR tau sj xyOn glSo1 glSo2)
      refine ⟨?_, ?_⟩
      · have hEm := nk_emitCand302_eq gamMeta bktGams bkt aj t srcId lCur eCur nd sCur sNxt prevOV xyOn
          gLC radScur gAddV h3V sB.hasH3 (nB, tB, mB, vmB, vlB, nxB, s2) hs2.symm .c2 0 0 oR oR
          (min sNxt.g 2) sNxt.tp (min sCur.g 2) sCur.tp f2 [] [] ie2 [] false
        simpa only [emitNK, trSectorBuildAcc, trSig302, trD2BlockKind, List.map_nil] using hEm
      · exact (hEmitH3 s2 nB tB mB vmB vlB nxB .c2 0 0 oR oR (min sNxt.g 2) sNxt.tp (min sCur.g 2) sCur.tp f2 [] [] ie2 [] false).trans hs2
    -- Step C4 body
    have hC4Body : ∀ (accX : NKSectorBuildAcc) (gT0 : Nat),
        accX.2.2.2.2.2.2.hasH3 = sB.hasH3 →
        let gT := gT0 + 1
        let lN := lCur + gAddV + gT
        let maxERem := min (eTot - (eCur + 1)) (remEdges * sMaxEff)
        let okL := if t < aj - 1 then lN ≤ Lj && Lj - lN ≤ remVerts * cert.hd.gmc + maxERem * cert.hd.gmt else lN == Lj
        let r :=
          let (nx, tx, mx, vmx, vlx, nxx, sx) := accX
          if !okL then (nx, tx, mx, vmx, vlx, nxx, sx)
          else
            let sT : NativeKernel.VoronoiK3B.Sig302 := ⟨0, gT, 1, sjt, 0⟩
            let oL := NativeKernel.VoronoiK3B.oBetween302 sx.secTag xyOn sCur sT sj lCur Lj bkt.gX bkt.gY
            let oR := NativeKernel.VoronoiK3B.oBetween302 sx.secTag xyOn sT sNxt sj (lCur + gT) Lj bkt.gX bkt.gY
            let (f4, b4, c4, ie4, sv4, sx') := NativeKernel.VoronoiK3B.getC4_302 sx gamMeta bktGams bkt sCur sNxt gT oL oR tau sj xyOn gLC glSo1 glSo2 radBlk
            emitNK sx' nx tx mx vmx vlx nxx .c4 1 gT oL oR (min gT 2) 1 (min gT 2) 1 f4 b4 c4 ie4 sv4 (sx'.hasH3 && gT ≥ cert.hd.gmm)
        DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepC4Body_302 (trK302FullCert cert) (gamMeta.map trGamMeta302) bktGams
          (trD2Bucket bkt) eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur (trV302 tau)
          (trD2NdKey2 nd) (trSig302 sCur) (trSig302 sNxt) (trV302 prevOV) xyOn gLC glSo1 glSo2 radScur radBlk
          gAddV h3V (trSectorBuildAcc accX) gT0 = trSectorBuildAcc r ∧
        r.2.2.2.2.2.2.hasH3 = sB.hasH3 := by
      intro accX gT0 hXH3
      rcases accX with ⟨nx, tx, mx, vmx, vlx, nxx, sx⟩
      dsimp only at hXH3
      unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepC4Body_302
      dsimp only [trSectorBuildAcc, trK302FullCert, trK302FullHdr]
      refine if_bool_tr_and_h3 (by by_cases ht : t < aj - 1 <;> simp [ht]) _ _ _ _ sB.hasH3 ?_ ?_
      · exact ⟨rfl, hXH3⟩
      · rw [trD2BuilderState_secTag]
        have hbGX : (trD2Bucket bkt).gX = bkt.gX := rfl
        have hbGY : (trD2Bucket bkt).gY = bkt.gY := rfl
        rw [hbGX, hbGY]
        set sT : NativeKernel.VoronoiK3B.Sig302 := ⟨0, gT0 + 1, 1, sjt, 0⟩
        have hsT : trSig302 sT = ⟨0, gT0 + 1, 1, sjt, 0⟩ := rfl
        have hoL := nk_oBetween302_eq sx.secTag xyOn sCur sT sj lCur Lj bkt.gX bkt.gY
        have hoR := nk_oBetween302_eq sx.secTag xyOn sT sNxt sj (lCur + (gT0 + 1)) Lj bkt.gX bkt.gY
        rw [hsT] at hoL hoR
        rw [hoL, hoR]
        set oL := NativeKernel.VoronoiK3B.oBetween302 sx.secTag xyOn sCur sT sj lCur Lj bkt.gX bkt.gY
        set oR := NativeKernel.VoronoiK3B.oBetween302 sx.secTag xyOn sT sNxt sj (lCur + (gT0 + 1)) Lj bkt.gX bkt.gY
        rcases hC4r : NativeKernel.VoronoiK3B.getC4_302 sx gamMeta bktGams bkt sCur sNxt (gT0 + 1) oL oR tau sj xyOn gLC glSo1 glSo2 radBlk with ⟨f4, b4, c4, ie4, sv4, sx'⟩
        rw [nk_getC4_302_eq, hC4r]; dsimp only [trC46Res]; rw [trD2BuilderState_hasH3]
        have hsx' : sx'.hasH3 = sB.hasH3 :=
          ((congrArg (fun q => q.2.2.2.2.2.hasH3) hC4r).symm.trans
            (nk_getC4_302_hasH3 sx gamMeta bktGams bkt sCur sNxt (gT0 + 1) oL oR tau sj xyOn gLC glSo1 glSo2 radBlk)).trans hXH3
        refine ⟨?_, ?_⟩
        · exact nk_emitCand302_eq gamMeta bktGams bkt aj t srcId lCur eCur nd sCur sNxt prevOV xyOn
            gLC radScur gAddV h3V sB.hasH3 (nx, tx, mx, vmx, vlx, nxx, sx') hsx'.symm .c4 1 (gT0 + 1) oL oR
            (min (gT0 + 1) 2) 1 (min (gT0 + 1) 2) 1 f4 b4 c4 ie4 sv4 (sx'.hasH3 && gT0 + 1 ≥ cert.hd.gmm)
        · exact (hEmitH3 sx' nx tx mx vmx vlx nxx .c4 1 (gT0 + 1) oL oR (min (gT0 + 1) 2) 1 (min (gT0 + 1) 2) 1 f4 b4 c4 ie4 sv4 (sx'.hasH3 && gT0 + 1 ≥ cert.hd.gmm)).trans hsx'
    -- Step C6 dg
    have hC6Dg : ∀ (gA gB : Nat) (oL oM oR : NativeKernel.VoronoiK3B.V302) (h3C6 : Bool)
        (accY : NKSectorBuildAcc) (dg : Nat),
        accY.2.2.2.2.2.2.hasH3 = sB.hasH3 →
        let r :=
          let (ny, ty, my, vmy, vly, nxy, sy) := accY
          let (f6, b6, c6, ie6, sv6, sy') := NativeKernel.VoronoiK3B.getC6_302 sy gamMeta bktGams bkt sCur sNxt gA gB dg oL oM oR tau sj xyOn gLC glSo1 glSo2 radBlk
          emitNK sy' ny ty my vmy vly nxy (.c6 (dg != 0)) 2 (gA + gB) oL oR
            (min gA 2) (if gA == 0 then 0 else 1) (min gB 2) (if gB == 0 then 0 else 1) f6 b6 c6 ie6 sv6 h3C6
        DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepC6Dg_302 (gamMeta.map trGamMeta302) bktGams (trD2Bucket bkt)
          sj aj t srcId lCur eCur (trV302 tau) (trD2NdKey2 nd) (trSig302 sCur) (trSig302 sNxt) (trV302 prevOV)
          xyOn gLC glSo1 glSo2 radScur radBlk gAddV h3V gA gB (trV302 oL) (trV302 oM) (trV302 oR) h3C6
          (trSectorBuildAcc accY) dg = trSectorBuildAcc r ∧
        r.2.2.2.2.2.2.hasH3 = sB.hasH3 := by
      intro gA gB oL oM oR h3C6 accY dg hYH3
      rcases accY with ⟨ny, ty, my, vmy, vly, nxy, sy⟩
      dsimp only at hYH3
      unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepC6Dg_302
      dsimp only [trSectorBuildAcc]
      rcases hC6r : NativeKernel.VoronoiK3B.getC6_302 sy gamMeta bktGams bkt sCur sNxt gA gB dg oL oM oR tau sj xyOn gLC glSo1 glSo2 radBlk with ⟨f6, b6, c6, ie6, sv6, sy'⟩
      rw [nk_getC6_302_eq, hC6r]; dsimp only [trC46Res]
      have hsy' : sy'.hasH3 = sB.hasH3 :=
        ((congrArg (fun q => q.2.2.2.2.2.hasH3) hC6r).symm.trans
          (nk_getC6_302_hasH3 sy gamMeta bktGams bkt sCur sNxt gA gB dg oL oM oR tau sj xyOn gLC glSo1 glSo2 radBlk)).trans hYH3
      refine ⟨?_, ?_⟩
      · exact nk_emitCand302_eq gamMeta bktGams bkt aj t srcId lCur eCur nd sCur sNxt prevOV xyOn
          gLC radScur gAddV h3V sB.hasH3 (ny, ty, my, vmy, vly, nxy, sy') hsy'.symm (.c6 (dg != 0)) 2 (gA + gB) oL oR
          (min gA 2) (if gA == 0 then 0 else 1) (min gB 2) (if gB == 0 then 0 else 1) f6 b6 c6 ie6 sv6 h3C6
      · exact (hEmitH3 sy' ny ty my vmy vly nxy (.c6 (dg != 0)) 2 (gA + gB) oL oR (min gA 2) (if gA == 0 then 0 else 1) (min gB 2) (if gB == 0 then 0 else 1) f6 b6 c6 ie6 sv6 h3C6).trans hsy'
    -- Generic fold transport preserving `.hasH3 = sB.hasH3`
    have hFoldTr : ∀ {α : Type} (xs : List α)
        (f2 : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.SectorBuildAcc → α → DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.SectorBuildAcc)
        (f1 : NKSectorBuildAcc → α → NKSectorBuildAcc),
        (∀ a x, a.2.2.2.2.2.2.hasH3 = sB.hasH3 →
          f2 (trSectorBuildAcc a) x = trSectorBuildAcc (f1 a x) ∧ (f1 a x).2.2.2.2.2.2.hasH3 = sB.hasH3) →
        ∀ a0, a0.2.2.2.2.2.2.hasH3 = sB.hasH3 →
          xs.foldl f2 (trSectorBuildAcc a0) = trSectorBuildAcc (xs.foldl f1 a0) ∧
          (xs.foldl f1 a0).2.2.2.2.2.2.hasH3 = sB.hasH3 := by
      intro α xs f2 f1 hS
      induction xs with
      | nil => intro a0 h0; exact ⟨rfl, h0⟩
      | cons x rest ih =>
        intro a0 h0
        simp only [List.foldl_cons]
        obtain ⟨hE, hH⟩ := hS a0 x h0
        rw [hE]; exact ih (f1 a0 x) hH
    -- Combine C2 → C4 → C6
    have hLHS :
        DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepSNxt_302 (trK302FullCert cert) (gamMeta.map trGamMeta302) bktGams
          (trD2Bucket bkt) eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur (trV302 tau)
          (trD2NdKey2 nd) (trSig302 sCur) (trV302 prevOV) xyOn gLC glSo1 glSo2 radScur radBlk
          (trSectorBuildAcc (nB, tB, mB, vmB, vlB, nxB, sB)) (trSig302 sNxt) =
        DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepC6_302 (trK302FullCert cert) (gamMeta.map trGamMeta302) bktGams
          (trD2Bucket bkt) eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur (trV302 tau)
          (trD2NdKey2 nd) (trSig302 sCur) (trSig302 sNxt) (trV302 prevOV) xyOn gLC glSo1 glSo2 radScur radBlk
          gAddV h3V
          (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepC4_302 (trK302FullCert cert) (gamMeta.map trGamMeta302) bktGams
            (trD2Bucket bkt) eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur (trV302 tau)
            (trD2NdKey2 nd) (trSig302 sCur) (trSig302 sNxt) (trV302 prevOV) xyOn gLC glSo1 glSo2 radScur radBlk
            gAddV h3V
            (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepC2_302 (trK302FullCert cert) (gamMeta.map trGamMeta302) bktGams
              (trD2Bucket bkt) eTot sj aj Lj sMaxEff t remVerts remEdges srcId lCur eCur (trV302 tau)
              (trD2NdKey2 nd) (trSig302 sCur) (trSig302 sNxt) (trV302 prevOV) xyOn gLC glSo1 glSo2 radScur
              gAddV h3V (trSectorBuildAcc (nB, tB, mB, vmB, vlB, nxB, sB)))) := rfl
    have hC4 :
        DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepC4_302 (trK302FullCert cert) (gamMeta.map trGamMeta302) bktGams
          (trD2Bucket bkt) eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur (trV302 tau)
          (trD2NdKey2 nd) (trSig302 sCur) (trSig302 sNxt) (trV302 prevOV) xyOn gLC glSo1 glSo2 radScur radBlk
          gAddV h3V (trSectorBuildAcc accC) = trSectorBuildAcc accD ∧
        accD.2.2.2.2.2.2.hasH3 = sB.hasH3 := by
      unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepC4_302
      let stepC4NK : NKSectorBuildAcc → Nat → NKSectorBuildAcc := fun (nx, tx, mx, vmx, vlx, nxx, sx) gT0 =>
        let gT := gT0 + 1
        let lN := lCur + gAddV + gT
        let maxERem := min (eTot - (eCur + 1)) (remEdges * sMaxEff)
        let okL := if t < aj - 1 then lN ≤ Lj && Lj - lN ≤ remVerts * cert.hd.gmc + maxERem * cert.hd.gmt else lN == Lj
        if !okL then (nx, tx, mx, vmx, vlx, nxx, sx)
        else
          let sT : NativeKernel.VoronoiK3B.Sig302 := ⟨0, gT, 1, sjt, 0⟩
          let oL := NativeKernel.VoronoiK3B.oBetween302 sx.secTag xyOn sCur sT sj lCur Lj bkt.gX bkt.gY
          let oR := NativeKernel.VoronoiK3B.oBetween302 sx.secTag xyOn sT sNxt sj (lCur + gT) Lj bkt.gX bkt.gY
          let (f4, b4, c4, ie4, sv4, sx') := NativeKernel.VoronoiK3B.getC4_302 sx gamMeta bktGams bkt sCur sNxt gT oL oR tau sj xyOn gLC glSo1 glSo2 radBlk
          emitNK sx' nx tx mx vmx vlx nxx .c4 1 gT oL oR (min gT 2) 1 (min gT 2) 1 f4 b4 c4 ie4 sv4 (sx'.hasH3 && gT ≥ cert.hd.gmm)
      have hAccD : accD = (if !cert.hd.ac4 || eCur + 1 > eTot then accC
        else (List.range cert.hd.gmt).foldl stepC4NK accC) := rfl
      rw [hAccD]
      dsimp (config := { zeta := false }) only [trK302FullCert, trK302FullHdr]
      by_cases h4 : (!cert.hd.ac4 || @decide (eCur + 1 > eTot) (Nat.decLt eTot (eCur + 1))) = true
      · simp (config := { zeta := false }) only [h4, ↓reduceIte, hC2.2, and_self]
      · simp (config := { zeta := false, etaStruct := .none }) only [h4, Bool.false_eq_true, ↓reduceIte]
        exact hFoldTr (List.range cert.hd.gmt)
          (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepC4Body_302 (trK302FullCert cert) (gamMeta.map trGamMeta302) bktGams
            (trD2Bucket bkt) eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur (trV302 tau)
            (trD2NdKey2 nd) (trSig302 sCur) (trSig302 sNxt) (trV302 prevOV) xyOn gLC glSo1 glSo2 radScur radBlk
            gAddV h3V)
          stepC4NK hC4Body accC hC2.2
    have hC6 :
        DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepC6_302 (trK302FullCert cert) (gamMeta.map trGamMeta302) bktGams
          (trD2Bucket bkt) eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur (trV302 tau)
          (trD2NdKey2 nd) (trSig302 sCur) (trSig302 sNxt) (trV302 prevOV) xyOn gLC glSo1 glSo2 radScur radBlk
          gAddV h3V (trSectorBuildAcc accD) = trSectorBuildAcc accE := by
      unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepC6_302
      let stepC6DgNK (gA gB : Nat) (oL oM oR : NativeKernel.VoronoiK3B.V302) (h3C6 : Bool) :
          NKSectorBuildAcc → Nat → NKSectorBuildAcc := fun (ny, ty, my, vmy, vly, nxy, sy) dg =>
        let (f6, b6, c6, ie6, sv6, sy') := NativeKernel.VoronoiK3B.getC6_302 sy gamMeta bktGams bkt sCur sNxt gA gB dg oL oM oR tau sj xyOn gLC glSo1 glSo2 radBlk
        emitNK sy' ny ty my vmy vly nxy (.c6 (dg != 0)) 2 (gA + gB) oL oR
          (min gA 2) (if gA == 0 then 0 else 1) (min gB 2) (if gB == 0 then 0 else 1) f6 b6 c6 ie6 sv6 h3C6
      let stepC6BNK (gA : Nat) : NKSectorBuildAcc → Nat → NKSectorBuildAcc := fun (nx, tx, mx, vmx, vlx, nxx, sx) gB =>
        let lN := lCur + gAddV + gA + gB
        let maxERem := min (eTot - (eCur + 2)) (remEdges * sMaxEff)
        let okL := if t < aj - 1 then lN ≤ Lj && Lj - lN ≤ remVerts * cert.hd.gmc + maxERem * cert.hd.gmt else lN == Lj
        if !okL then (nx, tx, mx, vmx, vlx, nxx, sx)
        else
          let sA : NativeKernel.VoronoiK3B.Sig302 := ⟨0, gA, 1, sjt, if sx.secTag then 1 else 0⟩
          let sB' : NativeKernel.VoronoiK3B.Sig302 := ⟨0, gB, 1, sjt, if sx.secTag then 2 else 0⟩
          let oL := NativeKernel.VoronoiK3B.oBetween302 sx.secTag xyOn sCur sA sj lCur Lj bkt.gX bkt.gY
          let oM := NativeKernel.VoronoiK3B.oBetween302 sx.secTag xyOn sA sB' sj (lCur + gA) Lj bkt.gX bkt.gY
          let oR := NativeKernel.VoronoiK3B.oBetween302 sx.secTag xyOn sB' sNxt sj (lCur + gA + gB) Lj bkt.gX bkt.gY
          let h3C6 := sx.hasH3 && (gA ≥ cert.hd.gmm || gB ≥ cert.hd.gmm)
          [0, 1].foldl (stepC6DgNK gA gB oL oM oR h3C6) (nx, tx, mx, vmx, vlx, nxx, sx)
      let stepC6ANK : NKSectorBuildAcc → Nat → NKSectorBuildAcc := fun accA gA =>
        (List.range (cert.hd.gmt + 1)).foldl (stepC6BNK gA) accA
      have hAccE : accE = (if !cert.hd.ac6 || eCur + 2 > eTot then accD
        else (List.range (cert.hd.gmt + 1)).foldl stepC6ANK accD) := rfl
      rw [hAccE]
      dsimp (config := { zeta := false }) only [trK302FullCert, trK302FullHdr]
      by_cases h6 : (!cert.hd.ac6 || @decide (eCur + 2 > eTot) (Nat.decLt eTot (eCur + 2))) = true
      · simp (config := { zeta := false }) only [h6, ↓reduceIte]
      · simp (config := { zeta := false, etaStruct := .none }) only [h6, Bool.false_eq_true, ↓reduceIte]
        have hC6B : ∀ (gA : Nat) (accX : NKSectorBuildAcc) (gB : Nat),
            accX.2.2.2.2.2.2.hasH3 = sB.hasH3 →
            DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepC6B_302 (trK302FullCert cert) (gamMeta.map trGamMeta302) bktGams
              (trD2Bucket bkt) eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur (trV302 tau)
              (trD2NdKey2 nd) (trSig302 sCur) (trSig302 sNxt) (trV302 prevOV) xyOn gLC glSo1 glSo2 radScur radBlk
              gAddV h3V gA (trSectorBuildAcc accX) gB =
            trSectorBuildAcc (stepC6BNK gA accX gB) ∧
            (stepC6BNK gA accX gB).2.2.2.2.2.2.hasH3 = sB.hasH3 := by
          intro gA accX gB hXH3
          rcases accX with ⟨nx, tx, mx, vmx, vlx, nxx, sx⟩
          dsimp only at hXH3
          unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepC6B_302
          have hbGX : (trD2Bucket bkt).gX = bkt.gX := rfl
          have hbGY : (trD2Bucket bkt).gY = bkt.gY := rfl
          have hSecEq : (trSectorBuildAcc (nx, tx, mx, vmx, vlx, nxx, sx)).2.2.2.2.2.2.secTag = sx.secTag := rfl
          have hH3Eq : (trSectorBuildAcc (nx, tx, mx, vmx, vlx, nxx, sx)).2.2.2.2.2.2.hasH3 = sx.hasH3 := rfl
          simp only [hSecEq, hH3Eq, trK302FullCert, trK302FullHdr, stepC6BNK, hbGX, hbGY]
          refine if_bool_tr_and_h3 (by by_cases ht : t < aj - 1 <;> simp [ht]) _ _ _ _ sB.hasH3 ?_ ?_
          · exact ⟨rfl, hXH3⟩
          · set sA : NativeKernel.VoronoiK3B.Sig302 := ⟨0, gA, 1, sjt, if sx.secTag then 1 else 0⟩
            set sB' : NativeKernel.VoronoiK3B.Sig302 := ⟨0, gB, 1, sjt, if sx.secTag then 2 else 0⟩
            have hsA : trSig302 sA = ⟨0, gA, 1, sjt, if sx.secTag then 1 else 0⟩ := rfl
            have hsB' : trSig302 sB' = ⟨0, gB, 1, sjt, if sx.secTag then 2 else 0⟩ := rfl
            have hoL := nk_oBetween302_eq sx.secTag xyOn sCur sA sj lCur Lj bkt.gX bkt.gY
            have hoM := nk_oBetween302_eq sx.secTag xyOn sA sB' sj (lCur + gA) Lj bkt.gX bkt.gY
            have hoR := nk_oBetween302_eq sx.secTag xyOn sB' sNxt sj (lCur + gA + gB) Lj bkt.gX bkt.gY
            rw [hsA] at hoL hoM
            rw [hsB'] at hoM hoR
            rw [hoL, hoM, hoR]
            set oL := NativeKernel.VoronoiK3B.oBetween302 sx.secTag xyOn sCur sA sj lCur Lj bkt.gX bkt.gY
            set oM := NativeKernel.VoronoiK3B.oBetween302 sx.secTag xyOn sA sB' sj (lCur + gA) Lj bkt.gX bkt.gY
            set oR := NativeKernel.VoronoiK3B.oBetween302 sx.secTag xyOn sB' sNxt sj (lCur + gA + gB) Lj bkt.gX bkt.gY
            have hFold2 : ∀ (f2 : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.SectorBuildAcc → Nat → DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.SectorBuildAcc)
                (f1 : NKSectorBuildAcc → Nat → NKSectorBuildAcc) (a0 : NKSectorBuildAcc)
                (hS : ∀ a dg, a.2.2.2.2.2.2.hasH3 = sB.hasH3 →
                  f2 (trSectorBuildAcc a) dg = trSectorBuildAcc (f1 a dg) ∧ (f1 a dg).2.2.2.2.2.2.hasH3 = sB.hasH3),
                a0.2.2.2.2.2.2.hasH3 = sB.hasH3 →
                f2 (f2 (trSectorBuildAcc a0) 0) 1 = trSectorBuildAcc (f1 (f1 a0 0) 1) ∧
                (f1 (f1 a0 0) 1).2.2.2.2.2.2.hasH3 = sB.hasH3 := by
              intro f2 f1 a0 hS h0
              obtain ⟨he0, hh0⟩ := hS a0 0 h0
              rw [he0]
              exact hS (f1 a0 0) 1 hh0
            simp only [List.foldl_cons, List.foldl_nil]
            refine hFold2 _ _ (nx, tx, mx, vmx, vlx, nxx, sx) ?_ hXH3
            intro a dg hAH3
            rcases a with ⟨ny, ty, my, vmy, vly, nxy, sy⟩
            have hDg := hC6Dg gA gB oL oM oR (sx.hasH3 && (gA ≥ cert.hd.gmm || gB ≥ cert.hd.gmm)) (ny, ty, my, vmy, vly, nxy, sy) dg hAH3
            rcases hC6r : NativeKernel.VoronoiK3B.getC6_302 sy gamMeta bktGams bkt sCur sNxt gA gB dg oL oM oR tau sj xyOn gLC glSo1 glSo2 radBlk with ⟨f6, b6, c6, ie6, sv6, sy'⟩
            have hL := hDg.1
            have hsy' : sy'.hasH3 = sB.hasH3 :=
              ((congrArg (fun q => q.2.2.2.2.2.hasH3) hC6r).symm.trans
                (nk_getC6_302_hasH3 sy gamMeta bktGams bkt sCur sNxt gA gB dg oL oM oR tau sj xyOn gLC glSo1 glSo2 radBlk)).trans hAH3
            have hR :
                (stepC6DgNK gA gB oL oM oR (sx.hasH3 && (gA ≥ cert.hd.gmm || gB ≥ cert.hd.gmm)) (ny, ty, my, vmy, vly, nxy, sy) dg).2.2.2.2.2.2.hasH3 = sB.hasH3 := by
              dsimp only [stepC6DgNK]
              rw [hC6r]; dsimp only
              exact (hEmitH3 sy' ny ty my vmy vly nxy (.c6 (dg != 0)) 2 (gA + gB) oL oR
                (min gA 2) (if gA == 0 then 0 else 1) (min gB 2) (if gB == 0 then 0 else 1) f6 b6 c6 ie6 sv6
                (sx.hasH3 && (gA ≥ cert.hd.gmm || gB ≥ cert.hd.gmm))).trans hsy'
            exact ⟨by convert hL <;> exact decide_eq_decide.mpr Iff.rfl, hR⟩
        exact (hFoldTr (List.range (cert.hd.gmt + 1))
          (fun accA gA => (List.range (cert.hd.gmt + 1)).foldl
            (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepC6B_302 (trK302FullCert cert) (gamMeta.map trGamMeta302) bktGams
              (trD2Bucket bkt) eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur (trV302 tau)
              (trD2NdKey2 nd) (trSig302 sCur) (trSig302 sNxt) (trV302 prevOV) xyOn gLC glSo1 glSo2 radScur radBlk
              gAddV h3V gA) accA)
          stepC6ANK
          (fun accA gA hAH3 =>
            hFoldTr (List.range (cert.hd.gmt + 1))
              (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepC6B_302 (trK302FullCert cert) (gamMeta.map trGamMeta302) bktGams
                (trD2Bucket bkt) eTot sj aj Lj sjt sMaxEff t remVerts remEdges srcId lCur eCur (trV302 tau)
                (trD2NdKey2 nd) (trSig302 sCur) (trSig302 sNxt) (trV302 prevOV) xyOn gLC glSo1 glSo2 radScur radBlk
                gAddV h3V gA)
              (stepC6BNK gA) (hC6B gA) accA hAH3)
          accD hC4.2).1
    rw [hLHS, hC2.1, hC4.1]; exact hC6
  -- Layer-by-layer induction over `List.range' t0 k 1` maintaining `SectorSortInv t0 aj`
  have hListFold : ∀ {α : Type} (xs : List α)
      (f2 : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.SectorBuildAcc → α → DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.SectorBuildAcc)
      (f1 : NKSectorBuildAcc → α → NKSectorBuildAcc),
      (∀ a x, f2 (trSectorBuildAcc a) x = trSectorBuildAcc (f1 a x)) →
      ∀ a0, xs.foldl f2 (trSectorBuildAcc a0) = trSectorBuildAcc (xs.foldl f1 a0) := by
    intro α xs f2 f1 hS
    induction xs with
    | nil => intro a0; rfl
    | cons x rest ih =>
      intro a0
      simp only [List.foldl_cons]
      rw [hS a0 x]
      exact ih (f1 a0 x)
  have hRangeFold : ∀ (stepNK : NKSectorBuildAcc → Nat → NKSectorBuildAcc),
      (∀ t < aj, ∀ acc, SectorSortInv t aj (trSectorBuildAcc acc) →
        DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorLayer302 (trK302FullCert cert) (gamMeta.map trGamMeta302) bktGams
          (trD2Bucket bkt) eTot sj aj Lj sjt sMaxEff (trV302 tau) (trSig302 sStart) (trSig302 sEnd) xyOn
          gLC gx0Gl gy0Gl radX radY (trSectorBuildAcc acc) t =
        trSectorBuildAcc (stepNK acc t)) →
      ∀ (k t0 : Nat), t0 + k = aj → ∀ (acc : NKSectorBuildAcc),
        SectorSortInv t0 aj (trSectorBuildAcc acc) →
        (List.range' t0 k 1).foldl
          (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorLayer302 (trK302FullCert cert) (gamMeta.map trGamMeta302) bktGams
            (trD2Bucket bkt) eTot sj aj Lj sjt sMaxEff (trV302 tau) (trSig302 sStart) (trSig302 sEnd) xyOn
            gLC gx0Gl gy0Gl radX radY) (trSectorBuildAcc acc) =
        trSectorBuildAcc ((List.range' t0 k 1).foldl stepNK acc) := by
    intro stepNK hStep k
    induction k with
    | zero => intro t0 _ acc _; rfl
    | succ k' ih =>
      intro t0 hk acc hInv
      rw [List.range'_succ, List.foldl_cons, List.foldl_cons]
      have hL := hStep t0 (by omega) acc hInv
      rw [hL]
      have hInv' : SectorSortInv (t0 + 1) aj (trSectorBuildAcc (stepNK acc t0)) := by
        rw [← hL]
        exact sectorLayer302_inv hInv
      exact ih (t0 + 1) (by omega) (stepNK acc t0) hInv'
  have hMainPrune : ∀ (p2 : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.SectorBuildAcc) (p1 : NKSectorBuildAcc),
      p2 = trSectorBuildAcc p1 →
      (let (ndsRaw, trsRaw, _, _, _, endIdsRaw, stF) := p2
       let (keepNds, keepTrs, keepEnds) := DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.pruneSector302 ndsRaw trsRaw endIdsRaw
       (keepNds, keepTrs, keepEnds, stF)) =
      (let r1 :=
         let (ndsRaw, trsRaw, _, _, _, endIdsRaw, stF) := p1
         let (keepNds, keepTrs, keepEnds) := Id.run do
           let mut canEnd := Array.replicate ndsRaw.size false
           for eid in endIdsRaw do
             canEnd := canEnd.set! eid true
           for k in [0:trsRaw.size] do
             let tr := trsRaw.getD (trsRaw.size - 1 - k) default
             if canEnd.getD tr.dst false then
               canEnd := canEnd.set! tr.src true
           let mut oldToNew := Array.replicate ndsRaw.size 0
           let mut keepNds : Array NativeKernel.VoronoiK3B.D2NdKey2 := #[]
           for i in [0:ndsRaw.size] do
             if canEnd.getD i false then
               oldToNew := oldToNew.set! i keepNds.size
               keepNds := keepNds.push (ndsRaw.getD i default)
           let keepTrs := trsRaw.foldl (fun (acc : Array NativeKernel.VoronoiK3B.D2RawTrans)
               (tr : NativeKernel.VoronoiK3B.D2RawTrans) =>
             if canEnd.getD tr.src false && canEnd.getD tr.dst false then
               acc.push { tr with src := oldToNew.getD tr.src 0, dst := oldToNew.getD tr.dst 0 }
             else acc) #[]
           let keepEnds := endIdsRaw.foldl (fun (acc : Array Nat) (eid : Nat) =>
             if canEnd.getD eid false then acc.push (oldToNew.getD eid 0) else acc) #[]
           return (keepNds, keepTrs, keepEnds)
         (keepNds, keepTrs, keepEnds, stF)
       (r1.1.map trD2NdKey2, r1.2.1.map trD2RawTrans, r1.2.2.1, trD2BuilderState r1.2.2.2)) := by
    intro p2 p1 hp; subst hp
    rcases p1 with ⟨ndsRaw, trsRaw, mpRaw, vmpRaw, vlistRaw, endIdsRaw, stF⟩
    dsimp (config := { zeta := false, etaStruct := .none }) only [trSectorBuildAcc]
    rw [nk_pruneSector302_eq ndsRaw trsRaw endIdsRaw]
  let rootNK : NativeKernel.VoronoiK3B.D2NdKey2 := ⟨0, 0, 0, 0, ⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, false⟩
  let initNK : NKSectorBuildAcc :=
    (#[rootNK], #[], (NativeKernel.VoronoiK2.K2Map.empty 64).insert rootNK 0,
     NativeKernel.VoronoiK2.K2Map.empty 32, #[], #[0], st0)
  have hInitTr : trSectorBuildAcc initNK =
      (#[⟨0, 0, 0, 0, ⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, false⟩], #[],
       (K2Map.empty 64).insert ⟨0, 0, 0, 0, ⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, false⟩ 0,
       K2Map.empty 32, #[], #[0], trD2BuilderState st0) := by
    have hArr1 : (#[rootNK]).map trD2NdKey2 = #[trD2NdKey2 rootNK] := by apply Array.ext'; simp
    dsimp only [trSectorBuildAcc, initNK]
    rw [hArr1, Array.map_empty, Array.map_empty,
      ← mapK2Map_insert trD2NdKey2 id trD2NdKey2_hash trD2NdKey2_beq,
      ← mapK2Map_empty trD2NdKey2 id 64, ← mapK2Map_empty trV302 id 32]
    rfl
  have hInitInv : SectorSortInv 0 aj (trSectorBuildAcc initNK) := by
    rw [hInitTr]; exact sectorSortInv_init aj (trD2BuilderState st0)
  unfold NativeKernel.VoronoiK3B.buildOneSector302Exact DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.buildOneSector302Exact
  apply hMainPrune
  have hStSec : (trD2BuilderState st0).secTag = st0.secTag := rfl
  have hHdAc6 : (trK302FullCert cert).hd.ac6 = cert.hd.ac6 := rfl
  have hHdAc4 : (trK302FullCert cert).hd.ac4 = cert.hd.ac4 := rfl
  rw [hStSec, hHdAc6, hHdAc4, List.range_eq_range', ← hInitTr]
  refine hRangeFold _ ?_ aj 0 (Nat.zero_add aj) initNK hInitInv
  intro t _ acc _
  rcases acc with ⟨nds, trs, mp, vmp, vlist, curIds, s⟩
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorLayer302
  conv_lhs => dsimp (config := { zeta := false, etaStruct := .none }) only [trSectorBuildAcc]
  have hHdGmc : (trK302FullCert cert).hd.gmc = cert.hd.gmc := rfl
  rw [hHdGmc]
  have hSort :
      (if t == 0 || curIds.size ≤ 1 then curIds
       else curIds.mergeSort (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.cmpD2Nd2 (nds.map trD2NdKey2) (vlist.map trV302))) =
      (if t == 0 || curIds.size ≤ 1 then curIds
       else curIds.mergeSort (NativeKernel.VoronoiK3B.cmpD2Nd2 nds vlist)) := by
    by_cases hTriv : (t == 0 || @decide (curIds.size ≤ 1) (Nat.decLe curIds.size 1)) = true
    · simp (config := { zeta := false }) only [hTriv, ↓reduceIte]
    · simp (config := { zeta := false }) only [hTriv, Bool.false_eq_true, ↓reduceIte]
      have hCmpEq : NativeKernel.VoronoiK3B.cmpD2Nd2 nds vlist =
          DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.cmpD2Nd2 (nds.map trD2NdKey2) (vlist.map trV302) := by
        funext a b; exact nk_cmpD2Nd2_eq nds vlist a b
      rw [hCmpEq]
  have hNxt :
      (if t == aj - 1 then [trSig302 sEnd]
       else (List.range (cert.hd.gmc + 1)).map (fun g => (⟨0, g, 0, sjt, 0⟩ : Sig302))) =
      (if t == aj - 1 then [sEnd]
       else (List.range (cert.hd.gmc + 1)).map (fun g => (⟨0, g, 0, sjt, 0⟩ : NativeKernel.VoronoiK3B.Sig302))).map trSig302 := by
    by_cases he : (t == aj - 1) = true <;> simp [he, List.map_map, Function.comp_def, trSig302]
  rw [hSort, hNxt]
  conv_rhs => dsimp (config := { zeta := false, etaStruct := .none }) only
  have hEta7 : ∀ (p : NKSectorBuildAcc),
      (match p with | (a, b, c, d, e, f, g) => (a, b, c, d, e, f, g)) = p :=
    fun ⟨_, _, _, _, _, _, _⟩ => rfl
  set remVerts := if aj ≥ t + 2 then aj - 2 - t else 0
  set remEdges := aj - 1 - t
  set glSo1 := if sj == 0 && t == 0 then gx0Gl else []
  set glSo2 := if sj == 0 && t == aj - 1 then gy0Gl else []
  set sortedIds := if t == 0 || @decide (curIds.size ≤ 1) (Nat.decLe curIds.size 1) then curIds else curIds.mergeSort (NativeKernel.VoronoiK3B.cmpD2Nd2 nds vlist)
  set nxtNK : List NativeKernel.VoronoiK3B.Sig302 :=
    if t == aj - 1 then [sEnd] else (List.range (cert.hd.gmc + 1)).map (fun g => ⟨0, g, 0, sjt, 0⟩)
  have hListFoldEta7 : ∀ (xs : Array Nat)
      (f2 : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.SectorBuildAcc → Nat → DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.SectorBuildAcc)
      (f1 : NKSectorBuildAcc → Nat → NKSectorBuildAcc),
      (∀ a x, f2 (trSectorBuildAcc a) x = trSectorBuildAcc (f1 a x)) →
      ∀ a0, xs.foldl f2 (trSectorBuildAcc a0) =
        trSectorBuildAcc (match xs.foldl f1 a0 with | (a, b, c, d, e, f, g) => (a, b, c, d, e, f, g)) := by
    intro xs f2 f1 hS a0
    rw [← Array.foldl_toList, ← Array.foldl_toList, hEta7]
    exact hListFold xs.toList f2 f1 hS a0
  refine hListFoldEta7 sortedIds _ _ ?_ (nds, trs, mp, vmp, vlist, #[], s)
  intro a0 srcId
  rcases a0 with ⟨nA, tA, mA, vmA, vlA, nxA, sA⟩
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepSrc_302
  conv_lhs => dsimp (config := { zeta := false, etaStruct := .none }) only [trSectorBuildAcc]
  conv_rhs => dsimp (config := { zeta := false, etaStruct := .none }) only
  have hnd : (nA.map trD2NdKey2).getD srcId default = trD2NdKey2 (nA.getD srcId default) :=
    array_map_getD trD2NdKey2 nA srcId default
  have hsCur : (if t == 0 then trSig302 sStart else (trD2NdKey2 (nA.getD srcId default)).sig) =
      trSig302 (if t == 0 then sStart else (nA.getD srcId default).sig) := by
    by_cases h0 : (t == 0) = true <;> simp [h0, trD2NdKey2]
  have hprevO : (if t == 0 then (default : V302) else (vlA.map trV302).getD (trD2NdKey2 (nA.getD srcId default)).prevOId default) =
      trV302 (if t == 0 then default else vlA.getD (nA.getD srcId default).prevOId default) := by
    by_cases h0 : (t == 0) = true
    · simp [h0]; rfl
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      exact array_map_getD trV302 vlA (nA.getD srcId default).prevOId default
  have hSrcStep : ∀ (nd2 : D2NdKey2) (nd1 : NativeKernel.VoronoiK3B.D2NdKey2)
      (sC2 : Sig302) (sC1 : NativeKernel.VoronoiK3B.Sig302)
      (pO2 : V302) (pO1 : NativeKernel.VoronoiK3B.V302)
      (remV remE lC eC : Nat) (g1 g2 rS rB : List (Nat × Rat)),
      nd2 = trD2NdKey2 nd1 → sC2 = trSig302 sC1 → pO2 = trV302 pO1 →
      (nxtNK.map trSig302).foldl (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sectorStepSNxt_302 (trK302FullCert cert)
        (gamMeta.map trGamMeta302) bktGams (trD2Bucket bkt) eTot sj aj Lj sjt sMaxEff t remV remE
        srcId lC eC (trV302 tau) nd2 sC2 pO2 xyOn gLC g1 g2 rS rB)
        (trSectorBuildAcc (nA, tA, mA, vmA, vlA, nxA, sA)) =
      trSectorBuildAcc (nxtNK.foldl (fun aB sNxt =>
        let gAddV := if t < aj - 1 then sNxt.g else 0
        let h3V := aB.2.2.2.2.2.2.hasH3 && t < aj - 1 && sNxt.g ≥ cert.hd.gmm
        let emitNK (stX : NativeKernel.VoronoiK3B.D2BuilderState) (nX : Array NativeKernel.VoronoiK3B.D2NdKey2)
            (tX : Array NativeKernel.VoronoiK3B.D2RawTrans)
            (mX : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.D2NdKey2 Nat)
            (vmX : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Nat)
            (vlX : Array NativeKernel.VoronoiK3B.V302) (nxX : Array Nat)
            (bk : NativeKernel.VoronoiK3B.D2BlockKind) (de dl : Nat) (oBlkL oBlkR : NativeKernel.VoronoiK3B.V302)
            (oRG oRT oLG oLT : Nat) (fb bb : List Nat) (cb : List NativeKernel.VoronoiK3B.D2CutOption)
            (ieb : List Nat) (svb : List NativeKernel.VoronoiK3B.V302) (h3B : Bool) : NKSectorBuildAcc :=
          let lN := lC + gAddV + dl
          let eN := eC + de
          let h3N := nd1.h3 || h3V || h3B
          let (svsP, fsAll, bsAll, csAll, stY) :=
            if t > 0 then
              let (_, fsC, bsC, csC, stC) := NativeKernel.VoronoiK3B.buildSooCost302 stX gamMeta bktGams bkt
                sC1 pO1 oBlkL (max 1 nd1.prevG) (max 1 oRG) xyOn gLC none rS
              (svb ++ [NativeKernel.VoronoiK3B.svOf302 stX.secTag xyOn sC1], fb ++ fsC, bb ++ bsC, cb ++ csC, stC)
            else (svb, fb, bb, cb, stX)
          let foG := if t == 0 then oRG else nd1.foG
          let foT := if t == 0 then oRT else nd1.foT
          if t == aj - 1 then
            let endK : NativeKernel.VoronoiK3B.D2NdKey2 := ⟨aj, 2, 0, eN, ⟨0, 0, 0, 0, 0⟩, 0, 0, foG, foT, oLG, oLT, aB.2.2.2.2.2.2.hasH3 && h3N⟩
            let (dstId, isNew, mY, nY) :=
              match mX.find? endK with
              | some id => (id, false, mX, nX)
              | none => let id := nX.size; (id, true, mX.insert endK id, nX.push endK)
            let tr : NativeKernel.VoronoiK3B.D2RawTrans := ⟨srcId, dstId, bk, fsAll.toArray, bsAll.toArray, csAll.toArray, ieb.toArray, svsP.toArray, de⟩
            (nY, tX.push tr, mY, vmX, vlX, if isNew then nxX.push dstId else nxX, stY)
          else
            let (oid, vmY, vlY) :=
              match vmX.find? oBlkR with
              | some id => (id, vmX, vlX)
              | none => let id := vlX.size; (id, vmX.insert oBlkR id, vlX.push oBlkR)
            let midK : NativeKernel.VoronoiK3B.D2NdKey2 := ⟨t + 1, 1, lN, eN, sNxt, oid, oLG, foG, foT, 0, 0, h3N⟩
            let (dstId, isNew, mY, nY) :=
              match mX.find? midK with
              | some id => (id, false, mX, nX)
              | none => let id := nX.size; (id, true, mX.insert midK id, nX.push midK)
            let tr : NativeKernel.VoronoiK3B.D2RawTrans := ⟨srcId, dstId, bk, fsAll.toArray, bsAll.toArray, csAll.toArray, ieb.toArray, svsP.toArray, de⟩
            (nY, tX.push tr, mY, vmY, vlY, if isNew then nxX.push dstId else nxX, stY)
        let accC :=
          let (nB, tB, mB, vmB, vlB, nxB, sB) := aB
          if sB.forbidC200 && sC1.xb == 0 && sNxt.xb == 0 && sC1.g == 0 && sNxt.g == 0 then aB
          else
            let lN := lC + gAddV
            let maxERem := min (eTot - eC) (remE * sMaxEff)
            let okL := if t < aj - 1 then lN ≤ Lj && Lj - lN ≤ remV * cert.hd.gmc + maxERem * cert.hd.gmt else lN == Lj
            if !okL then aB
            else
              let oR := NativeKernel.VoronoiK3B.oBetween302 sB.secTag xyOn sC1 sNxt sj lC Lj bkt.gX bkt.gY
              let (f2, ie2, s2) := NativeKernel.VoronoiK3B.getC2_302 sB sC1 sNxt oR tau sj xyOn g1 g2
              emitNK s2 nB tB mB vmB vlB nxB .c2 0 0 oR oR (min sNxt.g 2) sNxt.tp (min sC1.g 2) sC1.tp f2 [] [] ie2 [] false
        let accD :=
          if !cert.hd.ac4 || eC + 1 > eTot then accC
          else
            let maxERem := min (eTot - (eC + 1)) (remE * sMaxEff)
            (List.range cert.hd.gmt).foldl (fun (nx, tx, mx, vmx, vlx, nxx, sx) gT0 =>
              let gT := gT0 + 1
              let lN := lC + gAddV + gT
              let okL := if t < aj - 1 then lN ≤ Lj && Lj - lN ≤ remV * cert.hd.gmc + maxERem * cert.hd.gmt else lN == Lj
              if !okL then (nx, tx, mx, vmx, vlx, nxx, sx)
              else
                let sT : NativeKernel.VoronoiK3B.Sig302 := ⟨0, gT, 1, sjt, 0⟩
                let oL := NativeKernel.VoronoiK3B.oBetween302 sx.secTag xyOn sC1 sT sj lC Lj bkt.gX bkt.gY
                let oR := NativeKernel.VoronoiK3B.oBetween302 sx.secTag xyOn sT sNxt sj (lC + gT) Lj bkt.gX bkt.gY
                let (f4, b4, c4, ie4, sv4, sx') := NativeKernel.VoronoiK3B.getC4_302 sx gamMeta bktGams bkt sC1 sNxt gT oL oR tau sj xyOn gLC g1 g2 rB
                emitNK sx' nx tx mx vmx vlx nxx .c4 1 gT oL oR (min gT 2) 1 (min gT 2) 1 f4 b4 c4 ie4 sv4 (sx'.hasH3 && gT ≥ cert.hd.gmm)) accC
        if !cert.hd.ac6 || eC + 2 > eTot then accD
        else
          let maxERem := min (eTot - (eC + 2)) (remE * sMaxEff)
          (List.range (cert.hd.gmt + 1)).foldl (fun accA gA =>
            (List.range (cert.hd.gmt + 1)).foldl (fun (nx, tx, mx, vmx, vlx, nxx, sx) gB =>
              let lN := lC + gAddV + gA + gB
              let okL := if t < aj - 1 then lN ≤ Lj && Lj - lN ≤ remV * cert.hd.gmc + maxERem * cert.hd.gmt else lN == Lj
              if !okL then (nx, tx, mx, vmx, vlx, nxx, sx)
              else
                let sA : NativeKernel.VoronoiK3B.Sig302 := ⟨0, gA, 1, sjt, if sx.secTag then 1 else 0⟩
                let sB : NativeKernel.VoronoiK3B.Sig302 := ⟨0, gB, 1, sjt, if sx.secTag then 2 else 0⟩
                let oL := NativeKernel.VoronoiK3B.oBetween302 sx.secTag xyOn sC1 sA sj lC Lj bkt.gX bkt.gY
                let oM := NativeKernel.VoronoiK3B.oBetween302 sx.secTag xyOn sA sB sj (lC + gA) Lj bkt.gX bkt.gY
                let oR := NativeKernel.VoronoiK3B.oBetween302 sx.secTag xyOn sB sNxt sj (lC + gA + gB) Lj bkt.gX bkt.gY
                let h3C6 := sx.hasH3 && (gA ≥ cert.hd.gmm || gB ≥ cert.hd.gmm)
                [0, 1].foldl (fun (ny, ty, my, vmy, vly, nxy, sy) dg =>
                  let (f6, b6, c6, ie6, sv6, sy') := NativeKernel.VoronoiK3B.getC6_302 sy gamMeta bktGams bkt sC1 sNxt gA gB dg oL oM oR tau sj xyOn gLC g1 g2 rB
                  emitNK sy' ny ty my vmy vly nxy (.c6 (dg != 0)) 2 (gA + gB) oL oR
                    (min gA 2) (if gA == 0 then 0 else 1) (min gB 2) (if gB == 0 then 0 else 1) f6 b6 c6 ie6 sv6 h3C6)
                  (nx, tx, mx, vmx, vlx, nxx, sx)) accA) accD) (nA, tA, mA, vmA, vlA, nxA, sA)) := by
    intro nd2 nd1 sC2 sC1 pO2 pO1 remV remE lC eC g1 g2 rS rB h1 h2 h3
    subst h1 h2 h3
    rw [List.foldl_map]
    exact hListFold nxtNK _ _ (fun aB sNxt =>
      hEmitInv t remV remE srcId lC eC nd1 sC1 sNxt pO1 g1 g2 rS rB aB) (nA, tA, mA, vmA, vlA, nxA, sA)
  have hSrcEq := hSrcStep _ (nA.getD srcId default) _ (if t == 0 then sStart else (nA.getD srcId default).sig)
    _ (if t == 0 then default else vlA.getD (nA.getD srcId default).prevOId default)
    (if aj ≥ t + 2 then aj - 2 - t else 0) (aj - 1 - t)
    (if t == 0 then 0 else (nA.getD srcId default).lCur)
    (if t == 0 then 0 else (nA.getD srcId default).eCur)
    (if sj == 0 && t == 0 then gx0Gl else []) (if sj == 0 && t == aj - 1 then gy0Gl else [])
    (let sCur := if t == 0 then sStart else (nA.getD srcId default).sig
     let lCur := if t == 0 then 0 else (nA.getD srcId default).lCur
     let lBefore := if t > 0 then lCur - sCur.g else 0
     let needRad := if sj == 0 && lBefore == 0 then radX else if sj == 1 && lBefore == 0 then radY else []
     if t > 0 && sCur.g > 0 then needRad else [])
    (let sCur := if t == 0 then sStart else (nA.getD srcId default).sig
     let lCur := if t == 0 then 0 else (nA.getD srcId default).lCur
     let lBefore := if t > 0 then lCur - sCur.g else 0
     let needRad := if sj == 0 && lBefore == 0 then radX else if sj == 1 && lBefore == 0 then radY else []
     if t > 0 && sCur.g > 0 then [] else needRad)
    hnd hsCur hprevO
  have hEta7P : ∀ (p : NKSectorBuildAcc),
      (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2) = p :=
    fun ⟨_, _, _, _, _, _, _⟩ => rfl
  rw [hnd] at hSrcEq ⊢
  refine Eq.trans ?_ (hSrcEq.trans (congrArg trSectorBuildAcc ?_))
  · dsimp +zetaHave only [trD2NdKey2, remVerts, remEdges, glSo1, glSo2, sMaxEff]
    cases h0 : (t == 0) <;> simp only [Bool.false_eq_true, ↓reduceIte, trSig302] <;> rfl
  · dsimp +zetaHave only [remVerts, remEdges, glSo1, glSo2, sMaxEff]
    apply congrArg (fun f => List.foldl f (nA, tA, mA, vmA, vlA, nxA, sA) nxtNK)
    funext aB sNxt
    rcases aB with ⟨nB, tB, mB, vmB, vlB, nxB, sB⟩
    dsimp only
    simp only [hEta7P]
    have hEqC : ∀ (c : Bool) (a b a' b' : NKSectorBuildAcc),
        a = a' → b = b' → (if c then a else b) = (if c then a' else b') := by
      intro c _ _ _ _ ha hb; subst ha hb; rfl
    have hAc4Pass : ∀ (c4 : Bool) (a0 b0 : NKSectorBuildAcc)
        (f4 g4 : NKSectorBuildAcc → Nat → NKSectorBuildAcc),
        a0 = b0 → (∀ x y, f4 x y = g4 x y) →
        (if c4 then a0 else List.foldl f4 a0 (List.range cert.hd.gmt)) =
        (if c4 then b0 else List.foldl g4 b0 (List.range cert.hd.gmt)) := by
      intro c4 _ _ f4 g4 hab hfg; subst hab
      have hfe : f4 = g4 := funext fun x => funext fun y => hfg x y
      subst hfe; rfl
    have hAc6Pass : ∀ (c6 : Bool) (a0 b0 : NKSectorBuildAcc)
        (f6 g6 : NKSectorBuildAcc → Nat → NKSectorBuildAcc),
        a0 = b0 → (∀ x y, f6 x y = g6 x y) →
        (if c6 then a0 else List.foldl f6 a0 (List.range (cert.hd.gmt + 1))) =
        (if c6 then b0 else List.foldl g6 b0 (List.range (cert.hd.gmt + 1))) := by
      intro c6 _ _ f6 g6 hab hfg; subst hab
      have hfe : f6 = g6 := funext fun x => funext fun y => hfg x y
      subst hfe; rfl
    refine hAc6Pass _ _ _ _ _ (hAc4Pass _ _ _ _ _ ?_ ?_) ?_
    · refine hEqC _ _ _ _ _ rfl (hEqC _ _ _ _ _ rfl ?_)
      generalize NativeKernel.VoronoiK3B.getC2_302 sB _ sNxt _ tau sj xyOn _ _ = r2
      rcases r2 with ⟨f2, ie2, s2⟩; dsimp only
      by_cases ht : t > 0 <;> simp only [ht, ↓reduceIte]
      · generalize NativeKernel.VoronoiK3B.buildSooCost302 s2 gamMeta bktGams bkt _ _ _ _ _ xyOn gLC none _ = rS
        rcases rS with ⟨_, fsC, bsC, csC, stC⟩; dsimp only
        by_cases hEnd : (t == aj - 1) = true <;> simp only [hEnd, ↓reduceIte, Bool.false_eq_true]
        · cases mB.find? _ <;> rfl
        · cases vmB.find? _ <;> (dsimp only; cases mB.find? _ <;> rfl)
      · by_cases hEnd : (t == aj - 1) = true <;> simp only [hEnd, ↓reduceIte, Bool.false_eq_true]
        · cases mB.find? _ <;> rfl
        · cases vmB.find? _ <;> (dsimp only; cases mB.find? _ <;> rfl)
    · intro aX gT0; rcases aX with ⟨nx, tx, mx, vmx, vlx, nxx, sx⟩; dsimp only
      refine hEqC _ _ _ _ _ rfl ?_
      generalize NativeKernel.VoronoiK3B.getC4_302 sx gamMeta bktGams bkt _ sNxt (gT0 + 1) _ _ tau sj xyOn gLC _ _ _ = r4
      rcases r4 with ⟨f4, b4, c4, ie4, sv4, sx'⟩; dsimp only
      by_cases ht : t > 0 <;> simp only [ht, ↓reduceIte]
      · generalize NativeKernel.VoronoiK3B.buildSooCost302 sx' gamMeta bktGams bkt _ _ _ _ _ xyOn gLC none _ = rS
        rcases rS with ⟨_, fsC, bsC, csC, stC⟩; dsimp only
        by_cases hEnd : (t == aj - 1) = true <;> simp only [hEnd, ↓reduceIte, Bool.false_eq_true]
        · cases mx.find? _ <;> rfl
        · cases vmx.find? _ <;> (dsimp only; cases mx.find? _ <;> rfl)
      · by_cases hEnd : (t == aj - 1) = true <;> simp only [hEnd, ↓reduceIte, Bool.false_eq_true]
        · cases mx.find? _ <;> rfl
        · cases vmx.find? _ <;> (dsimp only; cases mx.find? _ <;> rfl)
    · intro accA gA
      apply congrArg (fun f => List.foldl f accA (List.range (cert.hd.gmt + 1)))
      funext aX gB; rcases aX with ⟨nx, tx, mx, vmx, vlx, nxx, sx⟩; dsimp only
      refine hEqC _ _ _ _ _ rfl ?_
      apply congrArg (fun f => List.foldl f (nx, tx, mx, vmx, vlx, nxx, sx) [0, 1])
      funext aY dg; rcases aY with ⟨ny, ty, my, vmy, vly, nxy, sy⟩; dsimp only
      generalize NativeKernel.VoronoiK3B.getC6_302 sy gamMeta bktGams bkt _ sNxt gA gB dg _ _ _ tau sj xyOn gLC _ _ _ = r6
      rcases r6 with ⟨f6, b6, c6, ie6, sv6, sy'⟩; dsimp only
      by_cases ht : t > 0 <;> simp only [ht, ↓reduceIte]
      · generalize NativeKernel.VoronoiK3B.buildSooCost302 sy' gamMeta bktGams bkt _ _ _ _ _ xyOn gLC none _ = rS
        rcases rS with ⟨_, fsC, bsC, csC, stC⟩; dsimp only
        by_cases hEnd : (t == aj - 1) = true <;> simp only [hEnd, ↓reduceIte, Bool.false_eq_true]
        · cases my.find? _ <;> rfl
        · cases vmy.find? _ <;> (dsimp only; cases my.find? _ <;> rfl)
      · by_cases hEnd : (t == aj - 1) = true <;> simp only [hEnd, ↓reduceIte, Bool.false_eq_true]
        · cases my.find? _ <;> rfl
        · cases vmy.find? _ <;> (dsimp only; cases my.find? _ <;> rfl)

private abbrev NKJoinAcc302 :=
  NativeKernel.VoronoiK2.K2Map (Array Int) Nat × NativeKernel.VoronoiK2.K2Map (Array Int) Nat ×
    Array NativeKernel.VoronoiK3B.D2RawFan × Array NativeKernel.VoronoiK3B.D2RawFan ×
    Array NativeKernel.VoronoiK3B.D2JoinSpec × NativeKernel.VoronoiK3B.D2BuilderState

private def trJoinAcc302 (a : NKJoinAcc302) : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.JoinAcc302 :=
  (mapK2Map id id a.1, mapK2Map id id a.2.1, a.2.2.1.map trD2RawFan,
   a.2.2.2.1.map trD2RawFan, a.2.2.2.2.1.map trD2JoinSpec, trD2BuilderState a.2.2.2.2.2)

private def nkJoinInnerStep302
    (gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302) (bktGams : List Nat)
    (bkt : NativeKernel.VoronoiK3B.D2Bucket) (eTot : Nat) (portGe3 xyOn : Bool)
    (sX sY : NativeKernel.VoronoiK3B.Sig302)
    (s0N s1N : Array NativeKernel.VoronoiK3B.D2NdKey2) (e0Id : Nat)
    (acc : NKJoinAcc302) (e1Id : Nat) : NKJoinAcc302 :=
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
        let oXL : NativeKernel.VoronoiK3B.V302 :=
          if xyOn && bkt.gX ≥ 1 then ⟨5, []⟩
          else if e1.oLeftG == 0 || bkt.gX == 0 then ⟨3, [0]⟩
          else ⟨2, [Int.ofNat e1.oLeftG, Int.ofNat (min bkt.gX 2), Int.ofNat e1.oLeftT, 0]⟩
        let oXR : NativeKernel.VoronoiK3B.V302 :=
          if xyOn && bkt.gX ≥ 1 then ⟨6, []⟩
          else if e0.foG == 0 || bkt.gX == 0 then ⟨3, [0]⟩
          else ⟨2, [Int.ofNat (min bkt.gX 2), Int.ofNat e0.foG, 0, Int.ofNat e0.foT]⟩
        let (_, fs, bs, cs, st') := NativeKernel.VoronoiK3B.buildSooCost302 sC gamMeta bktGams bkt sX oXL oXR (max 1 e1.oLeftG) (max 1 e0.foG) xyOn [] (some 0) []
        let id := fXs.size
        (id, fxM.insert kx id, fXs.push ⟨fs.toArray, bs.toArray, cs.toArray⟩, st')
    let (fyId, fyM', fYs', sC2) :=
      match fyM.find? ky with
      | some id => (id, fyM, fYs, sC1)
      | none =>
        let oYL : NativeKernel.VoronoiK3B.V302 :=
          if xyOn && bkt.gY ≥ 1 then ⟨8, []⟩
          else if e0.oLeftG == 0 || bkt.gY == 0 then ⟨3, [0]⟩
          else ⟨2, [Int.ofNat e0.oLeftG, Int.ofNat (min bkt.gY 2), Int.ofNat e0.oLeftT, 0]⟩
        let oYR : NativeKernel.VoronoiK3B.V302 :=
          if xyOn && bkt.gY ≥ 1 then ⟨9, []⟩
          else if e1.foG == 0 || bkt.gY == 0 then ⟨3, [0]⟩
          else ⟨2, [Int.ofNat (min bkt.gY 2), Int.ofNat e1.foG, 0, Int.ofNat e1.foT]⟩
        let (_, fs, bs, cs, st') := NativeKernel.VoronoiK3B.buildSooCost302 sC1 gamMeta bktGams bkt sY oYL oYR (max 1 e0.oLeftG) (max 1 e1.foG) xyOn [] (some 1) []
        let id := fYs.size
        (id, fyM.insert ky id, fYs.push ⟨fs.toArray, bs.toArray, cs.toArray⟩, st')
    (fxM', fyM', fXs', fYs', jns.push ⟨e0Id, e1Id, fxId, fyId⟩, sC2)

private theorem nk_joinInnerStep302_eq
    (gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302) (bktGams : List Nat)
    (bkt : NativeKernel.VoronoiK3B.D2Bucket) (eTot : Nat) (portGe3 xyOn : Bool)
    (sX sY : NativeKernel.VoronoiK3B.Sig302)
    (s0N s1N : Array NativeKernel.VoronoiK3B.D2NdKey2) (e0Id : Nat)
    (acc : NKJoinAcc302) (e1Id : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.joinInnerStep302 (gamMeta.map trGamMeta302) bktGams (trD2Bucket bkt)
      eTot portGe3 xyOn (trSig302 sX) (trSig302 sY) (s0N.map trD2NdKey2) (s1N.map trD2NdKey2)
      e0Id (trJoinAcc302 acc) e1Id =
    trJoinAcc302 (nkJoinInnerStep302 gamMeta bktGams bkt eTot portGe3 xyOn sX sY s0N s1N e0Id acc e1Id) := by
  unfold nkJoinInnerStep302
  rcases bkt with ⟨a0, a1, L0, L1, gX, gY⟩
  have htrBkt : trD2Bucket ⟨a0, a1, L0, L1, gX, gY⟩ = ⟨a0, a1, L0, L1, gX, gY⟩ := rfl
  rw [htrBkt]
  rcases acc with ⟨fxM, fyM, fXs, fYs, jns, sC⟩
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.joinInnerStep302
  have he0 : (s0N.map trD2NdKey2).getD e0Id default = trD2NdKey2 (s0N.getD e0Id default) :=
    array_map_getD trD2NdKey2 s0N e0Id default
  have he1 : (s1N.map trD2NdKey2).getD e1Id default = trD2NdKey2 (s1N.getD e1Id default) :=
    array_map_getD trD2NdKey2 s1N e1Id default
  dsimp (config := { etaStruct := .none }) +zetaHave only [trJoinAcc302]
  rw [he0, he1, trD2BuilderState_hasH3]
  set e0 := s0N.getD e0Id default
  set e1 := s1N.getD e1Id default
  dsimp only [trD2NdKey2]
  by_cases hOk : (!(e0.eCur + e1.eCur == eTot && (!sC.hasH3 || portGe3 || e0.h3 || e1.h3))) = true
  · simp only [hOk, ↓reduceIte]
  · simp (config := { etaStruct := .none }) only [hOk, Bool.false_eq_true, ↓reduceIte]
    set kx : Array Int := #[Int.ofNat e1.oLeftG, Int.ofNat e1.oLeftT, Int.ofNat e0.foG, Int.ofNat e0.foT]
    set ky : Array Int := #[Int.ofNat e0.oLeftG, Int.ofNat e0.oLeftT, Int.ofNat e1.foG, Int.ofNat e1.foT]
    have hfxFind : (mapK2Map id id fxM).find? kx = fxM.find? kx := by
      have hf := mapK2Map_find? id id nk_arrayInt_hash nk_arrayInt_beq fxM kx
      simpa using hf
    have hfyFind : (mapK2Map id id fyM).find? ky = fyM.find? ky := by
      have hf := mapK2Map_find? id id nk_arrayInt_hash nk_arrayInt_beq fyM ky
      simpa using hf
    have hToArrMap : ∀ {α β : Type} (f : α → β) (l : List α), (l.map f).toArray = l.toArray.map f := by
      intro α β f l; apply Array.ext'; simp
    let bkt : NativeKernel.VoronoiK3B.D2Bucket := ⟨a0, a1, L0, L1, gX, gY⟩
    have hV302Mk : ∀ (tag : Nat) (a : List Int), (⟨tag, a⟩ : V302) = trV302 ⟨tag, a⟩ := fun _ _ => rfl
    have hTrIteV : ∀ (p : Prop) (d : Decidable p) (a b : NativeKernel.VoronoiK3B.V302),
        (@ite V302 p d (trV302 a) (trV302 b)) = trV302 (@ite NativeKernel.VoronoiK3B.V302 p d a b) := by
      intro p d a b; cases d <;> rfl
    rw [hfxFind, hfyFind]
    let oXL : NativeKernel.VoronoiK3B.V302 :=
      if xyOn && bkt.gX ≥ 1 then ⟨5, []⟩
      else if e1.oLeftG == 0 || bkt.gX == 0 then ⟨3, [0]⟩
      else ⟨2, [Int.ofNat e1.oLeftG, Int.ofNat (min bkt.gX 2), Int.ofNat e1.oLeftT, 0]⟩
    let oXR : NativeKernel.VoronoiK3B.V302 :=
      if xyOn && bkt.gX ≥ 1 then ⟨6, []⟩
      else if e0.foG == 0 || bkt.gX == 0 then ⟨3, [0]⟩
      else ⟨2, [Int.ofNat (min bkt.gX 2), Int.ofNat e0.foG, 0, Int.ofNat e0.foT]⟩
    let oYL : NativeKernel.VoronoiK3B.V302 :=
      if xyOn && bkt.gY ≥ 1 then ⟨8, []⟩
      else if e0.oLeftG == 0 || bkt.gY == 0 then ⟨3, [0]⟩
      else ⟨2, [Int.ofNat e0.oLeftG, Int.ofNat (min bkt.gY 2), Int.ofNat e0.oLeftT, 0]⟩
    let oYR : NativeKernel.VoronoiK3B.V302 :=
      if xyOn && bkt.gY ≥ 1 then ⟨9, []⟩
      else if e1.foG == 0 || bkt.gY == 0 then ⟨3, [0]⟩
      else ⟨2, [Int.ofNat (min bkt.gY 2), Int.ofNat e1.foG, 0, Int.ofNat e1.foT]⟩
    cases fxM.find? kx with
    | some fidX =>
      dsimp (config := { etaStruct := .none }) only
      cases fyM.find? ky with
      | some fidY => simp only [trD2JoinSpec, Array.map_push]
      | none =>
        dsimp (config := { etaStruct := .none }) only
        conv_lhs => simp (config := { zeta := false }) only [hV302Mk, hTrIteV]
        have hSY := nk_buildSooCost302_eq sC gamMeta bktGams bkt sY oYL oYR (max 1 e0.oLeftG) (max 1 e1.foG) xyOn [] (some 1) []
        rw [htrBkt] at hSY
        rcases hS2 : NativeKernel.VoronoiK3B.buildSooCost302 sC gamMeta bktGams bkt sY oYL oYR (max 1 e0.oLeftG) (max 1 e1.foG) xyOn [] (some 1) [] with ⟨_, fs2, bs2, cs2, st2⟩
        rw [hSY, hS2]
        have hInsY := mapK2Map_insert id id nk_arrayInt_hash nk_arrayInt_beq fyM ky fYs.size
        dsimp only [id] at hInsY
        simp only [trSooRes, trD2JoinSpec, trD2RawFan, Array.size_map, Array.map_push, hToArrMap, ← hInsY]
    | none =>
      dsimp (config := { etaStruct := .none }) only
      conv_lhs => simp (config := { zeta := false }) only [hV302Mk, hTrIteV]
      have hSX := nk_buildSooCost302_eq sC gamMeta bktGams bkt sX oXL oXR (max 1 e1.oLeftG) (max 1 e0.foG) xyOn [] (some 0) []
      rw [htrBkt] at hSX
      rcases hS1 : NativeKernel.VoronoiK3B.buildSooCost302 sC gamMeta bktGams bkt sX oXL oXR (max 1 e1.oLeftG) (max 1 e0.foG) xyOn [] (some 0) [] with ⟨_, fs1, bs1, cs1, st1⟩
      rw [hSX, hS1]
      dsimp (config := { etaStruct := .none }) only [trSooRes]
      have hInsX := mapK2Map_insert id id nk_arrayInt_hash nk_arrayInt_beq fxM kx fXs.size
      dsimp only [id] at hInsX
      cases fyM.find? ky with
      | some fidY =>
        simp only [trD2JoinSpec, trD2RawFan, Array.size_map, Array.map_push, hToArrMap, ← hInsX]
      | none =>
        dsimp (config := { etaStruct := .none }) only
        have hSY := nk_buildSooCost302_eq st1 gamMeta bktGams bkt sY oYL oYR (max 1 e0.oLeftG) (max 1 e1.foG) xyOn [] (some 1) []
        rw [htrBkt] at hSY
        rcases hS2 : NativeKernel.VoronoiK3B.buildSooCost302 st1 gamMeta bktGams bkt sY oYL oYR (max 1 e0.oLeftG) (max 1 e1.foG) xyOn [] (some 1) [] with ⟨_, fs2, bs2, cs2, st2⟩
        rw [hSY, hS2]
        have hInsY := mapK2Map_insert id id nk_arrayInt_hash nk_arrayInt_beq fyM ky fYs.size
        dsimp only [id] at hInsY
        simp only [trSooRes, trD2JoinSpec, trD2RawFan, Array.size_map, Array.map_push, hToArrMap, ← hInsX, ← hInsY]

private theorem nk_joinLoop_eq
    (gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302) (bktGams : List Nat)
    (bkt : NativeKernel.VoronoiK3B.D2Bucket) (eTot : Nat) (portGe3 xyOn : Bool)
    (sX sY : NativeKernel.VoronoiK3B.Sig302)
    (s0N s1N : Array NativeKernel.VoronoiK3B.D2NdKey2)
    (s0E s1E : Array Nat) (initJ : NKJoinAcc302) :
    s0E.foldl (fun acc0 e0Id =>
      s1E.foldl (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.joinInnerStep302 (gamMeta.map trGamMeta302) bktGams (trD2Bucket bkt)
        eTot portGe3 xyOn (trSig302 sX) (trSig302 sY) (s0N.map trD2NdKey2) (s1N.map trD2NdKey2) e0Id) acc0)
      (trJoinAcc302 initJ) =
    trJoinAcc302 (s0E.foldl (fun acc0 e0Id =>
      s1E.foldl (nkJoinInnerStep302 gamMeta bktGams bkt eTot portGe3 xyOn sX sY s0N s1N e0Id) acc0) initJ) := by
  have hInner : ∀ (e0Id : Nat) (ys : List Nat) (a1 : NKJoinAcc302),
      ys.foldl (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.joinInnerStep302 (gamMeta.map trGamMeta302) bktGams (trD2Bucket bkt)
        eTot portGe3 xyOn (trSig302 sX) (trSig302 sY) (s0N.map trD2NdKey2) (s1N.map trD2NdKey2) e0Id)
        (trJoinAcc302 a1) =
      trJoinAcc302 (ys.foldl (nkJoinInnerStep302 gamMeta bktGams bkt eTot portGe3 xyOn sX sY s0N s1N e0Id) a1) := by
    intro e0Id ys
    induction ys with
    | nil => intro a1; rfl
    | cons e1Id restY ihY =>
      intro a1
      simp only [List.foldl_cons]
      rw [nk_joinInnerStep302_eq gamMeta bktGams bkt eTot portGe3 xyOn sX sY s0N s1N e0Id a1 e1Id]
      exact ihY (nkJoinInnerStep302 gamMeta bktGams bkt eTot portGe3 xyOn sX sY s0N s1N e0Id a1 e1Id)
  have hOuter : ∀ (xs : List Nat) (a0 : NKJoinAcc302),
      xs.foldl (fun acc0 e0Id =>
        s1E.foldl (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.joinInnerStep302 (gamMeta.map trGamMeta302) bktGams (trD2Bucket bkt)
          eTot portGe3 xyOn (trSig302 sX) (trSig302 sY) (s0N.map trD2NdKey2) (s1N.map trD2NdKey2) e0Id) acc0)
        (trJoinAcc302 a0) =
      trJoinAcc302 (xs.foldl (fun acc0 e0Id =>
        s1E.foldl (nkJoinInnerStep302 gamMeta bktGams bkt eTot portGe3 xyOn sX sY s0N s1N e0Id) acc0) a0) := by
    intro xs
    induction xs with
    | nil => intro a0; rfl
    | cons e0Id rest ih =>
      intro a0
      simp only [List.foldl_cons]
      have h1 := hInner e0Id s1E.toList a0
      rw [Array.foldl_toList, Array.foldl_toList] at h1
      rw [h1]
      exact ih (s1E.foldl (nkJoinInnerStep302 gamMeta bktGams bkt eTot portGe3 xyOn sX sY s0N s1N e0Id) a0)
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact hOuter s0E.toList initJ

private theorem nk_buildOneBucket302_eq
    (st0 : NativeKernel.VoronoiK3B.D2BuilderState) (cert : NativeKernel.VoronoiK3B.K302FullCert)
    (gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302) (bktGams : List Nat)
    (bi : Nat) (bkt : NativeKernel.VoronoiK3B.D2Bucket) :
    let r1 := NativeKernel.VoronoiK3B.buildOneBucket302 st0 cert gamMeta bktGams bi bkt
    let r2 := DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.buildOneBucket302 (trD2BuilderState st0) (trK302FullCert cert)
      (gamMeta.map trGamMeta302) bktGams bi (trD2Bucket bkt)
    r2 = (trD2BuiltBkt r1.1, trD2BuilderState r1.2) := by
  rcases bkt with ⟨a0, a1, L0, L1, gX, gY⟩
  have htrBkt : trD2Bucket ⟨a0, a1, L0, L1, gX, gY⟩ = ⟨a0, a1, L0, L1, gX, gY⟩ := rfl
  rw [htrBkt]
  unfold NativeKernel.VoronoiK3B.buildOneBucket302 DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.buildOneBucket302
  have hHdN : (trK302FullCert cert).hd.nTarget = cert.hd.nTarget := rfl
  have hHdB : (trK302FullCert cert).hd.B = cert.hd.B := rfl
  have hHdGmm : (trK302FullCert cert).hd.gmm = cert.hd.gmm := rfl
  rw [trD2BuilderState_xySplitReq, trD2BuilderState_secTag, hHdN, hHdB, hHdGmm]
  dsimp (config := { etaStruct := .none }) +zetaHave only
  set xyOn := st0.xySplitReq && @decide (L0 ≥ 1) (Nat.decLe 1 L0) && @decide (L1 ≥ 1) (Nat.decLe 1 L1)
  set d0 : NativeKernel.VoronoiK3B.V302 := ⟨0, [Int.ofNat (a0 + 2)]⟩
  set d1 : NativeKernel.VoronoiK3B.V302 := ⟨0, [Int.ofNat (a1 + 2)]⟩
  set sX : NativeKernel.VoronoiK3B.Sig302 := ⟨if xyOn then 11 else 1, gX, 0, 0, 0⟩
  set sY : NativeKernel.VoronoiK3B.Sig302 := ⟨if xyOn then 12 else 1, gY, 0, 0, 0⟩
  have hgm : ∀ gi, (gamMeta.map trGamMeta302).getD gi default = trGamMeta302 (gamMeta.getD gi default) :=
    fun gi => array_map_getD trGamMeta302 gamMeta gi default
  have hsvX := nk_svOf302_eq st0.secTag xyOn sX
  have hsvY := nk_svOf302_eq st0.secTag xyOn sY
  dsimp only [xyOn, sX, sY, trSig302] at hsvX hsvY
  have hglXY :
      bktGams.foldl (fun (gx, gy) gi =>
        let gm := (gamMeta.map trGamMeta302).getD gi default
        let m1wb := DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.ratDiv (mkRat (-1) 1) gm.wb
        let p2wb := DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.ratDiv (mkRat 2 1) gm.wb
        let m1wc := DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.ratDiv (mkRat (-1) 1) gm.wc
        let p2wc := DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.ratDiv (mkRat 2 1) gm.wc
        ((0, gi, m1wb) :: (1, gi, p2wb) :: (2, gi, p2wb) :: gx,
         (0, gi, m1wc) :: (1, gi, p2wc) :: (2, gi, p2wc) :: gy)) ([], []) =
      bktGams.foldl (fun (gx, gy) gi =>
        let gm := gamMeta.getD gi default
        let m1wb := NativeKernel.VoronoiK2.ratDiv (mkRat (-1) 1) gm.wb
        let p2wb := NativeKernel.VoronoiK2.ratDiv (mkRat 2 1) gm.wb
        let m1wc := NativeKernel.VoronoiK2.ratDiv (mkRat (-1) 1) gm.wc
        let p2wc := NativeKernel.VoronoiK2.ratDiv (mkRat 2 1) gm.wc
        ((0, gi, m1wb) :: (1, gi, p2wb) :: (2, gi, p2wb) :: gx,
         (0, gi, m1wc) :: (1, gi, p2wc) :: (2, gi, p2wc) :: gy)) ([], []) := by
    refine congrFun (congrFun (congrArg List.foldl ?_) ([], [])) bktGams
    funext acc gi; rcases acc with ⟨gx, gy⟩; dsimp +zetaHave only; rw [hgm gi]; rfl
  dsimp +zetaHave -iota -proj only at hglXY
  rw [hsvX, hsvY, hglXY]
  generalize (bktGams.foldl _ ([], [])) = glXY
  rcases glXY with ⟨glX, glY⟩
  dsimp (config := { etaStruct := .none }) only
  have hRF1 := tr_regFace st0 1
    ⟨NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn sX, none, 0, none, 0⟩
    ⟨d0, some (NativeKernel.VoronoiK3B.sdKey302 1 d1), -1, none, 0⟩
    ⟨d1, some (NativeKernel.VoronoiK3B.sdKey302 2 d0), 1, none, 0⟩ glX
  change (trD2BuilderState st0).regFace 1
      ⟨trV302 (NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn sX), none, 0, none, 0⟩
      ⟨⟨0, [Int.ofNat (a0 + 2)]⟩, some (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sdKey302 1 ⟨0, [Int.ofNat (a1 + 2)]⟩), -1, none, 0⟩
      ⟨⟨0, [Int.ofNat (a1 + 2)]⟩, some (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sdKey302 2 ⟨0, [Int.ofNat (a0 + 2)]⟩), 1, none, 0⟩ glX = _ at hRF1
  rcases hf1 : st0.regFace 1 ⟨NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn sX, none, 0, none, 0⟩
      ⟨d0, some (NativeKernel.VoronoiK3B.sdKey302 1 d1), -1, none, 0⟩
      ⟨d1, some (NativeKernel.VoronoiK3B.sdKey302 2 d0), 1, none, 0⟩ glX with ⟨fSddX, st1⟩
  rw [hRF1, hf1]; dsimp (config := { etaStruct := .none }) only
  have hRF2 := tr_regFace st1 1
    ⟨NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn sY, none, 0, none, 0⟩
    ⟨d1, some (NativeKernel.VoronoiK3B.sdKey302 1 d0), -1, none, 0⟩
    ⟨d0, some (NativeKernel.VoronoiK3B.sdKey302 2 d1), 1, none, 0⟩ glY
  change (trD2BuilderState st1).regFace 1
      ⟨trV302 (NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn sY), none, 0, none, 0⟩
      ⟨⟨0, [Int.ofNat (a1 + 2)]⟩, some (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sdKey302 1 ⟨0, [Int.ofNat (a0 + 2)]⟩), -1, none, 0⟩
      ⟨⟨0, [Int.ofNat (a0 + 2)]⟩, some (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.sdKey302 2 ⟨0, [Int.ofNat (a1 + 2)]⟩), 1, none, 0⟩ glY = _ at hRF2
  rcases hf2 : st1.regFace 1 ⟨NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn sY, none, 0, none, 0⟩
      ⟨d1, some (NativeKernel.VoronoiK3B.sdKey302 1 d0), -1, none, 0⟩
      ⟨d0, some (NativeKernel.VoronoiK3B.sdKey302 2 d1), 1, none, 0⟩ glY with ⟨fSddY, st2⟩
  rw [hRF2, hf2]; dsimp (config := { etaStruct := .none }) only
  rw [trD2BuilderState_mFrac]
  have hgL0 : (bktGams.filterMap fun gi =>
      let gm := (gamMeta.map trGamMeta302).getD gi default
      if gm.side == 0 && gm.Ak.num != 0 then some (gi, (mkRat (-4) 1) * (st2.mFrac * st2.mFrac) * gm.Ak) else none) =
      (bktGams.filterMap fun gi =>
      let gm := gamMeta.getD gi default
      if gm.side == 0 && gm.Ak.num != 0 then some (gi, (mkRat (-4) 1) * (st2.mFrac * st2.mFrac) * gm.Ak) else none) := by
    congr 1; funext gi; dsimp +zetaHave only; rw [hgm gi]; rfl
  have hgL1 : (bktGams.filterMap fun gi =>
      let gm := (gamMeta.map trGamMeta302).getD gi default
      if gm.side == 1 && gm.Ak.num != 0 then some (gi, (mkRat (-4) 1) * (st2.mFrac * st2.mFrac) * gm.Ak) else none) =
      (bktGams.filterMap fun gi =>
      let gm := gamMeta.getD gi default
      if gm.side == 1 && gm.Ak.num != 0 then some (gi, (mkRat (-4) 1) * (st2.mFrac * st2.mFrac) * gm.Ak) else none) := by
    congr 1; funext gi; dsimp +zetaHave only; rw [hgm gi]; rfl
  have hgx0 : (bktGams.map fun gi => (gi, DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.ratDiv (mkRat 4 1) ((gamMeta.map trGamMeta302).getD gi default).wa)) =
      (bktGams.map fun gi => (gi, NativeKernel.VoronoiK2.ratDiv (mkRat 4 1) (gamMeta.getD gi default).wa)) := by
    congr 1; funext gi; rw [hgm gi]; rfl
  have hgy0 : (bktGams.map fun gi => (gi, DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.ratDiv (mkRat 4 1) ((gamMeta.map trGamMeta302).getD gi default).wd)) =
      (bktGams.map fun gi => (gi, NativeKernel.VoronoiK2.ratDiv (mkRat 4 1) (gamMeta.getD gi default).wd)) := by
    congr 1; funext gi; rw [hgm gi]; rfl
  have hrad : (bktGams.filterMap fun gi =>
      let gm := (gamMeta.map trGamMeta302).getD gi default
      if gm.ck.num != 0 then some (gi, (mkRat (-4) 1) * st2.mFrac * gm.ck) else none) =
      (bktGams.filterMap fun gi =>
      let gm := gamMeta.getD gi default
      if gm.ck.num != 0 then some (gi, (mkRat (-4) 1) * st2.mFrac * gm.ck) else none) := by
    congr 1; funext gi; dsimp +zetaHave only; rw [hgm gi]; rfl
  dsimp +zetaHave -iota -proj only at hgL0 hgL1 hrad
  rw [hgL0, hgL1, hgx0, hgy0, hrad]
  let bkt : NativeKernel.VoronoiK3B.D2Bucket := ⟨a0, a1, L0, L1, gX, gY⟩
  set gL0 := bktGams.filterMap fun gi =>
    let gm := gamMeta.getD gi default
    if gm.side == 0 && gm.Ak.num != 0 then some (gi, (mkRat (-4) 1) * (st2.mFrac * st2.mFrac) * gm.Ak) else none
  set gL1 := bktGams.filterMap fun gi =>
    let gm := gamMeta.getD gi default
    if gm.side == 1 && gm.Ak.num != 0 then some (gi, (mkRat (-4) 1) * (st2.mFrac * st2.mFrac) * gm.Ak) else none
  set gx0Gl := if gX == 0 then bktGams.map fun gi => (gi, NativeKernel.VoronoiK2.ratDiv (mkRat 4 1) (gamMeta.getD gi default).wa) else []
  set gy0Gl := if gY == 0 then bktGams.map fun gi => (gi, NativeKernel.VoronoiK2.ratDiv (mkRat 4 1) (gamMeta.getD gi default).wd) else []
  set radX := if gX == 0 && @decide (L0 ≥ 1) (Nat.decLe 1 L0) then
    bktGams.filterMap fun gi => let gm := gamMeta.getD gi default; if gm.ck.num != 0 then some (gi, (mkRat (-4) 1) * st2.mFrac * gm.ck) else none else []
  set radY := if gY == 0 && @decide (L1 ≥ 1) (Nat.decLe 1 L1) then
    bktGams.filterMap fun gi => let gm := gamMeta.getD gi default; if gm.ck.num != 0 then some (gi, (mkRat (-4) 1) * st2.mFrac * gm.ck) else none else []
  have hS0 := nk_buildOneSector302Exact_eq st2 cert gamMeta bktGams bkt
    (cert.hd.nTarget - cert.hd.B - 2 - a0 - a1) 0 a0 L0 d0 sX sY xyOn gL0 gx0Gl gy0Gl radX radY
  dsimp only [bkt, trD2Bucket, trV302, trSig302] at hS0
  rcases hs0 : NativeKernel.VoronoiK3B.buildOneSector302Exact st2 cert gamMeta bktGams bkt
      (cert.hd.nTarget - cert.hd.B - 2 - a0 - a1) 0 a0 L0 d0 sX sY xyOn gL0 gx0Gl gy0Gl radX radY with ⟨s0N, s0T, s0E, st3⟩
  rw [hS0, hs0]; dsimp (config := { etaStruct := .none }) only
  have hS1 := nk_buildOneSector302Exact_eq st3 cert gamMeta bktGams bkt
    (cert.hd.nTarget - cert.hd.B - 2 - a0 - a1) 1 a1 L1 d1 sY sX xyOn gL1 [] [] radX radY
  dsimp only [bkt, trD2Bucket, trV302, trSig302] at hS1
  rcases hs1 : NativeKernel.VoronoiK3B.buildOneSector302Exact st3 cert gamMeta bktGams bkt
      (cert.hd.nTarget - cert.hd.B - 2 - a0 - a1) 1 a1 L1 d1 sY sX xyOn gL1 [] [] radX radY with ⟨s1N, s1T, s1E, st4⟩
  rw [hS1, hs1]; dsimp (config := { etaStruct := .none }) only
  set eTot := cert.hd.nTarget - cert.hd.B - 2 - a0 - a1
  set portGe3 := @decide (gX ≥ cert.hd.gmm) (Nat.decLe cert.hd.gmm gX) || @decide (gY ≥ cert.hd.gmm) (Nat.decLe cert.hd.gmm gY)
  let initJ : NKJoinAcc302 :=
    (NativeKernel.VoronoiK2.K2Map.empty 32, NativeKernel.VoronoiK2.K2Map.empty 32, #[], #[], #[], st4)
  have hInitJ : (K2Map.empty 32, K2Map.empty 32, #[], #[], #[], trD2BuilderState st4) = trJoinAcc302 initJ := by
    simp [trJoinAcc302, initJ, mapK2Map_empty]
  have hJF := nk_joinLoop_eq gamMeta bktGams bkt eTot portGe3 xyOn sX sY s0N s1N s0E s1E initJ
  dsimp only [bkt, sX, sY, trD2Bucket, trSig302] at hJF
  have hFinalJ : ∀ (p2 : DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.JoinAcc302) (p1 : NKJoinAcc302),
      p2 = trJoinAcc302 p1 →
      (match p2 with
       | (_, _, fansX, fansY, joins, stC) =>
         (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.D2BuiltBkt.mk bi ⟨a0, a1, L0, L1, gX, gY⟩ eTot portGe3
            ⟨0, [Int.ofNat (a0 + 2)]⟩ ⟨0, [Int.ofNat (a1 + 2)]⟩
            (trV302 (NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn sX))
            (trV302 (NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn sY))
            fSddX fSddY
            (s0N.map trD2NdKey2) (s0T.map trD2RawTrans)
            (s1N.map trD2NdKey2) (s1T.map trD2RawTrans)
            s0E s1E fansX fansY joins, stC)) =
      (let r1 := match p1 with
       | (_, _, fansX, fansY, joins, stC) =>
         (NativeKernel.VoronoiK3B.D2BuiltBkt.mk bi bkt eTot portGe3 d0 d1
            (NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn sX)
            (NativeKernel.VoronoiK3B.svOf302 st0.secTag xyOn sY)
            fSddX fSddY s0N s0T s1N s1T s0E s1E fansX fansY joins, stC)
       (trD2BuiltBkt r1.1, trD2BuilderState r1.2)) := by
    intro p2 p1 hp; subst hp; rcases p1 with ⟨_, _, _, _, _, _⟩; rfl
  apply hFinalJ
  rw [hInitJ]
  have h1 :
      s0E.foldl (fun acc0 e0Id =>
        s1E.foldl (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.joinInnerStep302 (gamMeta.map trGamMeta302) bktGams ⟨a0, a1, L0, L1, gX, gY⟩
          eTot portGe3 xyOn ⟨if xyOn then 11 else 1, gX, 0, 0, 0⟩ ⟨if xyOn then 12 else 1, gY, 0, 0, 0⟩
          (s0N.map trD2NdKey2) (s1N.map trD2NdKey2) e0Id) acc0)
        (trJoinAcc302 initJ) =
      s0E.foldl (fun acc0 e0Id =>
        s1E.foldl (DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.joinInnerStep302 (gamMeta.map trGamMeta302) bktGams (trD2Bucket bkt)
          eTot portGe3 xyOn (trSig302 sX) (trSig302 sY) (s0N.map trD2NdKey2) (s1N.map trD2NdKey2) e0Id) acc0)
        (trJoinAcc302 initJ) := by
    apply congrArg (fun f => s0E.foldl f (trJoinAcc302 initJ))
    funext acc0 e0Id
    apply congrArg (fun f => s1E.foldl f acc0)
    funext acc1 e1Id
    rfl
  refine h1.trans (hJF.trans (congrArg trJoinAcc302 ?_))
  apply congrArg (fun f => s0E.foldl f initJ)
  funext acc0 e0Id
  apply congrArg (fun f => s1E.foldl f acc0)
  funext acc1 e1Id
  rcases acc1 with ⟨fxM, fyM, fXs, fYs, jns, sC⟩
  dsimp only [nkJoinInnerStep302, bkt]
  by_cases hOk : (!( (s0N.getD e0Id default).eCur + (s1N.getD e1Id default).eCur == eTot &&
      (!sC.hasH3 || portGe3 || (s0N.getD e0Id default).h3 || (s1N.getD e1Id default).h3))) = true
  · simp only [hOk, ↓reduceIte]
  · simp only [hOk, Bool.false_eq_true, ↓reduceIte]
    cases fxM.find? #[Int.ofNat (s1N.getD e1Id default).oLeftG, Int.ofNat (s1N.getD e1Id default).oLeftT,
        Int.ofNat (s0N.getD e0Id default).foG, Int.ofNat (s0N.getD e0Id default).foT] <;>
      cases fyM.find? #[Int.ofNat (s0N.getD e0Id default).oLeftG, Int.ofNat (s0N.getD e0Id default).oLeftT,
          Int.ofNat (s1N.getD e1Id default).foG, Int.ofNat (s1N.getD e1Id default).foT] <;> rfl

private theorem mapK2Map_buckets_all {α₁ α₂ β₁ β₂ : Type}
    (f : α₁ → α₂) (g : β₁ → β₂) (m : NativeKernel.VoronoiK2.K2Map α₁ β₁)
    (p : Option (α₂ × β₂) → Bool) :
    (mapK2Map f g m).buckets.all p =
      m.buckets.all (fun ent => match ent with | none => p none | some (k, v) => p (some (f k, g v))) := by
  simp only [mapK2Map, Array.all_map, Function.comp_def]
  congr 1; funext ent; cases ent <;> rfl

private theorem nk_auditBucketCons302_eq (st : NativeKernel.VoronoiK3B.D2BuilderState)
    (gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302) (bktGams : List Nat)
    (bb : NativeKernel.VoronoiK3B.D2BuiltBkt) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.auditBucketCons302 (trD2BuilderState st) (gamMeta.map trGamMeta302)
      bktGams (trD2BuiltBkt bb) =
    NativeKernel.VoronoiK3B.auditBucketCons302 st gamMeta bktGams bb := by
  rcases bb with ⟨bi, ⟨a0, a1, L0, L1, gX, gY⟩, eTot, portGe3, d0, d1, svX, svY, fSddX, fSddY,
    sec0Nodes, sec0Trans, sec1Nodes, sec1Trans, sec0Ends, sec1Ends, fansX, fansY, joins⟩
  dsimp only [trD2BuiltBkt, trD2Bucket]
  unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.auditBucketCons302 NativeKernel.VoronoiK3B.auditBucketCons302
  simp only [Array.getElem?_map]
  cases hjn : joins[0]? with
  | none => rfl
  | some jn =>
    dsimp only [Option.map, trD2JoinSpec]
    have hTrace : ∀ (nds : Array NativeKernel.VoronoiK3B.D2NdKey2)
        (trs : Array NativeKernel.VoronoiK3B.D2RawTrans) (target : Nat),
        (trs.map trD2RawTrans).foldl (fun (acc : Array (Option D2RawTrans)) tr =>
          match acc.getD tr.dst none with
          | none => acc.set! tr.dst (some tr)
          | some _ => acc) (Array.replicate (nds.map trD2NdKey2).size none) =
        (trs.foldl (fun (acc : Array (Option NativeKernel.VoronoiK3B.D2RawTrans)) tr =>
          match acc.getD tr.dst none with
          | none => acc.set! tr.dst (some tr)
          | some _ => acc) (Array.replicate nds.size none)).map (Option.map trD2RawTrans) := by
      intro nds trs _
      rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
      have hG : ∀ (xs : List NativeKernel.VoronoiK3B.D2RawTrans)
          (acc : Array (Option NativeKernel.VoronoiK3B.D2RawTrans)),
          xs.foldl (fun a tr =>
            match a.getD (trD2RawTrans tr).dst none with
            | none => a.set! (trD2RawTrans tr).dst (some (trD2RawTrans tr))
            | some _ => a) (acc.map (Option.map trD2RawTrans)) =
          (xs.foldl (fun a tr =>
            match a.getD tr.dst none with
            | none => a.set! tr.dst (some tr)
            | some _ => a) acc).map (Option.map trD2RawTrans) := by
        intro xs
        induction xs with
        | nil => intro acc; rfl
        | cons tr rest ih =>
          intro acc
          simp only [List.foldl_cons]
          have hd : (trD2RawTrans tr).dst = tr.dst := rfl
          have hg : (acc.map (Option.map trD2RawTrans)).getD tr.dst none =
              (acc.getD tr.dst none).map trD2RawTrans := by
            simpa using array_map_getD (Option.map trD2RawTrans) acc tr.dst none
          rw [hd, hg]
          cases acc.getD tr.dst none with
          | none =>
            have hset : (acc.map (Option.map trD2RawTrans)).set! tr.dst (some (trD2RawTrans tr)) =
                (acc.set! tr.dst (some tr)).map (Option.map trD2RawTrans) := by
              rw [Array.set!_eq_setIfInBounds, Array.set!_eq_setIfInBounds, Array.map_setIfInBounds]; rfl
            rw [hset]; exact ih _
          | some _ => exact ih _
      have hRep : (Array.replicate (nds.map trD2NdKey2).size (none : Option D2RawTrans)) =
          (Array.replicate nds.size (none : Option NativeKernel.VoronoiK3B.D2RawTrans)).map (Option.map trD2RawTrans) := by
        apply Array.ext
        · simp
        · intro i h1 h2; simp
      rw [hRep]; exact hG trs.toList _
    have hGo : ∀ (byDst : Array (Option NativeKernel.VoronoiK3B.D2RawTrans)) (f cur : Nat)
        (acc : List NativeKernel.VoronoiK3B.D2RawTrans),
        DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.auditBucketCons302.go (byDst.map (Option.map trD2RawTrans)) f cur (acc.map trD2RawTrans) =
        (NativeKernel.VoronoiK3B.auditBucketCons302.go byDst f cur acc).map trD2RawTrans := by
      intro byDst f
      induction f with
      | zero => intro cur acc; rfl
      | succ f' ih =>
        intro cur acc
        unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.auditBucketCons302.go NativeKernel.VoronoiK3B.auditBucketCons302.go
        by_cases hc : (cur == 0) = true
        · simp [hc]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          have hg : (byDst.map (Option.map trD2RawTrans)).getD cur none =
              (byDst.getD cur none).map trD2RawTrans := by
            simpa using array_map_getD (Option.map trD2RawTrans) byDst cur none
          rw [hg]
          cases byDst.getD cur none with
          | none => rfl
          | some tr =>
            dsimp only [Option.map]
            have hsrc : (trD2RawTrans tr).src = tr.src := rfl
            rw [hsrc]
            simpa [List.map_cons] using ih tr.src (tr :: acc)
    have hP0 :
        DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.auditBucketCons302.go ((sec0Trans.map trD2RawTrans).foldl
          (fun (acc : Array (Option D2RawTrans)) tr =>
            match acc.getD tr.dst none with | none => acc.set! tr.dst (some tr) | some _ => acc)
          (Array.replicate (sec0Nodes.map trD2NdKey2).size none)) (sec0Nodes.map trD2NdKey2).size jn.end0 [] =
        (NativeKernel.VoronoiK3B.auditBucketCons302.go (sec0Trans.foldl
          (fun (acc : Array (Option NativeKernel.VoronoiK3B.D2RawTrans)) tr =>
            match acc.getD tr.dst none with | none => acc.set! tr.dst (some tr) | some _ => acc)
          (Array.replicate sec0Nodes.size none)) sec0Nodes.size jn.end0 []).map trD2RawTrans := by
      rw [hTrace sec0Nodes sec0Trans jn.end0, Array.size_map]
      simpa using hGo _ sec0Nodes.size jn.end0 []
    have hP1 :
        DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.auditBucketCons302.go ((sec1Trans.map trD2RawTrans).foldl
          (fun (acc : Array (Option D2RawTrans)) tr =>
            match acc.getD tr.dst none with | none => acc.set! tr.dst (some tr) | some _ => acc)
          (Array.replicate (sec1Nodes.map trD2NdKey2).size none)) (sec1Nodes.map trD2NdKey2).size jn.end1 [] =
        (NativeKernel.VoronoiK3B.auditBucketCons302.go (sec1Trans.foldl
          (fun (acc : Array (Option NativeKernel.VoronoiK3B.D2RawTrans)) tr =>
            match acc.getD tr.dst none with | none => acc.set! tr.dst (some tr) | some _ => acc)
          (Array.replicate sec1Nodes.size none)) sec1Nodes.size jn.end1 []).map trD2RawTrans := by
      rw [hTrace sec1Nodes sec1Trans jn.end1, Array.size_map]
      simpa using hGo _ sec1Nodes.size jn.end1 []
    have hfX : (fansX.map trD2RawFan).getD jn.fanXIdx ⟨#[], #[], #[]⟩ =
        trD2RawFan (fansX.getD jn.fanXIdx ⟨#[], #[], #[]⟩) := by
      simpa [trD2RawFan] using array_map_getD trD2RawFan fansX jn.fanXIdx ⟨#[], #[], #[]⟩
    have hfY : (fansY.map trD2RawFan).getD jn.fanYIdx ⟨#[], #[], #[]⟩ =
        trD2RawFan (fansY.getD jn.fanYIdx ⟨#[], #[], #[]⟩) := by
      simpa [trD2RawFan] using array_map_getD trD2RawFan fansY jn.fanYIdx ⟨#[], #[], #[]⟩
    erw [hP0, hP1, hfX, hfY]
    set p0 := NativeKernel.VoronoiK3B.auditBucketCons302.go (sec0Trans.foldl
        (fun (acc : Array (Option NativeKernel.VoronoiK3B.D2RawTrans)) tr =>
          match acc.getD tr.dst none with | none => acc.set! tr.dst (some tr) | some _ => acc)
        (Array.replicate sec0Nodes.size none)) sec0Nodes.size jn.end0 []
    set p1 := NativeKernel.VoronoiK3B.auditBucketCons302.go (sec1Trans.foldl
        (fun (acc : Array (Option NativeKernel.VoronoiK3B.D2RawTrans)) tr =>
          match acc.getD tr.dst none with | none => acc.set! tr.dst (some tr) | some _ => acc)
        (Array.replicate sec1Nodes.size none)) sec1Nodes.size jn.end1 []
    set fX := fansX.getD jn.fanXIdx ⟨#[], #[], #[]⟩
    set fY := fansY.getD jn.fanYIdx ⟨#[], #[], #[]⟩
    have hFs0 : (p0.map trD2RawTrans).flatMap (fun tr => tr.fs.toList) = p0.flatMap (fun tr => tr.fs.toList) := by
      rw [List.flatMap_map]; rfl
    have hFs1 : (p1.map trD2RawTrans).flatMap (fun tr => tr.fs.toList) = p1.flatMap (fun tr => tr.fs.toList) := by
      rw [List.flatMap_map]; rfl
    have hBs0 : (p0.map trD2RawTrans).flatMap (fun tr => tr.bs.toList) = p0.flatMap (fun tr => tr.bs.toList) := by
      rw [List.flatMap_map]; rfl
    have hBs1 : (p1.map trD2RawTrans).flatMap (fun tr => tr.bs.toList) = p1.flatMap (fun tr => tr.bs.toList) := by
      rw [List.flatMap_map]; rfl
    have hIes0 : (p0.map trD2RawTrans).flatMap (fun tr => tr.ies.toList) = p0.flatMap (fun tr => tr.ies.toList) := by
      rw [List.flatMap_map]; rfl
    have hIes1 : (p1.map trD2RawTrans).flatMap (fun tr => tr.ies.toList) = p1.flatMap (fun tr => tr.ies.toList) := by
      rw [List.flatMap_map]; rfl
    rw [hFs0, hFs1, hBs0, hBs1, hIes0, hIes1]
    have hStF : (trD2BuilderState st).fList = st.fList.map trFSpecKey302 := rfl
    have hStB : (trD2BuilderState st).bList = st.bList.map trBSpecKey302 := rfl
    have hfxFs : (trD2RawFan fX).fs = fX.fs := rfl
    have hfyFs : (trD2RawFan fY).fs = fY.fs := rfl
    have hfxBs : (trD2RawFan fX).bs = fX.bs := rfl
    have hfyBs : (trD2RawFan fY).bs = fY.bs := rfl
    rw [hStF, hStB, hfxFs, hfyFs, hfxBs, hfyBs]
    set allFs : List Nat := [fSddX, fSddY] ++
      (p0.flatMap fun tr => tr.fs.toList) ++ (p1.flatMap fun tr => tr.fs.toList) ++ fX.fs.toList ++ fY.fs.toList
    set allBs : List Nat :=
      (p0.flatMap fun tr => tr.bs.toList) ++ (p1.flatMap fun tr => tr.bs.toList) ++ fX.bs.toList ++ fY.bs.toList
    set allIes : List Nat :=
      (p0.flatMap fun tr => tr.ies.toList) ++ (p1.flatMap fun tr => tr.ies.toList)
    have hAddE : ∀ (m : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Int)
        (k : NativeKernel.VoronoiK3B.E302) (dv : Int),
        (mapK2Map trE302 id m).insert (trE302 k) (((mapK2Map trE302 id m).find? (trE302 k)).getD 0 + dv) =
        mapK2Map trE302 id (m.insert k ((m.find? k).getD 0 + dv)) := by
      intro m k dv
      have hf := mapK2Map_find? trE302 id trE302_hash trE302_beq m k
      rw [hf, Option.map_id]
      exact mapK2Map_insert trE302 id trE302_hash trE302_beq m k _
    have hAddV : ∀ (m : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Int)
        (k : NativeKernel.VoronoiK3B.V302) (dv : Int),
        (mapK2Map trV302 id m).insert (trV302 k) (((mapK2Map trV302 id m).find? (trV302 k)).getD 0 + dv) =
        mapK2Map trV302 id (m.insert k ((m.find? k).getD 0 + dv)) := by
      intro m k dv
      have hf := mapK2Map_find? trV302 id trV302_hash trV302_beq m k
      rw [hf, Option.map_id]
      exact mapK2Map_insert trV302 id trV302_hash trV302_beq m k _
    have hAddA : ∀ (m : NativeKernel.VoronoiK2.K2Map (Array Int) Int) (k : Array Int) (dv : Int),
        (mapK2Map id id m).insert k (((mapK2Map id id m).find? k).getD 0 + dv) =
        mapK2Map id id (m.insert k ((m.find? k).getD 0 + dv)) := by
      intro m k dv
      have hf := mapK2Map_find? id id nk_arrayInt_hash nk_arrayInt_beq m k
      dsimp only [id] at hf
      rw [hf, Option.map_id]
      exact mapK2Map_insert id id nk_arrayInt_hash nk_arrayInt_beq m k _
    have hFsFold : ∀ (step2 : K2Map E302 Int × K2Map (Array Int) Int × K2Map (Array Int) Int → Nat →
          K2Map E302 Int × K2Map (Array Int) Int × K2Map (Array Int) Int)
        (step1 : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Int ×
          NativeKernel.VoronoiK2.K2Map (Array Int) Int × NativeKernel.VoronoiK2.K2Map (Array Int) Int → Nat →
          NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Int ×
          NativeKernel.VoronoiK2.K2Map (Array Int) Int × NativeKernel.VoronoiK2.K2Map (Array Int) Int),
        (∀ em sm dm fi,
          step2 (mapK2Map trE302 id em, mapK2Map id id sm, mapK2Map id id dm) fi =
          (let r := step1 (em, sm, dm) fi
           (mapK2Map trE302 id r.1, mapK2Map id id r.2.1, mapK2Map id id r.2.2))) →
        ∀ (xs : List Nat) (em : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Int)
          (sm dm : NativeKernel.VoronoiK2.K2Map (Array Int) Int),
        xs.foldl step2 (mapK2Map trE302 id em, mapK2Map id id sm, mapK2Map id id dm) =
        (let r := xs.foldl step1 (em, sm, dm)
         (mapK2Map trE302 id r.1, mapK2Map id id r.2.1, mapK2Map id id r.2.2)) := by
      intro step2 step1 hS xs
      induction xs with
      | nil => intro em sm dm; rfl
      | cons fi rest ih =>
        intro em sm dm
        rw [List.foldl_cons, List.foldl_cons, hS em sm dm fi]
        exact ih _ _ _
    have hF1 := hFsFold
      (fun x fi =>
        let fsp := (st.fList.map trFSpecKey302).getD fi default
        [fsp.c0, fsp.c1, fsp.c2].foldl (fun x cn =>
          (match cn.ek with | some ek => if cn.sgn != 0 then x.1.insert ek ((x.1.find? ek).getD 0 + cn.sgn) else x.1 | none => x.1,
           (match cn.ie with
            | some ei => (x.2.1.insert #[Int.ofNat ei] ((x.2.1.find? #[Int.ofNat ei]).getD 0 + cn.ies),
                          x.2.2.insert #[Int.ofNat ei] ((x.2.2.find? #[Int.ofNat ei]).getD 0 + 1))
            | none => (x.2.1, x.2.2)).1,
           (match cn.ie with
            | some ei => (x.2.1.insert #[Int.ofNat ei] ((x.2.1.find? #[Int.ofNat ei]).getD 0 + cn.ies),
                          x.2.2.insert #[Int.ofNat ei] ((x.2.2.find? #[Int.ofNat ei]).getD 0 + 1))
            | none => (x.2.1, x.2.2)).2)) (x.1, x.2.1, x.2.2))
      (fun x fi =>
        let fsp := st.fList.getD fi default
        [fsp.c0, fsp.c1, fsp.c2].foldl (fun x cn =>
          (match cn.ek with | some ek => if cn.sgn != 0 then x.1.insert ek ((x.1.find? ek).getD 0 + cn.sgn) else x.1 | none => x.1,
           (match cn.ie with
            | some ei => (x.2.1.insert #[Int.ofNat ei] ((x.2.1.find? #[Int.ofNat ei]).getD 0 + cn.ies),
                          x.2.2.insert #[Int.ofNat ei] ((x.2.2.find? #[Int.ofNat ei]).getD 0 + 1))
            | none => (x.2.1, x.2.2)).1,
           (match cn.ie with
            | some ei => (x.2.1.insert #[Int.ofNat ei] ((x.2.1.find? #[Int.ofNat ei]).getD 0 + cn.ies),
                          x.2.2.insert #[Int.ofNat ei] ((x.2.2.find? #[Int.ofNat ei]).getD 0 + 1))
            | none => (x.2.1, x.2.2)).2)) (x.1, x.2.1, x.2.2))
      (fun em sm dm fi => by
      dsimp only
      have hfsp : (st.fList.map trFSpecKey302).getD fi default = trFSpecKey302 (st.fList.getD fi default) :=
        array_map_getD trFSpecKey302 st.fList fi default
      set fsp := st.fList.getD fi default
      have hFspEq : trFSpecKey302 fsp = ⟨fsp.ft, trCorner302 fsp.c0, trCorner302 fsp.c1, trCorner302 fsp.c2, fsp.gl⟩ := rfl
      rw [hfsp, hFspEq]
      have hStepC : ∀ (cn : NativeKernel.VoronoiK3B.Corner302)
          (eA : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Int)
          (sA dA : NativeKernel.VoronoiK2.K2Map (Array Int) Int),
          (match (trCorner302 cn).ek with | some ek => if (trCorner302 cn).sgn != 0 then (mapK2Map trE302 id eA).insert ek (((mapK2Map trE302 id eA).find? ek).getD 0 + (trCorner302 cn).sgn) else mapK2Map trE302 id eA | none => mapK2Map trE302 id eA,
           (match (trCorner302 cn).ie with
            | some ei => ((mapK2Map id id sA).insert #[Int.ofNat ei] (((mapK2Map id id sA).find? #[Int.ofNat ei]).getD 0 + (trCorner302 cn).ies),
                          (mapK2Map id id dA).insert #[Int.ofNat ei] (((mapK2Map id id dA).find? #[Int.ofNat ei]).getD 0 + 1))
            | none => (mapK2Map id id sA, mapK2Map id id dA)).1,
           (match (trCorner302 cn).ie with
            | some ei => ((mapK2Map id id sA).insert #[Int.ofNat ei] (((mapK2Map id id sA).find? #[Int.ofNat ei]).getD 0 + (trCorner302 cn).ies),
                          (mapK2Map id id dA).insert #[Int.ofNat ei] (((mapK2Map id id dA).find? #[Int.ofNat ei]).getD 0 + 1))
            | none => (mapK2Map id id sA, mapK2Map id id dA)).2) =
          (mapK2Map trE302 id (match cn.ek with | some ek => if cn.sgn != 0 then eA.insert ek ((eA.find? ek).getD 0 + cn.sgn) else eA | none => eA),
           mapK2Map id id (match cn.ie with
            | some ei => (sA.insert #[Int.ofNat ei] ((sA.find? #[Int.ofNat ei]).getD 0 + cn.ies),
                          dA.insert #[Int.ofNat ei] ((dA.find? #[Int.ofNat ei]).getD 0 + 1))
            | none => (sA, dA)).1,
           mapK2Map id id (match cn.ie with
            | some ei => (sA.insert #[Int.ofNat ei] ((sA.find? #[Int.ofNat ei]).getD 0 + cn.ies),
                          dA.insert #[Int.ofNat ei] ((dA.find? #[Int.ofNat ei]).getD 0 + 1))
            | none => (sA, dA)).2) := by
        intro cn eA sA dA
        rcases cn with ⟨v, ek, sgn, ie, ies⟩
        cases ek <;> cases ie <;> simp [trCorner302, hAddE, hAddA] <;> split_ifs <;> rfl
      have hFoldC : ∀ (cs : List NativeKernel.VoronoiK3B.Corner302)
          (s2 : K2Map E302 Int × K2Map (Array Int) Int × K2Map (Array Int) Int → Corner302 → _)
          (s1 : _ → NativeKernel.VoronoiK3B.Corner302 → _),
          (∀ eA sA dA cn, s2 (mapK2Map trE302 id eA, mapK2Map id id sA, mapK2Map id id dA) (trCorner302 cn) =
            (let r := s1 (eA, sA, dA) cn; (mapK2Map trE302 id r.1, mapK2Map id id r.2.1, mapK2Map id id r.2.2))) →
          ∀ eA sA dA,
            (cs.map trCorner302).foldl s2 (mapK2Map trE302 id eA, mapK2Map id id sA, mapK2Map id id dA) =
            (let r := cs.foldl s1 (eA, sA, dA); (mapK2Map trE302 id r.1, mapK2Map id id r.2.1, mapK2Map id id r.2.2)) := by
        intro cs s2 s1 hSC
        induction cs with
        | nil => intro eA sA dA; rfl
        | cons cn rest ih =>
          intro eA sA dA; simp only [List.map_cons, List.foldl_cons, hSC]; exact ih _ _ _
      exact hFoldC [fsp.c0, fsp.c1, fsp.c2] _ _ (fun eA sA dA cn => by
        rcases cn with ⟨v, ek, sgn, ie, ies⟩
        cases ek <;> cases ie <;> simp [trCorner302, hAddE, hAddA] <;> split_ifs <;> rfl) em sm dm)
      allFs (NativeKernel.VoronoiK2.K2Map.empty 64) (NativeKernel.VoronoiK2.K2Map.empty 32) (NativeKernel.VoronoiK2.K2Map.empty 32)
    have hBsFold : ∀ (xs : List Nat) (em : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.E302 Int)
        (pm : NativeKernel.VoronoiK2.K2Map NativeKernel.VoronoiK3B.V302 Int),
        xs.foldl (fun (em, pm) bId =>
          let bsp := (st.bList.map trBSpecKey302).getD bId default
          (em.insert bsp.ekOO ((em.find? bsp.ekOO).getD 0 + (-1)),
           let pm1 := pm.insert bsp.ou ((pm.find? bsp.ou).getD 0 + 1)
           pm1.insert bsp.ov ((pm1.find? bsp.ov).getD 0 + (-1)))) (mapK2Map trE302 id em, mapK2Map trV302 id pm) =
        (let r := xs.foldl (fun (em, pm) bId =>
          let bsp := st.bList.getD bId default
          (em.insert bsp.ekOO ((em.find? bsp.ekOO).getD 0 + (-1)),
           let pm1 := pm.insert bsp.ou ((pm.find? bsp.ou).getD 0 + 1)
           pm1.insert bsp.ov ((pm1.find? bsp.ov).getD 0 + (-1)))) (em, pm)
         (mapK2Map trE302 id r.1, mapK2Map trV302 id r.2)) := by
      intro xs
      induction xs with
      | nil => intro em pm; rfl
      | cons bId rest ih =>
        intro em pm
        simp only [List.foldl_cons]
        have hbsp : (st.bList.map trBSpecKey302).getD bId default = trBSpecKey302 (st.bList.getD bId default) :=
          array_map_getD trBSpecKey302 st.bList bId default
        rw [hbsp]; dsimp only [trBSpecKey302]
        rw [hAddE, hAddV, hAddV]
        exact ih _ _
    have hIeFold : ∀ (xs : List Nat) (pm : NativeKernel.VoronoiK2.K2Map (Array Int) Int),
        xs.foldl (fun pm ei => pm.insert #[Int.ofNat ei] ((pm.find? #[Int.ofNat ei]).getD 0 + 1))
          (mapK2Map id id pm) =
        mapK2Map id id (xs.foldl (fun pm ei => pm.insert #[Int.ofNat ei] ((pm.find? #[Int.ofNat ei]).getD 0 + 1)) pm) := by
      intro xs
      induction xs with
      | nil => intro pm; rfl
      | cons ei rest ih =>
        intro pm; simp only [List.foldl_cons]; rw [hAddA]; exact ih _
    have hE64 : (K2Map.empty 64 : K2Map E302 Int) = mapK2Map trE302 id (NativeKernel.VoronoiK2.K2Map.empty 64) :=
      (mapK2Map_empty trE302 id 64).symm
    have hV64 : (K2Map.empty 64 : K2Map V302 Int) = mapK2Map trV302 id (NativeKernel.VoronoiK2.K2Map.empty 64) :=
      (mapK2Map_empty trV302 id 64).symm
    have hA32 : (K2Map.empty 32 : K2Map (Array Int) Int) = mapK2Map id id (NativeKernel.VoronoiK2.K2Map.empty 32) :=
      (mapK2Map_empty id id 32).symm
    rw [← hE64, ← hA32] at hF1
    erw [hF1]
    generalize hRF : (allFs.foldl _ (NativeKernel.VoronoiK2.K2Map.empty 64, NativeKernel.VoronoiK2.K2Map.empty 32, NativeKernel.VoronoiK2.K2Map.empty 32)) = rF
    rcases rF with ⟨ek1, is1, id1⟩
    dsimp (config := { etaStruct := .none }) only
    have hB1 := hBsFold allBs ek1 (NativeKernel.VoronoiK2.K2Map.empty 64)
    rw [← hV64] at hB1
    dsimp +zetaHave -iota -proj only at hB1
    rw [hB1]
    generalize hRB : (allBs.foldl _ (ek1, NativeKernel.VoronoiK2.K2Map.empty 64)) = rB
    rcases rB with ⟨ek2, pb2⟩
    dsimp (config := { etaStruct := .none }) only
    have hI1 := hIeFold allIes (NativeKernel.VoronoiK2.K2Map.empty 32)
    rw [← hA32] at hI1
    rw [hI1]
    set iePi : NativeKernel.VoronoiK2.K2Map (Array Int) Int :=
      allIes.foldl (fun pm ei => pm.insert #[Int.ofNat ei] ((pm.find? #[Int.ofNat ei]).getD 0 + 1)) (NativeKernel.VoronoiK2.K2Map.empty 32)
    have hAllZ : ∀ {α₁ α₂ : Type} (f : α₁ → α₂) (m : NativeKernel.VoronoiK2.K2Map α₁ Int),
        (mapK2Map f id m).buckets.all (fun ent => match ent with | none => true | some (_, v) => v == 0) =
        m.buckets.all (fun ent => match ent with | none => true | some (_, v) => v == 0) := by
      intro α₁ α₂ f m; rw [mapK2Map_buckets_all]; congr 1; funext ent; cases ent <;> rfl
    have hDel1 : (mapK2Map id id id1).buckets.all (fun ent => match ent with | none => true | some (k, v) => v == 2 * ((mapK2Map id id iePi).find? k).getD (0 : Int)) =
        id1.buckets.all (fun ent => match ent with | none => true | some (k, v) => v == 2 * (iePi.find? k).getD (0 : Int)) := by
      rw [mapK2Map_buckets_all]; congr 1; funext ent
      cases ent with
      | none => rfl
      | some p =>
        rcases p with ⟨k, v⟩
        have hf := mapK2Map_find? id id nk_arrayInt_hash nk_arrayInt_beq iePi k
        dsimp only [id] at hf ⊢; rw [hf]; cases iePi.find? k <;> rfl
    have hDel2 : (mapK2Map id id iePi).buckets.all (fun ent => match ent with | none => true | some (k, v) => ((mapK2Map id id id1).find? k).getD (0 : Int) == 2 * v) =
        iePi.buckets.all (fun ent => match ent with | none => true | some (k, v) => (id1.find? k).getD (0 : Int) == 2 * v) := by
      rw [mapK2Map_buckets_all]; congr 1; funext ent
      cases ent with
      | none => rfl
      | some p =>
        rcases p with ⟨k, v⟩
        have hf := mapK2Map_find? id id nk_arrayInt_hash nk_arrayInt_beq id1 k
        dsimp only [id] at hf ⊢; rw [hf]; cases id1.find? k <;> rfl
    erw [hAllZ trE302 ek2, hAllZ trV302 pb2, hAllZ id is1, hDel1, hDel2]
    have hIf : ∀ (c1 c2 : Bool) (a1 b1 a2 b2 : Bool), c1 = c2 → a1 = a2 → b1 = b2 →
        (if c1 then a1 else b1) = (if c2 then a2 else b2) := by
      intro _ _ _ _ _ _ hc ha hb; subst hc ha hb; rfl
    refine hIf _ _ _ _ _ _ (by
      apply congrArg Bool.not
      have hR1 := hRF
      have hR2 := hRB
      conv_rhs => erw [hR1]
      conv_rhs => dsimp (config := { etaStruct := .none }) only
      conv_rhs => erw [hR2]
      conv_rhs => dsimp (config := { etaStruct := .none }) only
      rfl) rfl ?_
    congr 1; funext gi
    have hgm : (gamMeta.map trGamMeta302).getD gi default = trGamMeta302 (gamMeta.getD gi default) :=
      array_map_getD trGamMeta302 gamMeta gi default
    have hSoSum : ∀ (fl : Array Nat),
        fl.foldl (fun acc fi =>
          let fsp := (st.fList.map trFSpecKey302).getD fi default
          fsp.gl.foldl (fun a2 x =>
            if x.2.1 != gi then a2
            else
              let cn := if x.1 == 0 then fsp.c0 else if x.1 == 1 then fsp.c1 else fsp.c2
              match cn.ek with
              | some ek => if ek.tag == 3 || ek.tag == 4 then a2 + x.2.2 else a2
              | none => a2) acc) (mkRat 0 1) =
        fl.foldl (fun acc fi =>
          let fsp := st.fList.getD fi default
          fsp.gl.foldl (fun a2 x =>
            if x.2.1 != gi then a2
            else
              let cn := if x.1 == 0 then fsp.c0 else if x.1 == 1 then fsp.c1 else fsp.c2
              match cn.ek with
              | some ek => if ek.tag == 3 || ek.tag == 4 then a2 + x.2.2 else a2
              | none => a2) acc) (mkRat 0 1) := by
      intro fl
      rw [← Array.foldl_toList, ← Array.foldl_toList]
      congr 1; funext acc fi
      have hfsp : (st.fList.map trFSpecKey302).getD fi default = trFSpecKey302 (st.fList.getD fi default) :=
        array_map_getD trFSpecKey302 st.fList fi default
      dsimp +zetaHave only; rw [hfsp]; dsimp only [trFSpecKey302]
      congr 1; funext a2 x; rcases x with ⟨sl, gi_, cf⟩
      dsimp only
      by_cases hg : (gi_ != gi) = true
      · simp [hg]
      · simp only [hg, Bool.false_eq_true, ↓reduceIte]
        have hCnTag : ∀ (c : NativeKernel.VoronoiK3B.Corner302),
            (match (trCorner302 c).ek with | some ek => if ek.tag == 3 || ek.tag == 4 then a2 + cf else a2 | none => a2) =
            (match c.ek with | some ek => if ek.tag == 3 || ek.tag == 4 then a2 + cf else a2 | none => a2) := by
          intro c; rcases c with ⟨_, ek, _, _, _⟩; cases ek <;> rfl
        split_ifs <;> exact hCnTag _
    have hZip : (p0.map trD2RawTrans).zipIdx = p0.zipIdx.map (fun (tr, idx) => (trD2RawTrans tr, idx)) := by
      have hGen : ∀ (xs : List NativeKernel.VoronoiK3B.D2RawTrans) (n : Nat),
          (xs.map trD2RawTrans).zipIdx n = (xs.zipIdx n).map (fun (tr, idx) => (trD2RawTrans tr, idx)) := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons x xs ih => intro n; simp [List.zipIdx_cons, ih]
      exact hGen p0 0
    have hBsG :
        allBs.foldl (fun (ga, ra) bId =>
          let bsp := (st.bList.map trBSpecKey302).getD bId default
          let ga' := bsp.gL.foldl (fun a (g_, cf) => if g_ == gi then a + cf else a) ga
          let ra1 := bsp.gf1i.foldl (fun a (g_, cf) => if g_ == gi then a + cf else a) ra
          let ra2 := bsp.gf1j.foldl (fun a (g_, cf) => if g_ == gi then a - cf else a) ra1
          (ga', ra2)) (mkRat 0 1, mkRat 0 1) =
        allBs.foldl (fun (ga, ra) bId =>
          let bsp := st.bList.getD bId default
          let ga' := bsp.gL.foldl (fun a (g_, cf) => if g_ == gi then a + cf else a) ga
          let ra1 := bsp.gf1i.foldl (fun a (g_, cf) => if g_ == gi then a + cf else a) ra
          let ra2 := bsp.gf1j.foldl (fun a (g_, cf) => if g_ == gi then a - cf else a) ra1
          (ga', ra2)) (mkRat 0 1, mkRat 0 1) := by
      congr 1; funext acc bId; rcases acc with ⟨ga, ra⟩
      have hbsp : (st.bList.map trBSpecKey302).getD bId default = trBSpecKey302 (st.bList.getD bId default) :=
        array_map_getD trBSpecKey302 st.bList bId default
      dsimp +zetaHave only; rw [hbsp]; rfl
    rw [hgm, hZip, List.foldl_map, List.all_map, hBsG]
    have hSoX := hSoSum fX.fs
    have hSoY := hSoSum fY.fs
    dsimp +zetaHave -iota -proj only at hSoX hSoY
    erw [hSoX, hSoY]
    have hP0Fold : ∀ (init : Rat × Rat × Bool),
        p0.zipIdx.foldl (fun (sx, sy, ok) (tr, idx) =>
          let sv := (trD2RawTrans tr).fs.foldl (fun acc fi =>
            let fsp := (st.fList.map trFSpecKey302).getD fi default
            fsp.gl.foldl (fun a2 (x : Nat × Nat × Rat) =>
              if x.2.1 != gi then a2
              else
                let cn := if x.1 == 0 then fsp.c0 else if x.1 == 1 then fsp.c1 else fsp.c2
                match cn.ek with
                | some ek => if ek.tag == 3 || ek.tag == 4 then a2 + x.2.2 else a2
                | none => a2) acc) (mkRat 0 1)
          if idx == 0 then (sx + sv, sy, ok)
          else if idx == a0 - 1 then (sx, sy + sv, ok)
          else (sx, sy, ok && sv.num == 0)) init =
        p0.zipIdx.foldl (fun (sx, sy, ok) (tr, idx) =>
          let sv := tr.fs.foldl (fun acc fi =>
            let fsp := st.fList.getD fi default
            fsp.gl.foldl (fun a2 (x : Nat × Nat × Rat) =>
              if x.2.1 != gi then a2
              else
                let cn := if x.1 == 0 then fsp.c0 else if x.1 == 1 then fsp.c1 else fsp.c2
                match cn.ek with
                | some ek => if ek.tag == 3 || ek.tag == 4 then a2 + x.2.2 else a2
                | none => a2) acc) (mkRat 0 1)
          if idx == 0 then (sx + sv, sy, ok)
          else if idx == a0 - 1 then (sx, sy + sv, ok)
          else (sx, sy, ok && sv.num == 0)) init := by
      intro init
      congr 1; funext acc x; rcases acc with ⟨sx, sy, ok⟩; rcases x with ⟨tr, idx⟩
      dsimp +zetaHave only [trD2RawTrans]; rw [hSoSum tr.fs]
    have hP1All :
        p1.all (fun tr =>
          ((trD2RawTrans tr).fs.foldl (fun acc fi =>
            let fsp := (st.fList.map trFSpecKey302).getD fi default
            fsp.gl.foldl (fun a2 (x : Nat × Nat × Rat) =>
              if x.2.1 != gi then a2
              else
                let cn := if x.1 == 0 then fsp.c0 else if x.1 == 1 then fsp.c1 else fsp.c2
                match cn.ek with
                | some ek => if ek.tag == 3 || ek.tag == 4 then a2 + x.2.2 else a2
                | none => a2) acc) (mkRat 0 1)).num == 0) =
        p1.all (fun tr =>
          (tr.fs.foldl (fun acc fi =>
            let fsp := st.fList.getD fi default
            fsp.gl.foldl (fun a2 (x : Nat × Nat × Rat) =>
              if x.2.1 != gi then a2
              else
                let cn := if x.1 == 0 then fsp.c0 else if x.1 == 1 then fsp.c1 else fsp.c2
                match cn.ek with
                | some ek => if ek.tag == 3 || ek.tag == 4 then a2 + x.2.2 else a2
                | none => a2) acc) (mkRat 0 1)).num == 0) := by
      congr 1; funext tr; dsimp only [trD2RawTrans]; rw [hSoSum tr.fs]
    dsimp +zetaHave -iota -proj only at hP0Fold hP1All
    erw [hP0Fold, hP1All]; rfl

theorem nk_buildAllBucketsByBi302_eq
    (cert : NativeKernel.VoronoiK3B.K302FullCert)
    (gamMeta : Array NativeKernel.VoronoiK3B.GamMeta302) (bktGams : Array (List Nat))
    (bi : Nat) (ba : Array NativeKernel.VoronoiK3B.D2BuiltBkt)
    (sx : NativeKernel.VoronoiK3B.D2BuilderState) (bktRangeByTid : Array (List Nat)) :
    DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.buildAllBucketsByBi302 (trK302FullCert cert) (gamMeta.map trGamMeta302)
      bktGams bi (ba.map trD2BuiltBkt) (trD2BuilderState sx) bktRangeByTid =
    (NativeKernel.VoronoiK3B.buildAllBucketsByBi302 cert gamMeta bktGams bi ba sx bktRangeByTid).map
      (fun (baF, sxF, brF) => (baF.map trD2BuiltBkt, trD2BuilderState sxF, brF)) := by
  have hGen : ∀ (k bi : Nat) (hk : cert.activeBkts.size - bi = k)
      (ba : Array NativeKernel.VoronoiK3B.D2BuiltBkt)
      (sx : NativeKernel.VoronoiK3B.D2BuilderState) (bktRangeByTid : Array (List Nat)),
      DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.buildAllBucketsByBi302 (trK302FullCert cert) (gamMeta.map trGamMeta302)
        bktGams bi (ba.map trD2BuiltBkt) (trD2BuilderState sx) bktRangeByTid =
      (NativeKernel.VoronoiK3B.buildAllBucketsByBi302 cert gamMeta bktGams bi ba sx bktRangeByTid).map
        (fun (baF, sxF, brF) => (baF.map trD2BuiltBkt, trD2BuilderState sxF, brF)) := by
    intro k
    induction k with
    | zero =>
      intro bi hk ba sx br
      have hge : ¬ bi < cert.activeBkts.size := by omega
      unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.buildAllBucketsByBi302 NativeKernel.VoronoiK3B.buildAllBucketsByBi302
      simp [trK302FullCert, hge]
    | succ k' ih =>
      intro bi hk ba sx br
      have hlt : bi < cert.activeBkts.size := by omega
      unfold DiskCovering.N30.Lower.Residual.Bridges.SectorDPOnline.buildAllBucketsByBi302 NativeKernel.VoronoiK3B.buildAllBucketsByBi302
      have hlt2 : bi < (trK302FullCert cert).activeBkts.size := by simp [trK302FullCert, hlt]
      simp (config := { etaStruct := .none }) only [hlt, hlt2, ↓reduceIte]
      have hbGet : (trK302FullCert cert).activeBkts.getD bi ⟨0, 0, 0, 0, 0, 0⟩ =
          trD2Bucket (cert.activeBkts.getD bi default) := by
        have hdef : trD2Bucket default = ⟨0, 0, 0, 0, 0, 0⟩ := rfl
        rw [← hdef]
        exact array_map_getD trD2Bucket cert.activeBkts bi default
      rw [hbGet]
      have hB1 := nk_buildOneBucket302_eq sx cert gamMeta (bktGams.getD bi []) bi
        (cert.activeBkts.getD bi default)
      rcases hbb : NativeKernel.VoronoiK3B.buildOneBucket302 sx cert gamMeta (bktGams.getD bi []) bi
          (cert.activeBkts.getD bi default) with ⟨bb, sx'⟩
      rw [hB1, hbb]; dsimp (config := { etaStruct := .none }) only
      rw [nk_auditBucketCons302_eq]
      cases NativeKernel.VoronoiK3B.auditBucketCons302 sx' gamMeta (bktGams.getD bi []) bb with
      | false => rfl
      | true =>
        simp (config := { etaStruct := .none }) only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Array.size_map, trK302FullCert]
        rw [← Array.map_push]
        exact ih (bi + 1) (by omega) (ba.push bb) sx' _
  exact hGen (cert.activeBkts.size - bi) bi rfl ba sx bktRangeByTid

end DiskCovering.N30.Lower.Residual.Bridges.NativeSectorDP
