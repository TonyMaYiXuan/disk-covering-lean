module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N30.Lower.NativeKernel
public import DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
import Mathlib.Tactic

@[expose] public section

/-!
Direct kernel-proved equivalence bridge between the compiled online-K2 cyclic
DP checker `DiskCovering.N30.Lower.NativeKernel.VoronoiK3.checkK301FullFromArray`
(invoked by the `CyclicFixedSkeletonDP.Part00..03` shards) and the verified bridge
`DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline`.

All theorems are parameterized universally over `CompactStream.Payload` (zero
inlined shard data) and over the single hypothesis record
`VoronoiK2OnlineUbSound` on `NativeKernel.VoronoiK2.evalFaceUpperOnline` and
`NativeKernel.VoronoiK2.evalBoundaryUpperOnline`.
-/

namespace DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Residual.Interface (Q0 ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction (ShellSites oooBoundaryEdges)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
  (BoundarySpec BoundaryDomain boundaryObj betaOfS)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (FaceSpec FaceDomain faceObj)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (AtScaleU30 GlobalDualWeights dualFaceWeight dualBoundaryWeight ownerPrev)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
  (FixedSkeletonDPCert checkDPSchemaMode checkFixedSkeletonDP evalTableTermsVec)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization
  (extractedShellWord PhysicalFaceBound PhysicalBndBound PhysicalTableTelescoping
   allTablePiAngleNum)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (CoreBlockCover extractCentralPatchData shellRing dihedralShellRing centralFaces)
open DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec
  (k301LocalCode k301LocalAt stepEarCarryG buildE1StepTrace buildK301CycleSteps
   WordMatchesDPFilter coreStepFaces coreStepBnd)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
  (OnlineK2Oracle K301FullCert K301FullMother K301FullItem K301ItemCertData
   K301ItemValid K301BundleValid decodeK301FullCert skel301WellFormed
   mkItem301Filter selectRawTermSpec RawEdge301 RawEdgeConsistent SameTransMeta
   rawEdgeToDPTransEdge dedupStepEdges301 dedupStepEdges301_dominates stepBndEdgeCount)


/-! ## Section 1: `VoronoiK2OnlineUbSound` & `OnlineK2Oracle` Instantiation -/

/-- Convert a formal `FaceSpec` to `NativeKernel.VoronoiK2.FaceSpec`. -/
@[inline] def toNKFaceSpec (sp : FaceSpec) :
    NativeKernel.VoronoiK2.FaceSpec :=
  { p0 := sp.p0, p1 := sp.p1, p2 := sp.p2
    l0 := sp.l0, l1 := sp.l1, l2 := sp.l2
    m0 := sp.m0, m1 := sp.m1, m2 := sp.m2
    ordered := sp.ordered }

/-- Convert a `NativeKernel.VoronoiK2.FaceSpec` to a formal `FaceSpec`. -/
@[inline] def ofNKFaceSpec
    (sp : NativeKernel.VoronoiK2.FaceSpec) : FaceSpec :=
  { p0 := sp.p0, p1 := sp.p1, p2 := sp.p2
    l0 := sp.l0, l1 := sp.l1, l2 := sp.l2
    m0 := sp.m0, m1 := sp.m1, m2 := sp.m2
    ordered := sp.ordered }

/-- Convert a formal `BoundarySpec` to `NativeKernel.VoronoiK2.BoundarySpec`. -/
@[inline] def toNKBoundarySpec (sp : BoundarySpec) :
    NativeKernel.VoronoiK2.BoundarySpec :=
  { qNum := sp.qNum, qDen := sp.qDen
    L := sp.L, pi := sp.pi, pj := sp.pj, lx := sp.lx, le := sp.le
    p1i := sp.p1i, p1j := sp.p1j, p2i := sp.p2i, p2j := sp.p2j
    wi := sp.wi, wj := sp.wj
    enforceLo := sp.enforceLo, cutMult := sp.cutMult, lMaxSq := sp.lMaxSq }

/-- Convert a `NativeKernel.VoronoiK2.BoundarySpec` to a formal `BoundarySpec`. -/
@[inline] def ofNKBoundarySpec
    (sp : NativeKernel.VoronoiK2.BoundarySpec) : BoundarySpec :=
  { qNum := sp.qNum, qDen := sp.qDen
    L := sp.L, pi := sp.pi, pj := sp.pj, lx := sp.lx, le := sp.le
    p1i := sp.p1i, p1j := sp.p1j, p2i := sp.p2i, p2j := sp.p2j
    wi := sp.wi, wj := sp.wj
    enforceLo := sp.enforceLo, cutMult := sp.cutMult, lMaxSq := sp.lMaxSq }

/-- Soundness contract for the concrete online upper-bound evaluators
`NativeKernel.VoronoiK2.evalFaceUpperOnline` and
`NativeKernel.VoronoiK2.evalBoundaryUpperOnline` at scale `S = 2^64`. -/
structure VoronoiK2OnlineUbSound : Prop where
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

/-- Instantiate `Bridges.CyclicDPOnline.OnlineK2Oracle` directly from
`VoronoiK2OnlineUbSound`. -/
def toOnlineK2Oracle (hSound : VoronoiK2OnlineUbSound) : OnlineK2Oracle where
  evalFaceUpper := fun sp tolRaw =>
    NativeKernel.VoronoiK2.evalFaceUpperOnline (toNKFaceSpec sp) tolRaw
  evalBndUpper := fun sp tolRaw =>
    NativeKernel.VoronoiK2.evalBoundaryUpperOnline (toNKBoundarySpec sp) tolRaw
  face_sound := fun sp tolRaw v fb hEval _ _ _ _ hDom =>
    hSound.face_sound (toNKFaceSpec sp) tolRaw v fb hEval hDom
  bnd_sound := fun sp tolRaw v fb hU hEval _ _ _ _ hDom =>
    hSound.bnd_sound (toNKBoundarySpec sp) tolRaw v fb hU hEval hDom

/-! ## Section 2: `IntStream` & `upperPiRat` Exact Equalities -/

private theorem nk_allIdxAux_eq (n i : Nat) (f : Nat → Bool) :
    NativeKernel.IntStream.allIdxAux n i f = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allIdxAux n i f := by
  induction hn : n - i generalizing i with
  | zero =>
    have hge : ¬(i < n) := by omega
    rw [NativeKernel.IntStream.allIdxAux, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allIdxAux]
    simp [hge]
  | succ k ih =>
    have hlt : i < n := by omega
    rw [NativeKernel.IntStream.allIdxAux, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allIdxAux]
    simp only [hlt, ↓reduceIte]
    cases f i
    · rfl
    · exact ih (i + 1) (by omega)

private theorem nk_allIdx_eq (n : Nat) (f : Nat → Bool) :
    NativeKernel.IntStream.allIdx n f = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allIdx n f :=
  nk_allIdxAux_eq n 0 f

private theorem nk_allArrayAux_eq {α : Type} (a : Array α) (i : Nat) (f : α → Bool) :
    NativeKernel.IntStream.allArrayAux a i f = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArrayAux a i f := by
  induction hn : a.size - i generalizing i with
  | zero =>
    have hge : ¬(i < a.size) := by omega
    rw [NativeKernel.IntStream.allArrayAux, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArrayAux]
    simp [hge]
  | succ k ih =>
    have hlt : i < a.size := by omega
    rw [NativeKernel.IntStream.allArrayAux, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArrayAux]
    simp only [hlt, ↓reduceDIte]
    cases f a[i]
    · rfl
    · exact ih (i + 1) (by omega)

private theorem nk_allArray_eq {α : Type} (a : Array α) (f : α → Bool) :
    NativeKernel.IntStream.allArray a f = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray a f :=
  nk_allArrayAux_eq a 0 f

private theorem nk_sumBoundIdxsAux_eq (bounds : Array Int) (idxs : Array Nat)
    (pos : Nat) (acc : Int) :
    NativeKernel.IntStream.sumBoundIdxsAux bounds idxs pos acc =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsAux bounds idxs pos acc := by
  induction hn : idxs.size - pos generalizing pos acc with
  | zero =>
    have hge : ¬(pos < idxs.size) := by omega
    rw [NativeKernel.IntStream.sumBoundIdxsAux, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsAux]
    simp [hge]
  | succ k ih =>
    have hlt : pos < idxs.size := by omega
    rw [NativeKernel.IntStream.sumBoundIdxsAux, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsAux]
    simp only [hlt, ↓reduceDIte]
    split_ifs
    · rfl
    · exact ih (pos + 1) _ (by omega)

private theorem nk_sumBoundIdxsArr_eq (bounds : Array Int) (idxs : Array Nat) :
    NativeKernel.IntStream.sumBoundIdxsArr bounds idxs =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsArr bounds idxs :=
  nk_sumBoundIdxsAux_eq bounds idxs 0 0

private theorem nk_readInt_eq (data : Array Int) (pos : Nat) :
    NativeKernel.IntStream.readInt data pos = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readInt data pos := rfl

private theorem nk_readNat_eq (data : Array Int) (pos : Nat) :
    NativeKernel.IntStream.readNat data pos = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNat data pos := rfl

private theorem nk_readBool_eq (data : Array Int) (pos : Nat) :
    NativeKernel.IntStream.readBool data pos = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readBool data pos := rfl

private theorem nk_readNatPair_eq (data : Array Int) (pos : Nat) :
    NativeKernel.IntStream.readNatPair data pos = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNatPair data pos := rfl

private theorem nk_readNatIntPair_eq (data : Array Int) (pos : Nat) :
    NativeKernel.IntStream.readNatIntPair data pos =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNatIntPair data pos := rfl

private theorem nk_readNatTriple_eq (data : Array Int) (pos : Nat) :
    NativeKernel.IntStream.readNatTriple data pos =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNatTriple data pos := rfl

private theorem nk_readArrayAux_map {α β : Type} (f : α → β)
    (r1 : Array Int → Nat → Option (α × Nat))
    (r2 : Array Int → Nat → Option (β × Nat))
    (hr : ∀ (d : Array Int) (p : Nat), r2 d p = (r1 d p).map (fun (x, p') => (f x, p')))
    (data : Array Int) :
    ∀ (rem pos : Nat) (acc : Array α),
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readArrayAux r2 data rem pos (acc.map f) =
        (NativeKernel.IntStream.readArrayAux r1 data rem pos acc).map
          (fun (arr, p') => (arr.map f, p')) := by
  intro rem
  induction rem with
  | zero => intro pos acc; rfl
  | succ rem ih =>
    intro pos acc
    simp only [NativeKernel.IntStream.readArrayAux, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readArrayAux, hr]
    cases h : r1 data pos with
    | none => rfl
    | some xp =>
      rcases xp with ⟨x, pos'⟩
      simp only [Option.map_some]
      have hpush : (acc.map f).push (f x) = (acc.push x).map f := by
        simp [Array.map_push]
      rw [hpush]
      exact ih pos' (acc.push x)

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
    have hemp : (Array.emptyWithCapacity (α := β) n) =
        (Array.emptyWithCapacity (α := α) n).map f := by
      apply Array.ext
      · simp
      · intro i hi _; simp at hi
    rw [hemp]
    exact nk_readArrayAux_map f r1 r2 hr data n p1 (Array.emptyWithCapacity n)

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
  rw [nk_readArray_eq r1 r2 hr]
  rfl

private theorem nk_readIntArray_eq (data : Array Int) (pos : Nat) :
    NativeKernel.IntStream.readIntArray data pos =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readIntArray data pos :=
  nk_readArray_eq _ _ (fun _ _ => rfl) data pos

private theorem nk_readNatArray_eq (data : Array Int) (pos : Nat) :
    NativeKernel.IntStream.readNatArray data pos =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNatArray data pos :=
  nk_readArray_eq _ _ (fun _ _ => rfl) data pos

private theorem nk_fdivS_eq (a : Int) :
    NativeKernel.VoronoiK2.fdivS a =
      DiskCovering.N30.Lower.Exact.FixedInterval.fdivPos a S := by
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

private theorem nk_cdivS_eq (a : Int) :
    NativeKernel.VoronoiK2.cdivS a =
      DiskCovering.N30.Lower.Exact.FixedInterval.cdivPos a S := by
  unfold NativeKernel.VoronoiK2.cdivS DiskCovering.N30.Lower.Exact.FixedInterval.cdivPos
  rw [nk_fdivS_eq]
  rfl

private theorem fdivPos_le_cdivPos (a d : Int) (hd : 0 < d) :
    a / d ≤ -((-a) / d) := by
  have h1 := Int.mul_ediv_add_emod a d
  have h2 := Int.mul_ediv_add_emod (-a) d
  have h3 := Int.emod_nonneg a (by omega : d ≠ 0)
  have h4 := Int.emod_nonneg (-a) (by omega : d ≠ 0)
  have h5 := Int.emod_lt_of_pos a hd
  have h6 := Int.emod_lt_of_pos (-a) hd
  nlinarith

private theorem nk_upperPiRat_eq (num den : Int) :
    NativeKernel.VoronoiK2.upperPiRat num den =
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.upperPiRat num den := by
  unfold NativeKernel.VoronoiK2.upperPiRat DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.upperPiRat
  unfold NativeKernel.VoronoiK2.FixedIv.mul DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.mul
  have hofLo :
      (NativeKernel.VoronoiK2.FixedIv.ofFrac num den).lo =
        (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofFrac num den).lo := by
    unfold NativeKernel.VoronoiK2.FixedIv.ofFrac DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofFrac
    split_ifs <;> rfl
  have hofHi :
      (NativeKernel.VoronoiK2.FixedIv.ofFrac num den).hi =
        (DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofFrac num den).hi := by
    unfold NativeKernel.VoronoiK2.FixedIv.ofFrac DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv.ofFrac
    split_ifs <;> rfl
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

/-! ## Section 3: Generic `K2Map` & `K2Memo` Structural Transport -/

private theorem array_map_getD {α β : Type} (f : α → β) (a : Array α) (i : Nat) (d : α) :
    (a.map f).getD i (f d) = f (a.getD i d) := by
  by_cases hi : i < a.size
  · have hi' : i < (a.map f).size := by simpa using hi
    rw [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.array_getD_eq_getElem (a.map f) hi', DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.array_getD_eq_getElem a hi, Array.getElem_map]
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

private def mapK2Map {α₁ α₂ β₁ β₂ : Type} (f : α₁ → α₂) (g : β₁ → β₂)
    (m : NativeKernel.VoronoiK2.K2Map α₁ β₁) : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map α₂ β₂ :=
  ⟨m.buckets.map (Option.map fun (k, v) => (f k, g v)), m.size⟩

private theorem mapK2Map_empty {α₁ α₂ β₁ β₂ : Type} (f : α₁ → α₂) (g : β₁ → β₂) (cap : Nat) :
    mapK2Map f g (NativeKernel.VoronoiK2.K2Map.empty cap) =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty cap := by
  unfold mapK2Map NativeKernel.VoronoiK2.K2Map.empty DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty
  simp [Array.map_replicate]

private theorem mapK2Map_findAux {α₁ α₂ β₁ β₂ : Type}
    [NativeKernel.VoronoiK2.K2Key α₁] [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key α₂]
    (f : α₁ → α₂) (g : β₁ → β₂)
    (hbeq : ∀ a b : α₁, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key.beqK (f a) (f b) =
      NativeKernel.VoronoiK2.K2Key.beqK a b)
    (bkts : Array (Option (α₁ × β₁))) (k : α₁) :
    ∀ (rem idx : Nat),
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.findAux (bkts.map (Option.map fun (k', v') => (f k', g v'))) (f k) rem idx =
        (NativeKernel.VoronoiK2.K2Map.findAux bkts k rem idx).map g := by
  intro rem
  induction rem with
  | zero => intro idx; rfl
  | succ rem ih =>
    intro idx
    unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.findAux NativeKernel.VoronoiK2.K2Map.findAux
    have hget : (bkts.map (Option.map fun (k', v') => (f k', g v'))).getD idx none =
        (bkts.getD idx none).map (fun (k', v') => (f k', g v')) :=
      array_map_getD (Option.map fun (k', v') => (f k', g v')) bkts idx none
    rw [hget]
    cases bkts.getD idx none with
    | none => rfl
    | some kv =>
      rcases kv with ⟨k', v'⟩
      dsimp only [Option.map_some]
      rw [hbeq]
      cases NativeKernel.VoronoiK2.K2Key.beqK k' k with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Array.size_map]
        exact ih _

private theorem mapK2Map_find? {α₁ α₂ β₁ β₂ : Type}
    [NativeKernel.VoronoiK2.K2Key α₁] [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key α₂]
    (f : α₁ → α₂) (g : β₁ → β₂)
    (hhash : ∀ a : α₁, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key.hashK (f a) =
      NativeKernel.VoronoiK2.K2Key.hashK a)
    (hbeq : ∀ a b : α₁, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key.beqK (f a) (f b) =
      NativeKernel.VoronoiK2.K2Key.beqK a b)
    (m : NativeKernel.VoronoiK2.K2Map α₁ β₁) (k : α₁) :
    (mapK2Map f g m).find? (f k) = (m.find? k).map g := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.find? NativeKernel.VoronoiK2.K2Map.find? mapK2Map
  simp only [Array.size_map, hhash]
  split_ifs
  · rfl
  · exact mapK2Map_findAux f g hbeq m.buckets k m.buckets.size _

private theorem mapK2Map_putRawAux {α₁ α₂ β₁ β₂ : Type}
    [NativeKernel.VoronoiK2.K2Key α₁] [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key α₂]
    (f : α₁ → α₂) (g : β₁ → β₂)
    (hbeq : ∀ a b : α₁, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key.beqK (f a) (f b) =
      NativeKernel.VoronoiK2.K2Key.beqK a b)
    (bkts : Array (Option (α₁ × β₁))) (k : α₁) (v : β₁) :
    ∀ (rem idx : Nat),
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.putRawAux (bkts.map (Option.map fun (k', v') => (f k', g v'))) (f k) (g v) rem idx =
        let res := NativeKernel.VoronoiK2.K2Map.putRawAux bkts k v rem idx
        (res.1.map (Option.map fun (k', v') => (f k', g v')), res.2) := by
  intro rem
  induction rem with
  | zero => intro idx; rfl
  | succ rem ih =>
    intro idx
    unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.putRawAux NativeKernel.VoronoiK2.K2Map.putRawAux
    have hget : (bkts.map (Option.map fun (k', v') => (f k', g v'))).getD idx none =
        (bkts.getD idx none).map (fun (k', v') => (f k', g v')) :=
      array_map_getD (Option.map fun (k', v') => (f k', g v')) bkts idx none
    rw [hget]
    cases bkts.getD idx none with
    | none =>
      dsimp only [Option.map_none]
      have hset := array_map_set! (Option.map fun (k', v') => (f k', g v')) bkts idx (some (k, v))
      exact Prod.ext hset.symm rfl
    | some kv =>
      rcases kv with ⟨k', v'⟩
      dsimp only [Option.map_some]
      rw [hbeq]
      cases NativeKernel.VoronoiK2.K2Key.beqK k' k with
      | true =>
        simp only [↓reduceIte]
        have hset := array_map_set! (Option.map fun (k', v') => (f k', g v')) bkts idx (some (k, v))
        exact Prod.ext hset.symm rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Array.size_map]
        exact ih _

private theorem mapK2Map_rehash {α₁ α₂ β₁ β₂ : Type}
    [NativeKernel.VoronoiK2.K2Key α₁] [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key α₂]
    (f : α₁ → α₂) (g : β₁ → β₂)
    (hhash : ∀ a : α₁, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key.hashK (f a) =
      NativeKernel.VoronoiK2.K2Key.hashK a)
    (hbeq : ∀ a b : α₁, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key.beqK (f a) (f b) =
      NativeKernel.VoronoiK2.K2Key.beqK a b)
    (m : NativeKernel.VoronoiK2.K2Map α₁ β₁) (newCap : Nat) :
    mapK2Map f g (m.rehash newCap) = (mapK2Map f g m).rehash newCap := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.rehash NativeKernel.VoronoiK2.K2Map.rehash mapK2Map
  dsimp only
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
  suffices hL : ∀ (L : List (Option (α₁ × β₁))) (acc : Array (Option (α₁ × β₁))) (cnt : Nat),
      L.foldl (fun (a, c) ent =>
        match Option.map (fun (k, v) => (f k, g v)) ent with
        | none => (a, c)
        | some (k, v) =>
          let idx := (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key.hashK k % newCap.toUInt64).toNat
          let (a', added) := DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.putRawAux a k v newCap idx
          (a', if added then c + 1 else c))
        (acc.map (Option.map fun (k, v) => (f k, g v)), cnt) =
      let res := L.foldl (fun (a, c) ent =>
        match ent with
        | none => (a, c)
        | some (k, v) =>
          let idx := (NativeKernel.VoronoiK2.K2Key.hashK k % newCap.toUInt64).toNat
          let (a', added) := NativeKernel.VoronoiK2.K2Map.putRawAux a k v newCap idx
          (a', if added then c + 1 else c)) (acc, cnt)
      (res.1.map (Option.map fun (k, v) => (f k, g v)), res.2) by
    have h0 := hL m.buckets.toList (Array.replicate newCap none) 0
    have hrep : (Array.replicate newCap (none : Option (α₂ × β₂))) =
        (Array.replicate newCap (none : Option (α₁ × β₁))).map
          (Option.map fun (k, v) => (f k, g v)) := by
      simp [Array.map_replicate]
    rw [hrep]
    have h1 := congrArg (fun p : Array (Option (α₂ × β₂)) × Nat =>
        (⟨p.1, p.2⟩ : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map α₂ β₂)) h0
    exact h1.symm
  intro L
  induction L with
  | nil => intro acc cnt; rfl
  | cons hd tl ih =>
    intro acc cnt
    cases hd with
    | none => exact ih acc cnt
    | some kv =>
      rcases kv with ⟨k, v⟩
      simp only [List.foldl_cons, Option.map_some, hhash]
      rw [mapK2Map_putRawAux f g hbeq acc k v newCap _]
      exact ih _ _

private theorem mapK2Map_insert {α₁ α₂ β₁ β₂ : Type}
    [NativeKernel.VoronoiK2.K2Key α₁] [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key α₂]
    (f : α₁ → α₂) (g : β₁ → β₂)
    (hhash : ∀ a : α₁, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key.hashK (f a) =
      NativeKernel.VoronoiK2.K2Key.hashK a)
    (hbeq : ∀ a b : α₁, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key.beqK (f a) (f b) =
      NativeKernel.VoronoiK2.K2Key.beqK a b)
    (m : NativeKernel.VoronoiK2.K2Map α₁ β₁) (k : α₁) (v : β₁) :
    mapK2Map f g (m.insert k v) = (mapK2Map f g m).insert (f k) (g v) := by
  unfold NativeKernel.VoronoiK2.K2Map.insert DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.insert
  have hsz : (mapK2Map f g m).buckets.size = m.buckets.size := by simp [mapK2Map]
  have hsz2 : (mapK2Map f g m).size = m.size := rfl
  have hm' : mapK2Map f g
      (if m.size * 2 + 1 ≥ m.buckets.size then m.rehash (max 32 (m.buckets.size * 2)) else m) =
      if (mapK2Map f g m).size * 2 + 1 ≥ (mapK2Map f g m).buckets.size then
        (mapK2Map f g m).rehash (max 32 ((mapK2Map f g m).buckets.size * 2))
      else mapK2Map f g m := by
    rw [hsz, hsz2]
    split_ifs
    · exact mapK2Map_rehash f g hhash hbeq m _
    · rfl
  dsimp only
  rw [← hm']
  set m1 := if m.size * 2 + 1 ≥ m.buckets.size then m.rehash (max 32 (m.buckets.size * 2)) else m
  dsimp only [mapK2Map]
  simp only [Array.size_map, hhash]
  rw [mapK2Map_putRawAux f g hbeq m1.buckets k v m1.buckets.size _]

private theorem mapK2Map_insert_id {α₁ α₂ β : Type}
    [NativeKernel.VoronoiK2.K2Key α₁] [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key α₂]
    (f : α₁ → α₂)
    (hhash : ∀ a : α₁, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key.hashK (f a) =
      NativeKernel.VoronoiK2.K2Key.hashK a)
    (hbeq : ∀ a b : α₁, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key.beqK (f a) (f b) =
      NativeKernel.VoronoiK2.K2Key.beqK a b)
    (m : NativeKernel.VoronoiK2.K2Map α₁ β) (k : α₁) (v : β) :
    mapK2Map f id (m.insert k v) = (mapK2Map f id m).insert (f k) v :=
  mapK2Map_insert f id hhash hbeq m k v

private theorem mapK2Map_find?_keyId {α β₁ β₂ : Type}
    [NativeKernel.VoronoiK2.K2Key α] [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key α]
    (g : β₁ → β₂)
    (hhash : ∀ a : α, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key.hashK a =
      NativeKernel.VoronoiK2.K2Key.hashK a)
    (hbeq : ∀ a b : α, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key.beqK a b =
      NativeKernel.VoronoiK2.K2Key.beqK a b)
    (m : NativeKernel.VoronoiK2.K2Map α β₁) (k : α) :
    (mapK2Map id g m).find? k = (m.find? k).map g :=
  mapK2Map_find? id g hhash hbeq m k

private theorem mapK2Map_insert_keyId {α β₁ β₂ : Type}
    [NativeKernel.VoronoiK2.K2Key α] [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key α]
    (g : β₁ → β₂)
    (hhash : ∀ a : α, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key.hashK a =
      NativeKernel.VoronoiK2.K2Key.hashK a)
    (hbeq : ∀ a b : α, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key.beqK a b =
      NativeKernel.VoronoiK2.K2Key.beqK a b)
    (m : NativeKernel.VoronoiK2.K2Map α β₁) (k : α) (v : β₁) :
    mapK2Map id g (m.insert k v) = (mapK2Map id g m).insert k (g v) :=
  mapK2Map_insert id g hhash hbeq m k v

private def trFaceKey (k : NativeKernel.VoronoiK2.FaceKey) : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.FaceKey :=
  ⟨k.den, k.p0, k.l0, k.m0, k.p1, k.l1, k.m1, k.p2, k.l2, k.m2⟩

private def trBndKeyInt (k : NativeKernel.VoronoiK2.BndKeyInt) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.BndKeyInt :=
  ⟨k.den, k.L, k.pi, k.pj, k.lx, k.le, k.p1i, k.p1j, k.p2i, k.p2j, k.wi, k.wj, k.isCut⟩

private def trK2Stats (s : NativeKernel.VoronoiK2.K2Stats) : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Stats :=
  ⟨s.faceTot, s.faceMiss, s.ordTot, s.ordMiss, s.adjTot, s.adjMiss,
   s.cutTot, s.cutMiss, s.s64Fallbacks⟩

private def trK2Memo (m : NativeKernel.VoronoiK2.K2Memo) : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Memo :=
  ⟨mapK2Map trFaceKey id m.faces, mapK2Map trBndKeyInt id m.bndsInt, trK2Stats m.stats⟩

private theorem nk_mix64_eq (x : UInt64) :
    NativeKernel.VoronoiK2.mix64 x = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mix64 x := rfl

private theorem nk_hashInt64Mix_eq (h : UInt64) (z : Int) :
    NativeKernel.VoronoiK2.hashInt64Mix h z = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix h z := rfl

private theorem trFaceKey_hash (k : NativeKernel.VoronoiK2.FaceKey) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key.hashK (trFaceKey k) =
      NativeKernel.VoronoiK2.K2Key.hashK k := by
  change (let h := DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix 14695981039346656037 k.den
    let h := DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix h k.p0) k.l0) k.m0
    let h := DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix h k.p1) k.l1) k.m1
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix h k.p2) k.l2) k.m2) = _
  simp only [← nk_hashInt64Mix_eq]
  rfl

private theorem trFaceKey_beq (a b : NativeKernel.VoronoiK2.FaceKey) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key.beqK (trFaceKey a) (trFaceKey b) =
      NativeKernel.VoronoiK2.K2Key.beqK a b := by
  cases a; cases b; rfl

private theorem trBndKeyInt_hash (k : NativeKernel.VoronoiK2.BndKeyInt) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key.hashK (trBndKeyInt k) =
      NativeKernel.VoronoiK2.K2Key.hashK k := by
  change (let h := DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix 14695981039346656037 k.den
    let h := DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix h k.L) k.pi) k.pj
    let h := DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix h k.lx) k.le) k.p1i
    let h := DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix h k.p1j) k.p2i) k.p2j
    let h := DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix h k.wi) k.wj
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mix64 (h ^^^ (if k.isCut then 1 else 0))) = _
  simp only [← nk_hashInt64Mix_eq, ← nk_mix64_eq]
  rfl

private theorem trBndKeyInt_beq (a b : NativeKernel.VoronoiK2.BndKeyInt) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key.beqK (trBndKeyInt a) (trBndKeyInt b) =
      NativeKernel.VoronoiK2.K2Key.beqK a b := by
  cases a; cases b; rfl

private theorem nk_arrayInt_hash (a : Array Int) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key.hashK a = NativeKernel.VoronoiK2.K2Key.hashK a := by
  change a.foldl DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix 14695981039346656037 =
    a.foldl NativeKernel.VoronoiK2.hashInt64Mix 14695981039346656037
  have hf : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix = NativeKernel.VoronoiK2.hashInt64Mix := by
    funext h z; exact (nk_hashInt64Mix_eq h z).symm
  rw [hf]

private theorem nk_arrayInt_beq (a b : Array Int) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key.beqK a b = NativeKernel.VoronoiK2.K2Key.beqK a b := by
  change (a.size == b.size && DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allIdx a.size fun i => a.getD i 0 == b.getD i 0) =
    (a.size == b.size &&
      NativeKernel.IntStream.allIdx a.size fun i => a.getD i 0 == b.getD i 0)
  rw [nk_allIdx_eq]

private theorem trK2Memo_empty (fCap bCap : Nat) :
    trK2Memo (NativeKernel.VoronoiK2.K2Memo.empty fCap bCap) =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Memo.empty fCap bCap := by
  unfold trK2Memo NativeKernel.VoronoiK2.K2Memo.empty DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Memo.empty
  rw [mapK2Map_empty, mapK2Map_empty]
  rfl

private theorem nk_getOrEvalFace_eq (hSound : VoronoiK2OnlineUbSound)
    (memo : NativeKernel.VoronoiK2.K2Memo)
    (k : NativeKernel.VoronoiK2.FaceKey) (tolRaw : Int) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Memo.getOrEvalFace (toOnlineK2Oracle hSound) (trK2Memo memo) (trFaceKey k) tolRaw =
      (memo.getOrEvalFace k tolRaw).map (fun (v, m') => (v, trK2Memo m')) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Memo.getOrEvalFace NativeKernel.VoronoiK2.K2Memo.getOrEvalFace
  dsimp only [trK2Memo, toOnlineK2Oracle]
  rw [mapK2Map_find? trFaceKey id trFaceKey_hash trFaceKey_beq memo.faces k]
  cases memo.faces.find? k with
  | some v => rfl
  | none =>
    dsimp only [Option.map_none]
    have hsp : toNKFaceSpec (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.faceSpecOfKey (trFaceKey k)) =
        NativeKernel.VoronoiK2.faceSpecOfKey k := rfl
    rw [hsp]
    cases NativeKernel.VoronoiK2.evalFaceUpperOnline
        (NativeKernel.VoronoiK2.faceSpecOfKey k) tolRaw with
    | none => rfl
    | some vfb =>
      rcases vfb with ⟨v, fb⟩
      dsimp only [Option.map_some]
      rw [← mapK2Map_insert_id trFaceKey trFaceKey_hash trFaceKey_beq]
      rfl

private theorem nk_getOrEvalBndInt_eq (hSound : VoronoiK2OnlineUbSound)
    (memo : NativeKernel.VoronoiK2.K2Memo) (uNum uDen : Int)
    (k : NativeKernel.VoronoiK2.BndKeyInt) (tolOrd tolCut : Int) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Memo.getOrEvalBndInt (toOnlineK2Oracle hSound) (trK2Memo memo) uNum uDen
        (trBndKeyInt k) tolOrd tolCut =
      (memo.getOrEvalBndInt uNum uDen k tolOrd tolCut).map (fun (v, m') => (v, trK2Memo m')) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Memo.getOrEvalBndInt
    NativeKernel.VoronoiK2.K2Memo.getOrEvalBndInt
  dsimp only [trK2Memo, toOnlineK2Oracle]
  rw [mapK2Map_find? trBndKeyInt id trBndKeyInt_hash trBndKeyInt_beq memo.bndsInt k]
  cases memo.bndsInt.find? k with
  | some v =>
    dsimp only [Option.map_some, id, trBndKeyInt]
    by_cases hc : k.isCut = true
    · simp only [hc, ↓reduceIte]; rfl
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
      by_cases ha : (k.wi != 0 || k.wj != 0) = true
      · simp only [ha, ↓reduceIte]; rfl
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]; rfl
  | none =>
    dsimp only [Option.map_none]
    have hsp : toNKBoundarySpec (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.bndSpecOfIntKey uNum uDen (trBndKeyInt k)) =
        NativeKernel.VoronoiK2.bndSpecOfIntKey uNum uDen k := rfl
    have htol : (if (trBndKeyInt k).isCut || (!(trBndKeyInt k).isCut &&
        ((trBndKeyInt k).wi != 0 || (trBndKeyInt k).wj != 0)) then tolCut else tolOrd) =
        (if k.isCut || (!k.isCut && (k.wi != 0 || k.wj != 0)) then tolCut else tolOrd) := rfl
    rw [hsp, htol]
    cases NativeKernel.VoronoiK2.evalBoundaryUpperOnline
        (NativeKernel.VoronoiK2.bndSpecOfIntKey uNum uDen k)
        (if k.isCut || (!k.isCut && (k.wi != 0 || k.wj != 0)) then tolCut else tolOrd) with
    | none => rfl
    | some vfb =>
      rcases vfb with ⟨v, fb⟩
      dsimp only [Option.map_some]
      rw [← mapK2Map_insert_id trBndKeyInt trBndKeyInt_hash trBndKeyInt_beq]
      dsimp only [trBndKeyInt]
      by_cases hc : k.isCut = true
      · simp only [hc, ↓reduceIte]; rfl
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
        by_cases ha : (k.wi != 0 || k.wj != 0) = true
        · simp only [ha, ↓reduceIte]; rfl
        · simp only [ha, Bool.false_eq_true, ↓reduceIte]; rfl

/-! ## Section 4: `checkFixedSkeletonDPBucketed` Structural Transport -/

private def trPsiMode :
    NativeKernel.VoronoiK3.PsiMode → DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.PsiMode
  | .off => .off
  | .cutEp => .cutEp

private def trMotherPriceTable
    (m : NativeKernel.VoronoiK3.MotherPriceTable) : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.MotherPriceTable :=
  ⟨m.L, m.p, m.lx, m.le, m.p1, m.p2, m.psi⟩

private def trPriceTableDiff
    (d : NativeKernel.VoronoiK3.PriceTableDiff) : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.PriceTableDiff :=
  ⟨d.dL, d.dp, d.dlx, d.dle, d.dp1, d.dp2, d.dpsi⟩

private def trPriceTable
    (t : NativeKernel.VoronoiK3.PriceTable) : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.PriceTable :=
  ⟨t.L, t.p, t.lx, t.le, t.p1, t.p2, t.psi⟩

private def trSchema301Mode :
    NativeKernel.VoronoiK3.Schema301Mode → DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.Schema301Mode
  | .oPort => .oPort
  | .pos => .pos

private def trRegimeKind :
    NativeKernel.VoronoiK3.RegimeKind → DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.RegimeKind
  | .all => .all
  | .bh => .bh
  | .z => .z

private def trDPSchemaMode :
    NativeKernel.VoronoiK3.DPSchemaMode → DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.DPSchemaMode
  | .schema301 m cSS c2 e1 pm no00 gb => .schema301 (trSchema301Mode m) cSS c2 e1 (trPsiMode pm) no00 gb
  | .k3Engine0 rk d => .k3Engine0 (trRegimeKind rk) d
  | .k3Engine3 rk d => .k3Engine3 (trRegimeKind rk) d

private def trDPFilterSpec
    (s : NativeKernel.VoronoiK3.DPFilterSpec) : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.DPFilterSpec :=
  { K := s.K, B0 := s.B0, gLo := s.gLo, gHi := s.gHi, gMaxTip := s.gMaxTip,
    c2Flag := s.c2Flag, e1Flag := s.e1Flag, psiMode := trPsiMode s.psiMode,
    posLo := s.posLo, posHi := s.posHi, isOrd := s.isOrd,
    earFu := s.earFu, earFm := s.earFm,
    reqHasZero := s.reqHasZero, reqDegS5 := s.reqDegS5, reqNonportZ := s.reqNonportZ,
    reqMaxG2 := s.reqMaxG2, reqNoOrd00 := s.reqNoOrd00, reqNoOrd000 := s.reqNoOrd000,
    exclWords := s.exclWords }

private def trDPState
    (s : NativeKernel.VoronoiK3.DPState) : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.DPState :=
  { localState := s.localState, bSum := s.bSum, e1Used := s.e1Used, e1Prox := s.e1Prox,
    capUsed := s.capUsed, earCarryG := s.earCarryG, hasZero := s.hasZero,
    hasDegS5 := s.hasDegS5, hasNonportZ := s.hasNonportZ, hasGGe3 := s.hasGGe3,
    ordRun := s.ordRun, leadOrdRun := s.leadOrdRun, allOrdZero := s.allOrdZero,
    hasOrd00 := s.hasOrd00, hasOrd000 := s.hasOrd000, exclMask := s.exclMask }

private theorem trDPState_inj {a b : NativeKernel.VoronoiK3.DPState}
    (h : trDPState a = trDPState b) : a = b := by
  cases a; cases b
  simp only [trDPState, DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.DPState.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

private theorem trDPState_beq (a b : NativeKernel.VoronoiK3.DPState) :
    (trDPState a == trDPState b) = (a == b) := by
  cases h : (a == b)
  · simp only [beq_eq_false_iff_ne] at h ⊢
    intro heq; exact h (trDPState_inj heq)
  · simp only [beq_iff_eq] at h ⊢
    rw [h]

def trTableTermSpec
    (t : NativeKernel.VoronoiK3.TableTermSpec) : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.TableTermSpec :=
  ⟨t.faceIdxs, t.bndIdxs, t.piAngleNum⟩

def trDPTransEdge
    (e : NativeKernel.VoronoiK3.DPTransEdge) : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.DPTransEdge :=
  { srcLocal := e.srcLocal, dstLocal := e.dstLocal, gCur := e.gCur, gNext := e.gNext,
    srcE1Used := e.srcE1Used, srcE1Prox := e.srcE1Prox,
    dstE1Used := e.dstE1Used, dstE1Prox := e.dstE1Prox,
    isCutStep := e.isCutStep, isCapStep := e.isCapStep, capBAdd := e.capBAdd,
    earCarryG := e.earCarryG, tableTerms := e.tableTerms.map trTableTermSpec }

private def trFixedSkeletonDPCert
    (c : NativeKernel.VoronoiK3.FixedSkeletonDPCert) :
    FixedSkeletonDPCert :=
  { schemaMode := trDPSchemaMode c.schemaMode, nTarget := c.nTarget, BFull := c.BFull,
    K := c.K, d := c.d, den := c.den, kTables := c.kTables,
    filter := trDPFilterSpec c.filter, startStates := c.startStates,
    motherTables := c.motherTables.map trMotherPriceTable,
    tableDiffs := c.tableDiffs.map fun (mid, diff) => (mid, trPriceTableDiff diff),
    faceBounds := c.faceBounds, bndBounds := c.bndBounds,
    fixedTerms := c.fixedTerms.map trTableTermSpec,
    stepEdges := c.stepEdges.map (fun arr => arr.map trDPTransEdge) }

private theorem nk_applySparseDeltaAux_eq (seen : List Nat) (cur : Array Int)
    (deltas : List (Nat × Int)) :
    NativeKernel.VoronoiK3.applySparseDeltaAux seen cur deltas =
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.applySparseDeltaAux seen cur deltas := by
  induction deltas generalizing seen cur with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨idx, val⟩
    unfold NativeKernel.VoronoiK3.applySparseDeltaAux DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.applySparseDeltaAux
    dsimp only
    split_ifs
    · rfl
    · exact ih (idx :: seen) _

private theorem nk_applySparseDelta_eq (base : Array Int) (deltas : List (Nat × Int)) :
    NativeKernel.VoronoiK3.applySparseDelta base deltas =
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.applySparseDelta base deltas :=
  nk_applySparseDeltaAux_eq [] base deltas

private theorem nk_checkPsiModeShape_eq
    (pm : NativeKernel.VoronoiK3.PsiMode)
    (m : NativeKernel.VoronoiK3.MotherPriceTable)
    (d : NativeKernel.VoronoiK3.PriceTableDiff) :
    NativeKernel.VoronoiK3.checkPsiModeShape pm m d =
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkPsiModeShape (trPsiMode pm) (trMotherPriceTable m) (trPriceTableDiff d) := by
  cases pm <;> rfl

private theorem list_all_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.all_cons, h hd List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem nk_resolvePriceTable_eq
    (pm : NativeKernel.VoronoiK3.PsiMode)
    (m : NativeKernel.VoronoiK3.MotherPriceTable)
    (d : NativeKernel.VoronoiK3.PriceTableDiff) :
    DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.resolvePriceTable (trPsiMode pm) (trMotherPriceTable m) (trPriceTableDiff d) =
      (NativeKernel.VoronoiK3.resolvePriceTable pm m d).map trPriceTable := by
  unfold DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.resolvePriceTable NativeKernel.VoronoiK3.resolvePriceTable
  rw [← nk_checkPsiModeShape_eq]
  by_cases h : NativeKernel.VoronoiK3.checkPsiModeShape pm m d = true
  · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      trMotherPriceTable, trPriceTableDiff, ← nk_applySparseDelta_eq]
    by_cases hsz : (m.lx.size != m.le.size || m.p1.size != m.p2.size) = true
    · simp only [hsz, ↓reduceIte]; rfl
    · simp only [hsz, Bool.false_eq_true, ↓reduceIte]
      cases NativeKernel.VoronoiK3.applySparseDelta m.p d.dp with | none => rfl | some _ =>
      cases NativeKernel.VoronoiK3.applySparseDelta m.lx d.dlx with | none => rfl | some _ =>
      cases NativeKernel.VoronoiK3.applySparseDelta m.le d.dle with | none => rfl | some _ =>
      cases NativeKernel.VoronoiK3.applySparseDelta m.p1 d.dp1 with | none => rfl | some _ =>
      cases NativeKernel.VoronoiK3.applySparseDelta m.p2 d.dp2 with | none => rfl | some _ =>
      cases NativeKernel.VoronoiK3.applySparseDelta m.psi d.dpsi with | none => rfl | some _ => rfl
  · simp only [h, Bool.not_false, ↓reduceIte, trMotherPriceTable]; split_ifs <;> rfl

private theorem nk_validateGBoundsAux_eq (K gLo gmc gmt : Nat) (earTips seen : List Nat)
    (gb : List (Nat × Nat × Nat)) :
    NativeKernel.VoronoiK3.validateGBoundsAux K gLo gmc gmt earTips seen gb =
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validateGBoundsAux K gLo gmc gmt earTips seen gb := by
  induction gb generalizing seen with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨idx, lo, hi⟩
    unfold NativeKernel.VoronoiK3.validateGBoundsAux DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validateGBoundsAux
    dsimp only
    rw [ih (idx :: seen)]

private theorem nk_checkDPSchemaMode_eq
    (cert : NativeKernel.VoronoiK3.FixedSkeletonDPCert) :
    NativeKernel.VoronoiK3.checkDPSchemaMode cert =
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkDPSchemaMode (trFixedSkeletonDPCert cert) := by
  unfold NativeKernel.VoronoiK3.checkDPSchemaMode DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkDPSchemaMode
  dsimp only [trFixedSkeletonDPCert, trDPFilterSpec]
  simp only [Array.size_map]
  cases cert.schemaMode with
  | schema301 mode cSS c2 e1 pm no00 gb =>
    have hpm : (trPsiMode cert.filter.psiMode == trPsiMode pm) = (cert.filter.psiMode == pm) := by
      cases cert.filter.psiMode <;> cases pm <;> rfl
    have hpmOff : (trPsiMode pm == DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.PsiMode.off) =
        (pm == NativeKernel.VoronoiK3.PsiMode.off) := by
      cases pm <;> rfl
    have hgb : NativeKernel.VoronoiK3.validateGBounds
        cert.K cert.filter.gLo cert.filter.gHi cert.filter.gMaxTip cert.filter.earFm gb =
        DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validateGBounds
        cert.K cert.filter.gLo cert.filter.gHi cert.filter.gMaxTip cert.filter.earFm gb :=
      nk_validateGBoundsAux_eq _ _ _ _ _ [] gb
    cases mode <;> simp only [trDPSchemaMode, trSchema301Mode, hpm, hpmOff, hgb] <;> rfl
  | k3Engine0 rk d =>
    have hpmOff : (trPsiMode cert.filter.psiMode == DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.PsiMode.off) =
        (cert.filter.psiMode == NativeKernel.VoronoiK3.PsiMode.off) := by
      cases cert.filter.psiMode <;> rfl
    cases rk <;> simp only [trDPSchemaMode, trRegimeKind, hpmOff] <;> rfl
  | k3Engine3 rk d =>
    have hpmOff : (trPsiMode cert.filter.psiMode == DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.PsiMode.off) =
        (cert.filter.psiMode == NativeKernel.VoronoiK3.PsiMode.off) := by
      cases cert.filter.psiMode <;> rfl
    cases rk <;> simp only [trDPSchemaMode, trRegimeKind, hpmOff] <;> rfl

private theorem nk_checkMotherTableDiffs_eq
    (cert : NativeKernel.VoronoiK3.FixedSkeletonDPCert) :
    NativeKernel.VoronoiK3.checkMotherTableDiffs cert =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.checkMotherTableDiffsArr (trFixedSkeletonDPCert cert) := by
  unfold NativeKernel.VoronoiK3.checkMotherTableDiffs
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.checkMotherTableDiffsArr
  rw [nk_allArray_eq, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray_eq_toList_all, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray_eq_toList_all]
  dsimp only [trFixedSkeletonDPCert, trDPFilterSpec]
  rw [Array.toList_map, List.all_map]
  symm
  apply list_all_congr
  intro p _
  rcases p with ⟨mid, diff⟩
  simp only [Function.comp_apply, Array.size_map]
  have hget : (cert.motherTables.map trMotherPriceTable).getD mid
      ⟨0, #[], #[], #[], #[], #[], #[]⟩ =
      trMotherPriceTable (cert.motherTables.getD mid ⟨0, #[], #[], #[], #[], #[], #[]⟩) :=
    array_map_getD trMotherPriceTable cert.motherTables mid ⟨0, #[], #[], #[], #[], #[], #[]⟩
  rw [hget, nk_resolvePriceTable_eq]
  cases NativeKernel.VoronoiK3.resolvePriceTable cert.filter.psiMode
      (cert.motherTables.getD mid ⟨0, #[], #[], #[], #[], #[], #[]⟩) diff <;> rfl

private theorem nk_evalTableTerm_eq (den : Int) (faceBounds bndBounds : Array Int)
    (ts : NativeKernel.VoronoiK3.TableTermSpec) :
    NativeKernel.VoronoiK3.evalTableTerm den faceBounds bndBounds ts =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.evalTableTermArr den faceBounds bndBounds (trTableTermSpec ts) := by
  unfold NativeKernel.VoronoiK3.evalTableTerm DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.evalTableTermArr
  dsimp only [trTableTermSpec]
  rw [nk_sumBoundIdxsArr_eq, nk_sumBoundIdxsArr_eq]
  cases DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsArr faceBounds ts.faceIdxs <;>
  cases DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsArr bndBounds ts.bndIdxs
  · rfl
  · rfl
  · rfl
  · simp [nk_upperPiRat_eq]

private theorem nk_evalTableTermsVec_eq (den : Int) (kTables : Nat)
    (faceBounds bndBounds : Array Int)
    (terms : List NativeKernel.VoronoiK3.TableTermSpec) :
    NativeKernel.VoronoiK3.evalTableTermsVec
        den kTables faceBounds bndBounds terms =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.evalTableTermsVecArr den kTables faceBounds bndBounds (terms.map trTableTermSpec) := by
  unfold NativeKernel.VoronoiK3.evalTableTermsVec DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.evalTableTermsVecArr
  simp only [List.length_map]
  split_ifs
  · rfl
  · suffices hgo : ∀ (L : List NativeKernel.VoronoiK3.TableTermSpec),
        NativeKernel.VoronoiK3.evalTableTermsVec.go den faceBounds bndBounds L =
          DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.evalTableTermsVecArr.go den faceBounds bndBounds (L.map trTableTermSpec) from
      hgo terms
    intro L
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.map_cons]
      unfold NativeKernel.VoronoiK3.evalTableTermsVec.go
        DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.evalTableTermsVecArr.go
      rw [nk_evalTableTerm_eq, ih]
      cases DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.evalTableTermArr den faceBounds bndBounds (trTableTermSpec hd) <;>
      cases DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.evalTableTermsVecArr.go den faceBounds bndBounds (tl.map trTableTermSpec) <;>
      rfl

private theorem list_toArray_map {α β : Type} (f : α → β) (L : List α) :
    (L.map f).toArray = L.toArray.map f := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp

private theorem nk_preweightStepEdges_eq
    (cert : NativeKernel.VoronoiK3.FixedSkeletonDPCert) (t : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.preweightStepEdgesArr (trFixedSkeletonDPCert cert) t =
      (NativeKernel.VoronoiK3.preweightStepEdges cert t).map
        (List.map fun (tr, wv) => (trDPTransEdge tr, wv)) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.preweightStepEdgesArr NativeKernel.VoronoiK3.preweightStepEdges
  have hget : ((trFixedSkeletonDPCert cert).stepEdges.getD t #[]).toList =
      ((cert.stepEdges.getD t #[]).toList).map trDPTransEdge := by
    dsimp only [trFixedSkeletonDPCert]
    have h1 : (cert.stepEdges.map fun arr => arr.map trDPTransEdge).getD t #[] =
        (cert.stepEdges.getD t #[]).map trDPTransEdge := by
      have h0 := array_map_getD (fun arr => arr.map trDPTransEdge) cert.stepEdges t #[]
      simpa using h0
    rw [h1, Array.toList_map]
  rw [hget]
  suffices hgo : ∀ (L : List NativeKernel.VoronoiK3.DPTransEdge),
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.preweightStepEdgesArr.go (trFixedSkeletonDPCert cert) (L.map trDPTransEdge) =
        (NativeKernel.VoronoiK3.preweightStepEdges.go cert L).map
          (List.map fun (tr, wv) => (trDPTransEdge tr, wv)) from hgo _
  intro L
  induction L with
  | nil => rfl
  | cons tr rest ih =>
    simp only [List.map_cons]
    unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.preweightStepEdgesArr.go
      NativeKernel.VoronoiK3.preweightStepEdges.go
    have hterms : (trDPTransEdge tr).tableTerms.toList = tr.tableTerms.toList.map trTableTermSpec := by
      simp [trDPTransEdge]
    rw [hterms, ih]
    dsimp only [trFixedSkeletonDPCert]
    rw [← nk_evalTableTermsVec_eq]
    cases NativeKernel.VoronoiK3.evalTableTermsVec cert.den cert.kTables
        cert.faceBounds cert.bndBounds tr.tableTerms.toList <;>
    cases NativeKernel.VoronoiK3.preweightStepEdges.go cert rest <;>
    rfl

private theorem nk_preweightAllSteps_eq
    (cert : NativeKernel.VoronoiK3.FixedSkeletonDPCert) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.preweightAllStepsArr (trFixedSkeletonDPCert cert) =
      (NativeKernel.VoronoiK3.preweightAllSteps cert).map
        (Array.map (List.map fun (tr, wv) => (trDPTransEdge tr, wv))) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.preweightAllStepsArr NativeKernel.VoronoiK3.preweightAllSteps
  suffices hgo : ∀ (t : Nat),
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.preweightAllStepsArr.go (trFixedSkeletonDPCert cert) t =
        (NativeKernel.VoronoiK3.preweightAllSteps.go cert t).map
          (List.map (List.map fun (tr, wv) => (trDPTransEdge tr, wv))) by
    have hK : (trFixedSkeletonDPCert cert).K = cert.K := rfl
    rw [hK, hgo cert.K]
    cases NativeKernel.VoronoiK3.preweightAllSteps.go cert cert.K with
    | none => rfl
    | some xs => dsimp only [Option.map_some]; rw [list_toArray_map]
  intro t
  induction t with
  | zero => rfl
  | succ t' ih =>
    unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.preweightAllStepsArr.go
      NativeKernel.VoronoiK3.preweightAllSteps.go
    rw [ih, nk_preweightStepEdges_eq]
    cases NativeKernel.VoronoiK3.preweightAllSteps.go cert t' <;>
    cases NativeKernel.VoronoiK3.preweightStepEdges cert t' <;>
    simp [Option.map]

private theorem nk_vecDom_eq (a b : List Int) :
    NativeKernel.VoronoiK3.vecDom a b = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.vecDom a b := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      unfold NativeKernel.VoronoiK3.vecDom DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.vecDom
      rw [ih ys]

private theorem nk_vecAdd_eq (a b : List Int) :
    NativeKernel.VoronoiK3.vecAdd a b = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.vecAdd a b := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      unfold NativeKernel.VoronoiK3.vecAdd DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.vecAdd
      rw [ih ys]

private theorem nk_vecHasNeg_eq (v : List Int) :
    NativeKernel.VoronoiK3.vecHasNeg v = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.vecHasNeg v := rfl

private theorem nk_paretoInsert_eq (x : List Int) (acc : List (List Int)) :
    NativeKernel.VoronoiK3.paretoInsert x acc = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.paretoInsert x acc := by
  unfold NativeKernel.VoronoiK3.paretoInsert DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.paretoInsert
  simp only [nk_vecDom_eq]

private theorem nk_paretoPrune_eq (xs : List (List Int)) :
    NativeKernel.VoronoiK3.paretoPrune xs = DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.paretoPrune xs := by
  unfold NativeKernel.VoronoiK3.paretoPrune DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.paretoPrune
  simp only [nk_paretoInsert_eq]

private theorem nk_matchBitsAt_eq (p g : Nat) (words : List (List Nat)) :
    NativeKernel.VoronoiK3.matchBitsAt p g words =
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.matchBitsAt p g words := by
  induction words with
  | nil => rfl
  | cons w rest ih =>
    unfold NativeKernel.VoronoiK3.matchBitsAt DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.matchBitsAt
    rw [ih]

private theorem nk_validE1Step_eq (e1Flag : Bool)
    (pm : NativeKernel.VoronoiK3.PsiMode)
    (tr : NativeKernel.VoronoiK3.DPTransEdge) :
    NativeKernel.VoronoiK3.validE1Step e1Flag pm tr =
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validE1Step e1Flag (trPsiMode pm) (trDPTransEdge tr) := by
  unfold NativeKernel.VoronoiK3.validE1Step DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validE1Step
  cases e1Flag <;> cases pm <;> rfl

private theorem option_map_ite_bool {α β : Type} (f : α → β) (c : Bool) (a b : Option α) :
    (if c then a else b).map f = if c then a.map f else b.map f := by
  cases c <;> rfl

private theorem nk_initDPState_eq
    (spec : NativeKernel.VoronoiK3.DPFilterSpec)
    (s0Local g0 e1Prox0 : Nat) :
    DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.initDPState (trDPFilterSpec spec) s0Local g0 e1Prox0 =
      (NativeKernel.VoronoiK3.initDPState spec s0Local g0 e1Prox0).map
        trDPState := by
  rcases spec with ⟨K, B0, gLo, gHi, gMaxTip, c2Flag, e1Flag, psiMode, posLo, posHi, isOrd,
    earFu, earFm, reqHasZero, reqDegS5, reqNonportZ, reqMaxG2, reqNoOrd00, reqNoOrd000, exclWords⟩
  cases psiMode <;>
  · unfold DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.initDPState NativeKernel.VoronoiK3.initDPState
    dsimp only [trDPFilterSpec, trPsiMode]
    simp only [option_map_ite_bool, Option.map_none, Option.map_some, nk_matchBitsAt_eq]
    rfl

private theorem nk_advanceDPState_eq
    (spec : NativeKernel.VoronoiK3.DPFilterSpec)
    (t : Nat) (st : NativeKernel.VoronoiK3.DPState)
    (tr : NativeKernel.VoronoiK3.DPTransEdge) :
    DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.advanceDPState (trDPFilterSpec spec) t (trDPState st) (trDPTransEdge tr) =
      (NativeKernel.VoronoiK3.advanceDPState spec t st tr).map trDPState := by
  unfold DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.advanceDPState NativeKernel.VoronoiK3.advanceDPState
  have hv : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validE1Step (trDPFilterSpec spec).e1Flag
      (trDPFilterSpec spec).psiMode (trDPTransEdge tr) =
      NativeKernel.VoronoiK3.validE1Step spec.e1Flag spec.psiMode tr :=
    (nk_validE1Step_eq spec.e1Flag spec.psiMode tr).symm
  rw [hv]
  dsimp only [trDPFilterSpec, trDPState, trDPTransEdge]
  simp only [option_map_ite_bool, Option.map_none, Option.map_some, nk_matchBitsAt_eq]
  rfl

private theorem nk_acceptFinalDPState_eq
    (spec : NativeKernel.VoronoiK3.DPFilterSpec)
    (s0Local g0 e1Prox0 : Nat)
    (st : NativeKernel.VoronoiK3.DPState)
    (tr : NativeKernel.VoronoiK3.DPTransEdge) :
    DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.acceptFinalDPState (trDPFilterSpec spec) s0Local g0 e1Prox0 (trDPState st) (trDPTransEdge tr) =
      NativeKernel.VoronoiK3.acceptFinalDPState
        spec s0Local g0 e1Prox0 st tr := by
  unfold DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.acceptFinalDPState NativeKernel.VoronoiK3.acceptFinalDPState
  have hv : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validE1Step (trDPFilterSpec spec).e1Flag
      (trDPFilterSpec spec).psiMode (trDPTransEdge tr) =
      NativeKernel.VoronoiK3.validE1Step spec.e1Flag spec.psiMode tr :=
    (nk_validE1Step_eq spec.e1Flag spec.psiMode tr).symm
  rw [hv]
  rfl

private theorem nk_hashDPState_eq
    (st : NativeKernel.VoronoiK3.DPState) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashDPState (trDPState st) =
      NativeKernel.VoronoiK3.hashDPState st := rfl

private abbrev mapDPTable
    (tbl : NativeKernel.VoronoiK3.DPTable) : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.DPTable :=
  tbl.map fun (q, vs) => (trDPState q, vs)

private abbrev mapBucketDP
    (bt : NativeKernel.VoronoiK3.BucketDPTable) : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.BucketDPTable :=
  bt.map mapDPTable

private theorem nk_insertDP_eq
    (q : NativeKernel.VoronoiK3.DPState) (v : List Int)
    (tbl : NativeKernel.VoronoiK3.DPTable) :
    DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.insertDP (trDPState q) v (mapDPTable tbl) =
      mapDPTable (NativeKernel.VoronoiK3.insertDP q v tbl) := by
  induction tbl with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨q', vs⟩
    unfold mapDPTable
    simp only [List.map_cons]
    unfold DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.insertDP NativeKernel.VoronoiK3.insertDP
    rw [trDPState_beq]
    split_ifs
    · rfl
    · simp only [List.map_cons]
      exact congrArg ((trDPState q', vs) :: ·) ih

private theorem nk_pruneDP_eq
    (tbl : NativeKernel.VoronoiK3.DPTable) :
    DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.pruneDP (mapDPTable tbl) =
      mapDPTable (NativeKernel.VoronoiK3.pruneDP tbl) := by
  unfold DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.pruneDP NativeKernel.VoronoiK3.pruneDP mapDPTable
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro p _
  rcases p with ⟨q, vs⟩
  simp [nk_paretoPrune_eq]

private theorem nk_insertDPBucketed_eq
    (bt : NativeKernel.VoronoiK3.BucketDPTable)
    (q : NativeKernel.VoronoiK3.DPState) (v : List Int) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.insertDPBucketed (mapBucketDP bt) (trDPState q) v =
      mapBucketDP (NativeKernel.VoronoiK3.insertDPBucketed bt q v) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.insertDPBucketed NativeKernel.VoronoiK3.insertDPBucketed
    mapBucketDP
  dsimp only
  rw [nk_hashDPState_eq]
  have hget : (bt.map mapDPTable).getD
      (NativeKernel.VoronoiK3.hashDPState q) [] =
      mapDPTable (bt.getD (NativeKernel.VoronoiK3.hashDPState q) []) :=
    array_map_getD mapDPTable bt _ []
  rw [hget, nk_insertDP_eq]
  have h1 : (bt.map mapDPTable).set!
      (NativeKernel.VoronoiK3.hashDPState q) [] =
      (bt.set! (NativeKernel.VoronoiK3.hashDPState q) []).map mapDPTable :=
    (array_map_set! mapDPTable bt _ []).symm
  rw [h1]
  exact (array_map_set! mapDPTable _ _ _).symm

private theorem nk_pruneDPBucketed_eq
    (bt : NativeKernel.VoronoiK3.BucketDPTable) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.pruneDPBucketed (mapBucketDP bt) =
      mapBucketDP (NativeKernel.VoronoiK3.pruneDPBucketed bt) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.pruneDPBucketed NativeKernel.VoronoiK3.pruneDPBucketed
    mapBucketDP
  rw [Array.map_map, Array.map_map]
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.getElem_map, Function.comp_apply]
    exact nk_pruneDP_eq _

private theorem nk_stepDPBucketedAux_eq
    (spec : NativeKernel.VoronoiK3.DPFilterSpec) (t : Nat)
    (wEdges : List (NativeKernel.VoronoiK3.DPTransEdge × List Int))
    (bt : NativeKernel.VoronoiK3.BucketDPTable) :
    ∀ (i : Nat) (acc : NativeKernel.VoronoiK3.BucketDPTable),
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.stepDPBucketedAux (trDPFilterSpec spec) t
          (wEdges.map fun (tr, wv) => (trDPTransEdge tr, wv)) (mapBucketDP bt) i (mapBucketDP acc) =
        mapBucketDP (NativeKernel.VoronoiK3.stepDPBucketedAux
          spec t wEdges bt i acc) := by
  intro i acc
  induction hn : bt.size - i generalizing i acc with
  | zero =>
    have hge : ¬(i < bt.size) := by omega
    have hge' : ¬(i < (mapBucketDP bt).size) := by simpa [mapBucketDP] using hge
    rw [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.stepDPBucketedAux, NativeKernel.VoronoiK3.stepDPBucketedAux]
    simp only [hge, hge', ↓reduceDIte]
  | succ k ih =>
    have hlt : i < bt.size := by omega
    have hlt' : i < (mapBucketDP bt).size := by simpa [mapBucketDP] using hlt
    rw [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.stepDPBucketedAux, NativeKernel.VoronoiK3.stepDPBucketedAux]
    simp only [hlt, hlt', ↓reduceDIte]
    have hfold :
        (mapBucketDP bt)[i].foldl (fun a (st, vs) =>
          (wEdges.map fun (tr, wv) => (trDPTransEdge tr, wv)).foldl (fun a2 (tr, wv) =>
            match DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.advanceDPState (trDPFilterSpec spec) t st tr with
            | none => a2
            | some st' => vs.foldl (fun a3 v => DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.insertDPBucketed a3 st' (DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.vecAdd v wv)) a2) a)
          (mapBucketDP acc) =
        mapBucketDP (bt[i].foldl (fun a (st, vs) =>
          wEdges.foldl (fun a2 (tr, wv) =>
            match NativeKernel.VoronoiK3.advanceDPState spec t st tr with
            | none => a2
            | some st' => vs.foldl (fun a3 v =>
                NativeKernel.VoronoiK3.insertDPBucketed a3 st'
                  (NativeKernel.VoronoiK3.vecAdd v wv)) a2) a) acc) := by
      simp only [Array.getElem_map, mapDPTable, List.foldl_map]
      suffices hL1 : ∀ (L : NativeKernel.VoronoiK3.DPTable)
          (a0 : NativeKernel.VoronoiK3.BucketDPTable),
          L.foldl (fun a p =>
            wEdges.foldl (fun a2 e =>
              match DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.advanceDPState (trDPFilterSpec spec) t (trDPState p.1) (trDPTransEdge e.1) with
              | none => a2
              | some st' => p.2.foldl (fun a3 v => DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.insertDPBucketed a3 st' (DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.vecAdd v e.2)) a2) a)
            (mapBucketDP a0) =
          mapBucketDP (L.foldl (fun a p =>
            wEdges.foldl (fun a2 e =>
              match NativeKernel.VoronoiK3.advanceDPState spec t p.1 e.1 with
              | none => a2
              | some st' => p.2.foldl (fun a3 v =>
                  NativeKernel.VoronoiK3.insertDPBucketed a3 st'
                    (NativeKernel.VoronoiK3.vecAdd v e.2)) a2) a) a0) from
        hL1 bt[i] acc
      intro L
      induction L with
      | nil => intro a0; rfl
      | cons hd tl ihL =>
        intro a0
        rcases hd with ⟨st, vs⟩
        simp only [List.foldl_cons]
        have hW : ∀ (W : List (NativeKernel.VoronoiK3.DPTransEdge × List Int))
            (b0 : NativeKernel.VoronoiK3.BucketDPTable),
            W.foldl (fun a2 e =>
              match DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.advanceDPState (trDPFilterSpec spec) t (trDPState st) (trDPTransEdge e.1) with
              | none => a2
              | some st' => vs.foldl (fun a3 v => DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.insertDPBucketed a3 st' (DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.vecAdd v e.2)) a2)
              (mapBucketDP b0) =
            mapBucketDP (W.foldl (fun a2 e =>
              match NativeKernel.VoronoiK3.advanceDPState spec t st e.1 with
              | none => a2
              | some st' => vs.foldl (fun a3 v =>
                  NativeKernel.VoronoiK3.insertDPBucketed a3 st'
                    (NativeKernel.VoronoiK3.vecAdd v e.2)) a2) b0) := by
          intro W
          induction W with
          | nil => intro b0; rfl
          | cons e rest ihW =>
            intro b0
            simp only [List.foldl_cons]
            rw [nk_advanceDPState_eq]
            cases NativeKernel.VoronoiK3.advanceDPState spec t st e.1 with
            | none => exact ihW b0
            | some st' =>
              dsimp only [Option.map_some]
              have hV : ∀ (V : List (List Int))
                  (c0 : NativeKernel.VoronoiK3.BucketDPTable),
                  V.foldl (fun a3 v => DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.insertDPBucketed a3 (trDPState st') (DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.vecAdd v e.2))
                    (mapBucketDP c0) =
                  mapBucketDP (V.foldl (fun a3 v =>
                    NativeKernel.VoronoiK3.insertDPBucketed a3 st'
                      (NativeKernel.VoronoiK3.vecAdd v e.2)) c0) := by
                intro V
                induction V with
                | nil => intro c0; rfl
                | cons v vrest ihV =>
                  intro c0
                  simp only [List.foldl_cons]
                  rw [← nk_vecAdd_eq, nk_insertDPBucketed_eq]
                  exact ihV _
              rw [hV vs b0]
              exact ihW _
        rw [hW wEdges a0]
        exact ihL _
    exact (congrArg (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.stepDPBucketedAux (trDPFilterSpec spec) t
        (wEdges.map fun (tr, wv) => (trDPTransEdge tr, wv)) (mapBucketDP bt) (i + 1)) hfold).trans
      (ih (i + 1) _ (by omega))

private theorem nk_stepDPBucketed_eq
    (spec : NativeKernel.VoronoiK3.DPFilterSpec) (t : Nat)
    (wEdges : List (NativeKernel.VoronoiK3.DPTransEdge × List Int))
    (bt : NativeKernel.VoronoiK3.BucketDPTable) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.stepDPBucketed (trDPFilterSpec spec) t
        (wEdges.map fun (tr, wv) => (trDPTransEdge tr, wv)) (mapBucketDP bt) =
      mapBucketDP (NativeKernel.VoronoiK3.stepDPBucketed spec t wEdges bt) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.stepDPBucketed NativeKernel.VoronoiK3.stepDPBucketed
  have hemp : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.emptyBucketDP = mapBucketDP NativeKernel.VoronoiK3.emptyBucketDP := by
    unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.emptyBucketDP NativeKernel.VoronoiK3.emptyBucketDP mapBucketDP
    simp [Array.map_replicate, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.dpBucketCount,
      NativeKernel.VoronoiK3.dpBucketCount, mapDPTable]
  rw [hemp, nk_stepDPBucketedAux_eq, nk_pruneDPBucketed_eq]

private theorem nk_runDPIntermediateBucketed_eq
    (cert : NativeKernel.VoronoiK3.FixedSkeletonDPCert)
    (allWEdges : Array (List (NativeKernel.VoronoiK3.DPTransEdge × List Int))) :
    ∀ (steps : Nat) (bt : NativeKernel.VoronoiK3.BucketDPTable),
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.runDPIntermediateBucketed (trFixedSkeletonDPCert cert)
          (allWEdges.map (List.map fun (tr, wv) => (trDPTransEdge tr, wv))) steps (mapBucketDP bt) =
        mapBucketDP (NativeKernel.VoronoiK3.runDPIntermediateBucketed
          cert allWEdges steps bt) := by
  intro steps
  induction steps with
  | zero => intro bt; rfl
  | succ steps ih =>
    intro bt
    unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.runDPIntermediateBucketed
      NativeKernel.VoronoiK3.runDPIntermediateBucketed
    rw [ih bt]
    have hget : (allWEdges.map (List.map fun (tr, wv) => (trDPTransEdge tr, wv))).getD steps [] =
        (allWEdges.getD steps []).map (fun (tr, wv) => (trDPTransEdge tr, wv)) :=
      array_map_getD (List.map fun (tr, wv) => (trDPTransEdge tr, wv)) allWEdges steps []
    dsimp only [trFixedSkeletonDPCert]
    rw [hget]
    exact nk_stepDPBucketed_eq cert.filter steps (allWEdges.getD steps []) _

private theorem nk_checkSingleStartDPBucketed_eq
    (cert : NativeKernel.VoronoiK3.FixedSkeletonDPCert)
    (fixedVec : List Int)
    (allWEdges : Array (List (NativeKernel.VoronoiK3.DPTransEdge × List Int)))
    (s0Local g0 e1Prox0 : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.checkSingleStartDPBucketed (trFixedSkeletonDPCert cert) fixedVec
        (allWEdges.map (List.map fun (tr, wv) => (trDPTransEdge tr, wv))) s0Local g0 e1Prox0 =
      NativeKernel.VoronoiK3.checkSingleStartDPBucketed
        cert fixedVec allWEdges s0Local g0 e1Prox0 := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.checkSingleStartDPBucketed
    NativeKernel.VoronoiK3.checkSingleStartDPBucketed
  have hinit : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.initDPState (trFixedSkeletonDPCert cert).filter s0Local g0 e1Prox0 =
      (NativeKernel.VoronoiK3.initDPState cert.filter s0Local g0 e1Prox0).map trDPState :=
    nk_initDPState_eq cert.filter s0Local g0 e1Prox0
  rw [hinit]
  cases NativeKernel.VoronoiK3.initDPState cert.filter s0Local g0 e1Prox0 with
  | none => rfl
  | some st0 =>
    dsimp only [Option.map_some]
    have hemp : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.emptyBucketDP =
        mapBucketDP NativeKernel.VoronoiK3.emptyBucketDP := by
      unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.emptyBucketDP NativeKernel.VoronoiK3.emptyBucketDP mapBucketDP
      simp [Array.map_replicate, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.dpBucketCount,
        NativeKernel.VoronoiK3.dpBucketCount, mapDPTable]
    have hK : (trFixedSkeletonDPCert cert).K = cert.K := rfl
    rw [hemp, hK, nk_insertDPBucketed_eq, nk_runDPIntermediateBucketed_eq]
    have hlast : (allWEdges.map (List.map fun (tr, wv) => (trDPTransEdge tr, wv))).getD
        (cert.K - 1) [] =
        (allWEdges.getD (cert.K - 1) []).map (fun (tr, wv) => (trDPTransEdge tr, wv)) :=
      array_map_getD (List.map fun (tr, wv) => (trDPTransEdge tr, wv)) allWEdges (cert.K - 1) []
    rw [hlast, nk_allArray_eq, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray_eq_toList_all,
        DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray_eq_toList_all]
    dsimp only [mapBucketDP]
    rw [Array.toList_map, List.all_map]
    apply list_all_congr
    intro bucket _
    simp only [Function.comp_apply, mapDPTable, List.all_map]
    apply list_all_congr
    intro p _
    rcases p with ⟨st, vs⟩
    simp only [Function.comp_apply]
    apply list_all_congr
    intro e _
    rcases e with ⟨tr, wv⟩
    have hacc : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.acceptFinalDPState (trFixedSkeletonDPCert cert).filter
        s0Local g0 e1Prox0 (trDPState st) (trDPTransEdge tr) =
        NativeKernel.VoronoiK3.acceptFinalDPState cert.filter s0Local g0 e1Prox0 st tr :=
      nk_acceptFinalDPState_eq cert.filter s0Local g0 e1Prox0 st tr
    simp only [Function.comp_apply, hacc, nk_vecAdd_eq, nk_vecHasNeg_eq]

private theorem nk_checkFixedSkeletonDPBucketed_eq
    (cert : NativeKernel.VoronoiK3.FixedSkeletonDPCert) :
    NativeKernel.VoronoiK3.checkFixedSkeletonDPBucketed cert =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.checkFixedSkeletonDPBucketed (trFixedSkeletonDPCert cert) := by
  unfold NativeKernel.VoronoiK3.checkFixedSkeletonDPBucketed
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.checkFixedSkeletonDPBucketed
  rw [nk_checkDPSchemaMode_eq, nk_checkMotherTableDiffs_eq]
  have hfixed : (trFixedSkeletonDPCert cert).fixedTerms.toList =
      cert.fixedTerms.toList.map trTableTermSpec := by
    simp [trFixedSkeletonDPCert]
  have hpre := nk_preweightAllSteps_eq cert
  have hev : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.evalTableTermsVecArr (trFixedSkeletonDPCert cert).den
      (trFixedSkeletonDPCert cert).kTables (trFixedSkeletonDPCert cert).faceBounds
      (trFixedSkeletonDPCert cert).bndBounds (trFixedSkeletonDPCert cert).fixedTerms.toList =
      NativeKernel.VoronoiK3.evalTableTermsVec cert.den cert.kTables
        cert.faceBounds cert.bndBounds cert.fixedTerms.toList := by
    rw [hfixed]
    exact (nk_evalTableTermsVec_eq cert.den cert.kTables cert.faceBounds cert.bndBounds
      cert.fixedTerms.toList).symm
  rw [hev, hpre]
  cases NativeKernel.VoronoiK3.evalTableTermsVec cert.den cert.kTables
      cert.faceBounds cert.bndBounds cert.fixedTerms.toList with
  | none => rfl
  | some fixedVec =>
    cases NativeKernel.VoronoiK3.preweightAllSteps cert with
    | none => rfl
    | some allWEdges =>
      dsimp only [Option.map_some]
      have hpm : ((trFixedSkeletonDPCert cert).filter.psiMode == DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.PsiMode.cutEp) =
          (cert.filter.psiMode == NativeKernel.VoronoiK3.PsiMode.cutEp) := by
        dsimp only [trFixedSkeletonDPCert, trDPFilterSpec]
        cases cert.filter.psiMode <;> rfl
      have he1 : (trFixedSkeletonDPCert cert).filter.e1Flag = cert.filter.e1Flag := rfl
      have hss : (trFixedSkeletonDPCert cert).startStates = cert.startStates := rfl
      rw [hpm, he1, hss, nk_allArray_eq, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray_eq_toList_all,
          DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allArray_eq_toList_all]
      congr 1
      apply list_all_congr
      intro p _
      rcases p with ⟨s0Local, g0⟩
      apply list_all_congr
      intro p0 _
      exact (nk_checkSingleStartDPBucketed_eq cert fixedVec allWEdges s0Local g0 p0).symm

/-! ## Section 5: `VoronoiK3` Online-K2 `k301` Exact Equivalence -/

private def trV301 (v : NativeKernel.VoronoiK3.V301) : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.V301 :=
  ⟨v.tag, v.a⟩

private theorem trV301_inj {u v : NativeKernel.VoronoiK3.V301}
    (h : trV301 u = trV301 v) : u = v := by
  cases u; cases v
  simp only [trV301, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.V301.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  rfl

private def trE301 (e : NativeKernel.VoronoiK3.E301) : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.E301 :=
  ⟨e.tag, e.wi, e.wj, e.ft0, e.ft1, trV301 e.vu, trV301 e.vv⟩

private theorem trE301_inj {x y : NativeKernel.VoronoiK3.E301}
    (h : trE301 x = trE301 y) : x = y := by
  cases x; cases y
  simp only [trE301, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.E301.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, hu, hv⟩
  rw [trV301_inj hu, trV301_inj hv]

private def trSkel301 (s : NativeKernel.VoronoiK3.Skel301) : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.Skel301 :=
  { K := s.K, Kp := s.Kp, cSS := s.cSS, d := s.d, i2f := s.i2f, isTip := s.isTip,
    ears := s.ears, degD := s.degD, hShell := s.hShell, portType := s.portType,
    shellAdjDeep := s.shellAdjDeep, dddEdgeNbrs := s.dddEdgeNbrs,
    sddEdgeNbrs := s.sddEdgeNbrs, dssDeep := s.dssDeep,
    dssLeftIsSdd := s.dssLeftIsSdd, dssRightIsSdd := s.dssRightIsSdd }

private def trK301FullMother
    (m : NativeKernel.VoronoiK3.K301FullMother) : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K301FullMother :=
  ⟨m.L, m.p, m.lx, m.le, m.p1, m.p2, m.psi⟩

private def trK301FullItem
    (it : NativeKernel.VoronoiK3.K301FullItem) : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K301FullItem :=
  ⟨it.skIdx, it.mid, it.dL, it.dp, it.dlx, it.dle, it.dp1, it.dp2, it.dpsi⟩

private def trK301FullCert
    (c : NativeKernel.VoronoiK3.K301FullCert) : K301FullCert :=
  { nTarget := c.nTarget, B := c.B, K := c.K, d := c.d,
    uNum := c.uNum, uDen := c.uDen, den := c.den,
    gmc := c.gmc, gmt := c.gmt, cSS := c.cSS, c2Flag := c.c2Flag,
    e1Flag := c.e1Flag, psiMode := c.psiMode, modeId := c.modeId, noOrd00 := c.noOrd00,
    gBounds := c.gBounds,
    skels := c.skels.map trSkel301,
    mothers := c.mothers.map trK301FullMother,
    items := c.items.map trK301FullItem }

private def trSkelMeta301
    (m : NativeKernel.VoronoiK3.SkelMeta301) : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.SkelMeta301 :=
  { K := m.K, Kp := m.Kp, ears := m.ears, earFu := m.earFu, earFm := m.earFm,
    earFv := m.earFv, dv := m.dv.map trV301, phFull := m.phFull, pmpR := m.pmpR,
    sDt := m.sDt, usePos := m.usePos, usePortRef := m.usePortRef, modeId := m.modeId,
    ssoInnerFt := m.ssoInnerFt, dssOdR := m.dssOdR, dssOdL := m.dssOdL,
    dssAtFull := m.dssAtFull, pt := m.pt }

private def trBndTable301
    (tb : NativeKernel.VoronoiK3.BndTable301) : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.BndTable301 :=
  { den := tb.den, L := tb.L, modeId := tb.modeId, psiMode := tb.psiMode,
    pMap := mapK2Map trV301 id tb.pMap,
    lxMap := mapK2Map trE301 id tb.lxMap,
    leMap := mapK2Map trE301 id tb.leMap,
    p1Map := mapK2Map trV301 id tb.p1Map,
    p2Map := mapK2Map trV301 id tb.p2Map,
    psiMap := mapK2Map trV301 id tb.psiMap }

private def trCollect301Acc
    (c : NativeKernel.VoronoiK3.Collect301Acc) : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.Collect301Acc :=
  { vs := mapK2Map trV301 id c.vs,
    es := mapK2Map trE301 id c.es,
    os := mapK2Map trV301 id c.os }

private def trTermBuilder301
    (st : NativeKernel.VoronoiK3.TermBuilder301) : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.TermBuilder301 :=
  { modeId := st.modeId, psiMode := st.psiMode, e1Flag := st.e1Flag, den := st.den,
    collectOnly := st.collectOnly, tb := trBndTable301 st.tb, coll := trCollect301Acc st.coll,
    fIdxMap := mapK2Map trFaceKey id st.fIdxMap, fList := st.fList.map trFaceKey,
    bIdxMap := mapK2Map trBndKeyInt id st.bIdxMap, bList := st.bList.map trBndKeyInt }

private theorem nk_cmpIntList_eq (xs ys : List Int) :
    NativeKernel.VoronoiK3.cmpIntList xs ys = DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.cmpIntList xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xr ih =>
    cases ys with
    | nil => rfl
    | cons y yr =>
      unfold NativeKernel.VoronoiK3.cmpIntList DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.cmpIntList
      cases compare x y
      · rfl
      · exact ih yr
      · rfl

private theorem trV301_cmp (u v : NativeKernel.VoronoiK3.V301) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.V301.cmp (trV301 u) (trV301 v) =
      NativeKernel.VoronoiK3.V301.cmp u v := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.V301.cmp NativeKernel.VoronoiK3.V301.cmp trV301
  cases compare u.tag v.tag
  · rfl
  · exact (nk_cmpIntList_eq u.a v.a).symm
  · rfl

private theorem nk_hashV301_eq (h : UInt64) (v : NativeKernel.VoronoiK3.V301) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashV301 h (trV301 v) = NativeKernel.VoronoiK3.hashV301 h v := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashV301 NativeKernel.VoronoiK3.hashV301 trV301
  have hf : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix = NativeKernel.VoronoiK2.hashInt64Mix := by
    funext x y; exact (nk_hashInt64Mix_eq x y).symm
  rw [hf]

private theorem trV301_hash (v : NativeKernel.VoronoiK3.V301) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key.hashK (trV301 v) =
      NativeKernel.VoronoiK2.K2Key.hashK v :=
  nk_hashV301_eq 14695981039346656037 v

private theorem trV301_beq (u v : NativeKernel.VoronoiK3.V301) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key.beqK (trV301 u) (trV301 v) =
      NativeKernel.VoronoiK2.K2Key.beqK u v := by
  change (trV301 u == trV301 v) = (u == v)
  cases h : (u == v)
  · simp only [beq_eq_false_iff_ne] at h ⊢
    intro heq; exact h (trV301_inj heq)
  · simp only [beq_iff_eq] at h ⊢
    rw [h]

private theorem trE301_cmp (x y : NativeKernel.VoronoiK3.E301) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.E301.cmp (trE301 x) (trE301 y) =
      NativeKernel.VoronoiK3.E301.cmp x y := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.E301.cmp NativeKernel.VoronoiK3.E301.cmp trE301
  dsimp only
  cases compare x.tag y.tag with
  | lt => rfl
  | gt => rfl
  | eq =>
    cases h1 : x.tag with
    | zero => simp only [trV301_cmp]; rfl
    | succ n1 =>
      cases n1 with
      | zero => simp only [trV301_cmp]; rfl
      | succ n2 =>
        cases n2 with
        | zero => simp only [trV301_cmp]; rfl
        | succ n3 =>
          cases n3 with
          | zero => simp only [trV301_cmp]; rfl
          | succ n4 =>
            cases n4 with
            | zero => simp only [trV301_cmp]; rfl
            | succ _ => simp only [trV301_cmp]; rfl

private theorem trE301_hash (e : NativeKernel.VoronoiK3.E301) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key.hashK (trE301 e) =
      NativeKernel.VoronoiK2.K2Key.hashK e := by
  change DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashV301 (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashV301
      (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix
        (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix
          (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.hashInt64Mix 14695981039346656037 (Int.ofNat e.tag)) e.wi) e.wj)
        (Int.ofNat e.ft0)) (Int.ofNat e.ft1)) (trV301 e.vu)) (trV301 e.vv) =
    NativeKernel.VoronoiK3.hashV301 (NativeKernel.VoronoiK3.hashV301
      (NativeKernel.VoronoiK2.hashInt64Mix (NativeKernel.VoronoiK2.hashInt64Mix
        (NativeKernel.VoronoiK2.hashInt64Mix (NativeKernel.VoronoiK2.hashInt64Mix
          (NativeKernel.VoronoiK2.hashInt64Mix 14695981039346656037 (Int.ofNat e.tag)) e.wi) e.wj)
        (Int.ofNat e.ft0)) (Int.ofNat e.ft1)) e.vu) e.vv
  simp only [nk_hashV301_eq, ← nk_hashInt64Mix_eq]

private theorem trE301_beq (x y : NativeKernel.VoronoiK3.E301) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Key.beqK (trE301 x) (trE301 y) =
      NativeKernel.VoronoiK2.K2Key.beqK x y := by
  change (trE301 x == trE301 y) = (x == y)
  cases h : (x == y)
  · simp only [beq_eq_false_iff_ne] at h ⊢
    intro heq; exact h (trE301_inj heq)
  · simp only [beq_iff_eq] at h ⊢
    rw [h]

private theorem nk_coarsenV301_eq (modeId ftS ftO : Nat)
    (v : NativeKernel.VoronoiK3.V301) :
    trV301 (NativeKernel.VoronoiK3.coarsenV301 modeId ftS ftO v) =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.coarsenV301 modeId ftS ftO (trV301 v) := by
  rcases v with ⟨tag, a⟩
  unfold NativeKernel.VoronoiK3.coarsenV301 DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.coarsenV301 trV301
  dsimp only
  cases a with
  | nil => split_ifs <;> rfl
  | cons h t =>
    cases t <;> split_ifs <;> rfl

private theorem nk_d3EdgeTag_eq (modeId psiMode ftS ftO : Nat)
    (vu vv : NativeKernel.VoronoiK3.V301)
    (od : Int) (isCut : Bool) (wi wj : Int) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.d3EdgeTag modeId psiMode ftS ftO (trV301 vu) (trV301 vv) od isCut wi wj =
      let res := NativeKernel.VoronoiK3.d3EdgeTag modeId psiMode ftS ftO vu vv od isCut wi wj
      (res.1.map trE301, res.2) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.d3EdgeTag NativeKernel.VoronoiK3.d3EdgeTag
  by_cases hftO : (ftO == 0) = true
  · simp only [hftO, ↓reduceIte, trV301_cmp]
    by_cases hcut : isCut = true
    · simp only [hcut, ↓reduceIte]
      cases NativeKernel.VoronoiK3.V301.cmp vu vv <;> rfl
    · simp only [hcut, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · rfl
      · rfl
      · rfl
      · rfl
  · simp only [hftO, Bool.false_eq_true, ↓reduceIte, ← nk_coarsenV301_eq, trV301_cmp]
    set eu := NativeKernel.VoronoiK3.coarsenV301 modeId ftS ftO vu
    set ev := NativeKernel.VoronoiK3.coarsenV301 modeId ftS ftO vv
    have hbeq : (trV301 eu == trV301 ev) = (eu == ev) := trV301_beq eu ev
    cases NativeKernel.VoronoiK3.V301.cmp eu ev <;> simp only [hbeq] <;> split_ifs <;> rfl

private theorem nk_oWithCut301_eq (psiMode : Nat)
    (o : NativeKernel.VoronoiK3.V301) (cv : Int) :
    trV301 (NativeKernel.VoronoiK3.oWithCut301 psiMode o cv) =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.oWithCut301 psiMode (trV301 o) cv := by
  unfold NativeKernel.VoronoiK3.oWithCut301 DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.oWithCut301 trV301
  split_ifs <;> rfl

private theorem option_bind_map {α β γ : Type} (o : Option α) (f : α → Option β) (g : β → γ) :
    (o.bind f).map g = o.bind (fun a => (f a).map g) := by
  cases o <;> rfl

private theorem option_bind_eq_map {α β γ : Type}
    {o₁ o₂ : Option α} (ho : o₁ = o₂)
    {f₁ : α → Option γ} {f₂ : α → Option β} {g : β → γ}
    (hf : ∀ a, f₁ a = (f₂ a).map g) :
    o₁.bind f₁ = (o₂.bind f₂).map g := by
  subst ho
  cases o₁ with
  | none => rfl
  | some a => exact hf a

private theorem option_bind_map_eq {α₁ α₂ β γ : Type}
    {o₁ : Option α₂} {o₂ : Option α₁} {f : α₁ → α₂} (ho : o₁ = o₂.map f)
    {k₁ : α₂ → Option γ} {k₂ : α₁ → Option β} {g : β → γ}
    (hk : ∀ a, k₁ (f a) = (k₂ a).map g) :
    o₁.bind k₁ = (o₂.bind k₂).map g := by
  rw [ho]
  cases o₂ with
  | none => rfl
  | some a => exact hk a

private theorem nk_decodeSkel301_eq (data : Array Int) (pos : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.decodeSkel301 data pos =
      (NativeKernel.VoronoiK3.decodeSkel301 data pos).map
        (fun (sk, p') => (trSkel301 sk, p')) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.decodeSkel301 NativeKernel.VoronoiK3.decodeSkel301
  have hft : ∀ c : Nat, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.ftCodeOfExport c =
      NativeKernel.VoronoiK3.ftCodeOfExport c := fun c => by cases c <;> rfl
  have hrDdd : ∀ (dt : Array Int) (q : Nat),
      (do
        let (d0, q) ← DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNat dt q; let (d1, q) ← DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNat dt q
        let (d2, q) ← DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNat dt q; let (f12, q) ← DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNat dt q
        let (f20, q) ← DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNat dt q; let (f01, q) ← DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNat dt q
        some ((d0, d1, d2, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.ftCodeOfExport f12, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.ftCodeOfExport f20,
               DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.ftCodeOfExport f01), q)) =
      (do
        let (d0, q) ← NativeKernel.IntStream.readNat dt q; let (d1, q) ← NativeKernel.IntStream.readNat dt q
        let (d2, q) ← NativeKernel.IntStream.readNat dt q; let (f12, q) ← NativeKernel.IntStream.readNat dt q
        let (f20, q) ← NativeKernel.IntStream.readNat dt q; let (f01, q) ← NativeKernel.IntStream.readNat dt q
        some ((d0, d1, d2, NativeKernel.VoronoiK3.ftCodeOfExport f12, NativeKernel.VoronoiK3.ftCodeOfExport f20,
               NativeKernel.VoronoiK3.ftCodeOfExport f01), q)) := by
    intro dt q
    simp only [Bind.bind, Option.bind, nk_readNat_eq, hft]
  have hrSdd : ∀ (dt : Array Int) (q : Nat),
      (do
        let (du, q) ← DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNat dt q; let (dv, q) ← DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNat dt q
        let (fd, q) ← DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNat dt q; let (fsv, q) ← DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNat dt q
        let (fsu, q) ← DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNat dt q
        some ((du, dv, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.ftCodeOfExport fd, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.ftCodeOfExport fsv,
               DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.ftCodeOfExport fsu), q)) =
      (do
        let (du, q) ← NativeKernel.IntStream.readNat dt q; let (dv, q) ← NativeKernel.IntStream.readNat dt q
        let (fd, q) ← NativeKernel.IntStream.readNat dt q; let (fsv, q) ← NativeKernel.IntStream.readNat dt q
        let (fsu, q) ← NativeKernel.IntStream.readNat dt q
        some ((du, dv, NativeKernel.VoronoiK3.ftCodeOfExport fd, NativeKernel.VoronoiK3.ftCodeOfExport fsv,
               NativeKernel.VoronoiK3.ftCodeOfExport fsu), q)) := by
    intro dt q
    simp only [Bind.bind, Option.bind, nk_readNat_eq, hft]
  have hrb : ∀ d p, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readBool d p = NativeKernel.IntStream.readBool d p :=
    fun _ _ => rfl
  have hrnp : ∀ d p, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNatPair d p = NativeKernel.IntStream.readNatPair d p :=
    fun _ _ => rfl
  have hrArrB := nk_readArray_eq _ _ hrb
  have hrArrNP := nk_readArray_eq _ _ hrnp
  have hrArrNat := nk_readArray_eq _ _ (fun d p => (nk_readNatArray_eq d p).symm)
  have hrArrDdd := nk_readArray_eq _ _ hrDdd
  have hrArrSdd := nk_readArray_eq _ _ hrSdd
  have hrArrSddArr := nk_readArray_eq _ _ (fun d p => (hrArrSdd d p).symm)
  dsimp only [Bind.bind]
  refine option_bind_eq_map (nk_readNat_eq _ _).symm fun ⟨_, _⟩ => ?_
  refine option_bind_eq_map (nk_readNat_eq _ _).symm fun ⟨_, _⟩ => ?_
  refine option_bind_eq_map (nk_readNat_eq _ _).symm fun ⟨_, _⟩ => ?_
  refine option_bind_eq_map (nk_readNat_eq _ _).symm fun ⟨_, _⟩ => ?_
  refine option_bind_eq_map (nk_readNatArray_eq _ _).symm fun ⟨_, _⟩ => ?_
  refine option_bind_eq_map (hrArrB _ _).symm fun ⟨_, _⟩ => ?_
  refine option_bind_eq_map (hrArrNP _ _).symm fun ⟨_, _⟩ => ?_
  refine option_bind_eq_map (nk_readNatArray_eq _ _).symm fun ⟨_, _⟩ => ?_
  refine option_bind_eq_map (nk_readNatArray_eq _ _).symm fun ⟨_, _⟩ => ?_
  refine option_bind_eq_map (nk_readNatArray_eq _ _).symm fun ⟨_, _⟩ => ?_
  refine option_bind_eq_map (hrArrNat _ _).symm fun ⟨_, _⟩ => ?_
  refine option_bind_eq_map (hrArrDdd _ _).symm fun ⟨_, _⟩ => ?_
  refine option_bind_eq_map (hrArrSddArr _ _).symm fun ⟨_, _⟩ => ?_
  refine option_bind_eq_map (nk_readNatArray_eq _ _).symm fun ⟨_, _⟩ => ?_
  refine option_bind_eq_map (hrArrB _ _).symm fun ⟨_, _⟩ => ?_
  refine option_bind_eq_map (hrArrB _ _).symm fun ⟨_, _⟩ => ?_
  rfl

private theorem nk_decodeK301FullMother_eq (data : Array Int) (pos : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.decodeK301FullMother data pos =
      (NativeKernel.VoronoiK3.decodeK301FullMother data pos).map
        (fun (m, p') => (trK301FullMother m, p')) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.decodeK301FullMother
    NativeKernel.VoronoiK3.decodeK301FullMother
  simp only [Bind.bind, option_bind_map, nk_readInt_eq, nk_readIntArray_eq]
  rfl

private theorem nk_decodeK301FullItem_eq (data : Array Int) (pos : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.decodeK301FullItem data pos =
      (NativeKernel.VoronoiK3.decodeK301FullItem data pos).map
        (fun (it, p') => (trK301FullItem it, p')) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.decodeK301FullItem
    NativeKernel.VoronoiK3.decodeK301FullItem
  have hrni : ∀ d p, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNatIntPair d p =
      NativeKernel.IntStream.readNatIntPair d p := fun _ _ => rfl
  simp only [Bind.bind, option_bind_map, nk_readNat_eq, nk_readInt_eq,
    nk_readList_eq _ _ hrni]
  rfl

private theorem nk_decodeK301FullHdr_eq (data : Array Int) :
    NativeKernel.VoronoiK3.decodeK301FullHdr data =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.decodeK301FullHdr data := rfl

private theorem nk_decodeK301FullCert_eq (data : Array Int) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.decodeK301FullCert data =
      (NativeKernel.VoronoiK3.decodeK301FullCert data).map trK301FullCert := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.decodeK301FullCert
    NativeKernel.VoronoiK3.decodeK301FullCert
  have hrnt : ∀ d p, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNatTriple d p =
      NativeKernel.IntStream.readNatTriple d p := fun _ _ => rfl
  simp only [Bind.bind, option_bind_map, nk_decodeK301FullHdr_eq]
  cases DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.decodeK301FullHdr data with
  | none => rfl
  | some hp =>
    rcases hp with ⟨⟨tag, nTarget, B, K, d, uNum, uDen, den, gmc, gmt, cSS, c2Flag,
      e1Flag, psiMode, modeId, noOrd00⟩, p16⟩
    dsimp only [Option.bind]
    by_cases htag : (tag != 301) = true
    · simp only [htag, ↓reduceIte]; rfl
    · simp only [htag, Bool.false_eq_true, ↓reduceIte, nk_readList_eq _ _ hrnt]
      cases DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readList DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.readNatTriple data p16 with
      | none => rfl
      | some gbp =>
        rcases gbp with ⟨gBounds, p17⟩
        dsimp only [Option.bind]
        rw [nk_readArray_map trSkel301 _ _ nk_decodeSkel301_eq]
        cases NativeKernel.IntStream.readArray NativeKernel.VoronoiK3.decodeSkel301 data p17 with
        | none => rfl
        | some skp =>
          rcases skp with ⟨skels, p18⟩
          dsimp only [Option.map_some, Option.bind]
          rw [nk_readArray_map trK301FullMother _ _ nk_decodeK301FullMother_eq]
          cases NativeKernel.IntStream.readArray NativeKernel.VoronoiK3.decodeK301FullMother data p18 with
          | none => rfl
          | some mtp =>
            rcases mtp with ⟨mothers, p19⟩
            dsimp only [Option.map_some, Option.bind]
            rw [nk_readArray_map trK301FullItem _ _ nk_decodeK301FullItem_eq]
            cases NativeKernel.IntStream.readArray NativeKernel.VoronoiK3.decodeK301FullItem data p19 with
            | none => rfl
            | some itp =>
              rcases itp with ⟨items, p20⟩
              dsimp only [Option.map_some, Option.bind]
              by_cases hp : (p20 == data.size) = true
              · simp only [hp, ↓reduceIte]; rfl
              · simp only [hp, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem nk_mkSkelMeta301_eq
    (sk : NativeKernel.VoronoiK3.Skel301) (modeId : Nat) :
    trSkelMeta301 (NativeKernel.VoronoiK3.mkSkelMeta301 sk modeId) =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkSkelMeta301 (trSkel301 sk) modeId := by
  unfold trSkelMeta301 NativeKernel.VoronoiK3.mkSkelMeta301
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkSkelMeta301 trSkel301
  dsimp only
  congr 1
  rw [Array.map_ofFn]
  congr 1
  funext j
  dsimp only [Function.comp_apply]
  split_ifs <;> rfl

private theorem nk_sv_eq (m : NativeKernel.VoronoiK3.SkelMeta301)
    (i g : Nat) :
    trV301 (m.sv i g) = (trSkelMeta301 m).sv i g := by
  unfold NativeKernel.VoronoiK3.SkelMeta301.sv DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.SkelMeta301.sv
    trSkelMeta301 trV301
  dsimp only
  split_ifs <;> rfl

private theorem nk_svCap_eq (m : NativeKernel.VoronoiK3.SkelMeta301)
    (side g diag : Nat) :
    trV301 (m.svCap side g diag) = (trSkelMeta301 m).svCap side g diag := by
  unfold NativeKernel.VoronoiK3.SkelMeta301.svCap DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.SkelMeta301.svCap
    trSkelMeta301 trV301
  dsimp only
  split_ifs <;> rfl

private theorem nk_oWide_eq (m : NativeKernel.VoronoiK3.SkelMeta301)
    (p3 n3 : Int) :
    trV301 (m.oWide p3 n3) = (trSkelMeta301 m).oWide p3 n3 := by
  unfold NativeKernel.VoronoiK3.SkelMeta301.oWide DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.SkelMeta301.oWide
    trSkelMeta301 trV301
  dsimp only
  split_ifs <;> rfl

private theorem nk_o4_eq (m : NativeKernel.VoronoiK3.SkelMeta301)
    (i : Nat) (u v : Int) (isCap : Bool) (capPos : Int) :
    trV301 (m.o4 i u v isCap capPos) = (trSkelMeta301 m).o4 i u v isCap capPos := by
  unfold NativeKernel.VoronoiK3.SkelMeta301.o4 DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.SkelMeta301.o4
    trSkelMeta301 trV301
  dsimp only
  split_ifs <;> rfl

private theorem nk_o3_eq (m : NativeKernel.VoronoiK3.SkelMeta301)
    (i : Nat) (p3 n3 : Int) (isCap : Bool) (capSide : Int) :
    trV301 (m.o3 i p3 n3 isCap capSide) = (trSkelMeta301 m).o3 i p3 n3 isCap capSide := by
  unfold NativeKernel.VoronoiK3.SkelMeta301.o3 DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.SkelMeta301.o3
    trSkelMeta301 trV301
  dsimp only
  split_ifs <;> rfl

private theorem nk_d3States_eq (modeId gMaxAll : Nat) :
    NativeKernel.VoronoiK3.d3States modeId gMaxAll =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.d3States modeId gMaxAll := rfl

private theorem nk_d3NextStates_eq (modeId gMaxAll : Nat) (sc : Nat × Nat) :
    NativeKernel.VoronoiK3.d3NextStates modeId gMaxAll sc =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.d3NextStates modeId gMaxAll sc := rfl

private theorem nk_psiExp301_eq (psiMode : Nat) (ps0 : Bool × Nat) :
    ∀ (rem : Nat),
      NativeKernel.VoronoiK3.psiExp301 psiMode ps0 rem =
        DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.psiExp301 psiMode ps0 rem := by
  intro rem
  induction rem generalizing ps0 with
  | zero => rfl
  | succ rem ih =>
    unfold NativeKernel.VoronoiK3.psiExp301 DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.psiExp301
    have hm : NativeKernel.VoronoiK3.psiMoves301 psiMode ps0.1 ps0.2 =
        DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.psiMoves301 psiMode ps0.1 ps0.2 := rfl
    rw [hm]
    congr 1
    funext x
    rcases x with ⟨isC, wi, wj, u', p'⟩
    dsimp only
    rw [ih (u', p')]

private theorem nk_psiSeqTrans301_eq (nBef nAft e1Flag psiMode : Nat) :
    NativeKernel.VoronoiK3.psiSeqTrans301 nBef nAft e1Flag psiMode =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.psiSeqTrans301 nBef nAft e1Flag psiMode := by
  unfold NativeKernel.VoronoiK3.psiSeqTrans301 DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.psiSeqTrans301
  split_ifs <;> simp only [nk_psiExp301_eq]

private theorem nk_vertexCutFlags301_eq (psiMode : Nat) (psIn : Bool × Nat)
    (moves : List (Bool × Int × Int)) :
    NativeKernel.VoronoiK3.vertexCutFlags301 psiMode psIn moves =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.vertexCutFlags301 psiMode psIn moves := by
  unfold NativeKernel.VoronoiK3.vertexCutFlags301 DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.vertexCutFlags301
  split_ifs
  · rfl
  · suffices hgo : ∀ (cur : Bool × Nat) (ms : List (Bool × Int × Int)),
        NativeKernel.VoronoiK3.vertexCutFlags301.go psiMode cur ms =
          DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.vertexCutFlags301.go psiMode cur ms from hgo psIn moves
    intro cur ms
    induction ms generalizing cur with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨ic, wi, wj⟩
      unfold NativeKernel.VoronoiK3.vertexCutFlags301.go
        DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.vertexCutFlags301.go
      have hm : NativeKernel.VoronoiK3.psiMoves301 psiMode cur.1 cur.2 =
          DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.psiMoves301 psiMode cur.1 cur.2 := rfl
      rw [hm]
      cases (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.psiMoves301 psiMode cur.1 cur.2).find?
          (fun (ic2, wi2, wj2, _, _) => ic2 == ic && wi2 == wi && wj2 == wj) with
      | none => rfl
      | some nxt =>
        rcases nxt with ⟨_, _, _, u1, p1⟩
        dsimp only
        rw [ih (u1, p1)]
        rfl

private theorem nk_allowedG301_eq (gBounds : List (Nat × Nat × Nat)) (earFm : List Nat)
    (gLo gmc gmt i g : Nat) :
    NativeKernel.VoronoiK3.allowedG301 gBounds earFm gLo gmc gmt i g =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allowedG301 gBounds earFm gLo gmc gmt i g := rfl

private theorem nk_mergeOrdAux_map {α β : Type} [Ord α] [Ord β] (f : α → β)
    (hcmp : ∀ x y : α, compare (f x) (f y) = compare x y) :
    ∀ (fuel : Nat) (xs ys acc : List α),
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mergeOrdAux fuel (xs.map f) (ys.map f) (acc.map f) =
        (NativeKernel.VoronoiK3.mergeOrdAux fuel xs ys acc).map f := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs ys acc
    simp [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mergeOrdAux, NativeKernel.VoronoiK3.mergeOrdAux]
  | succ fuel ih =>
    intro xs ys acc
    cases xs with
    | nil =>
      simp [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mergeOrdAux, NativeKernel.VoronoiK3.mergeOrdAux]
    | cons x xs' =>
      cases ys with
      | nil =>
        simp [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mergeOrdAux, NativeKernel.VoronoiK3.mergeOrdAux]
      | cons y ys' =>
        simp only [List.map_cons, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mergeOrdAux,
          NativeKernel.VoronoiK3.mergeOrdAux, hcmp]
        cases compare x y with
        | lt => exact ih xs' (y :: ys') (x :: acc)
        | eq => exact ih xs' ys' (x :: acc)
        | gt => exact ih (x :: xs') ys' (y :: acc)

private theorem nk_sortDedupAux_map {α β : Type} [Ord α] [Ord β] (f : α → β)
    (hcmp : ∀ x y : α, compare (f x) (f y) = compare x y) :
    ∀ (fuel : Nat) (xs : List α),
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sortDedupAux fuel (xs.map f) =
        (NativeKernel.VoronoiK3.sortDedupAux fuel xs).map f := by
  intro fuel
  induction fuel with
  | zero => intro xs; rfl
  | succ fuel ih =>
    intro xs
    cases xs with
    | nil => rfl
    | cons x rest =>
      cases rest with
      | nil => rfl
      | cons y rest' =>
        simp only [List.map_cons]
        unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sortDedupAux NativeKernel.VoronoiK3.sortDedupAux
        dsimp only
        have hlen : (f x :: f y :: rest'.map f).length = (x :: y :: rest').length := by simp
        have ht : (f x :: f y :: rest'.map f).take ((x :: y :: rest').length / 2) =
            ((x :: y :: rest').take ((x :: y :: rest').length / 2)).map f := by
          change ((x :: y :: rest').map f).take _ = _; rw [List.map_take]
        have hd : (f x :: f y :: rest'.map f).drop ((x :: y :: rest').length / 2) =
            ((x :: y :: rest').drop ((x :: y :: rest').length / 2)).map f := by
          change ((x :: y :: rest').map f).drop _ = _; rw [List.map_drop]
        rw [hlen, ht, hd, ih, ih]
        simp only [List.length_map]
        exact nk_mergeOrdAux_map f hcmp _ _ _ []

private theorem nk_sortDedupOrd_map {α β : Type} [Ord α] [Ord β] (f : α → β)
    (hcmp : ∀ x y : α, compare (f x) (f y) = compare x y) (xs : List α) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sortDedupOrd (xs.map f) =
      (NativeKernel.VoronoiK3.sortDedupOrd xs).map f := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sortDedupOrd NativeKernel.VoronoiK3.sortDedupOrd
  rw [List.length_map, nk_sortDedupAux_map f hcmp, list_toArray_map]

private theorem nk_collectKeys301_map {α β : Type} (f : α → β)
    (m : NativeKernel.VoronoiK2.K2Map α Unit) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.collectKeys301 (mapK2Map f id m) =
      (NativeKernel.VoronoiK3.collectKeys301 m).map f := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.collectKeys301 NativeKernel.VoronoiK3.collectKeys301 mapK2Map
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
  suffices hL : ∀ (L : List (Option (α × Unit))) (acc : List α),
      L.foldl (fun a ent =>
        match Option.map (fun (k, v) => (f k, id v)) ent with
        | some (k, _) => k :: a
        | none => a) (acc.map f) =
      (L.foldl (fun a ent =>
        match ent with
        | some (k, _) => k :: a
        | none => a) acc).map f from hL m.buckets.toList []
  intro L
  induction L with
  | nil => intro acc; rfl
  | cons hd tl ih =>
    intro acc
    cases hd with
    | none => exact ih acc
    | some kv =>
      rcases kv with ⟨k, u⟩
      exact ih (k :: acc)

private theorem nk_pv_eq (tb : NativeKernel.VoronoiK3.BndTable301)
    (v : NativeKernel.VoronoiK3.V301) :
    (trBndTable301 tb).pv (trV301 v) = tb.pv v := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.BndTable301.pv NativeKernel.VoronoiK3.BndTable301.pv trBndTable301
  dsimp only
  rw [mapK2Map_find? trV301 id trV301_hash trV301_beq tb.pMap v]
  cases tb.pMap.find? v <;> rfl

private theorem nk_eLxLe_eq (tb : NativeKernel.VoronoiK3.BndTable301)
    (ftS ftO : Nat) (vu vv : NativeKernel.VoronoiK3.V301)
    (od : Int) (isCut : Bool) (wi wj : Int) :
    (trBndTable301 tb).eLxLe ftS ftO (trV301 vu) (trV301 vv) od isCut wi wj =
      tb.eLxLe ftS ftO vu vv od isCut wi wj := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.BndTable301.eLxLe NativeKernel.VoronoiK3.BndTable301.eLxLe
    trBndTable301
  dsimp only
  rw [nk_d3EdgeTag_eq]
  cases NativeKernel.VoronoiK3.d3EdgeTag tb.modeId tb.psiMode ftS ftO vu vv od isCut wi wj with
  | mk oek sb =>
    cases oek with
    | none => rfl
    | some ek =>
      dsimp only [Option.map_some]
      rw [mapK2Map_find? trE301 id trE301_hash trE301_beq tb.lxMap ek,
          mapK2Map_find? trE301 id trE301_hash trE301_beq tb.leMap ek]
      cases tb.lxMap.find? ek <;> cases tb.leMap.find? ek <;> rfl

private theorem nk_addV_eq (acc : NativeKernel.VoronoiK3.Collect301Acc)
    (v : NativeKernel.VoronoiK3.V301) :
    trCollect301Acc (acc.addV v) = (trCollect301Acc acc).addV (trV301 v) := by
  unfold trCollect301Acc NativeKernel.VoronoiK3.Collect301Acc.addV
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.Collect301Acc.addV
  dsimp only
  rw [mapK2Map_find? trV301 id trV301_hash trV301_beq acc.vs v]
  cases acc.vs.find? v with
  | some _ => rfl
  | none =>
    dsimp only [Option.map_none]
    rw [← mapK2Map_insert_id trV301 trV301_hash trV301_beq]

private theorem nk_addO_eq (acc : NativeKernel.VoronoiK3.Collect301Acc)
    (o : NativeKernel.VoronoiK3.V301) :
    trCollect301Acc (acc.addO o) = (trCollect301Acc acc).addO (trV301 o) := by
  unfold trCollect301Acc NativeKernel.VoronoiK3.Collect301Acc.addO
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.Collect301Acc.addO
  dsimp only
  rw [mapK2Map_find? trV301 id trV301_hash trV301_beq acc.os o]
  cases acc.os.find? o with
  | some _ => rfl
  | none =>
    dsimp only [Option.map_none]
    rw [← mapK2Map_insert_id trV301 trV301_hash trV301_beq]

private theorem nk_addE_eq (acc : NativeKernel.VoronoiK3.Collect301Acc)
    (modeId psiMode ftS ftO : Nat)
    (vu vv : NativeKernel.VoronoiK3.V301)
    (od : Int) (isCut : Bool) (wi wj : Int) :
    trCollect301Acc (acc.addE modeId psiMode ftS ftO vu vv od isCut wi wj) =
      (trCollect301Acc acc).addE modeId psiMode ftS ftO (trV301 vu) (trV301 vv) od isCut wi wj := by
  unfold trCollect301Acc NativeKernel.VoronoiK3.Collect301Acc.addE
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.Collect301Acc.addE
  dsimp only
  rw [nk_d3EdgeTag_eq]
  cases NativeKernel.VoronoiK3.d3EdgeTag modeId psiMode ftS ftO vu vv od isCut wi wj with
  | mk oek _ =>
    cases oek with
    | none => rfl
    | some ek =>
      dsimp only [Option.map_some]
      rw [mapK2Map_find? trE301 id trE301_hash trE301_beq acc.es ek]
      cases acc.es.find? ek with
      | some _ => rfl
      | none =>
        dsimp only [Option.map_none]
        rw [← mapK2Map_insert_id trE301 trE301_hash trE301_beq]

private theorem nk_regFace_eq (st : NativeKernel.VoronoiK3.TermBuilder301)
    (v0 v1 v2 : NativeKernel.VoronoiK3.V301) (e0 e1 e2 : Int × Int) :
    (trTermBuilder301 st).regFace (trV301 v0) (trV301 v1) (trV301 v2) e0 e1 e2 =
      let res := st.regFace v0 v1 v2 e0 e1 e2
      (res.1, res.2.1, trTermBuilder301 res.2.2) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.TermBuilder301.regFace
    NativeKernel.VoronoiK3.TermBuilder301.regFace
  by_cases hc : st.collectOnly = true
  · simp only [trTermBuilder301, hc, ↓reduceIte]
  · have hc' : (trTermBuilder301 st).collectOnly = false := by simp [trTermBuilder301, hc]
    simp only [hc, hc', Bool.false_eq_true, ↓reduceIte]
    dsimp only [trTermBuilder301]
    simp only [nk_pv_eq]
    have hsf : ∀ x y z : Int × Int × Int, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sortFace3 x y z =
        NativeKernel.VoronoiK3.sortFace3 x y z := fun _ _ _ => rfl
    rw [hsf]
    rcases NativeKernel.VoronoiK3.sortFace3
        (st.tb.pv v0 - min (st.tb.pv v0) (min (st.tb.pv v1) (st.tb.pv v2)), e0.1, e0.2)
        (st.tb.pv v1 - min (st.tb.pv v0) (min (st.tb.pv v1) (st.tb.pv v2)), e1.1, e1.2)
        (st.tb.pv v2 - min (st.tb.pv v0) (min (st.tb.pv v1) (st.tb.pv v2)), e2.1, e2.2) with
      ⟨a0, a1, a2, b0, b1, b2, c0, c1, c2⟩
    let fk : NativeKernel.VoronoiK2.FaceKey := ⟨st.den, a0, a1, a2, b0, b1, b2, c0, c1, c2⟩
    have hfk : (⟨st.den, a0, a1, a2, b0, b1, b2, c0, c1, c2⟩ : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.FaceKey) =
        trFaceKey fk := rfl
    rw [hfk, mapK2Map_find? trFaceKey id trFaceKey_hash trFaceKey_beq st.fIdxMap fk]
    cases st.fIdxMap.find? fk with
    | some idx => rfl
    | none =>
      dsimp only [Option.map_none]
      simp only [Array.size_map, ← mapK2Map_insert_id trFaceKey trFaceKey_hash trFaceKey_beq,
        ← Array.map_push]
      rfl

private theorem nk_evalF_eq (st : NativeKernel.VoronoiK3.TermBuilder301)
    (v0 v1 v2 : NativeKernel.VoronoiK3.V301)
    (f0s f0o : Nat) (e0u e0v : NativeKernel.VoronoiK3.V301)
    (od0 : Int) (c0 : Bool) (w0i w0j : Int)
    (f1s f1o : Nat) (e1u e1v : NativeKernel.VoronoiK3.V301) (od1 : Int)
    (f2s f2o : Nat) (e2u e2v : NativeKernel.VoronoiK3.V301) (od2 : Int) :
    (trTermBuilder301 st).evalF (trV301 v0) (trV301 v1) (trV301 v2)
        f0s f0o (trV301 e0u) (trV301 e0v) od0 c0 w0i w0j
        f1s f1o (trV301 e1u) (trV301 e1v) od1
        f2s f2o (trV301 e2u) (trV301 e2v) od2 =
      let res := st.evalF v0 v1 v2 f0s f0o e0u e0v od0 c0 w0i w0j
        f1s f1o e1u e1v od1 f2s f2o e2u e2v od2
      (res.1, trTermBuilder301 res.2) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.TermBuilder301.evalF
    NativeKernel.VoronoiK3.TermBuilder301.evalF
  by_cases hc : st.collectOnly = true
  · simp only [trTermBuilder301, hc, ↓reduceIte, ← nk_addV_eq, ← nk_addE_eq]
  · have hc' : (trTermBuilder301 st).collectOnly = false := by
      simp [trTermBuilder301, hc]
    simp only [hc, hc', Bool.false_eq_true, ↓reduceIte]
    have htb : (trTermBuilder301 st).tb = trBndTable301 st.tb := rfl
    rw [htb, nk_eLxLe_eq, nk_eLxLe_eq, nk_eLxLe_eq, nk_regFace_eq]

private theorem nk_evalB_eq (st : NativeKernel.VoronoiK3.TermBuilder301)
    (oa ob : NativeKernel.VoronoiK3.V301)
    (isCut : Bool) (wi wj : Int) :
    (trTermBuilder301 st).evalB (trV301 oa) (trV301 ob) isCut wi wj =
      let res := st.evalB oa ob isCut wi wj
      (res.1, trTermBuilder301 res.2) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.TermBuilder301.evalB
    NativeKernel.VoronoiK3.TermBuilder301.evalB
  by_cases hc : st.collectOnly = true
  · simp only [trTermBuilder301, hc, ↓reduceIte, ← nk_addV_eq, ← nk_addO_eq, ← nk_addE_eq]
  · have hc' : (trTermBuilder301 st).collectOnly = false := by simp [trTermBuilder301, hc]
    simp only [hc, hc', Bool.false_eq_true, ↓reduceIte]
    dsimp only [trTermBuilder301]
    simp only [nk_pv_eq, nk_eLxLe_eq]
    dsimp only [trBndTable301]
    rw [mapK2Map_find? trV301 id trV301_hash trV301_beq st.tb.p1Map oa,
        mapK2Map_find? trV301 id trV301_hash trV301_beq st.tb.p1Map ob,
        mapK2Map_find? trV301 id trV301_hash trV301_beq st.tb.p2Map oa,
        mapK2Map_find? trV301 id trV301_hash trV301_beq st.tb.p2Map ob,
        mapK2Map_find? trV301 id trV301_hash trV301_beq st.tb.psiMap oa,
        mapK2Map_find? trV301 id trV301_hash trV301_beq st.tb.psiMap ob]
    have hoptD : ∀ (o : Option Int), (o.map id).getD 0 = o.getD 0 := fun o => by cases o <;> rfl
    simp only [hoptD]
    let pi := st.tb.pv oa
    let pj := st.tb.pv ob
    let lxle := st.tb.eLxLe 4 0 oa ob 0 isCut wi wj
    let c := min pi pj
    let wpi : Int := if st.e1Flag != 0 then wi * (st.tb.psiMap.find? oa).getD 0 else 0
    let wpj : Int := if st.e1Flag != 0 then wj * (st.tb.psiMap.find? ob).getD 0 else 0
    let bk : NativeKernel.VoronoiK2.BndKeyInt :=
      ⟨st.den, st.tb.L + c, pi - c, pj - c, lxle.1, lxle.2,
       (st.tb.p1Map.find? oa).getD 0, (st.tb.p1Map.find? ob).getD 0,
       (st.tb.p2Map.find? oa).getD 0, (st.tb.p2Map.find? ob).getD 0,
       wpi, wpj, isCut⟩
    have hbkEq :
        (⟨st.den, st.tb.L + c, pi - c, pj - c, lxle.1, lxle.2,
          (st.tb.p1Map.find? oa).getD 0, (st.tb.p1Map.find? ob).getD 0,
          (st.tb.p2Map.find? oa).getD 0, (st.tb.p2Map.find? ob).getD 0,
          wpi, wpj, isCut⟩ : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.BndKeyInt) = trBndKeyInt bk := rfl
    rw [hbkEq, mapK2Map_find? trBndKeyInt id trBndKeyInt_hash trBndKeyInt_beq st.bIdxMap bk]
    cases st.bIdxMap.find? bk with
    | some idx => rfl
    | none =>
      dsimp only [Option.map_none]
      simp only [Array.size_map, ← mapK2Map_insert_id trBndKeyInt trBndKeyInt_hash trBndKeyInt_beq,
        ← Array.map_push]
      rfl

private theorem list_foldl_map_state {α σ₁ σ₂ : Type} (h : σ₁ → σ₂)
    (f1 : σ₁ → α → σ₁) (f2 : σ₂ → α → σ₂)
    (hf : ∀ (s : σ₁) (a : α), f2 (h s) a = h (f1 s a)) :
    ∀ (L : List α) (s : σ₁), L.foldl f2 (h s) = h (L.foldl f1 s) := by
  intro L
  induction L with
  | nil => intro s; rfl
  | cons a rest ih =>
    intro s
    simp only [List.foldl_cons, hf]
    exact ih (f1 s a)

private theorem array_foldl_map_state {α σ₁ σ₂ : Type} (h : σ₁ → σ₂)
    (f1 : σ₁ → α → σ₁) (f2 : σ₂ → α → σ₂)
    (hf : ∀ (s : σ₁) (a : α), f2 (h s) a = h (f1 s a))
    (arr : Array α) (s : σ₁) :
    arr.foldl f2 (h s) = h (arr.foldl f1 s) := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact list_foldl_map_state h f1 f2 hf arr.toList s

private theorem list_foldl_map_both {α₁ α₂ σ₁ σ₂ : Type} (g : α₁ → α₂) (h : σ₁ → σ₂)
    (f1 : σ₁ → α₁ → σ₁) (f2 : σ₂ → α₂ → σ₂)
    (hf : ∀ (s : σ₁) (a : α₁), f2 (h s) (g a) = h (f1 s a)) :
    ∀ (L : List α₁) (s : σ₁), (L.map g).foldl f2 (h s) = h (L.foldl f1 s) := by
  intro L s
  rw [List.foldl_map]
  exact list_foldl_map_state h f1 (fun s' a => f2 s' (g a)) hf L s

private theorem array_foldlM_option_map {α₁ α₂ σ₁ σ₂ : Type} (g : α₁ → α₂) (h : σ₁ → σ₂)
    (f1 : σ₁ → α₁ → Option σ₁) (f2 : σ₂ → α₂ → Option σ₂)
    (hf : ∀ (s : σ₁) (a : α₁), f2 (h s) (g a) = (f1 s a).map h)
    (arr : Array α₁) (s : σ₁) :
    (arr.map g).foldlM f2 (h s) = (arr.foldlM f1 s).map h := by
  rw [← Array.foldlM_toList, ← Array.foldlM_toList, Array.toList_map]
  suffices hL : ∀ (L : List α₁) (s0 : σ₁),
      (L.map g).foldlM f2 (h s0) = (L.foldlM f1 s0).map h from hL arr.toList s
  intro L
  induction L with
  | nil => intro s0; rfl
  | cons a rest ih =>
    intro s0
    simp only [List.map_cons, List.foldlM_cons, Bind.bind, Option.bind, hf]
    cases f1 s0 a with
    | none => rfl
    | some s1 => exact ih s1

private theorem list_getD_map {α β : Type} (f : α → β) (L : List α) (i : Nat) (d : α) :
    (L.map f).getD i (f d) = f (L.getD i d) := by
  induction L generalizing i with
  | nil => rfl
  | cons hd tl ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i'

private theorem trV301_default :
    trV301 (default : NativeKernel.VoronoiK3.V301) = default := rfl

private theorem nk_evalLinkStep301_eq
    (meta_ : NativeKernel.VoronoiK3.SkelMeta301)
    (tb : NativeKernel.VoronoiK3.TermBuilder301)
    (e1Flag psiMode gMode iPrev iCur iNxt : Nat)
    (vsi vsn : NativeKernel.VoronoiK3.V301)
    (sc sn : Nat × Nat) (ftIn : Nat)
    (isCapPrev isCapCur isCapNxt : Bool) (capOLPos capORPos capSideCur capSideNxt : Int)
    (hasPrev hasCur hasNxt : Bool) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.evalLinkStep301 (trSkelMeta301 meta_) (trTermBuilder301 tb) e1Flag psiMode gMode
        iPrev iCur iNxt (trV301 vsi) (trV301 vsn) sc sn ftIn isCapPrev isCapCur isCapNxt
        capOLPos capORPos capSideCur capSideNxt hasPrev hasCur hasNxt =
      let res := NativeKernel.VoronoiK3.evalLinkStep301
        meta_ tb e1Flag psiMode gMode iPrev iCur iNxt vsi vsn sc sn ftIn
        isCapPrev isCapCur isCapNxt capOLPos capORPos capSideCur capSideNxt
        hasPrev hasCur hasNxt
      (res.1, trTermBuilder301 res.2) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.evalLinkStep301 NativeKernel.VoronoiK3.evalLinkStep301
  rcases sc with ⟨gi, ti⟩
  rcases sn with ⟨gn, tn⟩
  dsimp only
  let mapDesc : (NativeKernel.VoronoiK3.V301 ×
      NativeKernel.VoronoiK3.V301 ×
      NativeKernel.VoronoiK3.V301 × Nat × Nat) →
      (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.V301 × DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.V301 × DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.V301 × Nat × Nat) :=
    fun (a, b, c, d, e) => (trV301 a, trV301 b, trV301 c, d, e)
  have hoRB :
      (if gi == 0 then (trSkelMeta301 meta_).oWide (Int.ofNat ((ti >>> 1) &&& 1)) (Int.ofNat (ti &&& 1))
       else if gn == 0 then (trSkelMeta301 meta_).oWide (Int.ofNat ((tn >>> 1) &&& 1)) (Int.ofNat (tn &&& 1))
       else (trSkelMeta301 meta_).o4 (if hasCur then iCur else 0) (if gi ≥ 2 then 1 else 0)
         (if gn ≥ 2 then 1 else 0) ((isCapCur || isCapNxt) && !(isCapCur && !isCapNxt && gn == 1)) capORPos) =
      trV301 (if gi == 0 then meta_.oWide (Int.ofNat ((ti >>> 1) &&& 1)) (Int.ofNat (ti &&& 1))
        else if gn == 0 then meta_.oWide (Int.ofNat ((tn >>> 1) &&& 1)) (Int.ofNat (tn &&& 1))
        else meta_.o4 (if hasCur then iCur else 0) (if gi ≥ 2 then 1 else 0)
          (if gn ≥ 2 then 1 else 0) ((isCapCur || isCapNxt) && !(isCapCur && !isCapNxt && gn == 1)) capORPos) := by
    split_ifs <;> simp [nk_oWide_eq, nk_o4_eq]
  set oRB_nk := if gi == 0 then meta_.oWide (Int.ofNat ((ti >>> 1) &&& 1)) (Int.ofNat (ti &&& 1))
    else if gn == 0 then meta_.oWide (Int.ofNat ((tn >>> 1) &&& 1)) (Int.ofNat (tn &&& 1))
    else meta_.o4 (if hasCur then iCur else 0) (if gi ≥ 2 then 1 else 0)
      (if gn ≥ 2 then 1 else 0) ((isCapCur || isCapNxt) && !(isCapCur && !isCapNxt && gn == 1)) capORPos
  rw [hoRB]
  have hbef :
      (if gi == 1 then
        let oLB :=
          if gMode == 0 then
            if ti ≤ 1 then (trSkelMeta301 meta_).o4 (if hasPrev then iPrev else 0) (Int.ofNat ti) 0 (isCapPrev || isCapCur)
            else (trSkelMeta301 meta_).oWide 0 0
          else if gMode == 2 then
            (trSkelMeta301 meta_).o4 (if hasPrev then iPrev else 0) (Int.ofNat ti) 0 (isCapPrev || isCapCur)
          else
            if ti ≤ 1 then (trSkelMeta301 meta_).o4 (if hasPrev then iPrev else 0) (Int.ofNat ti) 0 (isCapPrev || isCapCur) capOLPos
            else (trSkelMeta301 meta_).oWide (Int.ofNat (ti - 2)) 0
        [(trV301 vsi, oLB, trV301 oRB_nk, 5, 5)]
      else if gi ≥ 2 then
        let mids := (List.range (gi - 1)).map fun m =>
          (trSkelMeta301 meta_).o3 (if hasCur then iCur else 0) (if m > 0 then 1 else 0) (if m < gi - 2 then 1 else 0) isCapCur capSideCur
        let inner := (List.range (gi - 2)).map fun k =>
          let m := k + 1
          (trV301 vsi, mids.getD (m - 1) default, mids.getD m default, 4, 4)
        inner ++ [(trV301 vsi, mids.getD (gi - 2) default, trV301 oRB_nk, 5, 4)]
      else []) =
      (if gi == 1 then
        let oLB :=
          if gMode == 0 then
            if ti ≤ 1 then meta_.o4 (if hasPrev then iPrev else 0) (Int.ofNat ti) 0 (isCapPrev || isCapCur)
            else meta_.oWide 0 0
          else if gMode == 2 then
            meta_.o4 (if hasPrev then iPrev else 0) (Int.ofNat ti) 0 (isCapPrev || isCapCur)
          else
            if ti ≤ 1 then meta_.o4 (if hasPrev then iPrev else 0) (Int.ofNat ti) 0 (isCapPrev || isCapCur) capOLPos
            else meta_.oWide (Int.ofNat (ti - 2)) 0
        [(vsi, oLB, oRB_nk, 5, 5)]
      else if gi ≥ 2 then
        let mids := (List.range (gi - 1)).map fun m =>
          meta_.o3 (if hasCur then iCur else 0) (if m > 0 then 1 else 0) (if m < gi - 2 then 1 else 0) isCapCur capSideCur
        let inner := (List.range (gi - 2)).map fun k =>
          let m := k + 1
          (vsi, mids.getD (m - 1) default, mids.getD m default, 4, 4)
        inner ++ [(vsi, mids.getD (gi - 2) default, oRB_nk, 5, 4)]
      else []).map mapDesc := by
    by_cases h1 : (gi == 1) = true
    · simp only [h1, ↓reduceIte, List.map_cons, List.map_nil, mapDesc]
      by_cases hg0 : (gMode == 0) = true
      · simp only [hg0, ↓reduceIte]
        by_cases hti : ti ≤ 1
        · simp only [hti, ↓reduceIte, nk_o4_eq]
        · simp only [hti, ↓reduceIte, nk_oWide_eq]
      · simp only [hg0, Bool.false_eq_true, ↓reduceIte]
        by_cases hg2 : (gMode == 2) = true
        · simp only [hg2, ↓reduceIte, nk_o4_eq]
        · simp only [hg2, Bool.false_eq_true, ↓reduceIte]
          by_cases hti : ti ≤ 1
          · simp only [hti, ↓reduceIte, nk_o4_eq]
          · simp only [hti, ↓reduceIte, nk_oWide_eq]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : gi ≥ 2
      · simp only [h2, ↓reduceIte]
        have hmids :
            ((List.range (gi - 1)).map fun m =>
              (trSkelMeta301 meta_).o3 (if hasCur then iCur else 0) (if m > 0 then 1 else 0) (if m < gi - 2 then 1 else 0) isCapCur capSideCur) =
            ((List.range (gi - 1)).map fun m =>
              meta_.o3 (if hasCur then iCur else 0) (if m > 0 then 1 else 0) (if m < gi - 2 then 1 else 0) isCapCur capSideCur).map trV301 := by
          rw [List.map_map]
          apply List.map_congr_left
          intro m _
          exact (nk_o3_eq meta_ _ _ _ _ _).symm
        rw [hmids, List.map_append, List.map_cons, List.map_nil]
        congr 1
        · conv_rhs => rw [List.map_map]
          apply List.map_congr_left
          intro k _
          simp only [Function.comp_apply, mapDesc, ← trV301_default, list_getD_map]
        · simp only [mapDesc, ← trV301_default, list_getD_map]
      · simp only [h2, ↓reduceIte]; rfl
  have haft :
      (if gn ≥ 2 then
        let o3f := (trSkelMeta301 meta_).o3 (if hasNxt then iNxt else 0) 0 (if gn ≥ 3 then 1 else 0) isCapNxt capSideNxt
        [(trV301 vsn, trV301 oRB_nk, o3f, 4, 5)]
      else []) =
      (if gn ≥ 2 then
        let o3f := meta_.o3 (if hasNxt then iNxt else 0) 0 (if gn ≥ 3 then 1 else 0) isCapNxt capSideNxt
        [(vsn, oRB_nk, o3f, 4, 5)]
      else []).map mapDesc := by
    by_cases hgn : gn ≥ 2
    · simp only [hgn, ↓reduceIte, List.map_cons, List.map_nil, mapDesc, nk_o3_eq]
    · simp only [hgn, ↓reduceIte]; rfl
  set bef_nk := if gi == 1 then
      let oLB :=
        if gMode == 0 then
          if ti ≤ 1 then meta_.o4 (if hasPrev then iPrev else 0) (Int.ofNat ti) 0 (isCapPrev || isCapCur)
          else meta_.oWide 0 0
        else if gMode == 2 then
          meta_.o4 (if hasPrev then iPrev else 0) (Int.ofNat ti) 0 (isCapPrev || isCapCur)
        else
          if ti ≤ 1 then meta_.o4 (if hasPrev then iPrev else 0) (Int.ofNat ti) 0 (isCapPrev || isCapCur) capOLPos
          else meta_.oWide (Int.ofNat (ti - 2)) 0
      [(vsi, oLB, oRB_nk, 5, 5)]
    else if gi ≥ 2 then
      let mids := (List.range (gi - 1)).map fun m =>
        meta_.o3 (if hasCur then iCur else 0) (if m > 0 then 1 else 0) (if m < gi - 2 then 1 else 0) isCapCur capSideCur
      let inner := (List.range (gi - 2)).map fun k =>
        let m := k + 1
        (vsi, mids.getD (m - 1) default, mids.getD m default, 4, 4)
      inner ++ [(vsi, mids.getD (gi - 2) default, oRB_nk, 5, 4)]
    else []
  set aft_nk := if gn ≥ 2 then
      let o3f := meta_.o3 (if hasNxt then iNxt else 0) 0 (if gn ≥ 3 then 1 else 0) isCapNxt capSideNxt
      [(vsn, oRB_nk, o3f, 4, 5)]
    else []
  rw [hbef, haft, List.length_map, List.length_map, ← nk_psiSeqTrans301_eq]
  exact list_foldl_map_state
    (h := fun (p : List ((Bool × Nat) × (Bool × Nat) × (Array Nat × Array Nat × Int)) ×
        NativeKernel.VoronoiK3.TermBuilder301) => (p.1, trTermBuilder301 p.2))
    _ _ (fun ⟨acc, st⟩ ⟨psIn, psOr, psOut, mBef, mAft⟩ => by
      dsimp only
      rw [← nk_vertexCutFlags301_eq, ← nk_vertexCutFlags301_eq, ← nk_oWithCut301_eq]
      have hcut : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.cutVOf301 psOr.2 =
          NativeKernel.VoronoiK3.cutVOf301 psOr.2 := rfl
      rw [hcut, nk_evalF_eq]
      have hInner :
          ∀ (desc : List (NativeKernel.VoronoiK3.V301 ×
              NativeKernel.VoronoiK3.V301 ×
              NativeKernel.VoronoiK3.V301 × Nat × Nat))
            (ms : List (Bool × Int × Int)) (cv : List Int)
            (tm0 : Array Nat × Array Nat × Int)
            (s0 : NativeKernel.VoronoiK3.TermBuilder301),
            ((List.zip (desc.map mapDesc) ms).zipIdx).foldl
              (fun (tm, s) (((vsk, oaB, obB, ftr, ftl), (ic, wi, wj)), idx) =>
                let oak := DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.oWithCut301 psiMode oaB (cv.getD idx 0)
                let obk := DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.oWithCut301 psiMode obB (cv.getD (idx + 1) 0)
                let (tb1, s1) := s.evalB oak obk ic wi wj
                let (tf1, s2) := s1.evalF vsk oak obk
                  4 0 oak obk 0 ic wi wj 4 ftr obk vsk 0 4 ftl vsk oak 0
                (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mergeTerm tm (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mergeTerm tb1 tf1), s2))
              (tm0, trTermBuilder301 s0) =
            let res := ((List.zip desc ms).zipIdx).foldl
              (fun (tm, s) (((vsk, oaB, obB, ftr, ftl), (ic, wi, wj)), idx) =>
                let oak := NativeKernel.VoronoiK3.oWithCut301 psiMode oaB (cv.getD idx 0)
                let obk := NativeKernel.VoronoiK3.oWithCut301 psiMode obB (cv.getD (idx + 1) 0)
                let (tb1, s1) := s.evalB oak obk ic wi wj
                let (tf1, s2) := s1.evalF vsk oak obk
                  4 0 oak obk 0 ic wi wj 4 ftr obk vsk 0 4 ftl vsk oak 0
                (NativeKernel.VoronoiK3.mergeTerm tm
                  (NativeKernel.VoronoiK3.mergeTerm tb1 tf1), s2))
              (tm0, s0)
            (res.1, trTermBuilder301 res.2) := by
        intro desc ms cv tm0 s0
        have hzip : (List.zip (desc.map mapDesc) ms).zipIdx =
            ((List.zip desc ms).zipIdx).map (fun ((d, m), idx) => ((mapDesc d, m), idx)) := by
          have hz1 : List.zip (desc.map mapDesc) ms = (List.zip desc ms).map (fun (d, m) => (mapDesc d, m)) := by
            induction desc generalizing ms with
            | nil => cases ms <;> rfl
            | cons x xs ih =>
              cases ms with
              | nil => rfl
              | cons y ys => simp [ih ys]
          rw [hz1, List.zipIdx_map]
          rfl
        rw [hzip]
        refine list_foldl_map_both
          (g := fun ((d, m), idx) => ((mapDesc d, m), idx))
          (h := fun (p : (Array Nat × Array Nat × Int) × NativeKernel.VoronoiK3.TermBuilder301) =>
            (p.1, trTermBuilder301 p.2))
          _ _ ?_ ((List.zip desc ms).zipIdx) (tm0, s0)
        intro ⟨tm, s⟩ ⟨⟨⟨vsk, oaB, obB, ftr, ftl⟩, ⟨ic, wi, wj⟩⟩, idx⟩
        dsimp only [mapDesc]
        rw [← nk_oWithCut301_eq, ← nk_oWithCut301_eq, nk_evalB_eq, nk_evalF_eq]
        rfl
      rw [hInner bef_nk mBef _ _ _, hInner aft_nk mAft _ _ _])
    _ ([], tb)

private theorem ite_bool_congr {α β : Type} (c : Bool) (f : α → β) (a₁ b₁ : β) (a₂ b₂ : α)
    (ha : a₁ = f a₂) (hb : b₁ = f b₂) :
    (if c = true then a₁ else b₁) = f (if c = true then a₂ else b₂) := by
  cases c <;> simp [ha, hb]

private theorem tr_comp {α β : Type} (tr : α → β)
    {f₁ : β → β} {f₂ : α → α} {x₁ : β} {x₂ : α}
    (hx : x₁ = tr x₂) (hf : ∀ s, f₁ (tr s) = tr (f₂ s)) :
    f₁ x₁ = tr (f₂ x₂) := by
  rw [hx, hf]

set_option maxHeartbeats 600000 in
private theorem nk_collectSkelUniv301_eq
    (cert : NativeKernel.VoronoiK3.K301FullCert)
    (sk : NativeKernel.VoronoiK3.Skel301)
    (st0 : NativeKernel.VoronoiK3.TermBuilder301) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.collectSkelUniv301 (trK301FullCert cert) (trSkel301 sk) (trTermBuilder301 st0) =
      trTermBuilder301 (NativeKernel.VoronoiK3.collectSkelUniv301 cert sk st0) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.collectSkelUniv301 NativeKernel.VoronoiK3.collectSkelUniv301
  have hmode : (trK301FullCert cert).modeId = cert.modeId := rfl
  rw [hmode, ← nk_mkSkelMeta301_eq]
  dsimp only [trK301FullCert, trSkel301]
  set meta_ := NativeKernel.VoronoiK3.mkSkelMeta301 sk cert.modeId
  have hdv : ∀ idx, (trSkelMeta301 meta_).dv.getD idx default = trV301 (meta_.dv.getD idx default) :=
    fun idx => array_map_getD trV301 meta_.dv idx default
  let f2_cb : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.TermBuilder301 → DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.TermBuilder301 := fun s1 =>
    sk.dddEdgeNbrs.foldl (fun s (d0, d1, d2, f12, f20, f01) =>
      let v0 := (trSkelMeta301 meta_).dv.getD d0 default
      let v1 := (trSkelMeta301 meta_).dv.getD d1 default
      let v2 := (trSkelMeta301 meta_).dv.getD d2 default
      (s.evalF v0 v1 v2 1 f12 v1 v2 0 false 0 0 1 f20 v2 v0 0 1 f01 v0 v1 0).2) s1
  let f2_nk : NativeKernel.VoronoiK3.TermBuilder301 → NativeKernel.VoronoiK3.TermBuilder301 := fun s1 =>
    sk.dddEdgeNbrs.foldl (fun s (d0, d1, d2, f12, f20, f01) =>
      let v0 := meta_.dv.getD d0 default; let v1 := meta_.dv.getD d1 default; let v2 := meta_.dv.getD d2 default
      (s.evalF v0 v1 v2 1 f12 v1 v2 0 false 0 0 1 f20 v2 v0 0 1 f01 v0 v1 0).2) s1
  let f3_cb : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.TermBuilder301 → DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.TermBuilder301 := fun s2 =>
    (List.range sk.K).foldl (fun s i =>
      let iprev := (i + sk.K - 1) % sk.K; let inext := (i + 1) % sk.K
      let isEar := (trSkelMeta301 meta_).earFu.contains i || (trSkelMeta301 meta_).earFm.contains i
      (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.d3States cert.modeId (max cert.gmc cert.gmt)).foldl (fun sA sc =>
        if !DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allowedG301 cert.gBounds (trSkelMeta301 meta_).earFm (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt i sc.1 then sA
        else
          let vsi := (trSkelMeta301 meta_).sv i sc.1
          let sB := { sA with coll := sA.coll.addV vsi }
          let sC := (sk.sddEdgeNbrs.getD i #[]).foldl (fun sX (du, dvi, fd, fsv, fsu) =>
            let vu := (trSkelMeta301 meta_).dv.getD du default; let vv := (trSkelMeta301 meta_).dv.getD dvi default
            (sX.evalF vsi vu vv 3 fd vu vv 0 false 0 0 3 fsv vv vsi 0 3 fsu vsi vu 0).2) sB
          (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.d3NextStates cert.modeId (max cert.gmc cert.gmt) sc).foldl (fun sD sn =>
            if !DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allowedG301 cert.gBounds (trSkelMeta301 meta_).earFm (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt inext sn.1 then sD
            else
              let vsn := (trSkelMeta301 meta_).sv inext sn.1
              let sE :=
                if isEar then sD
                else match (trSkelMeta301 meta_).dssAtFull.getD i none with
                  | none => sD
                  | some u =>
                    let dvj := (trSkelMeta301 meta_).dv.getD (sk.dssDeep.getD u 0) default
                    let rs := sk.dssRightIsSdd.getD u false
                    let ls := sk.dssLeftIsSdd.getD u false
                    (sD.evalF vsi vsn dvj
                      2 (if rs then 3 else 2) vsn dvj ((trSkelMeta301 meta_).dssOdR.getD u 0) false 0 0
                      2 (if ls then 3 else 2) dvj vsi ((trSkelMeta301 meta_).dssOdL.getD u 0)
                      2 5 vsi vsn 0).2
              (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.evalLinkStep301 (trSkelMeta301 meta_) sE cert.e1Flag cert.psiMode cert.modeId iprev i inext vsi vsn sc sn
                ((trSkelMeta301 meta_).ssoInnerFt.getD i 2) false false false 0 0 0 0 true true true).2) sC) s) s2
  let f3_nk : NativeKernel.VoronoiK3.TermBuilder301 → NativeKernel.VoronoiK3.TermBuilder301 := fun s2 =>
    (List.range sk.K).foldl (fun s i =>
      let iprev := (i + sk.K - 1) % sk.K; let inext := (i + 1) % sk.K
      let isEar := meta_.earFu.contains i || meta_.earFm.contains i
      (NativeKernel.VoronoiK3.d3States cert.modeId (max cert.gmc cert.gmt)).foldl (fun sA sc =>
        if !NativeKernel.VoronoiK3.allowedG301 cert.gBounds meta_.earFm (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt i sc.1 then sA
        else
          let vsi := meta_.sv i sc.1
          let sB := { sA with coll := sA.coll.addV vsi }
          let sC := (sk.sddEdgeNbrs.getD i #[]).foldl (fun sX (du, dvi, fd, fsv, fsu) =>
            let vu := meta_.dv.getD du default; let vv := meta_.dv.getD dvi default
            (sX.evalF vsi vu vv 3 fd vu vv 0 false 0 0 3 fsv vv vsi 0 3 fsu vsi vu 0).2) sB
          (NativeKernel.VoronoiK3.d3NextStates cert.modeId (max cert.gmc cert.gmt) sc).foldl (fun sD sn =>
            if !NativeKernel.VoronoiK3.allowedG301 cert.gBounds meta_.earFm (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt inext sn.1 then sD
            else
              let vsn := meta_.sv inext sn.1
              let sE :=
                if isEar then sD
                else match meta_.dssAtFull.getD i none with
                  | none => sD
                  | some u =>
                    let dvj := meta_.dv.getD (sk.dssDeep.getD u 0) default
                    let rs := sk.dssRightIsSdd.getD u false
                    let ls := sk.dssLeftIsSdd.getD u false
                    (sD.evalF vsi vsn dvj
                      2 (if rs then 3 else 2) vsn dvj (meta_.dssOdR.getD u 0) false 0 0
                      2 (if ls then 3 else 2) dvj vsi (meta_.dssOdL.getD u 0)
                      2 5 vsi vsn 0).2
              (NativeKernel.VoronoiK3.evalLinkStep301 meta_ sE cert.e1Flag cert.psiMode cert.modeId iprev i inext vsi vsn sc sn
                (meta_.ssoInnerFt.getD i 2) false false false 0 0 0 0 true true true).2) sC) s) s2
  let f4_cb : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.TermBuilder301 → DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.TermBuilder301 := fun s3 =>
    (trSkelMeta301 meta_).ears.foldl (fun s (rep, fu, fm, fv) =>
      let dvj := (trSkelMeta301 meta_).dv.getD (sk.dssDeep.getD rep 0) default
      let rs := sk.dssRightIsSdd.getD rep false
      let ls := sk.dssLeftIsSdd.getD rep false
      (List.range (cert.gmc + 1)).foldl (fun s1 gf =>
        if gf < (if cert.modeId == 2 then 1 else 0) || !DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allowedG301 cert.gBounds (trSkelMeta301 meta_).earFm (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt fu gf then s1
        else
          let vsu := (trSkelMeta301 meta_).sv fu gf
          (List.range cert.gmt).foldl (fun s2 gm0 =>
            let gm := gm0 + 1
            if !DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allowedG301 cert.gBounds (trSkelMeta301 meta_).earFm (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt fm gm then s2
            else
              let vsm := (trSkelMeta301 meta_).sv fm gm
              (List.range (cert.gmc + 1)).foldl (fun s3 gv =>
                if gv < (if cert.modeId == 2 then 1 else 0) || !DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allowedG301 cert.gBounds (trSkelMeta301 meta_).earFm (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt fv gv then s3
                else
                  let vsv := (trSkelMeta301 meta_).sv fv gv
                  let s4 := (s3.evalF vsu vsv dvj
                    2 (if rs then 3 else 2) vsv dvj ((trSkelMeta301 meta_).dssOdR.getD rep 0) false 0 0
                    2 (if ls then 3 else 2) dvj vsu ((trSkelMeta301 meta_).dssOdL.getD rep 0)
                    2 6 vsu vsv 0).2
                  (s4.evalF vsu vsm vsv 6 5 vsm vsv 0 false 0 0 6 2 vsv vsu 0 6 5 vsu vsm 0).2) s2) s1) s) s3
  let f4_nk : NativeKernel.VoronoiK3.TermBuilder301 → NativeKernel.VoronoiK3.TermBuilder301 := fun s3 =>
    meta_.ears.foldl (fun s (rep, fu, fm, fv) =>
      let dvj := meta_.dv.getD (sk.dssDeep.getD rep 0) default
      let rs := sk.dssRightIsSdd.getD rep false
      let ls := sk.dssLeftIsSdd.getD rep false
      (List.range (cert.gmc + 1)).foldl (fun s1 gf =>
        if gf < (if cert.modeId == 2 then 1 else 0) || !NativeKernel.VoronoiK3.allowedG301 cert.gBounds meta_.earFm (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt fu gf then s1
        else
          let vsu := meta_.sv fu gf
          (List.range cert.gmt).foldl (fun s2 gm0 =>
            let gm := gm0 + 1
            if !NativeKernel.VoronoiK3.allowedG301 cert.gBounds meta_.earFm (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt fm gm then s2
            else
              let vsm := meta_.sv fm gm
              (List.range (cert.gmc + 1)).foldl (fun s3 gv =>
                if gv < (if cert.modeId == 2 then 1 else 0) || !NativeKernel.VoronoiK3.allowedG301 cert.gBounds meta_.earFm (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt fv gv then s3
                else
                  let vsv := meta_.sv fv gv
                  let s4 := (s3.evalF vsu vsv dvj
                    2 (if rs then 3 else 2) vsv dvj (meta_.dssOdR.getD rep 0) false 0 0
                    2 (if ls then 3 else 2) dvj vsu (meta_.dssOdL.getD rep 0)
                    2 6 vsu vsv 0).2
                  (s4.evalF vsu vsm vsv 6 5 vsm vsv 0 false 0 0 6 2 vsv vsu 0 6 5 vsu vsm 0).2) s2) s1) s) s3
  let f5_cb : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.TermBuilder301 → DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.TermBuilder301 := fun s4 =>
    if cert.c2Flag == 0 then s4
    else (List.range sk.K).foldl (fun s i =>
      let iprev := (i + sk.K - 1) % sk.K; let inext := (i + 1) % sk.K
      (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.d3States cert.modeId (max cert.gmc cert.gmt)).foldl (fun sA sc =>
        if !DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allowedG301 cert.gBounds (trSkelMeta301 meta_).earFm (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt i sc.1 then sA
        else
          [0, 1].foldl (fun sB diag =>
            (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.d3NextStates cert.modeId (max cert.gmc cert.gmt) sc).foldl (fun sC sA_ =>
              if sA_.1 < (if cert.modeId == 2 then 1 else 0) || cert.gmt < sA_.1 then sC
              else
                let vsi := (trSkelMeta301 meta_).sv i sc.1
                let vA := (trSkelMeta301 meta_).svCap 1 sA_.1 diag
                let sC1 := (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.evalLinkStep301 (trSkelMeta301 meta_) sC 0 0 cert.modeId iprev i 0 vsi vA sc sA_ 6 false false true 0 1 0 1 true true false).2
                (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.d3NextStates cert.modeId (max cert.gmc cert.gmt) sA_).foldl (fun sD sB_ =>
                  if sB_.1 < (if cert.modeId == 2 then 1 else 0) || cert.gmt < sB_.1 then sD
                  else
                    let vB := (trSkelMeta301 meta_).svCap 2 sB_.1 diag
                    let sD1 := (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.evalLinkStep301 (trSkelMeta301 meta_) sD 0 0 cert.modeId i 0 0 vA vB sA_ sB_ 6 false true true 1 2 1 2 true false false).2
                    let sD2 := { sD1 with coll := (sD1.coll.addV vA).addV vB }
                    (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.d3NextStates cert.modeId (max cert.gmc cert.gmt) sB_).foldl (fun sE sn =>
                      if !DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allowedG301 cert.gBounds (trSkelMeta301 meta_).earFm (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt inext sn.1 then sE
                      else
                        let vsn := (trSkelMeta301 meta_).sv inext sn.1
                        let sE1 := (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.evalLinkStep301 (trSkelMeta301 meta_) sE 0 0 cert.modeId 0 i inext vB vsn sB_ sn 6 true true false 2 3 2 0 false true true).2
                        let dvj := (trSkelMeta301 meta_).dv.getD (sk.dssDeep.getD i 0) default
                        let rs := sk.dssRightIsSdd.getD i false
                        let ls := sk.dssLeftIsSdd.getD i false
                        let sE2 := (sE1.evalF vsi vsn dvj
                          2 (if rs then 3 else 2) vsn dvj ((trSkelMeta301 meta_).dssOdR.getD i 0) false 0 0
                          2 (if ls then 3 else 2) dvj vsi ((trSkelMeta301 meta_).dssOdL.getD i 0)
                          2 6 vsi vsn 0).2
                        if diag == 0 then
                          let sE3 := (sE2.evalF vsi vB vsn 6 5 vB vsn 0 false 0 0 6 2 vsn vsi 0 6 6 vsi vB 0).2
                          (sE3.evalF vsi vA vB 6 5 vA vB 0 false 0 0 6 6 vB vsi 0 6 5 vsi vA 0).2
                        else
                          let sE3 := (sE2.evalF vsi vA vsn 6 6 vA vsn 0 false 0 0 6 2 vsn vsi 0 6 5 vsi vA 0).2
                          (sE3.evalF vA vB vsn 6 5 vB vsn 0 false 0 0 6 6 vsn vA 0 6 5 vA vB 0).2) sD2) sC1) sB) sA) s) s4
  let f5_nk : NativeKernel.VoronoiK3.TermBuilder301 → NativeKernel.VoronoiK3.TermBuilder301 := fun s4 =>
    if cert.c2Flag == 0 then s4
    else (List.range sk.K).foldl (fun s i =>
      let iprev := (i + sk.K - 1) % sk.K; let inext := (i + 1) % sk.K
      (NativeKernel.VoronoiK3.d3States cert.modeId (max cert.gmc cert.gmt)).foldl (fun sA sc =>
        if !NativeKernel.VoronoiK3.allowedG301 cert.gBounds meta_.earFm (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt i sc.1 then sA
        else
          [0, 1].foldl (fun sB diag =>
            (NativeKernel.VoronoiK3.d3NextStates cert.modeId (max cert.gmc cert.gmt) sc).foldl (fun sC sA_ =>
              if sA_.1 < (if cert.modeId == 2 then 1 else 0) || cert.gmt < sA_.1 then sC
              else
                let vsi := meta_.sv i sc.1
                let vA := meta_.svCap 1 sA_.1 diag
                let sC1 := (NativeKernel.VoronoiK3.evalLinkStep301 meta_ sC 0 0 cert.modeId iprev i 0 vsi vA sc sA_ 6 false false true 0 1 0 1 true true false).2
                (NativeKernel.VoronoiK3.d3NextStates cert.modeId (max cert.gmc cert.gmt) sA_).foldl (fun sD sB_ =>
                  if sB_.1 < (if cert.modeId == 2 then 1 else 0) || cert.gmt < sB_.1 then sD
                  else
                    let vB := meta_.svCap 2 sB_.1 diag
                    let sD1 := (NativeKernel.VoronoiK3.evalLinkStep301 meta_ sD 0 0 cert.modeId i 0 0 vA vB sA_ sB_ 6 false true true 1 2 1 2 true false false).2
                    let sD2 := { sD1 with coll := (sD1.coll.addV vA).addV vB }
                    (NativeKernel.VoronoiK3.d3NextStates cert.modeId (max cert.gmc cert.gmt) sB_).foldl (fun sE sn =>
                      if !NativeKernel.VoronoiK3.allowedG301 cert.gBounds meta_.earFm (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt inext sn.1 then sE
                      else
                        let vsn := meta_.sv inext sn.1
                        let sE1 := (NativeKernel.VoronoiK3.evalLinkStep301 meta_ sE 0 0 cert.modeId 0 i inext vB vsn sB_ sn 6 true true false 2 3 2 0 false true true).2
                        let dvj := meta_.dv.getD (sk.dssDeep.getD i 0) default
                        let rs := sk.dssRightIsSdd.getD i false
                        let ls := sk.dssLeftIsSdd.getD i false
                        let sE2 := (sE1.evalF vsi vsn dvj
                          2 (if rs then 3 else 2) vsn dvj (meta_.dssOdR.getD i 0) false 0 0
                          2 (if ls then 3 else 2) dvj vsi (meta_.dssOdL.getD i 0)
                          2 6 vsi vsn 0).2
                        if diag == 0 then
                          let sE3 := (sE2.evalF vsi vB vsn 6 5 vB vsn 0 false 0 0 6 2 vsn vsi 0 6 6 vsi vB 0).2
                          (sE3.evalF vsi vA vB 6 5 vA vB 0 false 0 0 6 6 vB vsi 0 6 5 vsi vA 0).2
                        else
                          let sE3 := (sE2.evalF vsi vA vsn 6 6 vA vsn 0 false 0 0 6 2 vsn vsi 0 6 5 vsi vA 0).2
                          (sE3.evalF vA vB vsn 6 5 vB vsn 0 false 0 0 6 6 vsn vA 0 6 5 vA vB 0).2) sD2) sC1) sB) sA) s) s4
  -- Step 1 (deep vertices fold)
  have hf1 :
      (List.range sk.d).foldl (fun (s : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.TermBuilder301) dj =>
        let c := s.coll.addV ((trSkelMeta301 meta_).dv.getD dj default)
        { s with coll := c }) (trTermBuilder301 st0) =
      trTermBuilder301 ((List.range sk.d).foldl (fun s dj =>
        let c := s.coll.addV (meta_.dv.getD dj default)
        { s with coll := c }) st0) := by
    apply list_foldl_map_state trTermBuilder301
    intro s dj
    simp only [hdv, trTermBuilder301, ← nk_addV_eq]
  -- Step 2 (dddEdgeNbrs fold)
  have hf2 : ∀ s1, f2_cb (trTermBuilder301 s1) = trTermBuilder301 (f2_nk s1) := by
    intro s1
    dsimp only [f2_cb, f2_nk]
    apply array_foldl_map_state trTermBuilder301
    intro s ⟨d0, d1, d2, f12, f20, f01⟩
    simp only [hdv, nk_evalF_eq]
  -- Step 3 (shell ring fold)
  have hf3 : ∀ s2, f3_cb (trTermBuilder301 s2) = trTermBuilder301 (f3_nk s2) := by
    intro s2
    dsimp only [f3_cb, f3_nk]
    apply list_foldl_map_state trTermBuilder301
    intro s i
    rw [← nk_d3States_eq]
    apply list_foldl_map_state trTermBuilder301
    intro sA sc
    have hcond : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allowedG301 cert.gBounds (trSkelMeta301 meta_).earFm
        (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt i sc.1 =
        NativeKernel.VoronoiK3.allowedG301 cert.gBounds meta_.earFm
        (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt i sc.1 := rfl
    by_cases hsc : (!NativeKernel.VoronoiK3.allowedG301 cert.gBounds meta_.earFm
        (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt i sc.1) = true
    · simp only [hcond, hsc, ↓reduceIte]
    · simp only [hcond, hsc, Bool.false_eq_true, ↓reduceIte]
      have hsvi : (trSkelMeta301 meta_).sv i sc.1 = trV301 (meta_.sv i sc.1) := (nk_sv_eq meta_ i sc.1).symm
      have hsB : ({ trTermBuilder301 sA with coll := (trTermBuilder301 sA).coll.addV ((trSkelMeta301 meta_).sv i sc.1) }) =
          trTermBuilder301 { sA with coll := sA.coll.addV (meta_.sv i sc.1) } := by
        rw [hsvi]; simp [trTermBuilder301, ← nk_addV_eq]
      rw [hsB, ← nk_d3NextStates_eq]
      have hsC :
          (sk.sddEdgeNbrs.getD i #[]).foldl (fun (sX : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.TermBuilder301) (du, dvi, fd, fsv, fsu) =>
            let vu := (trSkelMeta301 meta_).dv.getD du default
            let vv := (trSkelMeta301 meta_).dv.getD dvi default
            (sX.evalF ((trSkelMeta301 meta_).sv i sc.1) vu vv 3 fd vu vv 0 false 0 0 3 fsv vv ((trSkelMeta301 meta_).sv i sc.1) 0 3 fsu ((trSkelMeta301 meta_).sv i sc.1) vu 0).2)
            (trTermBuilder301 { sA with coll := sA.coll.addV (meta_.sv i sc.1) }) =
          trTermBuilder301 ((sk.sddEdgeNbrs.getD i #[]).foldl (fun sX (du, dvi, fd, fsv, fsu) =>
            let vu := meta_.dv.getD du default; let vv := meta_.dv.getD dvi default
            (sX.evalF (meta_.sv i sc.1) vu vv 3 fd vu vv 0 false 0 0 3 fsv vv (meta_.sv i sc.1) 0 3 fsu (meta_.sv i sc.1) vu 0).2)
            { sA with coll := sA.coll.addV (meta_.sv i sc.1) }) := by
        apply array_foldl_map_state trTermBuilder301
        intro sX ⟨du, dvi, fd, fsv, fsu⟩
        simp only [hsvi, hdv, nk_evalF_eq]
      rw [hsC]
      apply list_foldl_map_state trTermBuilder301
      intro sD sn
      have hcond2 : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allowedG301 cert.gBounds (trSkelMeta301 meta_).earFm
          (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt ((i + 1) % sk.K) sn.1 =
          NativeKernel.VoronoiK3.allowedG301 cert.gBounds meta_.earFm
          (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt ((i + 1) % sk.K) sn.1 := rfl
      by_cases hsn : (!NativeKernel.VoronoiK3.allowedG301 cert.gBounds meta_.earFm
          (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt ((i + 1) % sk.K) sn.1) = true
      · simp only [hcond2, hsn, ↓reduceIte]
      · simp only [hcond2, hsn, Bool.false_eq_true, ↓reduceIte]
        have hsvn : (trSkelMeta301 meta_).sv ((i + 1) % sk.K) sn.1 =
            trV301 (meta_.sv ((i + 1) % sk.K) sn.1) := (nk_sv_eq meta_ _ _).symm
        have hsE :
            (if (trSkelMeta301 meta_).earFu.contains i || (trSkelMeta301 meta_).earFm.contains i then trTermBuilder301 sD
             else match (trSkelMeta301 meta_).dssAtFull.getD i none with
               | none => trTermBuilder301 sD
               | some u =>
                 let dvj := (trSkelMeta301 meta_).dv.getD (sk.dssDeep.getD u 0) default
                 let rs := sk.dssRightIsSdd.getD u false
                 let ls := sk.dssLeftIsSdd.getD u false
                 ((trTermBuilder301 sD).evalF ((trSkelMeta301 meta_).sv i sc.1)
                   ((trSkelMeta301 meta_).sv ((i + 1) % sk.K) sn.1) dvj
                   2 (if rs then 3 else 2) ((trSkelMeta301 meta_).sv ((i + 1) % sk.K) sn.1) dvj ((trSkelMeta301 meta_).dssOdR.getD u 0) false 0 0
                   2 (if ls then 3 else 2) dvj ((trSkelMeta301 meta_).sv i sc.1) ((trSkelMeta301 meta_).dssOdL.getD u 0)
                   2 5 ((trSkelMeta301 meta_).sv i sc.1) ((trSkelMeta301 meta_).sv ((i + 1) % sk.K) sn.1) 0).2) =
            trTermBuilder301 (if meta_.earFu.contains i || meta_.earFm.contains i then sD
             else match meta_.dssAtFull.getD i none with
               | none => sD
               | some u =>
                 let dvj := meta_.dv.getD (sk.dssDeep.getD u 0) default
                 let rs := sk.dssRightIsSdd.getD u false
                 let ls := sk.dssLeftIsSdd.getD u false
                 (sD.evalF (meta_.sv i sc.1) (meta_.sv ((i + 1) % sk.K) sn.1) dvj
                   2 (if rs then 3 else 2) (meta_.sv ((i + 1) % sk.K) sn.1) dvj (meta_.dssOdR.getD u 0) false 0 0
                   2 (if ls then 3 else 2) dvj (meta_.sv i sc.1) (meta_.dssOdL.getD u 0)
                   2 5 (meta_.sv i sc.1) (meta_.sv ((i + 1) % sk.K) sn.1) 0).2) := by
          by_cases hear : (meta_.earFu.contains i || meta_.earFm.contains i) = true
          · have hear' : ((trSkelMeta301 meta_).earFu.contains i || (trSkelMeta301 meta_).earFm.contains i) = true := hear
            simp only [hear, hear', ↓reduceIte]
          · have hear' : ¬(((trSkelMeta301 meta_).earFu.contains i || (trSkelMeta301 meta_).earFm.contains i) = true) := hear
            simp only [hear, hear']
            have hdss : (trSkelMeta301 meta_).dssAtFull.getD i none = meta_.dssAtFull.getD i none := rfl
            rw [hdss]
            cases meta_.dssAtFull.getD i none with
            | none => rfl
            | some u => simp only [hsvi, hsvn, hdv, nk_evalF_eq]; rfl
        have hsso : (trSkelMeta301 meta_).ssoInnerFt.getD i 2 = meta_.ssoInnerFt.getD i 2 := rfl
        rw [hsE, hsvi, hsvn, hsso, nk_evalLinkStep301_eq]
  -- Step 4 (ears fold)
  have hf4 : ∀ s3, f4_cb (trTermBuilder301 s3) = trTermBuilder301 (f4_nk s3) := by
    intro s3
    dsimp only [f4_cb, f4_nk]
    apply array_foldl_map_state trTermBuilder301
    intro s ⟨rep, fu, fm, fv⟩
    apply list_foldl_map_state trTermBuilder301
    intro s1 gf
    have hallowFn : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allowedG301 = NativeKernel.VoronoiK3.allowedG301 := rfl
    have hearFmEq : (trSkelMeta301 meta_).earFm = meta_.earFm := rfl
    by_cases hgf : (decide (gf < (if cert.modeId == 2 then 1 else 0)) ||
        !NativeKernel.VoronoiK3.allowedG301 cert.gBounds meta_.earFm (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt fu gf) = true
    · rw [hallowFn, hearFmEq]; simp only [hgf, ↓reduceIte]
    · rw [hallowFn, hearFmEq]; simp only [hgf, Bool.false_eq_true, ↓reduceIte]
      apply list_foldl_map_state trTermBuilder301
      intro s2 gm0
      by_cases hgm : (!NativeKernel.VoronoiK3.allowedG301 cert.gBounds meta_.earFm (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt fm (gm0 + 1)) = true
      · simp only [hgm, ↓reduceIte]
      · simp only [hgm, Bool.false_eq_true, ↓reduceIte]
        apply list_foldl_map_state trTermBuilder301
        intro s3 gv
        by_cases hgv : (decide (gv < (if cert.modeId == 2 then 1 else 0)) ||
            !NativeKernel.VoronoiK3.allowedG301 cert.gBounds meta_.earFm (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt fv gv) = true
        · simp only [hgv, ↓reduceIte]
        · simp only [hgv, Bool.false_eq_true, ↓reduceIte]
          have hvsu : (trSkelMeta301 meta_).sv fu gf = trV301 (meta_.sv fu gf) := (nk_sv_eq meta_ _ _).symm
          have hvsm : (trSkelMeta301 meta_).sv fm (gm0 + 1) = trV301 (meta_.sv fm (gm0 + 1)) := (nk_sv_eq meta_ _ _).symm
          have hvsv : (trSkelMeta301 meta_).sv fv gv = trV301 (meta_.sv fv gv) := (nk_sv_eq meta_ _ _).symm
          have hodR : (trSkelMeta301 meta_).dssOdR.getD rep 0 = meta_.dssOdR.getD rep 0 := rfl
          have hodL : (trSkelMeta301 meta_).dssOdL.getD rep 0 = meta_.dssOdL.getD rep 0 := rfl
          simp only [hvsu, hvsm, hvsv, hdv, hodR, hodL, nk_evalF_eq]
  -- Step 5 (c2 cap loop)
  have hf5 : ∀ s4, f5_cb (trTermBuilder301 s4) = trTermBuilder301 (f5_nk s4) := by
    intro s4
    dsimp only [f5_cb, f5_nk]
    refine ite_bool_congr (cert.c2Flag == 0) trTermBuilder301 _ _ _ _ rfl ?_
    apply list_foldl_map_state trTermBuilder301
    intro s i
    rw [← nk_d3States_eq]
    apply list_foldl_map_state trTermBuilder301
    intro sA sc
    have hallowFn : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allowedG301 = NativeKernel.VoronoiK3.allowedG301 := rfl
    have hearFmEq : (trSkelMeta301 meta_).earFm = meta_.earFm := rfl
    rw [hallowFn, hearFmEq]
    by_cases hsc : (!NativeKernel.VoronoiK3.allowedG301 cert.gBounds meta_.earFm (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt i sc.1) = true
    · simp only [hsc, ↓reduceIte]
    · simp only [hsc, Bool.false_eq_true, ↓reduceIte]
      apply list_foldl_map_state trTermBuilder301
      intro sB diag
      rw [← nk_d3NextStates_eq]
      apply list_foldl_map_state trTermBuilder301
      intro sC sA_
      by_cases hgA : (decide (sA_.1 < (if cert.modeId == 2 then 1 else 0)) || decide (cert.gmt < sA_.1)) = true
      · simp only [hgA, ↓reduceIte]
      · simp only [hgA, Bool.false_eq_true, ↓reduceIte]
        have hsvi : (trSkelMeta301 meta_).sv i sc.1 = trV301 (meta_.sv i sc.1) := (nk_sv_eq meta_ _ _).symm
        have hvA : (trSkelMeta301 meta_).svCap 1 sA_.1 diag = trV301 (meta_.svCap 1 sA_.1 diag) := (nk_svCap_eq meta_ _ _ _).symm
        rw [hsvi, hvA, nk_evalLinkStep301_eq, ← nk_d3NextStates_eq]
        apply list_foldl_map_state trTermBuilder301
        intro sD sB_
        by_cases hgB : (decide (sB_.1 < (if cert.modeId == 2 then 1 else 0)) || decide (cert.gmt < sB_.1)) = true
        · simp only [hgB, ↓reduceIte]
        · simp only [hgB, Bool.false_eq_true, ↓reduceIte]
          have hvB : (trSkelMeta301 meta_).svCap 2 sB_.1 diag = trV301 (meta_.svCap 2 sB_.1 diag) := (nk_svCap_eq meta_ _ _ _).symm
          rw [hvB, nk_evalLinkStep301_eq]
          have hsD2 :
              ({ trTermBuilder301 (NativeKernel.VoronoiK3.evalLinkStep301 meta_ sD 0 0 cert.modeId i 0 0 (meta_.svCap 1 sA_.1 diag) (meta_.svCap 2 sB_.1 diag) sA_ sB_ 6 false true true 1 2 1 2 true false false).2 with
                coll := ((trTermBuilder301 (NativeKernel.VoronoiK3.evalLinkStep301 meta_ sD 0 0 cert.modeId i 0 0 (meta_.svCap 1 sA_.1 diag) (meta_.svCap 2 sB_.1 diag) sA_ sB_ 6 false true true 1 2 1 2 true false false).2).coll.addV (trV301 (meta_.svCap 1 sA_.1 diag))).addV (trV301 (meta_.svCap 2 sB_.1 diag)) }) =
              trTermBuilder301 { (NativeKernel.VoronoiK3.evalLinkStep301 meta_ sD 0 0 cert.modeId i 0 0 (meta_.svCap 1 sA_.1 diag) (meta_.svCap 2 sB_.1 diag) sA_ sB_ 6 false true true 1 2 1 2 true false false).2 with
                coll := ((NativeKernel.VoronoiK3.evalLinkStep301 meta_ sD 0 0 cert.modeId i 0 0 (meta_.svCap 1 sA_.1 diag) (meta_.svCap 2 sB_.1 diag) sA_ sB_ 6 false true true 1 2 1 2 true false false).2.coll.addV (meta_.svCap 1 sA_.1 diag)).addV (meta_.svCap 2 sB_.1 diag) } := by
            simp [trTermBuilder301, ← nk_addV_eq]
          rw [hsD2, ← nk_d3NextStates_eq]
          apply list_foldl_map_state trTermBuilder301
          intro sE sn
          by_cases hsn : (!NativeKernel.VoronoiK3.allowedG301 cert.gBounds meta_.earFm (if cert.modeId == 2 then 1 else 0) cert.gmc cert.gmt ((i + 1) % sk.K) sn.1) = true
          · simp only [hsn, ↓reduceIte]
          · simp only [hsn, Bool.false_eq_true, ↓reduceIte]
            have hsvn : (trSkelMeta301 meta_).sv ((i + 1) % sk.K) sn.1 = trV301 (meta_.sv ((i + 1) % sk.K) sn.1) :=
              (nk_sv_eq meta_ _ _).symm
            have hodR : (trSkelMeta301 meta_).dssOdR.getD i 0 = meta_.dssOdR.getD i 0 := rfl
            have hodL : (trSkelMeta301 meta_).dssOdL.getD i 0 = meta_.dssOdL.getD i 0 := rfl
            rw [hsvn, nk_evalLinkStep301_eq, hdv, hodR, hodL, nk_evalF_eq]
            by_cases hd0 : (diag == 0) = true
            · simp only [hd0, ↓reduceIte, nk_evalF_eq]
            · simp only [hd0, Bool.false_eq_true, ↓reduceIte, nk_evalF_eq]
  have h12 : f2_cb ((List.range sk.d).foldl (fun (s : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.TermBuilder301) dj =>
      let c := s.coll.addV ((trSkelMeta301 meta_).dv.getD dj default)
      { s with coll := c }) (trTermBuilder301 st0)) =
      trTermBuilder301 (f2_nk ((List.range sk.d).foldl (fun s dj =>
        let c := s.coll.addV (meta_.dv.getD dj default)
        { s with coll := c }) st0)) :=
    tr_comp trTermBuilder301 (f₁ := f2_cb) (f₂ := f2_nk) hf1 hf2
  have h13 := tr_comp trTermBuilder301 (f₁ := f3_cb) (f₂ := f3_nk) h12 hf3
  have h14 := tr_comp trTermBuilder301 (f₁ := f4_cb) (f₂ := f4_nk) h13 hf4
  exact tr_comp trTermBuilder301 (f₁ := f5_cb) (f₂ := f5_nk) h14 hf5

private theorem nk_buildCapEdges301_eq
    (cert : NativeKernel.VoronoiK3.K301FullCert)
    (sk : NativeKernel.VoronoiK3.Skel301)
    (meta_ : NativeKernel.VoronoiK3.SkelMeta301)
    (tb : NativeKernel.VoronoiK3.BndTable301)
    (gLo gMaxAll : Nat) (allow : Nat → Nat → Bool) (scIdx : Nat × Nat → Nat)
    (pCur pPrev pNxt : Nat) (sc : Nat × Nat) (baseSdd : Array Nat × Array Nat × Int)
    (esIn : List RawEdge301)
    (sIn : NativeKernel.VoronoiK3.TermBuilder301) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.buildCapEdges301 (trK301FullCert cert) (trSkel301 sk) (trSkelMeta301 meta_)
        (trBndTable301 tb) gLo gMaxAll allow scIdx pCur pPrev pNxt sc baseSdd
        esIn (trTermBuilder301 sIn) =
      let res := NativeKernel.VoronoiK3.buildCapEdges301
        cert sk meta_ tb gLo gMaxAll allow scIdx pCur pPrev pNxt sc baseSdd esIn sIn
      (res.1, trTermBuilder301 res.2) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.buildCapEdges301 NativeKernel.VoronoiK3.buildCapEdges301
  dsimp only [trK301FullCert, trSkel301]
  have hsvi : (trSkelMeta301 meta_).sv pCur sc.1 = trV301 (meta_.sv pCur sc.1) := (nk_sv_eq meta_ _ _).symm
  have hdv : (trSkelMeta301 meta_).dv.getD (sk.dssDeep.getD pCur 0) default =
      trV301 (meta_.dv.getD (sk.dssDeep.getD pCur 0) default) :=
    array_map_getD trV301 meta_.dv _ default
  rw [hsvi, hdv]
  refine list_foldl_map_state
    (h := fun (p : List RawEdge301 × NativeKernel.VoronoiK3.TermBuilder301) => (p.1, trTermBuilder301 p.2))
    _ _ ?_ [0, 1] (esIn, sIn)
  intro ⟨ec, sC⟩ diag
  dsimp only
  rw [← nk_d3NextStates_eq]
  refine list_foldl_map_state
    (h := fun (p : List RawEdge301 × NativeKernel.VoronoiK3.TermBuilder301) => (p.1, trTermBuilder301 p.2))
    _ _ ?_ _ (ec, sC)
  intro ⟨ec1, s1⟩ sA_
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.capSAStep
  dsimp only
  by_cases hgA : (decide (sA_.1 < gLo) || decide (cert.gmt < sA_.1)) = true
  · simp only [hgA, ↓reduceIte]
  · simp only [hgA, Bool.false_eq_true, ↓reduceIte]
    have hvA : (trSkelMeta301 meta_).svCap 1 sA_.1 diag = trV301 (meta_.svCap 1 sA_.1 diag) :=
      (nk_svCap_eq meta_ _ _ _).symm
    rw [hvA, nk_evalLinkStep301_eq, ← nk_d3NextStates_eq]
    refine list_foldl_map_state
      (h := fun (p : List RawEdge301 × NativeKernel.VoronoiK3.TermBuilder301) => (p.1, trTermBuilder301 p.2))
      _ _ ?_ _ (ec1, _)
    intro ⟨ec2, s3⟩ sB_
    unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.capSBStep
    dsimp only
    by_cases hgB : (decide (sB_.1 < gLo) || decide (cert.gmt < sB_.1)) = true
    · simp only [hgB, ↓reduceIte]
    · simp only [hgB, Bool.false_eq_true, ↓reduceIte]
      have hvB : (trSkelMeta301 meta_).svCap 2 sB_.1 diag = trV301 (meta_.svCap 2 sB_.1 diag) :=
        (nk_svCap_eq meta_ _ _ _).symm
      rw [hvB, nk_evalLinkStep301_eq, nk_pv_eq, nk_pv_eq, ← nk_d3NextStates_eq]
      refine list_foldl_map_state
        (h := fun (p : List RawEdge301 × NativeKernel.VoronoiK3.TermBuilder301) => (p.1, trTermBuilder301 p.2))
        _ _ ?_ _ (ec2, _)
      intro ⟨ec3, s5⟩ sn
      unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.capSnStep
      dsimp only
      by_cases hsn : (!allow pNxt sn.1) = true
      · simp only [hsn, ↓reduceIte]
      · simp only [hsn, Bool.false_eq_true, ↓reduceIte]
        have hsvn : (trSkelMeta301 meta_).sv pNxt sn.1 = trV301 (meta_.sv pNxt sn.1) :=
          (nk_sv_eq meta_ _ _).symm
        rw [hsvn, nk_evalLinkStep301_eq]
        dsimp only [trSkelMeta301]
        rw [nk_evalF_eq]
        by_cases hd0 : (diag == 0) = true
        · simp only [hd0, ↓reduceIte, nk_evalF_eq]; rfl
        · simp only [hd0, Bool.false_eq_true, ↓reduceIte, nk_evalF_eq]; rfl

/-- Exact `bestMap` max-weight deduplication expression used inside
`NativeKernel.VoronoiK3.buildAndCheckItem301`. -/
def nkDedupStepEdges301 (den : Int) (faceBounds bndBounds : Array Int)
    (arr : Array RawEdge301) :
    Array NativeKernel.VoronoiK3.DPTransEdge :=
  let toEdge (e : RawEdge301) :
      NativeKernel.VoronoiK3.DPTransEdge :=
    let (sl, dl, gc, gn, su, sp, du, dp, ic, icp, cba, ecg, tm) := e
    { srcLocal := sl, dstLocal := dl, gCur := gc, gNext := gn,
      srcE1Used := su, srcE1Prox := sp, dstE1Used := du, dstE1Prox := dp,
      isCutStep := ic, isCapStep := icp, capBAdd := cba, earCarryG := ecg,
      tableTerms := #[⟨tm.1, tm.2.1, tm.2.2⟩] }
  let evalW (tm : Array Nat × Array Nat × Int) : Int :=
    let fs := (NativeKernel.IntStream.sumBoundIdxsArr faceBounds tm.1).getD 0
    let bs := (NativeKernel.IntStream.sumBoundIdxsArr bndBounds tm.2.1).getD 0
    fs + bs + (if tm.2.2 == 0 then 0 else NativeKernel.VoronoiK2.upperPiRat tm.2.2 den)
  let bestMap := arr.foldl (fun (mp : NativeKernel.VoronoiK2.K2Map
      (Array Int) (Int × NativeKernel.VoronoiK3.DPTransEdge)) e =>
    let (sl, dl, _, _, su, sp, du, dp, _, icp, cba, ecg, tm) := e
    let key : Array Int := #[Int.ofNat sl, Int.ofNat dl, if su then 1 else 0, Int.ofNat sp,
                             if du then 1 else 0, Int.ofNat dp, if icp then 1 else 0,
                             Int.ofNat cba, Int.ofNat ecg]
    let w := evalW tm
    match mp.find? key with
    | some (oldW, _) => if w > oldW then mp.insert key (w, toEdge e) else mp
    | none => mp.insert key (w, toEdge e))
    (NativeKernel.VoronoiK2.K2Map.empty (max 64 arr.size))
  bestMap.buckets.foldl (fun acc ent =>
    match ent with | some (_, (_, ed)) => acc.push ed | none => acc) #[]

/-- Exact structural transport of the `bestMap` max-weight deduplication loop from
`NativeKernel.VoronoiK3` to `Bridges.CyclicDPOnline.dedupStepEdges301`. -/
theorem nk_dedupStepEdges301_eq (den : Int) (faceBounds bndBounds : Array Int)
    (arr : Array RawEdge301) :
    (nkDedupStepEdges301 den faceBounds bndBounds arr).map trDPTransEdge =
      dedupStepEdges301 den faceBounds bndBounds arr := by
  unfold nkDedupStepEdges301 dedupStepEdges301
  dsimp only
  let trVal : (Int × NativeKernel.VoronoiK3.DPTransEdge) →
      (Int × DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.DPTransEdge) := fun (w, ed) => (w, trDPTransEdge ed)
  have hMapEq :
      arr.foldl (fun (mp : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map (Array Int) (Int × DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.DPTransEdge)) e =>
        let (sl, dl, _, _, su, sp, du, dp, _, icp, cba, ecg, tm) := e
        let key : Array Int := #[Int.ofNat sl, Int.ofNat dl, if su then 1 else 0, Int.ofNat sp,
          if du then 1 else 0, Int.ofNat dp, if icp then 1 else 0, Int.ofNat cba, Int.ofNat ecg]
        let w := (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsArr faceBounds tm.1).getD 0 +
          (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsArr bndBounds tm.2.1).getD 0 +
          (if tm.2.2 == 0 then 0 else DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.upperPiRat tm.2.2 den)
        match mp.find? key with
        | some (oldW, _) => if w > oldW then mp.insert key (w, rawEdgeToDPTransEdge e) else mp
        | none => mp.insert key (w, rawEdgeToDPTransEdge e))
        (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty (max 64 arr.size)) =
      mapK2Map id trVal (arr.foldl (fun (mp : NativeKernel.VoronoiK2.K2Map
          (Array Int) (Int × NativeKernel.VoronoiK3.DPTransEdge)) e =>
        let (sl, dl, _, _, su, sp, du, dp, _, icp, cba, ecg, tm) := e
        let key : Array Int := #[Int.ofNat sl, Int.ofNat dl, if su then 1 else 0, Int.ofNat sp,
          if du then 1 else 0, Int.ofNat dp, if icp then 1 else 0, Int.ofNat cba, Int.ofNat ecg]
        let w := (NativeKernel.IntStream.sumBoundIdxsArr faceBounds tm.1).getD 0 +
          (NativeKernel.IntStream.sumBoundIdxsArr bndBounds tm.2.1).getD 0 +
          (if tm.2.2 == 0 then 0 else NativeKernel.VoronoiK2.upperPiRat tm.2.2 den)
        match mp.find? key with
        | some (oldW, _) =>
          if w > oldW then mp.insert key (w,
            { srcLocal := sl, dstLocal := dl, gCur := e.2.2.1, gNext := e.2.2.2.1,
              srcE1Used := su, srcE1Prox := sp, dstE1Used := du, dstE1Prox := dp,
              isCutStep := e.2.2.2.2.2.2.2.2.1, isCapStep := icp, capBAdd := cba,
              earCarryG := ecg, tableTerms := #[⟨tm.1, tm.2.1, tm.2.2⟩] }) else mp
        | none =>
          mp.insert key (w,
            { srcLocal := sl, dstLocal := dl, gCur := e.2.2.1, gNext := e.2.2.2.1,
              srcE1Used := su, srcE1Prox := sp, dstE1Used := du, dstE1Prox := dp,
              isCutStep := e.2.2.2.2.2.2.2.2.1, isCapStep := icp, capBAdd := cba,
              earCarryG := ecg, tableTerms := #[⟨tm.1, tm.2.1, tm.2.2⟩] }))
        (NativeKernel.VoronoiK2.K2Map.empty (max 64 arr.size))) := by
    rw [← mapK2Map_empty id trVal (max 64 arr.size)]
    apply array_foldl_map_state (mapK2Map id trVal)
    intro mp e
    rcases e with ⟨sl, dl, gc, gn, su, sp, du, dp, ic, icp, cba, ecg, tm⟩
    dsimp only
    rw [nk_sumBoundIdxsArr_eq, nk_sumBoundIdxsArr_eq, nk_upperPiRat_eq]
    rw [mapK2Map_find?_keyId trVal nk_arrayInt_hash nk_arrayInt_beq mp]
    let edNK : NativeKernel.VoronoiK3.DPTransEdge :=
      { srcLocal := sl, dstLocal := dl, gCur := gc, gNext := gn,
        srcE1Used := su, srcE1Prox := sp, dstE1Used := du, dstE1Prox := dp,
        isCutStep := ic, isCapStep := icp, capBAdd := cba, earCarryG := ecg,
        tableTerms := #[⟨tm.1, tm.2.1, tm.2.2⟩] }
    have hedEq : rawEdgeToDPTransEdge (sl, dl, gc, gn, su, sp, du, dp, ic, icp, cba, ecg, tm) =
        trDPTransEdge edNK := by
      simp [rawEdgeToDPTransEdge, trDPTransEdge, edNK, trTableTermSpec]
    cases mp.find? _ with
    | none =>
      dsimp only [Option.map_none]
      rw [hedEq]
      exact (mapK2Map_insert_keyId trVal nk_arrayInt_hash nk_arrayInt_beq mp _ (_, edNK)).symm
    | some old =>
      rcases old with ⟨oldW, oldEd⟩
      dsimp only [Option.map_some, trVal]
      by_cases hgt :
          ((DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsArr faceBounds tm.1).getD 0 +
            (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sumBoundIdxsArr bndBounds tm.2.1).getD 0 +
            (if tm.2.2 == 0 then 0 else DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.upperPiRat tm.2.2 den)) > oldW
      · simp only [hgt, ↓reduceIte]
        rw [hedEq]
        exact (mapK2Map_insert_keyId trVal nk_arrayInt_hash nk_arrayInt_beq mp _ (_, edNK)).symm
      · simp only [hgt, ↓reduceIte]
  set bmNK := arr.foldl (fun (mp : NativeKernel.VoronoiK2.K2Map
      (Array Int) (Int × NativeKernel.VoronoiK3.DPTransEdge)) e =>
    let (sl, dl, _, _, su, sp, du, dp, _, icp, cba, ecg, tm) := e
    let key : Array Int := #[Int.ofNat sl, Int.ofNat dl, if su then 1 else 0, Int.ofNat sp,
      if du then 1 else 0, Int.ofNat dp, if icp then 1 else 0, Int.ofNat cba, Int.ofNat ecg]
    let w := (NativeKernel.IntStream.sumBoundIdxsArr faceBounds tm.1).getD 0 +
      (NativeKernel.IntStream.sumBoundIdxsArr bndBounds tm.2.1).getD 0 +
      (if tm.2.2 == 0 then 0 else NativeKernel.VoronoiK2.upperPiRat tm.2.2 den)
    match mp.find? key with
    | some (oldW, _) =>
      if w > oldW then mp.insert key (w,
        { srcLocal := sl, dstLocal := dl, gCur := e.2.2.1, gNext := e.2.2.2.1,
          srcE1Used := su, srcE1Prox := sp, dstE1Used := du, dstE1Prox := dp,
          isCutStep := e.2.2.2.2.2.2.2.2.1, isCapStep := icp, capBAdd := cba,
          earCarryG := ecg, tableTerms := #[⟨tm.1, tm.2.1, tm.2.2⟩] }) else mp
    | none =>
      mp.insert key (w,
        { srcLocal := sl, dstLocal := dl, gCur := e.2.2.1, gNext := e.2.2.2.1,
          srcE1Used := su, srcE1Prox := sp, dstE1Used := du, dstE1Prox := dp,
          isCutStep := e.2.2.2.2.2.2.2.2.1, isCapStep := icp, capBAdd := cba,
          earCarryG := ecg, tableTerms := #[⟨tm.1, tm.2.1, tm.2.2⟩] }))
    (NativeKernel.VoronoiK2.K2Map.empty (max 64 arr.size))
  suffices hGoal :
      (bmNK.buckets.foldl (fun acc ent =>
        match ent with | some (_, (_, ed)) => acc.push ed | none => acc) #[]).map trDPTransEdge =
      ((mapK2Map id trVal bmNK).buckets.foldl (fun acc ent =>
        match ent with | some (_, (_, ed)) => acc.push ed | none => acc) #[]) by
    change (bmNK.buckets.foldl (fun acc ent =>
        match ent with | some (_, (_, ed)) => acc.push ed | none => acc) #[]).map trDPTransEdge = _
    rw [hGoal]
    exact congrArg (fun (mp : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map (Array Int) (Int × DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.DPTransEdge)) =>
      mp.buckets.foldl (fun acc ent =>
        match ent with | some (_, (_, ed)) => acc.push ed | none => acc) #[]) hMapEq.symm
  dsimp only [mapK2Map]
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map]
  symm
  have h0 : (#[] : Array DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.DPTransEdge) = (#[] : Array NativeKernel.VoronoiK3.DPTransEdge).map trDPTransEdge := by simp
  rw [h0]
  refine list_foldl_map_both
    (g := Option.map fun (kv : Array Int × (Int × NativeKernel.VoronoiK3.DPTransEdge)) => (id kv.1, trVal kv.2))
    (h := Array.map trDPTransEdge)
    _ _ ?_ bmNK.buckets.toList #[]
  intro acc ent
  cases ent with
  | none => rfl
  | some kv =>
    rcases kv with ⟨k, w, ed⟩
    simp [trVal, Array.map_push]

/-- **Kernel-Level `bestMap` Max-Weight Dedup Domination Theorem**:
every raw transition edge `e ∈ arr` has a dominating retained edge `ed` in
`(nkDedupStepEdges301 den faceBounds bndBounds arr).map trDPTransEdge` with
identical transition metadata (`SameTransMeta`) and weight `w1 ≤ w2`. -/
theorem native_bestMap_dedup_dominates {states : List (Nat × Nat)} {den : Int}
    {faceBounds bndBounds : Array Int} {arr : Array RawEdge301}
    (hCons : ∀ e ∈ arr.toList, RawEdgeConsistent states faceBounds.size bndBounds.size e) :
    ∀ e ∈ arr.toList,
      ∃ ed ∈ ((nkDedupStepEdges301 den faceBounds bndBounds arr).map trDPTransEdge).toList,
        SameTransMeta (rawEdgeToDPTransEdge e) ed ∧
        ∃ w1 w2 : Int,
          evalTableTermsVec den 1 faceBounds bndBounds (rawEdgeToDPTransEdge e).tableTerms.toList = some [w1] ∧
          evalTableTermsVec den 1 faceBounds bndBounds ed.tableTerms.toList = some [w2] ∧
          w1 ≤ w2 := by
  rw [nk_dedupStepEdges301_eq]
  exact dedupStepEdges301_dominates hCons

set_option maxHeartbeats 800000 in
private theorem nk_buildAndCheckItem301_eq (hSound : VoronoiK2OnlineUbSound)
    (cert : NativeKernel.VoronoiK3.K301FullCert)
    (sk : NativeKernel.VoronoiK3.Skel301)
    (tb : NativeKernel.VoronoiK3.BndTable301)
    (mother : NativeKernel.VoronoiK3.K301FullMother)
    (item : NativeKernel.VoronoiK3.K301FullItem)
    (memo : NativeKernel.VoronoiK2.K2Memo)
    (tolOrd tolCut : Int) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.buildAndCheckItem301 (toOnlineK2Oracle hSound) (trK301FullCert cert) (trSkel301 sk)
        (trBndTable301 tb) (trK301FullMother mother) (trK301FullItem item)
        (trK2Memo memo) tolOrd tolCut =
      (NativeKernel.VoronoiK3.buildAndCheckItem301
        cert sk tb mother item memo tolOrd tolCut).map (fun (ok, m') => (ok, trK2Memo m')) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.buildAndCheckItem301 DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.buildItem301RawGraph
    NativeKernel.VoronoiK3.buildAndCheckItem301
  have hmode : (trK301FullCert cert).modeId = cert.modeId := rfl
  have hKeq : (trSkel301 sk).K = sk.K := rfl
  have hdeq : (trSkel301 sk).d = sk.d := rfl
  have hgmc : (trK301FullCert cert).gmc = cert.gmc := rfl
  have hgmt : (trK301FullCert cert).gmt = cert.gmt := rfl
  have hgb : (trK301FullCert cert).gBounds = cert.gBounds := rfl
  have hddd : (trSkel301 sk).dddEdgeNbrs = sk.dddEdgeNbrs := rfl
  have hpsi : (trK301FullCert cert).psiMode = cert.psiMode := rfl
  have he1 : (trK301FullCert cert).e1Flag = cert.e1Flag := rfl
  have hden : (trK301FullCert cert).den = cert.den := rfl
  have hc2f : (trK301FullCert cert).c2Flag = cert.c2Flag := rfl
  have huN : (trK301FullCert cert).uNum = cert.uNum := rfl
  have huD : (trK301FullCert cert).uDen = cert.uDen := rfl
  rw [hmode, ← nk_mkSkelMeta301_eq, hKeq, hdeq, hgmc, hgmt, hgb, hddd, hpsi, he1, hden, huN, huD]
  dsimp only
  set meta_ := NativeKernel.VoronoiK3.mkSkelMeta301 sk cert.modeId
  set K := sk.K
  set gLo := if cert.modeId == 2 then 1 else 0
  set gMaxAll := max cert.gmc cert.gmt
  set states := NativeKernel.VoronoiK3.d3States cert.modeId gMaxAll
  set allow := fun i g => NativeKernel.VoronoiK3.allowedG301 cert.gBounds meta_.earFm gLo cert.gmc cert.gmt i g
  set fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
  set ring := Array.ofFn fun t : Fin K => (fu0 + t.val) % K
  set st0_nk : NativeKernel.VoronoiK3.TermBuilder301 :=
    { modeId := cert.modeId, psiMode := cert.psiMode, e1Flag := cert.e1Flag, den := cert.den,
      collectOnly := false, tb,
      coll := ⟨NativeKernel.VoronoiK2.K2Map.empty 16,
               NativeKernel.VoronoiK2.K2Map.empty 16,
               NativeKernel.VoronoiK2.K2Map.empty 16⟩,
      fIdxMap := NativeKernel.VoronoiK2.K2Map.empty 1024, fList := #[],
      bIdxMap := NativeKernel.VoronoiK2.K2Map.empty 512, bList := #[] }
  have hst0 :
      ({ modeId := cert.modeId, psiMode := cert.psiMode, e1Flag := cert.e1Flag, den := cert.den,
         collectOnly := false, tb := trBndTable301 tb,
         coll := ⟨DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty 16, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty 16, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty 16⟩,
         fIdxMap := DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty 1024, fList := #[],
         bIdxMap := DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty 512, bList := #[] } : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.TermBuilder301) =
      trTermBuilder301 st0_nk := by
    simp [trTermBuilder301, trCollect301Acc, st0_nk, mapK2Map_empty]
  have hdv : ∀ idx, (trSkelMeta301 meta_).dv.getD idx default = trV301 (meta_.dv.getD idx default) :=
    fun idx => array_map_getD trV301 meta_.dv idx default
  have hfixPi :
      (-2 * (trBndTable301 tb).L - (List.range sk.d).foldl
        (fun a dj => a + 2 * (trBndTable301 tb).pv ((trSkelMeta301 meta_).dv.getD dj default)) 0) =
      (-2 * tb.L - (List.range sk.d).foldl (fun a dj => a + 2 * tb.pv (meta_.dv.getD dj default)) 0) := by
    congr 1
    apply list_foldl_map_state id
    intro a dj
    simp only [id, hdv, nk_pv_eq]
  have hst1 :
      sk.dddEdgeNbrs.foldl (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.dddStep301 (trSkelMeta301 meta_))
        ((#[], #[], -2 * (trBndTable301 tb).L - (List.range sk.d).foldl
          (fun a dj => a + 2 * (trBndTable301 tb).pv ((trSkelMeta301 meta_).dv.getD dj default)) 0),
         trTermBuilder301 st0_nk) =
      let res := sk.dddEdgeNbrs.foldl (fun (tm, s) (d0, d1, d2, f12, f20, f01) =>
        let v0 := meta_.dv.getD d0 default; let v1 := meta_.dv.getD d1 default; let v2 := meta_.dv.getD d2 default
        let (tf, s') := s.evalF v0 v1 v2 1 f12 v1 v2 0 false 0 0 1 f20 v2 v0 0 1 f01 v0 v1 0
        (NativeKernel.VoronoiK3.mergeTerm tm tf, s'))
        ((#[], #[], -2 * tb.L - (List.range sk.d).foldl (fun a dj => a + 2 * tb.pv (meta_.dv.getD dj default)) 0), st0_nk)
      (res.1, trTermBuilder301 res.2) := by
    rw [hfixPi]
    refine array_foldl_map_state
      (h := fun (p : (Array Nat × Array Nat × Int) × NativeKernel.VoronoiK3.TermBuilder301) =>
        (p.1, trTermBuilder301 p.2)) _ _ ?_ sk.dddEdgeNbrs
      ((#[], #[], -2 * tb.L - (List.range sk.d).foldl (fun a dj => a + 2 * tb.pv (meta_.dv.getD dj default)) 0), st0_nk)
    intro ⟨tm, s⟩ ⟨d0, d1, d2, f12, f20, f01⟩
    unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.dddStep301
    dsimp only
    simp only [hdv, nk_evalF_eq]
    rfl
  rw [hst0, hst1]
  generalize sk.dddEdgeNbrs.foldl (fun (tm, s) (d0, d1, d2, f12, f20, f01) =>
    let v0 := meta_.dv.getD d0 default; let v1 := meta_.dv.getD d1 default; let v2 := meta_.dv.getD d2 default
    let (tf, s') := s.evalF v0 v1 v2 1 f12 v1 v2 0 false 0 0 1 f20 v2 v0 0 1 f01 v0 v1 0
    (NativeKernel.VoronoiK3.mergeTerm tm tf, s'))
    ((#[], #[], -2 * tb.L - (List.range sk.d).foldl (fun a dj => a + 2 * tb.pv (meta_.dv.getD dj default)) 0), st0_nk) = r1
  have hst2 :
      (List.range K).foldl
        (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.nodeSddOuterStep (trSkel301 sk) (trSkelMeta301 meta_) (trBndTable301 tb) gLo gMaxAll
          (fun i g => DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allowedG301 cert.gBounds (trSkelMeta301 meta_).earFm gLo cert.gmc cert.gmt i g))
        (#[], trTermBuilder301 r1.2) =
      let res := (List.range K).foldl (fun (arr, s) i =>
        let (row, s') := (List.range (gMaxAll + 1)).foldl (fun (rw, sx) g =>
          if g < gLo || !allow i g then (rw.push none, sx)
          else
            let vsi := meta_.sv i g
            let (tm, sy) := (sk.sddEdgeNbrs.getD i #[]).foldl (fun (t0, sr) (du, dvi, fd, fsv, fsu) =>
              let vu := meta_.dv.getD du default; let vv := meta_.dv.getD dvi default
              let (tf, sr') := sr.evalF vsi vu vv 3 fd vu vv 0 false 0 0 3 fsv vv vsi 0 3 fsu vsi vu 0
              (NativeKernel.VoronoiK3.mergeTerm t0 tf, sr'))
              ((#[], #[], -2 * tb.pv vsi), sx)
            (rw.push (some tm), sy)) (#[], s)
        (arr.push row, s')) (#[], r1.2)
      (res.1, trTermBuilder301 res.2) := by
    refine list_foldl_map_state
      (h := fun (p : Array (Array (Option (Array Nat × Array Nat × Int))) × NativeKernel.VoronoiK3.TermBuilder301) =>
        (p.1, trTermBuilder301 p.2)) _ _ ?_ (List.range K) (#[], r1.2)
    intro ⟨arr, s⟩ i
    unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.nodeSddOuterStep
    dsimp only
    have hRow :
        (List.range (gMaxAll + 1)).foldl
          (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.nodeSddInnerStep (trSkel301 sk) (trSkelMeta301 meta_) (trBndTable301 tb) gLo
            (fun i g => DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allowedG301 cert.gBounds (trSkelMeta301 meta_).earFm gLo cert.gmc cert.gmt i g) i)
          (#[], trTermBuilder301 s) =
        let res := (List.range (gMaxAll + 1)).foldl (fun (rw, sx) g =>
          if g < gLo || !allow i g then (rw.push none, sx)
          else
            let vsi := meta_.sv i g
            let (tm, sy) := (sk.sddEdgeNbrs.getD i #[]).foldl (fun (t0, sr) (du, dvi, fd, fsv, fsu) =>
              let vu := meta_.dv.getD du default; let vv := meta_.dv.getD dvi default
              let (tf, sr') := sr.evalF vsi vu vv 3 fd vu vv 0 false 0 0 3 fsv vv vsi 0 3 fsu vsi vu 0
              (NativeKernel.VoronoiK3.mergeTerm t0 tf, sr'))
              ((#[], #[], -2 * tb.pv vsi), sx)
            (rw.push (some tm), sy)) (#[], s)
        (res.1, trTermBuilder301 res.2) := by
      refine list_foldl_map_state
        (h := fun (p : Array (Option (Array Nat × Array Nat × Int)) × NativeKernel.VoronoiK3.TermBuilder301) =>
          (p.1, trTermBuilder301 p.2)) _ _ ?_ (List.range (gMaxAll + 1)) (#[], s)
      intro ⟨rw0, sx⟩ g
      unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.nodeSddInnerStep
      dsimp only [trSkel301]
      by_cases hcond : (decide (g < gLo) || !allow i g) = true
      · change (if (decide (g < gLo) || !allow i g) = true then _ else _) = _
        simp only [hcond, ↓reduceIte]
      · change (if (decide (g < gLo) || !allow i g) = true then _ else _) = _
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have hsvi : (trSkelMeta301 meta_).sv i g = trV301 (meta_.sv i g) := (nk_sv_eq meta_ i g).symm
        rw [hsvi, nk_pv_eq]
        have hSdd :
            (sk.sddEdgeNbrs.getD i #[]).foldl
              (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sddFaceStep301 (trSkelMeta301 meta_) (trV301 (meta_.sv i g)))
              ((#[], #[], -2 * tb.pv (meta_.sv i g)), trTermBuilder301 sx) =
            let res := (sk.sddEdgeNbrs.getD i #[]).foldl (fun (t0, sr) (du, dvi, fd, fsv, fsu) =>
              let vu := meta_.dv.getD du default; let vv := meta_.dv.getD dvi default
              let (tf, sr') := sr.evalF (meta_.sv i g) vu vv 3 fd vu vv 0 false 0 0 3 fsv vv (meta_.sv i g) 0 3 fsu (meta_.sv i g) vu 0
              (NativeKernel.VoronoiK3.mergeTerm t0 tf, sr'))
              ((#[], #[], -2 * tb.pv (meta_.sv i g)), sx)
            (res.1, trTermBuilder301 res.2) := by
          refine array_foldl_map_state
            (h := fun (p : (Array Nat × Array Nat × Int) × NativeKernel.VoronoiK3.TermBuilder301) =>
              (p.1, trTermBuilder301 p.2)) _ _ ?_ (sk.sddEdgeNbrs.getD i #[])
            ((#[], #[], -2 * tb.pv (meta_.sv i g)), sx)
          intro ⟨t0, sr⟩ ⟨du, dvi, fd, fsv, fsu⟩
          unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.sddFaceStep301
          dsimp only
          simp only [hdv, nk_evalF_eq]
          rfl
        rw [hSdd]
    rw [hRow]
  rw [hst2]
  generalize (List.range K).foldl (fun (arr, s) i =>
    let (row, s') := (List.range (gMaxAll + 1)).foldl (fun (rw, sx) g =>
      if g < gLo || !allow i g then (rw.push none, sx)
      else
        let vsi := meta_.sv i g
        let (tm, sy) := (sk.sddEdgeNbrs.getD i #[]).foldl (fun (t0, sr) (du, dvi, fd, fsv, fsu) =>
          let vu := meta_.dv.getD du default; let vv := meta_.dv.getD dvi default
          let (tf, sr') := sr.evalF vsi vu vv 3 fd vu vv 0 false 0 0 3 fsv vv vsi 0 3 fsu vsi vu 0
          (NativeKernel.VoronoiK3.mergeTerm t0 tf, sr'))
          ((#[], #[], -2 * tb.pv vsi), sx)
        (rw.push (some tm), sy)) (#[], s)
    (arr.push row, s')) (#[], r1.2) = r2
  have hst3 :
      (trSkelMeta301 meta_).ears.foldl
        (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.earOuterStep (trK301FullCert cert) (trSkel301 sk) (trSkelMeta301 meta_) gLo
          (fun i g => DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allowedG301 cert.gBounds (trSkelMeta301 meta_).earFm gLo cert.gmc cert.gmt i g))
        (Array.replicate K [], trTermBuilder301 r2.2) =
      let res := meta_.ears.foldl (fun (tbl, s) (rep, fu, fm, fv) =>
        let dvj := meta_.dv.getD (sk.dssDeep.getD rep 0) default
        let rs := sk.dssRightIsSdd.getD rep false
        let ls := sk.dssLeftIsSdd.getD rep false
        let (entries, s') := (List.range (cert.gmc + 1)).foldl (fun (e1, s1) gf =>
          if gf < gLo || !allow fu gf then (e1, s1)
          else
            let vsu := meta_.sv fu gf
            (List.range cert.gmt).foldl (fun (e2, s2) gm0 =>
              let gm := gm0 + 1
              if !allow fm gm then (e2, s2)
              else
                let vsm := meta_.sv fm gm
                (List.range (cert.gmc + 1)).foldl (fun (e3, s3) gv =>
                  if gv < gLo || !allow fv gv then (e3, s3)
                  else
                    let vsv := meta_.sv fv gv
                    let (t1, s4) := s3.evalF vsu vsv dvj
                      2 (if rs then 3 else 2) vsv dvj (meta_.dssOdR.getD rep 0) false 0 0
                      2 (if ls then 3 else 2) dvj vsu (meta_.dssOdL.getD rep 0)
                      2 6 vsu vsv 0
                    let (t2, s5) := s4.evalF vsu vsm vsv 6 5 vsm vsv 0 false 0 0 6 2 vsv vsu 0 6 5 vsu vsm 0
                    ((gf, gm, gv, NativeKernel.VoronoiK3.mergeTerm t1 t2) :: e3, s5))
                  (e2, s2)) (e1, s1)) ([], s)
        (tbl.set! fm entries, s')) (Array.replicate K [], r2.2)
      (res.1, trTermBuilder301 res.2) := by
    refine array_foldl_map_state
      (h := fun (p : Array (List (Nat × Nat × Nat × (Array Nat × Array Nat × Int))) × NativeKernel.VoronoiK3.TermBuilder301) =>
        (p.1, trTermBuilder301 p.2)) _ _ ?_ meta_.ears (Array.replicate K [], r2.2)
    intro ⟨tbl, s⟩ ⟨rep, fu, fm, fv⟩
    unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.earOuterStep
    have hdssDeep : (trSkel301 sk).dssDeep = sk.dssDeep := rfl
    have hdssR : (trSkel301 sk).dssRightIsSdd = sk.dssRightIsSdd := rfl
    have hdssL : (trSkel301 sk).dssLeftIsSdd = sk.dssLeftIsSdd := rfl
    dsimp only
    rw [hgmc, hdssDeep, hdssR, hdssL]
    have hEar :
        (List.range (cert.gmc + 1)).foldl
          (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.earGfStep (trK301FullCert cert) (trSkelMeta301 meta_) gLo
            (fun i g => DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allowedG301 cert.gBounds (trSkelMeta301 meta_).earFm gLo cert.gmc cert.gmt i g)
            rep fu fm fv ((trSkelMeta301 meta_).dv.getD (sk.dssDeep.getD rep 0) default)
            (sk.dssRightIsSdd.getD rep false) (sk.dssLeftIsSdd.getD rep false))
          ([], trTermBuilder301 s) =
        let res := (List.range (cert.gmc + 1)).foldl (fun (e1, s1) gf =>
          if gf < gLo || !allow fu gf then (e1, s1)
          else
            let vsu := meta_.sv fu gf
            (List.range cert.gmt).foldl (fun (e2, s2) gm0 =>
              let gm := gm0 + 1
              if !allow fm gm then (e2, s2)
              else
                let vsm := meta_.sv fm gm
                (List.range (cert.gmc + 1)).foldl (fun (e3, s3) gv =>
                  if gv < gLo || !allow fv gv then (e3, s3)
                  else
                    let vsv := meta_.sv fv gv
                    let (t1, s4) := s3.evalF vsu vsv (meta_.dv.getD (sk.dssDeep.getD rep 0) default)
                      2 (if sk.dssRightIsSdd.getD rep false then 3 else 2) vsv (meta_.dv.getD (sk.dssDeep.getD rep 0) default) (meta_.dssOdR.getD rep 0) false 0 0
                      2 (if sk.dssLeftIsSdd.getD rep false then 3 else 2) (meta_.dv.getD (sk.dssDeep.getD rep 0) default) vsu (meta_.dssOdL.getD rep 0)
                      2 6 vsu vsv 0
                    let (t2, s5) := s4.evalF vsu vsm vsv 6 5 vsm vsv 0 false 0 0 6 2 vsv vsu 0 6 5 vsu vsm 0
                    ((gf, gm, gv, NativeKernel.VoronoiK3.mergeTerm t1 t2) :: e3, s5))
                  (e2, s2)) (e1, s1)) ([], s)
        (res.1, trTermBuilder301 res.2) := by
      rw [hdv]
      refine list_foldl_map_state
        (h := fun (p : List (Nat × Nat × Nat × (Array Nat × Array Nat × Int)) × NativeKernel.VoronoiK3.TermBuilder301) =>
          (p.1, trTermBuilder301 p.2)) _ _ ?_ (List.range (cert.gmc + 1)) ([], s)
      intro ⟨e1, s1⟩ gf
      unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.earGfStep
      dsimp only
      by_cases hgf : (decide (gf < gLo) || !allow fu gf) = true
      · change (if (decide (gf < gLo) || !allow fu gf) = true then _ else _) = _
        simp only [hgf, ↓reduceIte]
      · change (if (decide (gf < gLo) || !allow fu gf) = true then _ else _) = _
        simp only [hgf, Bool.false_eq_true, ↓reduceIte]
        rw [hgmt]
        refine list_foldl_map_state
          (h := fun (p : List (Nat × Nat × Nat × (Array Nat × Array Nat × Int)) × NativeKernel.VoronoiK3.TermBuilder301) =>
            (p.1, trTermBuilder301 p.2)) _ _ ?_ (List.range cert.gmt) (e1, s1)
        intro ⟨e2, s2⟩ gm0
        unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.earGmStep
        dsimp only
        by_cases hgm : (!allow fm (gm0 + 1)) = true
        · change (if (!allow fm (gm0 + 1)) = true then _ else _) = _
          simp only [hgm, ↓reduceIte]
        · change (if (!allow fm (gm0 + 1)) = true then _ else _) = _
          simp only [hgm, Bool.false_eq_true, ↓reduceIte]
          rw [hgmc]
          refine list_foldl_map_state
            (h := fun (p : List (Nat × Nat × Nat × (Array Nat × Array Nat × Int)) × NativeKernel.VoronoiK3.TermBuilder301) =>
              (p.1, trTermBuilder301 p.2)) _ _ ?_ (List.range (cert.gmc + 1)) (e2, s2)
          intro ⟨e3, s3⟩ gv
          unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.earGvStep
          dsimp only
          by_cases hgv : (decide (gv < gLo) || !allow fv gv) = true
          · change (if (decide (gv < gLo) || !allow fv gv) = true then _ else _) = _
            simp only [hgv, ↓reduceIte]
          · change (if (decide (gv < gLo) || !allow fv gv) = true then _ else _) = _
            simp only [hgv, Bool.false_eq_true, ↓reduceIte]
            have hvsu : (trSkelMeta301 meta_).sv fu gf = trV301 (meta_.sv fu gf) := (nk_sv_eq meta_ _ _).symm
            have hvsm : (trSkelMeta301 meta_).sv fm (gm0 + 1) = trV301 (meta_.sv fm (gm0 + 1)) := (nk_sv_eq meta_ _ _).symm
            have hvsv : (trSkelMeta301 meta_).sv fv gv = trV301 (meta_.sv fv gv) := (nk_sv_eq meta_ _ _).symm
            have hodR : (trSkelMeta301 meta_).dssOdR.getD rep 0 = meta_.dssOdR.getD rep 0 := rfl
            have hodL : (trSkelMeta301 meta_).dssOdL.getD rep 0 = meta_.dssOdL.getD rep 0 := rfl
            simp only [hvsu, hvsm, hvsv, hodR, hodL, nk_evalF_eq]
            rfl
    rw [hEar]
  rw [hst3]
  generalize meta_.ears.foldl (fun (tbl, s) (rep, fu, fm, fv) =>
    let dvj := meta_.dv.getD (sk.dssDeep.getD rep 0) default
    let rs := sk.dssRightIsSdd.getD rep false
    let ls := sk.dssLeftIsSdd.getD rep false
    let (entries, s') := (List.range (cert.gmc + 1)).foldl (fun (e1, s1) gf =>
      if gf < gLo || !allow fu gf then (e1, s1)
      else
        let vsu := meta_.sv fu gf
        (List.range cert.gmt).foldl (fun (e2, s2) gm0 =>
          let gm := gm0 + 1
          if !allow fm gm then (e2, s2)
          else
            let vsm := meta_.sv fm gm
            (List.range (cert.gmc + 1)).foldl (fun (e3, s3) gv =>
              if gv < gLo || !allow fv gv then (e3, s3)
              else
                let vsv := meta_.sv fv gv
                let (t1, s4) := s3.evalF vsu vsv dvj
                  2 (if rs then 3 else 2) vsv dvj (meta_.dssOdR.getD rep 0) false 0 0
                  2 (if ls then 3 else 2) dvj vsu (meta_.dssOdL.getD rep 0)
                  2 6 vsu vsv 0
                let (t2, s5) := s4.evalF vsu vsm vsv 6 5 vsm vsv 0 false 0 0 6 2 vsv vsu 0 6 5 vsu vsm 0
                ((gf, gm, gv, NativeKernel.VoronoiK3.mergeTerm t1 t2) :: e3, s5))
              (e2, s2)) (e1, s1)) ([], s)
    (tbl.set! fm entries, s')) (Array.replicate K [], r2.2) = r3
  let scIdx (sc : Nat × Nat) : Nat :=
    match states.findIdx? (· == sc) with | some k => k | none => 0
  have hst4 :
      (List.range K).foldl
        (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.rawStepT (trK301FullCert cert) (trSkel301 sk) (trSkelMeta301 meta_) (trBndTable301 tb)
          gLo gMaxAll (fun i g => DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allowedG301 cert.gBounds (trSkelMeta301 meta_).earFm gLo cert.gmc cert.gmt i g)
          scIdx ring r2.1 r3.1)
        (#[], trTermBuilder301 r3.2) =
      let res := (List.range K).foldl (fun (stepsArr, s) t =>
        let pCur := ring.getD t 0
        let pPrev := (pCur + K - 1) % K
        let pNxt := (pCur + 1) % K
        let isEarStep := meta_.earFu.contains pCur || meta_.earFm.contains pCur
        let isFm := meta_.earFm.contains pCur
        let (edgesT, s') := states.foldl (fun (es, sA) sc =>
          if !allow pCur sc.1 then (es, sA)
          else
            let vsi := meta_.sv pCur sc.1
            let baseSdd := ((r2.1.getD pCur #[]).getD sc.1 none).getD (#[], #[], 0)
            let (es1, sB) := (NativeKernel.VoronoiK3.d3NextStates cert.modeId gMaxAll sc).foldl (fun (e1, s1) sn =>
              if !allow pNxt sn.1 then (e1, s1)
              else
                let vsn := meta_.sv pNxt sn.1
                let (baseV, s2) :=
                  if isEarStep then (baseSdd, s1)
                  else match meta_.dssAtFull.getD pCur none with
                    | none => (baseSdd, s1)
                    | some u =>
                      let dvj := meta_.dv.getD (sk.dssDeep.getD u 0) default
                      let rs := sk.dssRightIsSdd.getD u false
                      let ls := sk.dssLeftIsSdd.getD u false
                      let (tf, s2') := s1.evalF vsi vsn dvj
                        2 (if rs then 3 else 2) vsn dvj (meta_.dssOdR.getD u 0) false 0 0
                        2 (if ls then 3 else 2) dvj vsi (meta_.dssOdL.getD u 0)
                        2 5 vsi vsn 0
                      (NativeKernel.VoronoiK3.mergeTerm baseSdd tf, s2')
                let (links, s3) := NativeKernel.VoronoiK3.evalLinkStep301 meta_ s2 cert.e1Flag cert.psiMode cert.modeId pPrev pCur pNxt vsi vsn sc sn
                  (meta_.ssoInnerFt.getD pCur 2) false false false 0 0 0 0 true true true
                let e2 := links.foldl (fun acc (psIn, psOut, lv) =>
                  let tm0 := NativeKernel.VoronoiK3.mergeTerm baseV lv
                  let isCut := !psIn.1 && psOut.1
                  if isFm then
                    (r3.1.getD pCur []).foldl (fun a2 (gf, gm, gv, ect) =>
                      if gm == sc.1 && gv == sn.1 then
                        (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2, isCut, false, 0, gf,
                          NativeKernel.VoronoiK3.mergeTerm tm0 ect) :: a2
                      else a2) acc
                  else
                    (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2, isCut, false, 0, 0, tm0) :: acc) e1
                (e2, s3)) (es, sA)
            if cert.c2Flag == 0 then (es1, sB)
            else NativeKernel.VoronoiK3.buildCapEdges301 cert sk meta_ tb gLo gMaxAll allow scIdx pCur pPrev pNxt sc baseSdd es1 sB) ([], s)
        (stepsArr.push edgesT.toArray, s')) (#[], r3.2)
      (res.1, trTermBuilder301 res.2) := by
    refine list_foldl_map_state
      (h := fun (p : Array (Array (Nat × Nat × Nat × Nat × Bool × Nat × Bool × Nat × Bool × Bool × Nat × Nat × (Array Nat × Array Nat × Int))) × NativeKernel.VoronoiK3.TermBuilder301) =>
        (p.1, trTermBuilder301 p.2)) _ _ ?_ (List.range K) (#[], r3.2)
    intro ⟨stepsArr, s⟩ t
    unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.rawStepT
    have hKsk : (trSkel301 sk).K = K := rfl
    have hearFu : (trSkelMeta301 meta_).earFu = meta_.earFu := rfl
    have hearFm : (trSkelMeta301 meta_).earFm = meta_.earFm := rfl
    dsimp only
    rw [hKsk, hmode, hearFu, hearFm, ← nk_d3States_eq]
    have hT :
        states.foldl
          (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.rawScStep (trK301FullCert cert) (trSkel301 sk) (trSkelMeta301 meta_) (trBndTable301 tb)
            gLo gMaxAll (fun i g => DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allowedG301 cert.gBounds meta_.earFm gLo cert.gmc cert.gmt i g)
            scIdx r2.1 r3.1 (ring.getD t 0) ((ring.getD t 0 + K - 1) % K) ((ring.getD t 0 + 1) % K)
            (meta_.earFu.contains (ring.getD t 0) || meta_.earFm.contains (ring.getD t 0))
            (meta_.earFm.contains (ring.getD t 0)))
          ([], trTermBuilder301 s) =
        let res := states.foldl (fun (es, sA) sc =>
          if !allow (ring.getD t 0) sc.1 then (es, sA)
          else
            let vsi := meta_.sv (ring.getD t 0) sc.1
            let baseSdd := ((r2.1.getD (ring.getD t 0) #[]).getD sc.1 none).getD (#[], #[], 0)
            let (es1, sB) := (NativeKernel.VoronoiK3.d3NextStates cert.modeId gMaxAll sc).foldl (fun (e1, s1) sn =>
              if !allow ((ring.getD t 0 + 1) % K) sn.1 then (e1, s1)
              else
                let vsn := meta_.sv ((ring.getD t 0 + 1) % K) sn.1
                let (baseV, s2) :=
                  if meta_.earFu.contains (ring.getD t 0) || meta_.earFm.contains (ring.getD t 0) then (baseSdd, s1)
                  else match meta_.dssAtFull.getD (ring.getD t 0) none with
                    | none => (baseSdd, s1)
                    | some u =>
                      let dvj := meta_.dv.getD (sk.dssDeep.getD u 0) default
                      let rs := sk.dssRightIsSdd.getD u false
                      let ls := sk.dssLeftIsSdd.getD u false
                      let (tf, s2') := s1.evalF vsi vsn dvj
                        2 (if rs then 3 else 2) vsn dvj (meta_.dssOdR.getD u 0) false 0 0
                        2 (if ls then 3 else 2) dvj vsi (meta_.dssOdL.getD u 0)
                        2 5 vsi vsn 0
                      (NativeKernel.VoronoiK3.mergeTerm baseSdd tf, s2')
                let (links, s3) := NativeKernel.VoronoiK3.evalLinkStep301 meta_ s2 cert.e1Flag cert.psiMode cert.modeId ((ring.getD t 0 + K - 1) % K) (ring.getD t 0) ((ring.getD t 0 + 1) % K) vsi vsn sc sn
                  (meta_.ssoInnerFt.getD (ring.getD t 0) 2) false false false 0 0 0 0 true true true
                let e2 := links.foldl (fun acc (psIn, psOut, lv) =>
                  let tm0 := NativeKernel.VoronoiK3.mergeTerm baseV lv
                  let isCut := !psIn.1 && psOut.1
                  if meta_.earFm.contains (ring.getD t 0) then
                    (r3.1.getD (ring.getD t 0) []).foldl (fun a2 (gf, gm, gv, ect) =>
                      if gm == sc.1 && gv == sn.1 then
                        (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2, isCut, false, 0, gf,
                          NativeKernel.VoronoiK3.mergeTerm tm0 ect) :: a2
                      else a2) acc
                  else
                    (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2, isCut, false, 0, 0, tm0) :: acc) e1
                (e2, s3)) (es, sA)
            if cert.c2Flag == 0 then (es1, sB)
            else NativeKernel.VoronoiK3.buildCapEdges301 cert sk meta_ tb gLo gMaxAll allow scIdx (ring.getD t 0) ((ring.getD t 0 + K - 1) % K) ((ring.getD t 0 + 1) % K) sc baseSdd es1 sB) ([], s)
        (res.1, trTermBuilder301 res.2) := by
      refine list_foldl_map_state
        (h := fun (p : List (Nat × Nat × Nat × Nat × Bool × Nat × Bool × Nat × Bool × Bool × Nat × Nat × (Array Nat × Array Nat × Int)) × NativeKernel.VoronoiK3.TermBuilder301) =>
          (p.1, trTermBuilder301 p.2)) _ _ ?_ states ([], s)
      intro ⟨es, sA⟩ sc
      unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.rawScStep
      dsimp only
      by_cases hsc : (!allow (ring.getD t 0) sc.1) = true
      · change (if (!allow (ring.getD t 0) sc.1) = true then _ else _) = _
        simp only [hsc, ↓reduceIte]
      · change (if (!allow (ring.getD t 0) sc.1) = true then _ else _) = _
        simp only [hsc, Bool.false_eq_true, ↓reduceIte]
        have hsvi : (trSkelMeta301 meta_).sv (ring.getD t 0) sc.1 = trV301 (meta_.sv (ring.getD t 0) sc.1) :=
          (nk_sv_eq meta_ _ _).symm
        rw [hmode, ← nk_d3NextStates_eq]
        have hSn :
            (NativeKernel.VoronoiK3.d3NextStates cert.modeId gMaxAll sc).foldl
              (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.rawSnStep (trK301FullCert cert) (trSkel301 sk) (trSkelMeta301 meta_)
                (fun i g => DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.allowedG301 cert.gBounds meta_.earFm gLo cert.gmc cert.gmt i g)
                scIdx r3.1
                (ring.getD t 0) ((ring.getD t 0 + K - 1) % K) ((ring.getD t 0 + 1) % K)
                (meta_.earFu.contains (ring.getD t 0) || meta_.earFm.contains (ring.getD t 0))
                (meta_.earFm.contains (ring.getD t 0)) sc ((trSkelMeta301 meta_).sv (ring.getD t 0) sc.1)
                (((r2.1.getD (ring.getD t 0) #[]).getD sc.1 none).getD (#[], #[], 0)))
              (es, trTermBuilder301 sA) =
            let res := (NativeKernel.VoronoiK3.d3NextStates cert.modeId gMaxAll sc).foldl (fun (e1, s1) sn =>
              if !allow ((ring.getD t 0 + 1) % K) sn.1 then (e1, s1)
              else
                let vsn := meta_.sv ((ring.getD t 0 + 1) % K) sn.1
                let (baseV, s2) :=
                  if meta_.earFu.contains (ring.getD t 0) || meta_.earFm.contains (ring.getD t 0) then
                    ((((r2.1.getD (ring.getD t 0) #[]).getD sc.1 none).getD (#[], #[], 0)), s1)
                  else match meta_.dssAtFull.getD (ring.getD t 0) none with
                    | none => ((((r2.1.getD (ring.getD t 0) #[]).getD sc.1 none).getD (#[], #[], 0)), s1)
                    | some u =>
                      let dvj := meta_.dv.getD (sk.dssDeep.getD u 0) default
                      let rs := sk.dssRightIsSdd.getD u false
                      let ls := sk.dssLeftIsSdd.getD u false
                      let (tf, s2') := s1.evalF (meta_.sv (ring.getD t 0) sc.1) vsn dvj
                        2 (if rs then 3 else 2) vsn dvj (meta_.dssOdR.getD u 0) false 0 0
                        2 (if ls then 3 else 2) dvj (meta_.sv (ring.getD t 0) sc.1) (meta_.dssOdL.getD u 0)
                        2 5 (meta_.sv (ring.getD t 0) sc.1) vsn 0
                      (NativeKernel.VoronoiK3.mergeTerm
                        (((r2.1.getD (ring.getD t 0) #[]).getD sc.1 none).getD (#[], #[], 0)) tf, s2')
                let (links, s3) := NativeKernel.VoronoiK3.evalLinkStep301 meta_ s2 cert.e1Flag cert.psiMode cert.modeId ((ring.getD t 0 + K - 1) % K) (ring.getD t 0) ((ring.getD t 0 + 1) % K) (meta_.sv (ring.getD t 0) sc.1) vsn sc sn
                  (meta_.ssoInnerFt.getD (ring.getD t 0) 2) false false false 0 0 0 0 true true true
                let e2 := links.foldl (fun acc (psIn, psOut, lv) =>
                  let tm0 := NativeKernel.VoronoiK3.mergeTerm baseV lv
                  let isCut := !psIn.1 && psOut.1
                  if meta_.earFm.contains (ring.getD t 0) then
                    (r3.1.getD (ring.getD t 0) []).foldl (fun a2 (gf, gm, gv, ect) =>
                      if gm == sc.1 && gv == sn.1 then
                        (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2, isCut, false, 0, gf,
                          NativeKernel.VoronoiK3.mergeTerm tm0 ect) :: a2
                      else a2) acc
                  else
                    (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2, isCut, false, 0, 0, tm0) :: acc) e1
                (e2, s3)) (es, sA)
            (res.1, trTermBuilder301 res.2) := by
          refine list_foldl_map_state
            (h := fun (p : List (Nat × Nat × Nat × Nat × Bool × Nat × Bool × Nat × Bool × Bool × Nat × Nat × (Array Nat × Array Nat × Int)) × NativeKernel.VoronoiK3.TermBuilder301) =>
              (p.1, trTermBuilder301 p.2)) _ _ ?_
            (NativeKernel.VoronoiK3.d3NextStates cert.modeId gMaxAll sc) (es, sA)
          intro ⟨e1, s1⟩ sn
          unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.rawSnStep DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.rawLinksEmit
          dsimp only
          by_cases hsn : (!allow ((ring.getD t 0 + 1) % K) sn.1) = true
          · change (if (!allow ((ring.getD t 0 + 1) % K) sn.1) = true then _ else _) = _
            simp only [hsn, ↓reduceIte]
          · change (if (!allow ((ring.getD t 0 + 1) % K) sn.1) = true then _ else _) = _
            simp only [hsn, Bool.false_eq_true, ↓reduceIte]
            have hsvn : (trSkelMeta301 meta_).sv ((ring.getD t 0 + 1) % K) sn.1 =
                trV301 (meta_.sv ((ring.getD t 0 + 1) % K) sn.1) := (nk_sv_eq meta_ _ _).symm
            have hdssA : (trSkelMeta301 meta_).dssAtFull.getD (ring.getD t 0) none = meta_.dssAtFull.getD (ring.getD t 0) none := rfl
            have hd1 : (trSkel301 sk).dssDeep = sk.dssDeep := rfl
            have hd2 : (trSkel301 sk).dssRightIsSdd = sk.dssRightIsSdd := rfl
            have hd3 : (trSkel301 sk).dssLeftIsSdd = sk.dssLeftIsSdd := rfl
            have ho1 : (trSkelMeta301 meta_).dssOdR = meta_.dssOdR := rfl
            have ho2 : (trSkelMeta301 meta_).dssOdL = meta_.dssOdL := rfl
            have hsso : (trSkelMeta301 meta_).ssoInnerFt = meta_.ssoInnerFt := rfl
            by_cases hear : (meta_.earFu.contains (ring.getD t 0) || meta_.earFm.contains (ring.getD t 0)) = true
            · simp only [hear, ↓reduceIte, hsvi, hsvn, he1, hpsi, hmode, hsso, nk_evalLinkStep301_eq]
              rfl
            · simp only [hear, Bool.false_eq_true, ↓reduceIte, hdssA]
              cases meta_.dssAtFull.getD (ring.getD t 0) none with
              | none =>
                simp only [hsvi, hsvn, he1, hpsi, hmode, hsso, nk_evalLinkStep301_eq]
                rfl
              | some u =>
                simp only [hsvi, hsvn, hd1, hd2, hd3, ho1, ho2, hdv, nk_evalF_eq,
                  he1, hpsi, hmode, hsso, nk_evalLinkStep301_eq]
                rfl
        rw [hSn, hc2f]
        by_cases hc2 : (cert.c2Flag == 0) = true
        · simp only [hc2, ↓reduceIte]
        · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
          exact nk_buildCapEdges301_eq cert sk meta_ tb gLo gMaxAll allow scIdx
            (ring.getD t 0) ((ring.getD t 0 + K - 1) % K) ((ring.getD t 0 + 1) % K) sc _ _ _
    rw [hT]
  have hearsEq : (trSkelMeta301 meta_).ears = meta_.ears := rfl
  dsimp only
  rw [← nk_d3States_eq, hearsEq]
  dsimp only [scIdx, ring, states, fu0] at hst4
  erw [hst4]
  set r4 := (List.range K).foldl (fun (stepsArr, s) t =>
    let pCur := ring.getD t 0
    let pPrev := (pCur + K - 1) % K
    let pNxt := (pCur + 1) % K
    let isEarStep := meta_.earFu.contains pCur || meta_.earFm.contains pCur
    let isFm := meta_.earFm.contains pCur
    let (edgesT, s') := states.foldl (fun (es, sA) sc =>
      if !allow pCur sc.1 then (es, sA)
      else
        let vsi := meta_.sv pCur sc.1
        let baseSdd := ((r2.1.getD pCur #[]).getD sc.1 none).getD (#[], #[], 0)
        let (es1, sB) := (NativeKernel.VoronoiK3.d3NextStates cert.modeId gMaxAll sc).foldl (fun (e1, s1) sn =>
          if !allow pNxt sn.1 then (e1, s1)
          else
            let vsn := meta_.sv pNxt sn.1
            let (baseV, s2) :=
              if isEarStep then (baseSdd, s1)
              else match meta_.dssAtFull.getD pCur none with
                | none => (baseSdd, s1)
                | some u =>
                  let dvj := meta_.dv.getD (sk.dssDeep.getD u 0) default
                  let rs := sk.dssRightIsSdd.getD u false
                  let ls := sk.dssLeftIsSdd.getD u false
                  let (tf, s2') := s1.evalF vsi vsn dvj
                    2 (if rs then 3 else 2) vsn dvj (meta_.dssOdR.getD u 0) false 0 0
                    2 (if ls then 3 else 2) dvj vsi (meta_.dssOdL.getD u 0)
                    2 5 vsi vsn 0
                  (NativeKernel.VoronoiK3.mergeTerm baseSdd tf, s2')
            let (links, s3) := NativeKernel.VoronoiK3.evalLinkStep301 meta_ s2 cert.e1Flag cert.psiMode cert.modeId pPrev pCur pNxt vsi vsn sc sn
              (meta_.ssoInnerFt.getD pCur 2) false false false 0 0 0 0 true true true
            let e2 := links.foldl (fun acc (psIn, psOut, lv) =>
              let tm0 := NativeKernel.VoronoiK3.mergeTerm baseV lv
              let isCut := !psIn.1 && psOut.1
              if isFm then
                (r3.1.getD pCur []).foldl (fun a2 (gf, gm, gv, ect) =>
                  if gm == sc.1 && gv == sn.1 then
                    (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2, isCut, false, 0, gf,
                      NativeKernel.VoronoiK3.mergeTerm tm0 ect) :: a2
                  else a2) acc
              else
                (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2, isCut, false, 0, 0, tm0) :: acc) e1
            (e2, s3)) (es, sA)
        if cert.c2Flag == 0 then (es1, sB)
        else NativeKernel.VoronoiK3.buildCapEdges301 cert sk meta_ tb gLo gMaxAll allow scIdx pCur pPrev pNxt sc baseSdd es1 sB) ([], s)
    (stepsArr.push edgesT.toArray, s')) (#[], r3.2)
  dsimp only [Bind.bind, Pure.pure, trTermBuilder301]
  have hFaceLoop :
      (r4.2.fList.map trFaceKey).foldlM
        (fun (p : Array Int × DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Memo) fk =>
          (p.2.getOrEvalFace (toOnlineK2Oracle hSound) fk tolOrd).bind
            (fun (v, m') => some (p.1.push v, m')))
        (#[], trK2Memo memo) =
      (r4.2.fList.foldlM
        (fun (p : Array Int × NativeKernel.VoronoiK2.K2Memo) fk =>
          (p.2.getOrEvalFace fk tolOrd).bind
            (fun (v, m') => some (p.1.push v, m')))
        (#[], memo)).map (fun (arr, m) => (arr, trK2Memo m)) := by
    refine array_foldlM_option_map trFaceKey
      (fun (p : Array Int × NativeKernel.VoronoiK2.K2Memo) => (p.1, trK2Memo p.2)) _ _ ?_
      r4.2.fList (#[], memo)
    intro ⟨arr, m⟩ fk
    simp only [Option.bind, nk_getOrEvalFace_eq]
    cases m.getOrEvalFace fk tolOrd with
    | none => rfl
    | some vm => rfl
  refine option_bind_map_eq hFaceLoop fun ⟨faceBounds, memo1⟩ => ?_
  have hBndLoop :
      (r4.2.bList.map trBndKeyInt).foldlM
        (fun (p : Array Int × DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Memo) bk =>
          (p.2.getOrEvalBndInt (toOnlineK2Oracle hSound) cert.uNum cert.uDen bk tolOrd tolCut).bind
            (fun (v, m') => some (p.1.push v, m')))
        (#[], trK2Memo memo1) =
      (r4.2.bList.foldlM
        (fun (p : Array Int × NativeKernel.VoronoiK2.K2Memo) bk =>
          (p.2.getOrEvalBndInt cert.uNum cert.uDen bk tolOrd tolCut).bind
            (fun (v, m') => some (p.1.push v, m')))
        (#[], memo1)).map (fun (arr, m) => (arr, trK2Memo m)) := by
    refine array_foldlM_option_map trBndKeyInt
      (fun (p : Array Int × NativeKernel.VoronoiK2.K2Memo) => (p.1, trK2Memo p.2)) _ _ ?_
      r4.2.bList (#[], memo1)
    intro ⟨arr, m⟩ bk
    simp only [Option.bind, nk_getOrEvalBndInt_eq]
    cases m.getOrEvalBndInt cert.uNum cert.uDen bk tolOrd tolCut with
    | none => rfl
    | some vm => rfl
  refine option_bind_map_eq hBndLoop fun ⟨bndBounds, memo2⟩ => ?_
  simp only [Option.map_some]
  refine congrArg some (Prod.ext ?_ rfl)
  dsimp only
  rw [nk_checkFixedSkeletonDPBucketed_eq]
  congr 1
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkItem301DPCert
  have hmk : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkSkelMeta301 (trSkel301 sk) (trK301FullCert cert).modeId =
      trSkelMeta301 meta_ := (nk_mkSkelMeta301_eq sk cert.modeId).symm
  rw [hmk]
  simp only [trFixedSkeletonDPCert, trK301FullCert, trSkel301, trK301FullMother, trK301FullItem,
    trSkelMeta301, trDPSchemaMode, trDPFilterSpec, trSchema301Mode, trPsiMode]
  congr 1
  · by_cases h3 : (cert.modeId == 3) = true <;> by_cases h0 : (cert.psiMode == 0) = true <;>
      simp only [h3, h0, ↓reduceIte] <;> rfl
  · by_cases h0 : (cert.psiMode == 0) = true <;> simp only [h0, ↓reduceIte] <;> rfl
  · simp [trMotherPriceTable]
  · simp [trPriceTableDiff]
  · simp [trTableTermSpec]
  · rw [Array.map_map]
    apply Array.ext
    · simp only [Array.size_map]; rfl
    · intro i hi1 hi2
      have hi : i < r4.1.size := by simpa only [Array.size_map] using hi1
      simp only [Array.getElem_map, Function.comp_apply]
      exact (nk_dedupStepEdges301_eq cert.den faceBounds bndBounds (r4.1[i]'hi)).symm

private theorem option_forIn_array_map {α₁ α₂ σ₁ σ₂ : Type}
    (g : α₁ → α₂) (h : σ₁ → σ₂)
    (step1 : α₁ → σ₁ → Option (ForInStep σ₁))
    (step2 : α₂ → σ₂ → Option (ForInStep σ₂))
    (hstep : ∀ (a : α₁) (s : σ₁),
      step2 (g a) (h s) = (step1 a s).map (fun r => match r with
        | .done s' => .done (h s')
        | .yield s' => .yield (h s')))
    (arr : Array α₁) (init : σ₁) :
    forIn (arr.map g) (h init) step2 = (forIn arr init step1).map h := by
  have hforArr : ∀ {γ δ : Type} (xs : Array γ) (s : δ) (f : γ → δ → Option (ForInStep δ)),
      forIn xs s f = forIn xs.toList s f := by
    intro γ δ xs s f
    exact Array.forIn_toList.symm
  rw [hforArr, hforArr, Array.toList_map]
  suffices hL : ∀ (L : List α₁) (s : σ₁),
      forIn (L.map g) (h s) step2 = (forIn L s step1).map h from hL arr.toList init
  intro L
  induction L with
  | nil => intro s; rfl
  | cons a rest ih =>
    intro s
    simp only [List.map_cons, List.forIn_cons, Bind.bind, Option.bind, hstep]
    cases step1 a s with
    | none => rfl
    | some r =>
      cases r with
      | done s' => rfl
      | yield s' => exact ih s'

private theorem option_forIn_range_map {σ₁ σ₂ : Type} (h : σ₁ → σ₂)
    (step1 : Nat → σ₁ → Option (ForInStep σ₁))
    (step2 : Nat → σ₂ → Option (ForInStep σ₂))
    (hstep : ∀ (i : Nat) (s : σ₁),
      step2 i (h s) = (step1 i s).map (fun r => match r with
        | .done s' => .done (h s')
        | .yield s' => .yield (h s')))
    (n : Nat) (init : σ₁) :
    forIn [0:n] (h init) step2 = (forIn [0:n] init step1).map h := by
  change forIn' [0:n] (h init) (fun i _ s => step2 i s) =
    (forIn' [0:n] init (fun i _ s => step1 i s)).map h
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.forIn'_eq_forIn'_range']
  have hforList : ∀ {δ : Type} (L : List Nat) (s : δ) (f : Nat → δ → Option (ForInStep δ)),
      forIn' L s (fun i _ s' => f i s') = forIn L s f := by
    intro δ L
    induction L with
    | nil => intro s f; rfl
    | cons a rest ih =>
      intro s f
      simp only [List.forIn'_cons, List.forIn_cons, Bind.bind, Option.bind]
      cases f a s with
      | none => rfl
      | some r =>
        cases r with
        | done s' => rfl
        | yield s' => exact ih s' f
  rw [hforList, hforList]
  suffices hL : ∀ (L : List Nat) (s : σ₁),
      forIn L (h s) step2 = (forIn L s step1).map h from hL _ init
  intro L
  induction L with
  | nil => intro s; rfl
  | cons a rest ih =>
    intro s
    simp only [List.forIn_cons, Bind.bind, Option.bind, hstep]
    cases step1 a s with
    | none => rfl
    | some r =>
      cases r with
      | done s' => rfl
      | yield s' => exact ih s'

private theorem option_map_ite_none {α β : Type} (c : Bool) (f : α → β) (x : Option β) (y : Option α)
    (h : x = y.map f) :
    (if c = true then (none : Option β) else x) =
      (if c = true then (none : Option α) else y).map f := by
  cases c <;> simp [h]

private theorem forInStep_map_id {α : Type} (o : Option (ForInStep α)) :
    o.map (fun r => match r with | .done s => .done s | .yield s => .yield s) = o := by
  cases o with
  | none => rfl
  | some r => cases r <;> rfl

/-- Exact transport theorem equating `NativeKernel.VoronoiK3.checkK301FullWithMemo`
with `Bridges.CyclicDPOnline.checkK301FullWithMemo (toOnlineK2Oracle hSound)`. -/
private theorem nk_checkK301FullWithMemo_eq (hSound : VoronoiK2OnlineUbSound)
    (data : Array Int) (memo0 : NativeKernel.VoronoiK2.K2Memo)
    (tolOrd : Int := S / 50000) (tolCut : Int := S / 1000) :
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.checkK301FullWithMemo (toOnlineK2Oracle hSound) data (trK2Memo memo0) tolOrd tolCut =
      (NativeKernel.VoronoiK3.checkK301FullWithMemo
        data memo0 tolOrd tolCut).map (fun (nM, nI, m') => (nM, nI, trK2Memo m')) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.checkK301FullWithMemo
    NativeKernel.VoronoiK3.checkK301FullWithMemo
  simp only [Bind.bind, Pure.pure, nk_decodeK301FullCert_eq]
  cases NativeKernel.VoronoiK3.decodeK301FullCert data with
  | none => rfl
  | some cert =>
    simp only [Option.map_some, Option.bind_some]
    dsimp only [trK301FullCert]
    have hEmp : (cert.skels.map trSkel301).isEmpty = cert.skels.isEmpty := by
      simp [Array.isEmpty]
    simp only [hEmp, Array.size_map]
    repeat apply option_map_ite_none
    -- Match Loop 1 (`checkK301FullLoop1`)
    have hLoop1 :
        DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.checkK301FullLoop1 (trK301FullCert cert) =
          (forIn cert.items (Array.replicate cert.skels.size false, Array.replicate cert.mothers.size ([] : List Nat))
            fun it (seenSk, byMother) =>
              if it.skIdx ≥ cert.skels.size || seenSk.getD it.skIdx true || it.mid ≥ cert.mothers.size then
                none
              else
                some (.yield (seenSk.set! it.skIdx true, byMother.set! it.mid (it.skIdx :: byMother.getD it.mid [])))) := by
      unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.checkK301FullLoop1
      dsimp only [trK301FullCert, Bind.bind, Pure.pure]
      simp only [Array.size_map]
      have hbindSome : ∀ {α β : Type} (o : Option (α × β)),
          Option.bind o (fun (__s : α × β) => some (__s.1, __s.2)) = o := fun o => by cases o <;> rfl
      rw [hbindSome]
      have h1 := option_forIn_array_map trK301FullItem id
        (fun (it : NativeKernel.VoronoiK3.K301FullItem)
            (st : Array Bool × Array (List Nat)) =>
          if it.skIdx ≥ cert.skels.size || st.1.getD it.skIdx true || it.mid ≥ cert.mothers.size then
            none
          else
            some (.yield (st.1.set! it.skIdx true, st.2.set! it.mid (it.skIdx :: st.2.getD it.mid []))))
        (fun (it : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K301FullItem) (st : Array Bool × Array (List Nat)) =>
          if it.skIdx ≥ cert.skels.size || st.1.getD it.skIdx true || it.mid ≥ cert.mothers.size then
            none
          else
            some (.yield (st.1.set! it.skIdx true, st.2.set! it.mid (it.skIdx :: st.2.getD it.mid []))))
        (fun it st => (forInStep_map_id _).symm)
        cert.items
        (Array.replicate cert.skels.size false, Array.replicate cert.mothers.size ([] : List Nat))
      simp only [Option.map_id] at h1
      exact h1
    refine option_bind_eq_map hLoop1 fun ⟨seenSk, byMother⟩ => ?_
    -- Match Loop 2 (`checkK301FullLoop2`)
    let trUniv : (Array NativeKernel.VoronoiK3.V301 ×
        Array NativeKernel.VoronoiK3.E301 ×
        Array NativeKernel.VoronoiK3.V301) →
        (Array DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.V301 × Array DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.E301 × Array DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.V301) :=
      fun (Vu, Eu, Ou) => (Vu.map trV301, Eu.map trE301, Ou.map trV301)
    have hLoop2 :
        DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.checkK301FullLoop2 (trK301FullCert cert) byMother =
          (forIn [0:cert.mothers.size] (#[] : Array (Array NativeKernel.VoronoiK3.V301 ×
              Array NativeKernel.VoronoiK3.E301 ×
              Array NativeKernel.VoronoiK3.V301))
            fun mid motherUniv =>
              let skIdxs := byMother.getD mid []
              let initSt : NativeKernel.VoronoiK3.TermBuilder301 :=
                { modeId := cert.modeId, psiMode := cert.psiMode, e1Flag := cert.e1Flag, den := cert.den,
                  collectOnly := true,
                  tb := ⟨cert.den, 0, cert.modeId, cert.psiMode,
                         NativeKernel.VoronoiK2.K2Map.empty 16,
                         NativeKernel.VoronoiK2.K2Map.empty 16,
                         NativeKernel.VoronoiK2.K2Map.empty 16,
                         NativeKernel.VoronoiK2.K2Map.empty 16,
                         NativeKernel.VoronoiK2.K2Map.empty 16,
                         NativeKernel.VoronoiK2.K2Map.empty 16⟩,
                  coll := ⟨NativeKernel.VoronoiK2.K2Map.empty 256,
                           NativeKernel.VoronoiK2.K2Map.empty 512,
                           NativeKernel.VoronoiK2.K2Map.empty 256⟩,
                  fIdxMap := NativeKernel.VoronoiK2.K2Map.empty 16, fList := #[],
                  bIdxMap := NativeKernel.VoronoiK2.K2Map.empty 16, bList := #[] }
              let finSt := skIdxs.foldl (fun s ski =>
                NativeKernel.VoronoiK3.collectSkelUniv301 cert (cert.skels.getD ski default) s) initSt
              let Vu := NativeKernel.VoronoiK3.sortDedupOrd
                (NativeKernel.VoronoiK3.collectKeys301 finSt.coll.vs)
              let Eu := NativeKernel.VoronoiK3.sortDedupOrd
                (NativeKernel.VoronoiK3.collectKeys301 finSt.coll.es)
              let Ou := NativeKernel.VoronoiK3.sortDedupOrd
                (NativeKernel.VoronoiK3.collectKeys301 finSt.coll.os)
              let mt := cert.mothers.getD mid default
              let expPsi := if cert.psiMode == 0 then 0 else Ou.size
              if mt.p.size != Vu.size || mt.lx.size != Eu.size || mt.le.size != Eu.size ||
                 mt.p1.size != Ou.size || mt.p2.size != Ou.size || mt.psi.size != expPsi then
                none
              else
                some (.yield (motherUniv.push (Vu, Eu, Ou)))).map (Array.map trUniv) := by
      unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.checkK301FullLoop2
      dsimp only [Bind.bind, Pure.pure]
      have hmsz : (trK301FullCert cert).mothers.size = cert.mothers.size := Array.size_map
      rw [hmsz]
      have hbindSome2 : ∀ {γ : Type} (o : Option γ), Option.bind o some = o := fun o => by cases o <;> rfl
      rw [hbindSome2]
      have h0 : (#[] : Array (Array DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.V301 × Array DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.E301 × Array DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.V301)) =
          (#[] : Array (Array NativeKernel.VoronoiK3.V301 ×
            Array NativeKernel.VoronoiK3.E301 ×
            Array NativeKernel.VoronoiK3.V301)).map trUniv := by simp
      rw [h0]
      apply option_forIn_range_map (Array.map trUniv)
      intro mid motherUniv
      set initSt_nk : NativeKernel.VoronoiK3.TermBuilder301 :=
        { modeId := cert.modeId, psiMode := cert.psiMode, e1Flag := cert.e1Flag, den := cert.den,
          collectOnly := true,
          tb := ⟨cert.den, 0, cert.modeId, cert.psiMode,
                 NativeKernel.VoronoiK2.K2Map.empty 16,
                 NativeKernel.VoronoiK2.K2Map.empty 16,
                 NativeKernel.VoronoiK2.K2Map.empty 16,
                 NativeKernel.VoronoiK2.K2Map.empty 16,
                 NativeKernel.VoronoiK2.K2Map.empty 16,
                 NativeKernel.VoronoiK2.K2Map.empty 16⟩,
          coll := ⟨NativeKernel.VoronoiK2.K2Map.empty 256,
                   NativeKernel.VoronoiK2.K2Map.empty 512,
                   NativeKernel.VoronoiK2.K2Map.empty 256⟩,
          fIdxMap := NativeKernel.VoronoiK2.K2Map.empty 16, fList := #[],
          bIdxMap := NativeKernel.VoronoiK2.K2Map.empty 16, bList := #[] }
      have hinit :
          ({ modeId := (trK301FullCert cert).modeId, psiMode := (trK301FullCert cert).psiMode,
             e1Flag := (trK301FullCert cert).e1Flag, den := (trK301FullCert cert).den,
             collectOnly := true,
             tb := ⟨(trK301FullCert cert).den, 0, (trK301FullCert cert).modeId, (trK301FullCert cert).psiMode,
                    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty 16, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty 16,
                    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty 16, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty 16,
                    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty 16, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty 16⟩,
             coll := ⟨DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty 256, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty 512, DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty 256⟩,
             fIdxMap := DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty 16, fList := #[], bIdxMap := DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty 16, bList := #[] } :
            DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.TermBuilder301) = trTermBuilder301 initSt_nk := by
        simp [trTermBuilder301, trBndTable301, trCollect301Acc, trK301FullCert, initSt_nk, mapK2Map_empty]
      have hfin :
          (byMother.getD mid []).foldl (fun s ski =>
            DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.collectSkelUniv301 (trK301FullCert cert)
              ((trK301FullCert cert).skels.getD ski default) s) (trTermBuilder301 initSt_nk) =
          trTermBuilder301 ((byMother.getD mid []).foldl (fun s ski =>
            NativeKernel.VoronoiK3.collectSkelUniv301 cert
              (cert.skels.getD ski default) s) initSt_nk) := by
        apply list_foldl_map_state trTermBuilder301
        intro s ski
        have hsk : (trK301FullCert cert).skels.getD ski default =
            trSkel301 (cert.skels.getD ski default) :=
          array_map_getD trSkel301 cert.skels ski default
        rw [hsk, nk_collectSkelUniv301_eq]
      rw [hinit, hfin]
      have hmt : (cert.mothers.map trK301FullMother).getD mid default =
          trK301FullMother (cert.mothers.getD mid default) :=
        array_map_getD trK301FullMother cert.mothers mid default
      simp only [trTermBuilder301, trCollect301Acc,
        nk_collectKeys301_map trV301, nk_collectKeys301_map trE301,
        nk_sortDedupOrd_map trV301 trV301_cmp, nk_sortDedupOrd_map trE301 trE301_cmp,
        trK301FullCert, hmt, trK301FullMother, Array.size_map]
      split_ifs <;> simp [trUniv, Array.map_push]
    refine option_bind_map_eq hLoop2 fun motherUniv => ?_
    -- Match Loop 3 (`checkK301FullLoop3`)
    have hLoop3 :
        DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.checkK301FullLoop3 (toOnlineK2Oracle hSound) (trK301FullCert cert)
            (motherUniv.map trUniv) (trK2Memo memo0) tolOrd tolCut =
          (forIn cert.items memo0 fun (it : NativeKernel.VoronoiK3.K301FullItem)
              (memo : NativeKernel.VoronoiK2.K2Memo) => do
            let mt := cert.mothers.getD it.mid default
            let (Vu, Eu, Ou) := motherUniv.getD it.mid (#[], #[], #[])
            let p' ← NativeKernel.VoronoiK3.applySparseDelta mt.p it.dp
            let lx' ← NativeKernel.VoronoiK3.applySparseDelta mt.lx it.dlx
            let le' ← NativeKernel.VoronoiK3.applySparseDelta mt.le it.dle
            let p1' ← NativeKernel.VoronoiK3.applySparseDelta mt.p1 it.dp1
            let p2' ← NativeKernel.VoronoiK3.applySparseDelta mt.p2 it.dp2
            let psi' ← NativeKernel.VoronoiK3.applySparseDelta mt.psi it.dpsi
            let fillV (ks : Array NativeKernel.VoronoiK3.V301) (vs : Array Int) :
                NativeKernel.VoronoiK2.K2Map
                  NativeKernel.VoronoiK3.V301 Int :=
              (List.range ks.size).foldl (fun mp i => mp.insert (ks.getD i default) (vs.getD i 0))
                (NativeKernel.VoronoiK2.K2Map.empty (max 32 ks.size))
            let fillE (ks : Array NativeKernel.VoronoiK3.E301) (vs : Array Int) :
                NativeKernel.VoronoiK2.K2Map
                  NativeKernel.VoronoiK3.E301 Int :=
              (List.range ks.size).foldl (fun mp i => mp.insert (ks.getD i default) (vs.getD i 0))
                (NativeKernel.VoronoiK2.K2Map.empty (max 32 ks.size))
            let tb : NativeKernel.VoronoiK3.BndTable301 :=
              { den := cert.den, L := mt.L + it.dL, modeId := cert.modeId, psiMode := cert.psiMode,
                pMap := fillV Vu p', lxMap := fillE Eu lx', leMap := fillE Eu le',
                p1Map := fillV Ou p1', p2Map := fillV Ou p2',
                psiMap := if cert.psiMode == 0 then
                    NativeKernel.VoronoiK2.K2Map.empty 16
                  else fillV Ou psi' }
            let (ok, memo') ← NativeKernel.VoronoiK3.buildAndCheckItem301
              cert (cert.skels.getD it.skIdx default) tb mt it memo tolOrd tolCut
            if !ok then none else some (ForInStep.yield memo')).map trK2Memo := by
      unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.checkK301FullLoop3
      dsimp only [trK301FullCert, Bind.bind, Pure.pure]
      have hbindSome3 : ∀ {γ : Type} (o : Option γ), Option.bind o some = o := fun o => by cases o <;> rfl
      rw [hbindSome3]
      apply option_forIn_array_map trK301FullItem trK2Memo
      intro it memo
      rcases it with ⟨skIdx, mid, dL, dp, dlx, dle, dp1, dp2, dpsi⟩
      unfold trK301FullItem
      dsimp only
      have hmt : (cert.mothers.map trK301FullMother).getD mid default =
          trK301FullMother (cert.mothers.getD mid default) :=
        array_map_getD trK301FullMother cert.mothers mid default
      have huniv : (motherUniv.map trUniv).getD mid (#[], #[], #[]) =
          trUniv (motherUniv.getD mid (#[], #[], #[])) := by
        have h0 : ((#[], #[], #[]) : Array DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.V301 × Array DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.E301 × Array DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.V301) =
            trUniv (#[], #[], #[]) := by simp [trUniv]
        rw [h0]
        exact array_map_getD trUniv motherUniv mid (#[], #[], #[])
      have hsk : (cert.skels.map trSkel301).getD skIdx default =
          trSkel301 (cert.skels.getD skIdx default) :=
        array_map_getD trSkel301 cert.skels skIdx default
      rw [hmt]
      simp only [trK301FullMother, ← nk_applySparseDelta_eq]
      cases NativeKernel.VoronoiK3.applySparseDelta (cert.mothers.getD mid default).p dp with | none => rfl | some p' =>
      cases NativeKernel.VoronoiK3.applySparseDelta (cert.mothers.getD mid default).lx dlx with | none => rfl | some lx' =>
      cases NativeKernel.VoronoiK3.applySparseDelta (cert.mothers.getD mid default).le dle with | none => rfl | some le' =>
      cases NativeKernel.VoronoiK3.applySparseDelta (cert.mothers.getD mid default).p1 dp1 with | none => rfl | some p1' =>
      cases NativeKernel.VoronoiK3.applySparseDelta (cert.mothers.getD mid default).p2 dp2 with | none => rfl | some p2' =>
      cases NativeKernel.VoronoiK3.applySparseDelta (cert.mothers.getD mid default).psi dpsi with | none => rfl | some psi' =>
      simp only [Option.bind_some, huniv, hsk, trUniv]
      have hfillV : ∀ (ks : Array NativeKernel.VoronoiK3.V301) (vs : Array Int),
          (List.range (ks.map trV301).size).foldl
            (fun (mp : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.V301 Int) i => mp.insert ((ks.map trV301).getD i default) (vs.getD i 0))
            (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty (max 32 (ks.map trV301).size)) =
          mapK2Map trV301 id ((List.range ks.size).foldl
            (fun mp i => mp.insert (ks.getD i default) (vs.getD i 0))
            (NativeKernel.VoronoiK2.K2Map.empty (max 32 ks.size))) := by
        intro ks vs
        simp only [Array.size_map, ← mapK2Map_empty trV301 id]
        apply list_foldl_map_state (mapK2Map trV301 id)
        intro mp i
        rw [← trV301_default, array_map_getD trV301 ks i default]
        exact (mapK2Map_insert_id trV301 trV301_hash trV301_beq mp _ _).symm
      have hfillE : ∀ (ks : Array NativeKernel.VoronoiK3.E301) (vs : Array Int),
          (List.range (ks.map trE301).size).foldl
            (fun (mp : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.E301 Int) i => mp.insert ((ks.map trE301).getD i default) (vs.getD i 0))
            (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty (max 32 (ks.map trE301).size)) =
          mapK2Map trE301 id ((List.range ks.size).foldl
            (fun mp i => mp.insert (ks.getD i default) (vs.getD i 0))
            (NativeKernel.VoronoiK2.K2Map.empty (max 32 ks.size))) := by
        intro ks vs
        simp only [Array.size_map, ← mapK2Map_empty trE301 id]
        apply list_foldl_map_state (mapK2Map trE301 id)
        intro mp i
        have hdefE : (default : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.E301) = trE301 default := rfl
        rw [hdefE, array_map_getD trE301 ks i default]
        exact (mapK2Map_insert_id trE301 trE301_hash trE301_beq mp _ _).symm
      have htb :
          ({ den := cert.den, L := (cert.mothers.getD mid default).L + dL,
             modeId := cert.modeId, psiMode := cert.psiMode,
             pMap := (List.range ((motherUniv.getD mid (#[], #[], #[])).1.map trV301).size).foldl
               (fun mp i => mp.insert (((motherUniv.getD mid (#[], #[], #[])).1.map trV301).getD i default) (p'.getD i 0))
               (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty (max 32 ((motherUniv.getD mid (#[], #[], #[])).1.map trV301).size)),
             lxMap := (List.range ((motherUniv.getD mid (#[], #[], #[])).2.1.map trE301).size).foldl
               (fun mp i => mp.insert (((motherUniv.getD mid (#[], #[], #[])).2.1.map trE301).getD i default) (lx'.getD i 0))
               (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty (max 32 ((motherUniv.getD mid (#[], #[], #[])).2.1.map trE301).size)),
             leMap := (List.range ((motherUniv.getD mid (#[], #[], #[])).2.1.map trE301).size).foldl
               (fun mp i => mp.insert (((motherUniv.getD mid (#[], #[], #[])).2.1.map trE301).getD i default) (le'.getD i 0))
               (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty (max 32 ((motherUniv.getD mid (#[], #[], #[])).2.1.map trE301).size)),
             p1Map := (List.range ((motherUniv.getD mid (#[], #[], #[])).2.2.map trV301).size).foldl
               (fun mp i => mp.insert (((motherUniv.getD mid (#[], #[], #[])).2.2.map trV301).getD i default) (p1'.getD i 0))
               (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty (max 32 ((motherUniv.getD mid (#[], #[], #[])).2.2.map trV301).size)),
             p2Map := (List.range ((motherUniv.getD mid (#[], #[], #[])).2.2.map trV301).size).foldl
               (fun mp i => mp.insert (((motherUniv.getD mid (#[], #[], #[])).2.2.map trV301).getD i default) (p2'.getD i 0))
               (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty (max 32 ((motherUniv.getD mid (#[], #[], #[])).2.2.map trV301).size)),
             psiMap := if cert.psiMode == 0 then DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty 16 else
               (List.range ((motherUniv.getD mid (#[], #[], #[])).2.2.map trV301).size).foldl
                 (fun mp i => mp.insert (((motherUniv.getD mid (#[], #[], #[])).2.2.map trV301).getD i default) (psi'.getD i 0))
                 (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K2Map.empty (max 32 ((motherUniv.getD mid (#[], #[], #[])).2.2.map trV301).size)) } : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.BndTable301) =
          trBndTable301
            { den := cert.den, L := (cert.mothers.getD mid default).L + dL,
              modeId := cert.modeId, psiMode := cert.psiMode,
              pMap := (List.range (motherUniv.getD mid (#[], #[], #[])).1.size).foldl
                (fun mp i => mp.insert ((motherUniv.getD mid (#[], #[], #[])).1.getD i default) (p'.getD i 0))
                (NativeKernel.VoronoiK2.K2Map.empty (max 32 (motherUniv.getD mid (#[], #[], #[])).1.size)),
              lxMap := (List.range (motherUniv.getD mid (#[], #[], #[])).2.1.size).foldl
                (fun mp i => mp.insert ((motherUniv.getD mid (#[], #[], #[])).2.1.getD i default) (lx'.getD i 0))
                (NativeKernel.VoronoiK2.K2Map.empty (max 32 (motherUniv.getD mid (#[], #[], #[])).2.1.size)),
              leMap := (List.range (motherUniv.getD mid (#[], #[], #[])).2.1.size).foldl
                (fun mp i => mp.insert ((motherUniv.getD mid (#[], #[], #[])).2.1.getD i default) (le'.getD i 0))
                (NativeKernel.VoronoiK2.K2Map.empty (max 32 (motherUniv.getD mid (#[], #[], #[])).2.1.size)),
              p1Map := (List.range (motherUniv.getD mid (#[], #[], #[])).2.2.size).foldl
                (fun mp i => mp.insert ((motherUniv.getD mid (#[], #[], #[])).2.2.getD i default) (p1'.getD i 0))
                (NativeKernel.VoronoiK2.K2Map.empty (max 32 (motherUniv.getD mid (#[], #[], #[])).2.2.size)),
              p2Map := (List.range (motherUniv.getD mid (#[], #[], #[])).2.2.size).foldl
                (fun mp i => mp.insert ((motherUniv.getD mid (#[], #[], #[])).2.2.map id |>.getD i default) (p2'.getD i 0))
                (NativeKernel.VoronoiK2.K2Map.empty (max 32 (motherUniv.getD mid (#[], #[], #[])).2.2.size)),
              psiMap := if cert.psiMode == 0 then
                  NativeKernel.VoronoiK2.K2Map.empty 16
                else (List.range (motherUniv.getD mid (#[], #[], #[])).2.2.size).foldl
                  (fun mp i => mp.insert ((motherUniv.getD mid (#[], #[], #[])).2.2.getD i default) (psi'.getD i 0))
                  (NativeKernel.VoronoiK2.K2Map.empty (max 32 (motherUniv.getD mid (#[], #[], #[])).2.2.size)) } := by
        unfold trBndTable301
        simp only [hfillV, hfillE, Array.map_id]
        congr 1
        split_ifs
        · exact (mapK2Map_empty trV301 id 16).symm
        · rfl
      rw [Array.map_id] at htb
      change Option.bind (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.buildAndCheckItem301 (toOnlineK2Oracle hSound) (trK301FullCert cert)
          (trSkel301 (cert.skels.getD skIdx default)) _
          (trK301FullMother (cert.mothers.getD mid default))
          (trK301FullItem ⟨skIdx, mid, dL, dp, dlx, dle, dp1, dp2, dpsi⟩)
          (trK2Memo memo) tolOrd tolCut)
        (fun (ok, memo') => if !ok then none else some (ForInStep.yield memo')) = _
      rw [htb, nk_buildAndCheckItem301_eq]
      cases NativeKernel.VoronoiK3.buildAndCheckItem301 cert
          (cert.skels.getD skIdx default) _ (cert.mothers.getD mid default)
          ⟨skIdx, mid, dL, dp, dlx, dle, dp1, dp2, dpsi⟩ memo tolOrd tolCut with
      | none => rfl
      | some res =>
        rcases res with ⟨ok, memo'⟩
        simp only [Option.map_some, Option.bind_some]
        cases ok <;> rfl
    refine option_bind_map_eq hLoop3 fun memoFin => ?_
    rfl

/-- **Exact Array-Level Kernel Equivalence**:
`NativeKernel.VoronoiK3.checkK301FullFromArray` is bit-for-bit identical to
`Bridges.CyclicDPOnline.checkK301FullFromArray (toOnlineK2Oracle hSound)`. -/
theorem nk_checkK301FullFromArray_eq (hSound : VoronoiK2OnlineUbSound) (data : Array Int) :
    NativeKernel.VoronoiK3.checkK301FullFromArray data =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.checkK301FullFromArray (toOnlineK2Oracle hSound) data := by
  unfold NativeKernel.VoronoiK3.checkK301FullFromArray
    DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.checkK301FullFromArray
  rw [← trK2Memo_empty 4096 2048, nk_checkK301FullWithMemo_eq hSound, Option.isSome_map]
  rfl

/-! ## Section 6: non-unfolding Shard Extractors, Soundness & Exclusion Theorems -/

/-- Exact payload checker function invoked inside `CyclicFixedSkeletonDP.Part00..03.checkShard`. -/
def checkNativePayload (p : Payload) : Bool :=
  match p.decode with
  | some arr => NativeKernel.VoronoiK3.checkK301FullFromArray arr
  | none => false

/-- **Exact Payload-Level Kernel Equivalence**:
`checkNativePayload` equals `Bridges.CyclicDPOnline.checkK301FullFromPayload (toOnlineK2Oracle hSound)`. -/
theorem checkNativePayload_eq (hSound : VoronoiK2OnlineUbSound) (payload : Payload) :
    checkNativePayload payload =
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.checkK301FullFromPayload (toOnlineK2Oracle hSound) payload := by
  unfold checkNativePayload DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.checkK301FullFromPayload
  cases payload.decode with
  | none => rfl
  | some arr => exact nk_checkK301FullFromArray_eq hSound arr

/-- **non-unfolding Per-Bundle Shard Extractor**:
extracts `checkNativePayload p = true` from a shard's `payloads.all checkNativePayload = true`
theorem without unfolding the `[irreducible]` payload constant `p`. -/
theorem extract_cyclicDP_shard_payload {payloads : Array Payload}
    (hShard : payloads.all checkNativePayload = true)
    (i : Nat) (hi : i < payloads.size) {p : Payload} (heq : payloads[i] = p) :
    checkNativePayload p = true := by
  simpa [heq] using Array.all_eq_true.mp hShard i hi

/-- **Direct Decoded-Array Soundness**:
`NativeKernel.VoronoiK3.checkK301FullFromArray data = true` + `VoronoiK2OnlineUbSound`
materializes `cert: K301FullCert` satisfying `K301BundleValid cert` (including
`FixedSkeletonDP.checkFixedSkeletonDP = true`, `K301OnlineTransitionComplete` /
`K301TransitionComplete`, and `Oracles.OracleAdapter.CertifiedK2Oracle`). -/
theorem native_checkK301FullFromArray_sound (hSound : VoronoiK2OnlineUbSound)
    {data : Array Int}
    (hOk : NativeKernel.VoronoiK3.checkK301FullFromArray data = true) :
    ∃ cert : K301FullCert,
      decodeK301FullCert data = some cert ∧
      K301BundleValid cert :=
  DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.checkK301FullFromArray_sound
    (by rwa [← nk_checkK301FullFromArray_eq hSound])

/-- **Direct `CompactStream.Payload`-Parameterized Soundness**:
universally over ANY `payload: CompactStream.Payload`, `checkNativePayload payload = true`
+ `VoronoiK2OnlineUbSound` produces the full `Bridges.CyclicDPOnline.checkK301FullFromPayload_sound`
conclusion. -/
theorem native_checkK301FullFromPayload_sound (hSound : VoronoiK2OnlineUbSound)
    {payload : Payload} (hOk : checkNativePayload payload = true) :
    ∃ (data : Array Int) (cert : K301FullCert),
      payload.decode = some data ∧
      decodeK301FullCert data = some cert ∧
      K301BundleValid cert :=
  DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.checkK301FullFromPayload_sound
    (by rwa [← checkNativePayload_eq hSound])

/-- **non-unfolding Per-Bundle Shard Soundness**:
extracts `K301BundleValid` directly for bundle `i` of any `CyclicFixedSkeletonDP.Part00..03` shard. -/
theorem extract_cyclicDP_shard_sound (hSound : VoronoiK2OnlineUbSound)
    {payloads : Array Payload}
    (hShard : payloads.all checkNativePayload = true)
    (i : Nat) (hi : i < payloads.size) {p : Payload} (heq : payloads[i] = p) :
    ∃ (data : Array Int) (cert : K301FullCert),
      p.decode = some data ∧
      decodeK301FullCert data = some cert ∧
      K301BundleValid cert :=
  native_checkK301FullFromPayload_sound hSound
    (extract_cyclicDP_shard_payload hShard i hi heq)

/-- **Direct Native `CompactStream.Payload` Exclusion (Ordinary `e1 = 0`)**. -/
theorem native_cyclicDP_payload_excluded (hSound : VoronoiK2OnlineUbSound)
    {payload : Payload} (hPayload : checkNativePayload payload = true)
    {data : Array Int} (hDec : payload.decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert)
    {skIdx : Nat} (hSkLt : skIdx < cert.skels.size)
    (hE1Zero : cert.e1Flag = 0)
    (hWfSk : skel301WellFormed cert (cert.skels.getD skIdx default) = true)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hClean : oooBoundaryEdges D = ∅)
    (hK : shellCount D = (cert.skels.getD skIdx default).K)
    (shift : Nat) (mirror : Bool)
    (hMatch : ∀ (mt : K301FullMother) (it : K301FullItem) (dat : K301ItemCertData)
      (hv : K301ItemValid cert (cert.skels.getD skIdx default) mt it dat),
      it.skIdx = skIdx →
      have hKRaw : shellCount D = dat.rawCert.K := hK.trans hv.hK.symm
      have hKPos : 0 < dat.rawCert.K := by
        have hSchema := (Bool.and_eq_true _ _).mp
          ((Bool.and_eq_true _ _).mp (hv.hCheckRaw hWfSk)).1
        unfold checkDPSchemaMode at hSchema
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hSchema
        omega
      let ring := dihedralShellRing D hKPos
        (fun t : Fin dat.rawCert.K => shellRing (extractCentralPatchData D hT hCore) (t.cast hKRaw.symm))
        shift mirror
      WordMatchesDPFilter dat.rawCert.filter (extractedShellWord D ring) none ∧
      ∀ j < dat.rawCert.kTables,
        PhysicalTableTelescoping D dat.rawCert
          (buildK301CycleSteps dat.rawCert k301LocalCode (selectRawTermSpec dat.rawCert)
            (fun t => k301LocalAt (extractedShellWord D ring) t)
            (buildE1StepTrace false dat.rawCert.filter.psiMode 0 0 []) none) j) :
    False :=
  DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.cyclicDP_payload_excluded (oracle := toOnlineK2Oracle hSound)
    (by rwa [← checkNativePayload_eq hSound])
    hDec hCert hSkLt hE1Zero hWfSk D hT hCore hClean hK shift mirror hMatch

/-- **Direct Native `CompactStream.Payload` K2-Oracle Exclusion (`e1 = 0`)**. -/
theorem native_cyclicDP_payload_excluded_k2 (hSound : VoronoiK2OnlineUbSound)
    {payload : Payload} (hPayload : checkNativePayload payload = true)
    {data : Array Int} (hDec : payload.decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert)
    {skIdx : Nat} (hSkLt : skIdx < cert.skels.size)
    (hE1Zero : cert.e1Flag = 0)
    (hWfSk : skel301WellFormed cert (cert.skels.getD skIdx default) = true)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hClean : oooBoundaryEdges D = ∅)
    (hK : shellCount D = (cert.skels.getD skIdx default).K)
    (shift : Nat) (mirror : Bool)
    (hMatch : ∀ (mt : K301FullMother) (it : K301FullItem) (dat : K301ItemCertData)
      (hv : K301ItemValid cert (cert.skels.getD skIdx default) mt it dat),
      it.skIdx = skIdx →
      have hKRaw : shellCount D = dat.rawCert.K := hK.trans hv.hK.symm
      have hKPos : 0 < dat.rawCert.K := by
        have hSchema := (Bool.and_eq_true _ _).mp
          ((Bool.and_eq_true _ _).mp (hv.hCheckRaw hWfSk)).1
        unfold checkDPSchemaMode at hSchema
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hSchema
        omega
      let ring := dihedralShellRing D hKPos
        (fun t : Fin dat.rawCert.K => shellRing (extractCentralPatchData D hT hCore) (t.cast hKRaw.symm))
        shift mirror
      WordMatchesDPFilter dat.rawCert.filter (extractedShellWord D ring) none ∧
      ∃ (W : Fin dat.rawCert.kTables → GlobalDualWeights D)
        (faceSlot : Fin dat.rawCert.kTables → D.Face → Nat)
        (bndSlot : Fin dat.rawCert.kTables → Fin D.B → Nat),
        (∀ (j : Fin dat.rawCert.kTables) (k : Fin D.B), (W j).wL k + (W j).wR (ownerPrev D k) ≤ 0) ∧
        (∀ (j : Fin dat.rawCert.kTables) (f : D.Face),
          PhysicalFaceBound D (dat.rawCert.faceBounds.getD (faceSlot j f) 0) (dualFaceWeight (W j) f)) ∧
        (∀ (j : Fin dat.rawCert.kTables) (k : Fin D.B),
          PhysicalBndBound D (dat.rawCert.bndBounds.getD (bndSlot j k) 0) (dualBoundaryWeight (W j) k)) ∧
        (∀ j : Fin dat.rawCert.kTables,
          ((centralFaces D).toList.map (faceSlot j)).Perm
            (dat.rawCert.fixedTerms.getD j.val ⟨#[], #[], 0⟩).faceIdxs.toList) ∧
        (∀ j : Fin dat.rawCert.kTables,
          (dat.rawCert.fixedTerms.getD j.val ⟨#[], #[], 0⟩).bndIdxs.toList = []) ∧
        (∀ (j : Fin dat.rawCert.kTables) (t : Fin dat.rawCert.K),
          let word := extractedShellWord D ring
          let sc := k301LocalAt word t.val
          let sn := k301LocalAt word ((t.val + 1) % dat.rawCert.K)
          let cg := stepEarCarryG dat.rawCert.filter (k301LocalAt word) t.val
          let ts := (selectRawTermSpec dat.rawCert t.val sc sn false 0 false 0 false false 0 cg).getD j.val ⟨#[], #[], 0⟩
          ((coreStepFaces D hT hCore hKRaw hKPos shift mirror t).toList.map (faceSlot j)).Perm ts.faceIdxs.toList ∧
          ((coreStepBnd D hT hCore hKRaw hKPos shift mirror t).toList.map (bndSlot j)).Perm ts.bndIdxs.toList) ∧
        (∀ j : Fin dat.rawCert.kTables,
          let cycleSteps := buildK301CycleSteps dat.rawCert k301LocalCode (selectRawTermSpec dat.rawCert)
            (fun t => k301LocalAt (extractedShellWord D ring) t)
            (buildE1StepTrace false dat.rawCert.filter.psiMode 0 0 []) none;
          -(2 * (W j).L + 2 * (∑ v ∈ D.interiorSites, (W j).p v)) ≤
            (allTablePiAngleNum dat.rawCert cycleSteps j.val : ℝ) / (dat.rawCert.den : ℝ))) :
    False :=
  DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.cyclicDP_payload_excluded_k2 (oracle := toOnlineK2Oracle hSound)
    (by rwa [← checkNativePayload_eq hSound])
    hDec hCert hSkLt hE1Zero hWfSk D hT hCore hClean hK shift mirror hMatch

/-- **Direct Native `CompactStream.Payload` Single-`C6` Cap Exclusion (`c2 = 1, e1 = 0`)**. -/
theorem native_cyclicDP_payload_excluded_c2 (hSound : VoronoiK2OnlineUbSound)
    {payload : Payload} (hPayload : checkNativePayload payload = true)
    {data : Array Int} (hDec : payload.decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert)
    {skIdx : Nat} (hSkLt : skIdx < cert.skels.size)
    (hC2Ne : cert.c2Flag ≠ 0)
    (hWfSk : skel301WellFormed cert (cert.skels.getD skIdx default) = true)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (ring : Fin (cert.skels.getD skIdx default).K → Fin D.m)
    (ring_shell : ∀ t : Fin (cert.skels.getD skIdx default).K, ring t ∈ ShellSites D)
    (ring_inj : Function.Injective ring)
    (shift : Nat) (mirror : Bool)
    (fullWord : List Nat) (hFullLen : fullWord.length = (cert.skels.getD skIdx default).K + 2)
    (hFullSumPos : 0 < fullWord.sum)
    (capIdx : Nat) (hCapLt : capIdx < (cert.skels.getD skIdx default).K)
    (hTipA : (mkItem301Filter cert (cert.skels.getD skIdx default)).gLo ≤ fullWord.getD (capIdx + 1) 0 ∧
      fullWord.getD (capIdx + 1) 0 ≤ (mkItem301Filter cert (cert.skels.getD skIdx default)).gMaxTip)
    (hTipB : (mkItem301Filter cert (cert.skels.getD skIdx default)).gLo ≤ fullWord.getD (capIdx + 2) 0 ∧
      fullWord.getD (capIdx + 2) 0 ≤ (mkItem301Filter cert (cert.skels.getD skIdx default)).gMaxTip)
    (hFilt : WordMatchesDPFilter (mkItem301Filter cert (cert.skels.getD skIdx default))
      ((List.range (cert.skels.getD skIdx default).K).map fun t => fullWord.getD (if t ≤ capIdx then t else t + 2) 0)
      (some (capIdx, fullWord.getD (capIdx + 1) 0 + fullWord.getD (capIdx + 2) 0)))
    (hTables : ∀ (mt : K301FullMother) (it : K301FullItem) (dat : K301ItemCertData),
      it.skIdx = skIdx → K301ItemValid cert (cert.skels.getD skIdx default) mt it dat →
      ∀ j < dat.rawCert.kTables,
        PhysicalTableTelescoping D dat.rawCert
          (buildK301CycleSteps dat.rawCert k301LocalCode (selectRawTermSpec dat.rawCert)
            (fun t => k301LocalAt fullWord (if t ≤ capIdx then t else t + 2))
            ⟨0, fun _ => false, fun _ => 0, fun _ => false, fun _ => 0, fun _ => false⟩
            (some (capIdx, fullWord.getD (capIdx + 1) 0 + fullWord.getD (capIdx + 2) 0))) j) :
    False :=
  DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.cyclicDP_payload_excluded_c2 (oracle := toOnlineK2Oracle hSound)
    (by rwa [← checkNativePayload_eq hSound])
    hDec hCert hSkLt hC2Ne hWfSk D hT ring ring_shell ring_inj shift mirror
    fullWord hFullLen hFullSumPos capIdx hCapLt hTipA hTipB hFilt hTables

/-- **Direct Native `CompactStream.Payload` Excised Single-Ear Exclusion (`e1 = 1`)**. -/
theorem native_cyclicDP_payload_excluded_e1 (hSound : VoronoiK2OnlineUbSound)
    {payload : Payload} (hPayload : checkNativePayload payload = true)
    {data : Array Int} (hDec : payload.decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert)
    {skIdx : Nat} (hSkLt : skIdx < cert.skels.size)
    (hE1Ne : cert.e1Flag ≠ 0)
    (hWfSk : skel301WellFormed cert (cert.skels.getD skIdx default) = true)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (hK : shellCount D = (cert.skels.getD skIdx default).K)
    (shift : Nat) (mirror : Bool)
    (word : List Nat) (hWordLen : word.length = (cert.skels.getD skIdx default).K)
    (B0 cutPos : Nat) (hB3 : 3 ≤ B0) (hCut : cutPos < B0) (hWordSum : word.sum = B0)
    (hFilt : WordMatchesDPFilter (mkItem301Filter cert (cert.skels.getD skIdx default)) word none)
    (hTables : ∀ (mt : K301FullMother) (it : K301FullItem) (dat : K301ItemCertData),
      it.skIdx = skIdx → K301ItemValid cert (cert.skels.getD skIdx default) mt it dat →
      ∀ j < dat.rawCert.kTables,
        PhysicalTableTelescoping D dat.rawCert
          (buildK301CycleSteps dat.rawCert k301LocalCode (selectRawTermSpec dat.rawCert)
            (k301LocalAt word)
            (buildE1StepTrace true dat.rawCert.filter.psiMode B0 cutPos
              ((List.range dat.rawCert.K).map fun t =>
                stepBndEdgeCount (word.getD t 0) (word.getD ((t + 1) % dat.rawCert.K) 0))) none) j) :
    False :=
  DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.cyclicDP_payload_excluded_e1 (oracle := toOnlineK2Oracle hSound)
    (by rwa [← checkNativePayload_eq hSound])
    hDec hCert hSkLt hE1Ne hWfSk D hT hCore hK shift mirror word hWordLen
    B0 cutPos hB3 hCut hWordSum hFilt hTables

end DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP
