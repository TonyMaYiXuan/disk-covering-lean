module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
public import DiskCovering.N30.Lower.Residual.OneDeep.PocketDecomposition
public import DiskCovering.N30.Lower.Residual.Bridges.AuxNative
public import DiskCovering.N30.Lower.Residual.Frontend.Realization
public import DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
import Mathlib.Tactic

@[expose] public section

/-!
End-to-end `CompactStream.Payload`-parameterized exclusion bridge for the clean
single-deep (`d = 1`) regime `RegimeD1Clean D` on prepared strict `30`-disk
covers `D: RadialStrictVoronoiCover 30 radius` (`ResidualTarget D`):

1. **Unconditional Clean-Boundary & Core-Block Geometry (`B = 15..19`)**:
   - Proves `noBoundaryChords_of_no_ears_and_quads` for ALL `D.B ∈ {15..19}`
     directly from `singleEarCount D = 0 ∧ quadCapCount D = 0` via strong
     induction on the minimal short chord span (`OuterShellDecomposition`'s
     `oo_chord_short_span_le`, `oo_chord_cap_structure`, and
     `oo_chord_insideSites_empty` together with `ZMod 2` filling uniqueness and
     `GraphTopology.three_cycle_is_face`).
   - Derives `oooBoundaryEdges D = ∅`, `NoBoundaryChords D`, and
     `CoreBlockCover D` (`coreBlockCover_of_cover`) unconditionally from
     `ResidualTarget D` and `RegimeD1Clean D`, constructing
     `d1Clean_pocketDecomposition` directly from `hNoP3`.

2. **Unconditional Deep-Site Degree Caps & Euler/Pocket Reductions (`B = 15..19`)**:
   - Proves `b19_clean_deep_deg_le_eight` (`siteDegree D v₀ ≤ 8` at `D.B = 19`)
     via `Frontend.Realization.unconditional_e0_innerAreaDeficit_le`,
     `two_mul_deep_star_deficit_le_innerAreaDeficit`, and a pure-kernel
     `decide +kernel` check `2 * starDeficitLo 9 > (185 / 100) * S`.
   - Bundles sharp unconditional deep-site degree bounds across all five
     boundary counts `B ∈ {15, 16, 17, 18, 19}` (`≤ 8, 9, 9, 8, 8`), eliminating
     `(B = 17, k ≥ 10)`, `(B = 18, k ≥ 9)`, and `(B = 19, k ≥ 9)` without extra
     hypotheses, and couples Euler pocket conservation
     `D.B + k + 1 + c_1 + 2 c_2 = 30`, `c_1 + c_2 ≤ k` to eliminate
     `(B = 15, k ≤ 6)`, `(B = 16, k = 5)`, and `(B = 17, k = 5)` under `c_2 ≤ 1`.

3. **`CompactStream.Payload`-Parameterized `40`-Row Ring Bank & Slab-Partition Bridge**:
   - Connects `Bridges.AuxNative`'s `CompactStream.Payload` leaf bank directly into
     `OneDeepPocketDecomposition` (`d1Clean40RowClasses`, `D1ShiftedK2Wiring`,
     `d1_clean_cover_excluded_of_cover`) and `Oracles.OracleAdapter.CertifiedK2Oracle`
     (including `CertifiedK2Oracle.ofFastEvaluators`).
   - Proves slab-independence transport so single-leaf unified rows (such as the
     `40`-row schema-`3011` bank) and multi-slab partitioned banks (via
     `Bridges.AuxNative.checkD1SlabPartition_of_leafBank`) both exclude every cover
     in the `40`-row clean `d = 1` domain.
   - Exports `d1_clean_40_rows_payload_excluded_of_cover`,
     `d1_clean_40_rows_payload_excluded_of_fastEvaluators`, and
     `d1_clean_40_rows_slab_partition_payload_excluded_of_cover`, all universally
     parameterized over `payload: CompactStream.Payload`.
-/

namespace DiskCovering.N30.Lower.Residual.OneDeep.ExclusionBridge

open DiskCovering.Exact.Certificate
open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices positiveTriangle_valid)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
  (Edge edgeOfAdjacent touch touch_iff faceBoundary faceBoundary_linearIndependent)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
  (edgeCoefficient)
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 ResidualTarget rho_pos)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff three_cycle_is_face adjacent_of_face)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge (scaledNormRadius)
open DiskCovering.N30.Lower.Exact.FixedInterval (S FixedIv)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle (BoundarySpec BoundaryDomain boundaryObj betaOfS)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle (FaceSpec FaceDomain faceObj)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification
  (starDeficit starDeficitLo starDeficitLo_sound)
open DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier
  (RadialSlab D1RingLeafCert D1RingRealization checkSlabPartition
   checkD1RingLeaf checkD1SlabPartition)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites siteDegree
   BoundarySites_card ShellSites_card DeepSites_card site_partition_card
   boundaryPrev_next boundaryEdgeFace boundaryEdgeFace_unique
   oooBoundaryEdges isRawOOOEars isQuadCap isSingleEar
   singleEarIndices quadCapIndices singleEarCount quadCapCount
   attachedLeafCount pureShellSites singlePocketCount doublePocketCount
   RegimeD1Clean)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (AtScaleU30 ownerStep IsSymmetricFaceSpec)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (CoreBlockCover ownerStep_val ownerStep_add)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (faceIndicator boundary_next_adjacent edgeCoefficient_faceIndicator_iff
   oo_chord_cap_structure oo_chord_short_span_le oo_chord_insideSites_empty
   coreBlockCover_of_cover)
open DiskCovering.N30.Lower.Residual.OneDeep.Realization
  (q30Num q30Den unique_deep_scaledNormRadius_lt_five_sub_Q0
   NoBoundaryChords D1PocketDecomposition D1DualParams D1SpecStep MatchesTransition
   c1StepCount c2StepCount stepCount_conservation MatchesD1Row)
open DiskCovering.N30.Lower.Residual.OneDeep.PocketDecomposition
  (oooBoundaryEdges_empty_of_noBoundaryChords d1PocketDecomposition_of_cover
   d1PocketDecomposition_counts_eq D1RowClass d1Clean40RowClasses
   MatchesD1RowClass matchesD1Row_of_class d1_40_rows_exhaustive
   K2OracleCertified D1ShiftedK2Wiring k2OracleCertified_of_certifiedK2Oracle
   d1PhysicalRing_of_k2Oracle d1_clean_cover_excluded_of_certifiedK2_rows)
open DiskCovering.N30.Lower.Residual.Bridges.AuxNative
  (checkD1RingLeafFast checkD1RingLeafFast_eq decodeD1RingLeaves
   decodeD1RingLeavesFromPayload checkD1RingLeavesFromArray
   checkD1RingLeavesFromPayload checkD1RingLeavesFromPayload_sound
   checkD1SlabPartition_of_leafBank d1_ring_leaves_payload_excluded)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (innerAreaDeficit unconditional_e0_innerAreaDeficit_le
   two_mul_deep_star_deficit_le_innerAreaDeficit deep_star_deg_cap_all8_on_cover)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter (CertifiedK2Oracle)
open scoped BigOperators

/-! ## Section 1: Unconditional Clean-Boundary Zero-Chord & Core-Block Geometry -/

noncomputable section

private theorem no_raw_ooo_ears_of_counts_zero {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0) (k : Fin D.B) :
    ¬ isRawOOOEars D k := by
  classical
  intro hraw
  by_cases hq : isQuadCap D k
  · have hpos : 0 < quadCapCount D :=
      Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hq⟩⟩
    omega
  · have hs : isSingleEar D k := ⟨hraw, hq⟩
    have hpos : 0 < singleEarCount D :=
      Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hs⟩⟩
    omega

private theorem faceSet_eq_of_edgeCoefficient_eq {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {S₁ S₂ : Finset D.Face}
    (hcoeff : ∀ e : Edge D.center,
      edgeCoefficient (faceIndicator D S₁) e = edgeCoefficient (faceIndicator D S₂) e) :
    S₁ = S₂ := by
  have hsum : (∑ f : D.Face, (faceIndicator D S₁ f - faceIndicator D S₂ f) • faceBoundary f) = 0 := by
    funext e
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib]
    change edgeCoefficient (faceIndicator D S₁) e - edgeCoefficient (faceIndicator D S₂) e = 0
    rw [hcoeff e, sub_self]
  have hlin := Fintype.linearIndependent_iff.mp
    (faceBoundary_linearIndependent D.normalizedCover)
    (fun f => faceIndicator D S₁ f - faceIndicator D S₂ f) hsum
  ext f
  have hf : faceIndicator D S₁ f = faceIndicator D S₂ f := sub_eq_zero.mp (hlin f)
  by_cases h1 : f ∈ S₁ <;> by_cases h2 : f ∈ S₂
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · simp only [faceIndicator, h1, h2, ↓reduceIte] at hf
    exact absurd hf one_ne_zero
  · simp only [faceIndicator, h1, h2, ↓reduceIte] at hf
    exact absurd hf zero_ne_one
  · exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩

private theorem no_short_oo_chord_of_no_ears_and_quads (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0) :
    ∀ r : ℕ, 2 ≤ r → r + 14 ≤ D.B → ∀ a : Fin D.B,
      ¬ VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner (ownerStep D r a)) := by
  classical
  have hNoRaw := no_raw_ooo_ears_of_counts_zero D he1 hq0
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr2 hr14 a hadj
    by_cases hr_eq2 : r = 2
    · subst hr_eq2
      have h1 : VoronoiAdjacent D.center (D.boundary.owner a)
          (D.boundary.owner (D.boundary.next a)) := boundary_next_adjacent D a
      have h2 : VoronoiAdjacent D.center (D.boundary.owner (D.boundary.next a))
          (D.boundary.owner (ownerStep D 2 a)) := boundary_next_adjacent D (D.boundary.next a)
      have h3 : VoronoiAdjacent D.center (D.boundary.owner (ownerStep D 2 a))
          (D.boundary.owner a) :=
        ⟨hadj.1.symm, hadj.2.choose, hadj.2.choose_spec.2, hadj.2.choose_spec.1⟩
      obtain ⟨f, hfVal⟩ := three_cycle_is_face D h1 h2 h3
      have hf1 : f = boundaryEdgeFace D a :=
        boundaryEdgeFace_unique D a (by rw [hfVal]; simp) (by rw [hfVal]; simp)
      have hf2 : f = boundaryEdgeFace D (D.boundary.next a) :=
        boundaryEdgeFace_unique D (D.boundary.next a)
          (by rw [hfVal]; simp)
          (by rw [hfVal]; simp [ownerStep])
      have hraw : isRawOOOEars D (D.boundary.next a) := by
        unfold isRawOOOEars
        rw [boundaryPrev_next, ← hf1, hf2]
      exact hNoRaw (D.boundary.next a) hraw
    · have hr3 : 3 ≤ r := by omega
      obtain ⟨S₁, hSub₁, _, _, _, _, _, _, hCoeff₁⟩ :=
        oo_chord_cap_structure D a hr2 (by omega) hadj
      obtain ⟨S₂, hPure₂, _, _, _, _, hCoeff₂⟩ :=
        oo_chord_insideSites_empty D hT a hr2 hr14 hadj
      have hSeq : S₁ = S₂ := faceSet_eq_of_edgeCoefficient_eq D (fun e => by
        rw [hCoeff₁ e, hCoeff₂ e])
      have hVrim : ∀ f ∈ S₁,
          f.val ⊆ (Finset.univ : Finset (Fin (r + 1))).image
            (fun t => D.boundary.owner (ownerStep D t.val a)) := by
        intro f hfS v hvf
        rcases Finset.mem_union.mp (hSub₁ f hfS hvf) with hvR | hvI
        · exact hvR
        · exfalso
          have hvInt : v ∈ D.interiorSites := (Finset.mem_filter.mp hvI).1
          have hvBnd : v ∈ BoundarySites D := hPure₂ f (hSeq ▸ hfS) hvf
          exact (mem_interiorSites_iff D v).mp hvInt hvBnd
      let eChord : Edge D.center := edgeOfAdjacent hadj
      have heCoeff : edgeCoefficient (faceIndicator D S₁) eChord = 1 := by
        rw [hCoeff₁ eChord]
        simp [eChord]
      have heVal : eChord.val = {D.boundary.owner a, D.boundary.owner (ownerStep D r a)} := rfl
      have hcard1 : (S₁.filter (fun f => touch f eChord)).card = 1 :=
        ((edgeCoefficient_faceIndicator_iff D S₁ eChord hadj.1 heVal).2.1).mp heCoeff
      obtain ⟨f, hfEq⟩ := Finset.card_eq_one.mp hcard1
      have hfMem : f ∈ S₁.filter (fun g => touch g eChord) := by rw [hfEq]; simp
      obtain ⟨hfS, hfTouch⟩ := Finset.mem_filter.mp hfMem
      have hPairSub : {D.boundary.owner a, D.boundary.owner (ownerStep D r a)} ⊆ f.val := by
        simpa [touch, heVal] using hfTouch
      have haF : D.boundary.owner a ∈ f.val := hPairSub (by simp)
      have harF : D.boundary.owner (ownerStep D r a) ∈ f.val := hPairSub (by simp)
      let tri := positiveTriangle f
      have htriV : ({tri.a, tri.b, tri.c} : Finset (Fin D.m)) = f.val :=
        positiveTriangle_vertices f
      have htriVal := positiveTriangle_valid D.normalizedCover f
      have hfCard3 : f.val.card = 3 := by
        rw [← htriV, Finset.card_insert_of_notMem, Finset.card_pair htriVal.2.1.1]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨htriVal.1.1, htriVal.2.2.1.symm⟩
      have hDiffPos : 0 < (f.val \ {D.boundary.owner a, D.boundary.owner (ownerStep D r a)}).card := by
        have hsd := Finset.card_sdiff_add_card_eq_card hPairSub
        rw [hfCard3, Finset.card_pair hadj.1] at hsd
        omega
      obtain ⟨v, hvDiff⟩ := Finset.card_pos.mp hDiffPos
      obtain ⟨hvF, hvNotPair⟩ := Finset.mem_sdiff.mp hvDiff
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvNotPair
      obtain ⟨t, _, hvEq⟩ := Finset.mem_image.mp (hVrim f hfS hvF)
      have htNe0 : t.val ≠ 0 := by
        intro h0
        apply hvNotPair.1
        rw [← hvEq, h0]
        rfl
      have htNeR : t.val ≠ r := by
        intro hR
        apply hvNotPair.2
        rw [← hvEq, hR]
      have htLtR : t.val < r := by omega
      by_cases ht1 : t.val = 1
      · have hStepEq : ownerStep D (r - 1) (ownerStep D 1 a) = ownerStep D r a := by
          rw [ownerStep_add, show 1 + (r - 1) = r by omega]
        have hadjSub : VoronoiAdjacent D.center (D.boundary.owner (ownerStep D 1 a))
            (D.boundary.owner (ownerStep D (r - 1) (ownerStep D 1 a))) := by
          rw [hStepEq]
          have hv1 : D.boundary.owner (ownerStep D 1 a) = v := by rw [← hvEq, ht1]
          rw [hv1]
          exact adjacent_of_face D f hvNotPair.2 hvF harF
        exact ih (r - 1) (by omega) (by omega) (by omega) (ownerStep D 1 a) hadjSub
      · have hadjSub : VoronoiAdjacent D.center (D.boundary.owner a)
            (D.boundary.owner (ownerStep D t.val a)) := by
          rw [hvEq]
          exact adjacent_of_face D f (Ne.symm hvNotPair.1) haF hvF
        exact ih t.val htLtR (by omega) (by omega) a hadjSub

/-- **Unconditional Zero-Boundary-Chord Theorem (`B = 15..19`)**:
for EVERY prepared strict `30`-disk cover `D` (`ResidualTarget D`) with zero
single ears and zero quad caps (`singleEarCount D = 0 ∧ quadCapCount D = 0`),
`D` has NO non-consecutive `OO` Voronoi chords (`NoBoundaryChords D`). -/
theorem noBoundaryChords_of_no_ears_and_quads (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0) :
    NoBoundaryChords D := by
  intro a b hadj
  by_contra hnot
  push Not at hnot
  have hne : a ≠ b := fun h => hadj.1 (congrArg D.boundary.owner h)
  let r := (b.val + D.B - a.val) % D.B
  have hr_lt : r < D.B := Nat.mod_lt _ D.boundary.count_pos
  have hstep_r : ownerStep D r a = b := by
    apply Fin.ext
    rw [ownerStep_val]
    have ha := a.isLt
    have hb := b.isLt
    dsimp only [r]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show a.val + (b.val + D.B - a.val) = b.val + D.B by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  have hr_ne0 : r ≠ 0 := by
    intro h0
    rw [h0] at hstep_r
    exact hne hstep_r
  have hr_ne1 : r ≠ 1 := by
    intro h1
    rw [h1] at hstep_r
    exact hnot.1 hstep_r.symm
  have hr_neB1 : r ≠ D.B - 1 := by
    intro hB1
    apply hnot.2
    have hnext : D.boundary.next b = ownerStep D D.B a := by
      rw [← hstep_r, hB1]
      have hs := (Function.iterate_succ_apply' D.boundary.next (D.B - 1) a).symm
      rwa [show (D.B - 1).succ = D.B by omega] at hs
    rw [hnext]
    apply Fin.ext
    rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  have hadj_r : VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner (ownerStep D r a)) := by
    rwa [hstep_r]
  have hsp := oo_chord_short_span_le D hT a (by omega) hr_lt hadj_r
  by_cases hle : r ≤ D.B - r
  · exact no_short_oo_chord_of_no_ears_and_quads D hT he1 hq0 r (by omega) (by omega) a hadj_r
  · let r' := D.B - r
    have hstep_r' : ownerStep D r' b = a := by
      rw [← hstep_r, ownerStep_add, show r + r' = D.B by omega]
      apply Fin.ext
      rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
    have hadj' : VoronoiAdjacent D.center (D.boundary.owner b)
        (D.boundary.owner (ownerStep D r' b)) := by
      rw [hstep_r']
      exact ⟨hadj.1.symm, hadj.2.choose, hadj.2.choose_spec.2, hadj.2.choose_spec.1⟩
    exact no_short_oo_chord_of_no_ears_and_quads D hT he1 hq0 r' (by omega) (by omega) b hadj'

/-- Unconditional `oooBoundaryEdges D = ∅` for every cover with `e₁ = e₂ = 0`. -/
theorem oooBoundaryEdges_empty_of_no_ears_and_quads (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0) :
    oooBoundaryEdges D = ∅ :=
  oooBoundaryEdges_empty_of_noBoundaryChords D (noBoundaryChords_of_no_ears_and_quads D hT he1 hq0)

/-- `RegimeD1Clean D` unconditionally yields `CoreBlockCover D` via
`OuterShellDecomposition.coreBlockCover_of_cover`. -/
def d1Clean_coreBlockCover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D) :
    CoreBlockCover D :=
  coreBlockCover_of_cover D hT hR.2.2.2.2.1

/-- `RegimeD1Clean D` unconditionally implies `NoBoundaryChords D` across ALL `B ∈ {15..19}`. -/
theorem d1Clean_noBoundaryChords (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D) :
    NoBoundaryChords D :=
  noBoundaryChords_of_no_ears_and_quads D hT hR.2.2.1 hR.2.2.2.1

/-- `RegimeD1Clean D` unconditionally implies `oooBoundaryEdges D = ∅` across ALL `B ∈ {15..19}`. -/
theorem d1Clean_oooBoundaryEdges_empty (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D) :
    oooBoundaryEdges D = ∅ :=
  oooBoundaryEdges_empty_of_noBoundaryChords D (d1Clean_noBoundaryChords D hT hR)

/-- Automatic clean `d = 1` pocket decomposition constructor discharging BOTH
`NoBoundaryChords D` and `CoreBlockCover D` directly from `ResidualTarget D` and
`RegimeD1Clean D`. -/
def d1Clean_pocketDecomposition (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (hNoP3 : ∀ s ∈ pureShellSites D, (neighbors D.center s ∩ pureShellSites D).card ≤ 1) :
    D1PocketDecomposition D :=
  d1PocketDecomposition_of_cover D hT hR
    (d1Clean_noBoundaryChords D hT hR)
    (d1Clean_coreBlockCover D hT hR)
    hNoP3

/-! ## Section 2: Unconditional Deep-Site Degree Caps & Euler/Pocket Reductions (`B = 15..19`) -/

end

/-- Pure-kernel check that `2 * starDeficit 9 > 185 / 100`, ruling out deep degree `≥ 9`
on any clean (`oooBoundaryEdges D = ∅`) `m = 30, B = 19` cover. -/
def checkTwoStarDeficit9Gt185 : Bool :=
  decide ((FixedIv.ofFrac 185 100).hi < 2 * starDeficitLo 9)

theorem checkTwoStarDeficit9Gt185_ok : checkTwoStarDeficit9Gt185 = true := by
  decide +kernel

noncomputable section

private theorem two_mul_starDeficit_nine_gt_185 :
    (185 / 100 : ℝ) < 2 * starDeficit 9 := by
  have hchk0 := checkTwoStarDeficit9Gt185_ok
  unfold checkTwoStarDeficit9Gt185 at hchk0
  have hchk : (FixedIv.ofFrac 185 100).hi < 2 * starDeficitLo 9 :=
    of_decide_eq_true hchk0
  have h185 : (185 / 100 : ℝ) ≤ ((FixedIv.ofFrac 185 100).hi : ℝ) / (S : ℝ) := by
    have h := (FixedIv.ofFrac_contains (num := 185) (den := 100) (by norm_num)).2
    simpa using h
  have h9 := starDeficitLo_sound (k := 9) (by decide)
  have hlt : ((FixedIv.ofFrac 185 100).hi : ℝ) / (S : ℝ) <
      ((2 * starDeficitLo 9 : Int) : ℝ) / (S : ℝ) :=
    div_lt_div_of_pos_right (Int.cast_lt.mpr hchk) S_pos_real
  push_cast at hlt
  rw [mul_div_assoc] at hlt
  linarith

/-- **Unconditional `B = 19, e = 0` Deep-Site Degree Cap (`siteDegree D v₀ ≤ 8`)**:
combines `Frontend.Realization.unconditional_e0_innerAreaDeficit_le`
(`innerAreaDeficit D ≤ (185 / 100) D.rho²`) with
`Frontend.Realization.two_mul_deep_star_deficit_le_innerAreaDeficit` at `k = 9`. -/
theorem b19_clean_deep_deg_le_eight (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB19 : D.B = 19)
    (hClean : oooBoundaryEdges D = ∅) :
    ∀ v₀ ∈ DeepSites D, siteDegree D v₀ ≤ 8 := by
  intro v₀ hv₀
  by_contra hgt
  have hge9 : 9 ≤ siteDegree D v₀ := by omega
  have hdef := (unconditional_e0_innerAreaDeficit_le D hT hClean).2.2.2.1 hm30 hB19
  have hlb := two_mul_deep_star_deficit_le_innerAreaDeficit D hv₀ (k := 9) (by omega) hge9
  have hstrict := two_mul_starDeficit_nine_gt_185
  have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos (rho_pos D)
  nlinarith only [hdef, hlb, hstrict, hρ2]

/-- **All Five Sharp Clean `d = 1` Deep-Site Degree Bounds (`B = 15..19`)**:
discharges `oooBoundaryEdges D = ∅` automatically from `RegimeD1Clean D` and
proves sharp upper bounds `≤ 8, 9, 9, 8, 8` on `siteDegree D v₀` for
`B = 15, 16, 17, 18, 19` respectively (unconditionally eliminating
`(B = 17, k ≥ 10)`, `(B = 18, k ≥ 9)`, and `(B = 19, k ≥ 9)`!). -/
theorem d1Clean_deep_degree_caps (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D) :
    (D.B = 15 → ∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 8) ∧
    (D.B = 16 → ∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 9) ∧
    (D.B = 17 → ∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 9) ∧
    (D.B = 18 → ∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 8) ∧
    (D.B = 19 → ∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 8) := by
  have hClean := d1Clean_oooBoundaryEdges_empty D hT hR
  have hcaps := deep_star_deg_cap_all8_on_cover D hT hR.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h15 v₀ hv₀
    exact ⟨(hR.2.2.2.2.2 v₀ hv₀).1, hcaps.1 h15 v₀ hv₀⟩
  · intro h16 v₀ hv₀
    exact ⟨(hR.2.2.2.2.2 v₀ hv₀).1, hcaps.2.1 h16 hClean v₀ hv₀⟩
  · intro h17 v₀ hv₀
    exact ⟨(hR.2.2.2.2.2 v₀ hv₀).1, hcaps.2.2.2.1 h17 hClean v₀ hv₀⟩
  · intro h18 v₀ hv₀
    exact ⟨(hR.2.2.2.2.2 v₀ hv₀).1, hcaps.2.2.2.2.2.2.1 h18 hClean v₀ hv₀⟩
  · intro h19 v₀ hv₀
    exact ⟨(hR.2.2.2.2.2 v₀ hv₀).1, b19_clean_deep_deg_le_eight D hT hR.1 h19 hClean v₀ hv₀⟩

/-- **Exact Clean `d = 1` Euler & Pocket Conservation (`B + k + 1 + c₁ + 2 c₂ = 30`)**:
extracts the exact ring-pocket arithmetic from `d1Clean_pocketDecomposition` and
sharpens the feasible degree window across all five boundary counts `B = 15..19`
under `doublePocketCount D ≤ 1` (eliminating `(B = 15, k ≤ 6)`, `(B = 16, k = 5)`,
and `(B = 17, k = 5)` automatically!). -/
theorem d1Clean_euler_pocket_bounds (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (hNoP3 : ∀ s ∈ pureShellSites D, (neighbors D.center s ∩ pureShellSites D).card ≤ 1) :
    let decomp := d1Clean_pocketDecomposition D hT hR hNoP3
    D.B + decomp.ring.k + 1 + singlePocketCount D + 2 * doublePocketCount D = 30 ∧
    singlePocketCount D + doublePocketCount D ≤ decomp.ring.k ∧
    (doublePocketCount D ≤ 1 →
      (D.B = 15 → decomp.ring.k = 7 ∨ decomp.ring.k = 8) ∧
      (D.B = 16 → 6 ≤ decomp.ring.k ∧ decomp.ring.k ≤ 9) ∧
      (D.B = 17 → 6 ≤ decomp.ring.k ∧ decomp.ring.k ≤ 9) ∧
      (D.B = 18 → 5 ≤ decomp.ring.k ∧ decomp.ring.k ≤ 8) ∧
      (D.B = 19 → 5 ≤ decomp.ring.k ∧ decomp.ring.k ≤ 8)) := by
  intro decomp
  have hcnt := d1PocketDecomposition_counts_eq D hT hR
    (d1Clean_noBoundaryChords D hT hR) (d1Clean_coreBlockCover D hT hR) hNoP3
  have hcnt1 : c1StepCount decomp = singlePocketCount D := hcnt.1
  have hcnt2 : c2StepCount decomp = doublePocketCount D := hcnt.2
  have hcons := stepCount_conservation hR decomp
  have hcaps := d1Clean_deep_degree_caps D hT hR
  have hv0 := decomp.ring.v0_mem_deep
  have hkEq : siteDegree D decomp.ring.v0 = decomp.ring.k := decomp.ring.hk_eq.symm
  have hsum30 : D.B + decomp.ring.k + 1 + singlePocketCount D + 2 * doublePocketCount D = 30 := by
    have h1 : c1StepCount decomp + 2 * c2StepCount decomp = 29 - D.B - decomp.ring.k := hcons.2.1
    have h2 : decomp.ring.k ≤ shellCount D := by rw [← hkEq]; exact (hR.2.2.2.2.2 _ hv0).2
    have h3 : D.B + shellCount D + 1 = 30 := by
      have htot := site_partition_card D
      have hBc := BoundarySites_card D
      have hSc := ShellSites_card D
      have hDc := DeepSites_card D
      have hm30 := hR.1
      have hd1 := hR.2.1
      omega
    omega
  have hleK : singlePocketCount D + doublePocketCount D ≤ decomp.ring.k := by
    have h1 := hcons.1
    omega
  refine ⟨hsum30, hleK, fun hc2 => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro h15
    have hd := hcaps.1 h15 decomp.ring.v0 hv0
    rw [hkEq] at hd
    omega
  · intro h16
    have hd := hcaps.2.1 h16 decomp.ring.v0 hv0
    rw [hkEq] at hd
    omega
  · intro h17
    have hd := hcaps.2.2.1 h17 decomp.ring.v0 hv0
    rw [hkEq] at hd
    omega
  · intro h18
    have hd := hcaps.2.2.2.1 h18 decomp.ring.v0 hv0
    rw [hkEq] at hd
    omega
  · intro h19
    have hd := hcaps.2.2.2.2 h19 decomp.ring.v0 hv0
    rw [hkEq] at hd
    omega

/-- **Sharp Clean `d = 1` Structural Trichotomy**:
combining `d1Clean_noBoundaryChords`, `d1Clean_coreBlockCover`,
`d1Clean_deep_degree_caps`, `d1Clean_euler_pocket_bounds`, and
`OneDeepPocketDecomposition.d1_40_rows_exhaustive`, EVERY clean `d = 1` cover
`D` with `hNoP3` and `hc2: doublePocketCount D ≤ 1` lies in one of three
exact, disjoint-in-parameter regimes:
1. the `B ∈ {15, 16}` OB2 side-branch (`(15, k ∈ {7, 8})` or `(16, 6 ≤ k ≤ 9)`),
2. the K4 flow-duality side-branch (`(17, k = 9)` or `(19, 5 ≤ k ≤ 8)`), OR
3. one of the `40` schema-`3011` unified ring rows (`d1Clean40RowClasses`). -/
theorem d1Clean_regime_partition_sharp (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (hNoP3 : ∀ s ∈ pureShellSites D, (neighbors D.center s ∩ pureShellSites D).card ≤ 1)
    (hc2 : doublePocketCount D ≤ 1) :
    ((D.B = 15 ∧ ∀ v₀ ∈ DeepSites D, siteDegree D v₀ = 7 ∨ siteDegree D v₀ = 8) ∨
     (D.B = 16 ∧ ∀ v₀ ∈ DeepSites D, 6 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 9)) ∨
    ((D.B = 17 ∧ ∀ v₀ ∈ DeepSites D, siteDegree D v₀ = 9) ∨
     (D.B = 19 ∧ ∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 8)) ∨
    (∃ row ∈ d1Clean40RowClasses,
      MatchesD1RowClass (d1Clean_pocketDecomposition D hT hR hNoP3) row) := by
  let decomp := d1Clean_pocketDecomposition D hT hR hNoP3
  have hcnt2 : c2StepCount decomp = doublePocketCount D :=
    (d1PocketDecomposition_counts_eq D hT hR
      (d1Clean_noBoundaryChords D hT hR) (d1Clean_coreBlockCover D hT hR) hNoP3).2
  have heul := (d1Clean_euler_pocket_bounds D hT hR hNoP3).2.2 hc2
  have hv0Eq : ∀ v₀ ∈ DeepSites D, v₀ = decomp.ring.v0 := by
    intro v₀ hv₀
    have hmem : v₀ ∈ ({decomp.ring.v0} : Finset (Fin D.m)) := by
      rw [← decomp.ring.v0_deep]; exact hv₀
    exact Finset.mem_singleton.mp hmem
  have hdegEq : ∀ v₀ ∈ DeepSites D, siteDegree D v₀ = decomp.ring.k := by
    intro v₀ hv₀
    rw [hv0Eq v₀ hv₀, decomp.ring.hk_eq]
  have hBmem := hT.2.2.2.2 hR.1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hBmem
  rcases hBmem with h15 | h16 | h17 | h18 | h19
  · left; left
    refine ⟨h15, fun v₀ hv₀ => ?_⟩
    rw [hdegEq v₀ hv₀]
    exact heul.1 h15
  · left; right
    refine ⟨h16, fun v₀ hv₀ => ?_⟩
    rw [hdegEq v₀ hv₀]
    exact heul.2.1 h16
  · have h17k : 6 ≤ decomp.ring.k ∧ decomp.ring.k ≤ 9 := heul.2.2.1 h17
    by_cases hk9 : decomp.ring.k = 9
    · right; left; left
      exact ⟨h17, fun v₀ hv₀ => by rw [hdegEq v₀ hv₀, hk9]⟩
    · right; right
      exact d1_40_rows_exhaustive hR decomp (Or.inl h17) (by omega) (by omega)
  · right; right
    have h18k : 5 ≤ decomp.ring.k ∧ decomp.ring.k ≤ 8 := heul.2.2.2.1 h18
    exact d1_40_rows_exhaustive hR decomp (Or.inr h18) h18k.2 (by omega)
  · right; left; right
    refine ⟨h19, fun v₀ hv₀ => ?_⟩
    rw [hdegEq v₀ hv₀]
    exact heul.2.2.2.2 h19

/-! ## Section 3: Computable `40`-Row Payload Checkers & Slab-Independent Transport -/

end

/-- Pure computable header check deciding `row.matchesCert cert`. -/
def rowMatchesCertBool (row : D1RowClass) (cert : D1RingLeafCert) : Bool :=
  cert.nTarget == 30 &&
  cert.B == row.B &&
  cert.k == row.k &&
  cert.h == row.h &&
  cert.hasZeroFan == row.hasZeroFan &&
  cert.gTMode == row.gTMode &&
  cert.c2Mode == row.c2Mode &&
  cert.r0Mode == row.r0Mode &&
  cert.c2Side == row.c2Side

theorem rowMatchesCertBool_eq_true_iff (row : D1RowClass) (cert : D1RingLeafCert) :
    rowMatchesCertBool row cert = true ↔ row.matchesCert cert := by
  unfold rowMatchesCertBool D1RowClass.matchesCert
  simp only [Bool.and_eq_true, beq_iff_eq]
  tauto

/-- Filter a decoded list of `D1RingLeafCert` entries to those matching `row`. -/
def rowLeavesFromList (leaves : List D1RingLeafCert) (row : D1RowClass) : List D1RingLeafCert :=
  leaves.filter (rowMatchesCertBool row)

/-- Canonical `D1RowClass → List D1RingLeafCert` projection backed by a single
`CompactStream.Payload` leaf bank. -/
def rowLeavesFromPayload (payload : CompactStream.Payload) (row : D1RowClass) :
    List D1RingLeafCert :=
  match decodeD1RingLeavesFromPayload payload with
  | none => []
  | some leaves => rowLeavesFromList leaves row

theorem mem_rowLeavesFromList_iff {leaves : List D1RingLeafCert} {row : D1RowClass}
    {cert : D1RingLeafCert} :
    cert ∈ rowLeavesFromList leaves row ↔ cert ∈ leaves ∧ row.matchesCert cert := by
  unfold rowLeavesFromList
  rw [List.mem_filter, rowMatchesCertBool_eq_true_iff]

/-- Pure single-pass array checker verifying:
1. `decodeD1RingLeaves data = some leaves` with `leaves ≠ []`,
2. every `leaf ∈ leaves` passes `Bridges.AuxNative.checkD1RingLeafFast q30Num q30Den`, and
3. every `row ∈ d1Clean40RowClasses` has at least one matching leaf in `leaves`.
Works directly on single-leaf-per-row banks (including unified schema-`3011`
payloads whose nominal `slab` field is unsplit). -/
def checkD1LeafBank40RowsFromArray (data : Array Int) : Bool :=
  match decodeD1RingLeaves data with
  | none => false
  | some leaves =>
      !leaves.isEmpty &&
      leaves.all (checkD1RingLeafFast q30Num q30Den) &&
      d1Clean40RowClasses.all fun row => !(rowLeavesFromList leaves row).isEmpty

/-- `CompactStream.Payload`-parameterized `40`-row leaf-bank checker. -/
def checkD1LeafBank40RowsFromPayload (payload : CompactStream.Payload) : Bool :=
  match payload.decode with
  | none => false
  | some data => checkD1LeafBank40RowsFromArray data

theorem checkD1LeafBank40RowsFromPayload_sound (payload : CompactStream.Payload)
    (hchk : checkD1LeafBank40RowsFromPayload payload = true) :
    checkD1RingLeavesFromPayload q30Num q30Den payload = true ∧
    ∃ leaves : List D1RingLeafCert,
      decodeD1RingLeavesFromPayload payload = some leaves ∧
      (∀ cert ∈ leaves, checkD1RingLeaf q30Num q30Den cert = true) ∧
      (∀ row ∈ d1Clean40RowClasses, ∃ cert ∈ leaves, row.matchesCert cert) := by
  unfold checkD1LeafBank40RowsFromPayload at hchk
  unfold checkD1RingLeavesFromPayload decodeD1RingLeavesFromPayload
  cases hpay : payload.decode with
  | none => simp [hpay] at hchk
  | some data =>
    simp only [hpay] at hchk ⊢
    unfold checkD1LeafBank40RowsFromArray at hchk
    unfold checkD1RingLeavesFromArray
    cases hdec : decodeD1RingLeaves data with
    | none => simp [hdec] at hchk
    | some leaves =>
      simp only [hdec, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        List.all_eq_true] at hchk ⊢
      rcases hchk with ⟨⟨hne, hallFast⟩, hrows⟩
      refine ⟨⟨hne, hallFast⟩, leaves, by simp [hdec], ?_, ?_⟩
      · intro cert hmem
        rw [← checkD1RingLeafFast_eq]
        exact hallFast cert hmem
      · intro row hrow
        have hnonempty : rowLeavesFromList leaves row ≠ [] := hrows row hrow
        cases hsub : rowLeavesFromList leaves row with
        | nil => exact (hnonempty hsub).elim
        | cons cert rest =>
          have hmem : cert ∈ rowLeavesFromList leaves row := by rw [hsub]; exact List.mem_cons_self
          exact ⟨cert, (mem_rowLeavesFromList_iff.mp hmem).1, (mem_rowLeavesFromList_iff.mp hmem).2⟩

/-- Pure single-pass array checker verifying a multi-slab partitioned `40`-row bank
covering `[sLo / S, sHi / S]` on every row of `d1Clean40RowClasses`. -/
def checkD1SlabPartition40RowsFromArray (sLo sHi : Int) (data : Array Int) : Bool :=
  match decodeD1RingLeaves data with
  | none => false
  | some leaves =>
      !leaves.isEmpty &&
      leaves.all (checkD1RingLeafFast q30Num q30Den) &&
      d1Clean40RowClasses.all fun row =>
        checkSlabPartition sLo sHi ((rowLeavesFromList leaves row).map fun c => c.slab)

/-- `CompactStream.Payload`-parameterized multi-slab `40`-row partition checker. -/
def checkD1SlabPartition40RowsFromPayload (sLo sHi : Int) (payload : CompactStream.Payload) :
    Bool :=
  match payload.decode with
  | none => false
  | some data => checkD1SlabPartition40RowsFromArray sLo sHi data

theorem checkD1SlabPartition40RowsFromPayload_sound {sLo sHi : Int}
    (payload : CompactStream.Payload)
    (hchk : checkD1SlabPartition40RowsFromPayload sLo sHi payload = true) :
    checkD1RingLeavesFromPayload q30Num q30Den payload = true ∧
    ∃ leaves : List D1RingLeafCert,
      decodeD1RingLeavesFromPayload payload = some leaves ∧
      ∀ row ∈ d1Clean40RowClasses,
        checkD1SlabPartition q30Num q30Den sLo sHi (rowLeavesFromPayload payload row) = true ∧
        ∀ cert ∈ rowLeavesFromPayload payload row, cert ∈ leaves ∧ row.matchesCert cert := by
  unfold checkD1SlabPartition40RowsFromPayload at hchk
  cases hpay : payload.decode with
  | none => simp [hpay] at hchk
  | some data =>
    simp only [hpay] at hchk
    unfold checkD1SlabPartition40RowsFromArray at hchk
    cases hdec : decodeD1RingLeaves data with
    | none => simp [hdec] at hchk
    | some leaves =>
      simp only [hdec, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        List.all_eq_true] at hchk
      rcases hchk with ⟨⟨hne, hallFast⟩, hrows⟩
      have hpayChk : checkD1RingLeavesFromPayload q30Num q30Den payload = true := by
        unfold checkD1RingLeavesFromPayload checkD1RingLeavesFromArray
        simp only [hpay, hdec, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
          List.all_eq_true]
        exact ⟨hne, hallFast⟩
      have hpayDec : decodeD1RingLeavesFromPayload payload = some leaves := by
        unfold decodeD1RingLeavesFromPayload
        simp [hpay, hdec]
      refine ⟨hpayChk, leaves, hpayDec, fun row hrow => ?_⟩
      have hrowEq : rowLeavesFromPayload payload row = rowLeavesFromList leaves row := by
        unfold rowLeavesFromPayload
        rw [hpayDec]
      rw [hrowEq]
      refine ⟨?_, fun cert hmem => mem_rowLeavesFromList_iff.mp hmem⟩
      exact checkD1SlabPartition_of_leafBank payload hpayChk hpayDec
        (fun c hc => (mem_rowLeavesFromList_iff.mp hc).1) (hrows row hrow)

/-! ### Slab-Independence Transport for Unified Single-Leaf Certificates -/

noncomputable section

/-- Updating only `cert.slab` preserves `D1DualParams` identically. -/
def changeSlabDualParams {cert : D1RingLeafCert} (P : D1DualParams cert) (sl : RadialSlab) :
    D1DualParams { cert with slab := sl } where
  roleCuts := P.roleCuts
  roleCuts_valid := P.roleCuts_valid
  pO := P.pO
  ph1 := P.ph1
  ph2 := P.ph2
  pS := P.pS
  lOO := P.lOO
  mOO := P.mOO
  lOS := P.lOS
  mOS := P.mOS
  lZR := P.lZR
  mZR := P.mZR
  lSS := P.lSS
  mSS := P.mSS
  piState := P.piState
  piS := P.piS
  piTi := P.piTi
  piTo := P.piTo
  faceIdx := P.faceIdx
  bndIdx := P.bndIdx

/-- Updating only `cert.slab` preserves `K2OracleCertified` identically. -/
def changeSlabK2OracleCertified {cert : D1RingLeafCert} (hCert : K2OracleCertified cert)
    (sl : RadialSlab) :
    K2OracleCertified { cert with slab := sl } where
  den_pos := hCert.den_pos
  denPi_pos := hCert.denPi_pos
  muM_nonneg := hCert.muM_nonneg
  mu0_nonneg := hCert.mu0_nonneg
  muT3_nonneg := hCert.muT3_nonneg
  muR0_nonneg := hCert.muR0_nonneg
  params := changeSlabDualParams hCert.params sl
  faceCert st hleg fk hfk := hCert.faceCert st hleg fk hfk
  bndCert st hleg bk hbk := hCert.bndCert st hleg bk hbk
  transComplete st hleg := hCert.transComplete st hleg

/-- Updating only `cert.slab` preserves `MatchesD1Row decomp` identically. -/
theorem changeSlabMatchesD1Row {D : RadialStrictVoronoiCover 30 radius}
    {decomp : D1PocketDecomposition D} {cert : D1RingLeafCert}
    (hMatch : MatchesD1Row decomp cert) (sl : RadialSlab) :
    MatchesD1Row decomp { cert with slab := sl } where
  nTarget_eq := hMatch.nTarget_eq
  B_eq := hMatch.B_eq
  k_eq := hMatch.k_eq
  h_eq := hMatch.h_eq
  zeroFan_iff := hMatch.zeroFan_iff
  gT_match := hMatch.gT_match
  c2Mode_match := hMatch.c2Mode_match
  r0Mode_match := hMatch.r0Mode_match
  c2Side_match := hMatch.c2Side_match

/-- `D1RingRealization` is independent of `cert.slab`. -/
def d1RingRealization_of_changeSlab {qNum qDen : Int} {cert : D1RingLeafCert} {sl : RadialSlab}
    (R : D1RingRealization qNum qDen { cert with slab := sl }) :
    D1RingRealization qNum qDen cert where
  faceVal := R.faceVal
  bndVal := R.bndVal
  oracle := ⟨R.oracle.face_le, R.oracle.bnd_le⟩
  steps := R.steps
  steps_mem := R.steps_mem
  telescoping := R.telescoping

/-- Any single verified `D1RingLeafCert` matching `decomp` with `K2OracleCertified cert`
unconditionally yields `D1RingRealization q30Num q30Den cert`, regardless of `cert.slab`. -/
def d1RingRealization_of_k2Oracle_anySlab (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (decomp : D1PocketDecomposition D) (cert : D1RingLeafCert)
    (hMatch : MatchesD1Row decomp cert) (hCert : K2OracleCertified cert) :
    D1RingRealization q30Num q30Den cert := by
  have hs0 := unique_deep_scaledNormRadius_lt_five_sub_Q0 D hT hR.2.1 decomp.ring.v0_mem_deep
  have hcont : ({ cert with slab := ⟨0, S⟩ } : D1RingLeafCert).slab.Contains
      (scaledNormRadius D decomp.ring.v0) := by
    constructor
    · simpa using hs0.1
    · rw [show ((S : Int) : ℝ) / (S : ℝ) = 1 from div_self (ne_of_gt S_pos_real)]
      exact hs0.2.2.1.le
  let phys := d1PhysicalRing_of_k2Oracle D hT hR decomp { cert with slab := ⟨0, S⟩ }
    (changeSlabMatchesD1Row hMatch ⟨0, S⟩) (changeSlabK2OracleCertified hCert ⟨0, S⟩) hcont
  exact d1RingRealization_of_changeSlab phys.toRealization

/-! ## Section 4: Master `CompactStream.Payload`-Parameterized Clean `d = 1` Exclusions -/

/-- **Core `40`-Row Domain `CompactStream.Payload` Exclusion (`B ∈ {17, 18}`, not `(17, k = 9)`)**:
discharges `CoreBlockCover D`, `NoBoundaryChords D`, `oooBoundaryEdges D = ∅`,
`B = 18 → deg(v₀) ≤ 8`, and `B = 17 → deg(v₀) ≤ 9` automatically, closing every
clean `d = 1` cover in the `40`-row schema-`3011` domain directly from a single
verified `CompactStream.Payload` leaf bank and sound `CertifiedK2Oracle` witnesses. -/
theorem d1_clean_40_rows_core_payload_excluded (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (hNoP3 : ∀ s ∈ pureShellSites D, (neighbors D.center s ∩ pureShellSites D).card ≤ 1)
    (hc2 : doublePocketCount D ≤ 1)
    (hB : D.B = 17 ∨ D.B = 18)
    (hNot17k9 : D.B = 17 → ∀ v₀ ∈ DeepSites D, siteDegree D v₀ ≠ 9)
    (payload : CompactStream.Payload)
    (hPay : checkD1LeafBank40RowsFromPayload payload = true)
    (hOracle : ∀ leaves : List D1RingLeafCert,
      decodeD1RingLeavesFromPayload payload = some leaves →
      ∀ cert ∈ leaves,
        ∃ (fB bB pB : Array Int) (O : CertifiedK2Oracle fB bB pB),
          Nonempty (D1ShiftedK2Wiring cert O.faceSpec fB O.bndSpec bB)) :
    False := by
  let decomp := d1Clean_pocketDecomposition D hT hR hNoP3
  have hcnt2 : c2StepCount decomp = doublePocketCount D :=
    (d1PocketDecomposition_counts_eq D hT hR
      (d1Clean_noBoundaryChords D hT hR) (d1Clean_coreBlockCover D hT hR) hNoP3).2
  have hcaps := d1Clean_deep_degree_caps D hT hR
  have hk8 : decomp.ring.k ≤ 8 := by
    rw [decomp.ring.hk_eq]
    rcases hB with h17 | h18
    · have hle9 := (hcaps.2.2.1 h17 decomp.ring.v0 decomp.ring.v0_mem_deep).2
      have hne9 := hNot17k9 h17 decomp.ring.v0 decomp.ring.v0_mem_deep
      omega
    · exact (hcaps.2.2.2.1 h18 decomp.ring.v0 decomp.ring.v0_mem_deep).2
  have hc2' : c2StepCount decomp ≤ 1 := by omega
  obtain ⟨row, hRowMem, hRowMatch⟩ := d1_40_rows_exhaustive hR decomp hB hk8 hc2'
  obtain ⟨hChkPay, leaves, hDec, _, hRowCov⟩ := checkD1LeafBank40RowsFromPayload_sound payload hPay
  obtain ⟨cert, hCertMem, hCertMatch⟩ := hRowCov row hRowMem
  obtain ⟨fB, bB, pB, O, ⟨W⟩⟩ := hOracle leaves hDec cert hCertMem
  have hK2 : K2OracleCertified cert := k2OracleCertified_of_certifiedK2Oracle O W
  have hReal : D1RingRealization q30Num q30Den cert :=
    d1RingRealization_of_k2Oracle_anySlab D hT hR decomp cert
      (matchesD1Row_of_class hCertMatch hRowMatch) hK2
  exact d1_ring_leaves_payload_excluded payload hChkPay hDec hCertMem hReal

/-- **Master `CompactStream.Payload`-Parameterized Clean `d = 1` Exclusion
(`d1_clean_40_rows_payload_excluded_of_cover`)**:
closes ALL of `RegimeD1Clean D` across every `B ∈ {15, 16, 17, 18, 19}` from a
single `d1_40` `CompactStream.Payload` leaf bank + sound `CertifiedK2Oracle`
witnesses, automatically discharging:
- `CoreBlockCover D` (`attachedLeafCount D = 0`),
- `NoBoundaryChords D` and `oooBoundaryEdges D = ∅` (`singleEarCount D = 0 ∧ quadCapCount D = 0`),
- sharp deep-site degree caps (`B = 15 → k ≤ 8`, `B = 16 → k ≤ 9`, `B = 17 → k ≤ 9`,
  `B = 18 → k ≤ 8`, `B = 19 → k ≤ 8`), and
- Euler pocket lower bounds (`B = 15 → k ≥ 7`, `B = 16 → k ≥ 6`, `B = 17 → k ≥ 6`),

leaving ONLY the four genuinely external regime obligations:
1. `hNoP3` (pure-shell max degree `≤ 1`),
2. `hc2` (`doublePocketCount D ≤ 1`),
3. `hB1516` (OB2 circle-density exclusion on `(15, k ∈ {7, 8})` and `(16, 6 ≤ k ≤ 9)`),
4. `hK4Side` (flow-duality side-branch on `(17, k = 9)` and `(19, 5 ≤ k ≤ 8)`). -/
theorem d1_clean_40_rows_payload_excluded_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (hNoP3 : ∀ s ∈ pureShellSites D, (neighbors D.center s ∩ pureShellSites D).card ≤ 1)
    (hc2 : doublePocketCount D ≤ 1)
    (hB1516 :
      ((D.B = 15 ∧ ∀ v₀ ∈ DeepSites D, siteDegree D v₀ = 7 ∨ siteDegree D v₀ = 8) ∨
       (D.B = 16 ∧ ∀ v₀ ∈ DeepSites D, 6 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 9)) → False)
    (hK4Side :
      ((D.B = 17 ∧ ∀ v₀ ∈ DeepSites D, siteDegree D v₀ = 9) ∨
       (D.B = 19 ∧ ∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 8)) → False)
    (payload : CompactStream.Payload)
    (hPay : checkD1LeafBank40RowsFromPayload payload = true)
    (hOracle : ∀ leaves : List D1RingLeafCert,
      decodeD1RingLeavesFromPayload payload = some leaves →
      ∀ cert ∈ leaves,
        ∃ (fB bB pB : Array Int) (O : CertifiedK2Oracle fB bB pB),
          Nonempty (D1ShiftedK2Wiring cert O.faceSpec fB O.bndSpec bB)) :
    False := by
  rcases d1Clean_regime_partition_sharp D hT hR hNoP3 hc2 with h1516 | hK4 | ⟨row, hRowMem, hRowMatch⟩
  · exact hB1516 h1516
  · exact hK4Side hK4
  · obtain ⟨hChkPay, leaves, hDec, _, hRowCov⟩ := checkD1LeafBank40RowsFromPayload_sound payload hPay
    obtain ⟨cert, hCertMem, hCertMatch⟩ := hRowCov row hRowMem
    obtain ⟨fB, bB, pB, O, ⟨W⟩⟩ := hOracle leaves hDec cert hCertMem
    have hK2 : K2OracleCertified cert := k2OracleCertified_of_certifiedK2Oracle O W
    have hReal : D1RingRealization q30Num q30Den cert :=
      d1RingRealization_of_k2Oracle_anySlab D hT hR
        (d1Clean_pocketDecomposition D hT hR hNoP3) cert
        (matchesD1Row_of_class hCertMatch hRowMatch) hK2
    exact d1_ring_leaves_payload_excluded payload hChkPay hDec hCertMem hReal

/-- **Fast-Evaluator Plug-In Corollary (`CertifiedK2Oracle.ofFastEvaluators`)**:
plugs ANY proved-sound fast face and boundary evaluators `(evalFace, evalBnd)`
directly into `d1_clean_40_rows_payload_excluded_of_cover` with zero pad oracle
boilerplate (`padBounds = #[]`). -/
theorem d1_clean_40_rows_payload_excluded_of_fastEvaluators
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (hNoP3 : ∀ s ∈ pureShellSites D, (neighbors D.center s ∩ pureShellSites D).card ≤ 1)
    (hc2 : doublePocketCount D ≤ 1)
    (hB1516 :
      ((D.B = 15 ∧ ∀ v₀ ∈ DeepSites D, siteDegree D v₀ = 7 ∨ siteDegree D v₀ = 8) ∨
       (D.B = 16 ∧ ∀ v₀ ∈ DeepSites D, 6 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 9)) → False)
    (hK4Side :
      ((D.B = 17 ∧ ∀ v₀ ∈ DeepSites D, siteDegree D v₀ = 9) ∨
       (D.B = 19 ∧ ∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 8)) → False)
    (payload : CompactStream.Payload)
    (hPay : checkD1LeafBank40RowsFromPayload payload = true)
    (evalFace : FaceSpec → Int → Bool)
    (hFaceSound : ∀ (sp : FaceSpec) (b : Int), evalFace sp b = true →
      ∀ {ρ t0 t1 t2 : ℝ}, FaceDomain sp.ordered ρ t0 t1 t2 →
        faceObj sp ρ t0 t1 t2 ≤ (b : ℝ) / (S : ℝ))
    (evalBnd : BoundarySpec → Int → Bool)
    (hBndSound : ∀ (sp : BoundarySpec) (b : Int), AtScaleU30 sp → evalBnd sp b = true →
      ∀ {si sj d etaI : ℝ}, BoundaryDomain sp si sj d etaI →
        boundaryObj sp si sj (betaOfS Q0 si) (betaOfS Q0 sj) d etaI ≤
          (b : ℝ) / (S : ℝ))
    (hLeafEval : ∀ leaves : List D1RingLeafCert,
      decodeD1RingLeavesFromPayload payload = some leaves →
      ∀ cert ∈ leaves,
        ∃ (fB bB : Array Int) (faceSpec : Nat → FaceSpec) (bndSpec : Nat → BoundarySpec),
          (∀ idx < fB.size,
            (faceSpec idx).ordered = false ∨ IsSymmetricFaceSpec (faceSpec idx)) ∧
          (∀ idx < fB.size, evalFace (faceSpec idx) (fB.getD idx 0) = true) ∧
          (∀ idx < bB.size, AtScaleU30 (bndSpec idx)) ∧
          (∀ idx < bB.size, evalBnd (bndSpec idx) (bB.getD idx 0) = true) ∧
          Nonempty (D1ShiftedK2Wiring cert faceSpec fB bndSpec bB)) :
    False := by
  refine d1_clean_40_rows_payload_excluded_of_cover D hT hR hNoP3 hc2 hB1516 hK4Side payload hPay ?_
  intro leaves hDec cert hMem
  obtain ⟨fB, bB, fSp, bSp, hOrd, hFEv, hBSc, hBEv, ⟨W⟩⟩ := hLeafEval leaves hDec cert hMem
  let O : CertifiedK2Oracle fB bB #[] :=
    CertifiedK2Oracle.ofFastEvaluators
      evalFace hFaceSound
      evalBnd hBndSound
      (fun _ _ => false) (fun _ _ h => Bool.false_ne_true h |>.elim)
      fSp hOrd hFEv
      bSp hBSc hBEv
      (fun _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
      (fun idx hlt => by simp at hlt)
  exact ⟨fB, bB, #[], O, ⟨W⟩⟩

/-- **Multi-Slab Partition `CompactStream.Payload` Exclusion**:
connects `checkD1SlabPartition40RowsFromPayload sLo sHi payload = true` via
`Bridges.AuxNative.checkD1SlabPartition_of_leafBank` straight into
`OneDeepPocketDecomposition.d1_clean_cover_excluded_of_certifiedK2_rows` for
multi-slab partitioned banks covering `[sLo / S, sHi / S] ⊇ [0, 5 - Q₀]`. -/
theorem d1_clean_40_rows_slab_partition_payload_excluded_of_cover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (hNoP3 : ∀ s ∈ pureShellSites D, (neighbors D.center s ∩ pureShellSites D).card ≤ 1)
    (hc2 : doublePocketCount D ≤ 1)
    (hB1516 :
      ((D.B = 15 ∧ ∀ v₀ ∈ DeepSites D, siteDegree D v₀ = 7 ∨ siteDegree D v₀ = 8) ∨
       (D.B = 16 ∧ ∀ v₀ ∈ DeepSites D, 6 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 9)) → False)
    (hK4Side :
      ((D.B = 17 ∧ ∀ v₀ ∈ DeepSites D, siteDegree D v₀ = 9) ∨
       (D.B = 19 ∧ ∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 8)) → False)
    {sLo sHi : Int} (payload : CompactStream.Payload)
    (hPay : checkD1SlabPartition40RowsFromPayload sLo sHi payload = true)
    (hsLo : sLo ≤ 0) (hsHi : 5 - Q0 ≤ (sHi : ℝ) / (S : ℝ))
    (hOracle : ∀ leaves : List D1RingLeafCert,
      decodeD1RingLeavesFromPayload payload = some leaves →
      ∀ cert ∈ leaves,
        ∃ (fB bB pB : Array Int) (O : CertifiedK2Oracle fB bB pB),
          Nonempty (D1ShiftedK2Wiring cert O.faceSpec fB O.bndSpec bB)) :
    False := by
  have hBmem := hT.2.2.2.2 hR.1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hBmem
  have heul := (d1Clean_euler_pocket_bounds D hT hR hNoP3).2.2 hc2
  let decomp := d1Clean_pocketDecomposition D hT hR hNoP3
  have hv0Eq : ∀ v₀ ∈ DeepSites D, v₀ = decomp.ring.v0 := by
    intro v₀ hv₀
    have hmem : v₀ ∈ ({decomp.ring.v0} : Finset (Fin D.m)) := by
      rw [← decomp.ring.v0_deep]; exact hv₀
    exact Finset.mem_singleton.mp hmem
  have hdegEq : ∀ v₀ ∈ DeepSites D, siteDegree D v₀ = decomp.ring.k := by
    intro v₀ hv₀
    rw [hv0Eq v₀ hv₀, decomp.ring.hk_eq]
  have hB1718 : D.B = 17 ∨ D.B = 18 := by
    rcases hBmem with h15 | h16 | h17 | h18 | h19
    · exact (hB1516 (Or.inl ⟨h15, fun v₀ hv₀ => by rw [hdegEq v₀ hv₀]; exact heul.1 h15⟩)).elim
    · exact (hB1516 (Or.inr ⟨h16, fun v₀ hv₀ => by rw [hdegEq v₀ hv₀]; exact heul.2.1 h16⟩)).elim
    · exact Or.inl h17
    · exact Or.inr h18
    · exact (hK4Side (Or.inr ⟨h19, fun v₀ hv₀ => by rw [hdegEq v₀ hv₀]; exact heul.2.2.2.2 h19⟩)).elim
  have hk8 : ∀ v₀ ∈ DeepSites D, siteDegree D v₀ ≤ 8 := by
    intro v₀ hv₀
    rw [hdegEq v₀ hv₀]
    rcases hB1718 with h17 | h18
    · have h17k : 6 ≤ decomp.ring.k ∧ decomp.ring.k ≤ 9 := heul.2.2.1 h17
      by_cases hk9 : decomp.ring.k = 9
      · exact (hK4Side (Or.inl ⟨h17, fun w hw => by rw [hdegEq w hw, hk9]⟩)).elim
      · omega
    · exact (heul.2.2.2.1 h18).2
  obtain ⟨_, leaves, hDec, hRows⟩ := checkD1SlabPartition40RowsFromPayload_sound payload hPay
  refine d1_clean_cover_excluded_of_certifiedK2_rows D hT hR
    (d1Clean_noBoundaryChords D hT hR)
    (d1Clean_coreBlockCover D hT hR)
    hNoP3 hB1718 hk8 hc2 (rowLeavesFromPayload payload) ?_
  intro row hRowMem
  obtain ⟨hPart, hMemRow⟩ := hRows row hRowMem
  refine ⟨sLo, sHi, hPart, hsLo, hsHi, fun cert hCertMem => ?_⟩
  obtain ⟨hInLeaves, hMatchRow⟩ := hMemRow cert hCertMem
  exact ⟨hMatchRow, hOracle leaves hDec cert hInLeaves⟩

end
end DiskCovering.N30.Lower.Residual.OneDeep.ExclusionBridge
