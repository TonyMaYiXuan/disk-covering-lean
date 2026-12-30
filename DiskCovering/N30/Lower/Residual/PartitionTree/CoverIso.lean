module

public import DiskCovering.N30.Lower.Residual.PartitionTree.CoverIsoMid
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso

public section

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices directedEdges directed_edge_unique directed_edge_owners)
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation (full_edge_incidence full_rim_eq_outer)
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles (finRotate_val)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling (edgeOfAdjacent)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch (cyclicDPAllPayloads)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier (PsiMode edgeMoves6 edgeMoves6_invariant)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
  (V301 Skel301 SkelMeta301 K301FullCert decodeK301FullCert mkSkelMeta301
   befEdgeCount aftEdgeCount stepBndEdgeCount oWithCut301 cutVOf301 vertexCutFlags301 psiMoves301)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff adjacent_of_face site_decomposition)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (ShellSites DeepSites BoundarySites fanDegree attachedLeafCount oooBoundaryEdges
   shellBoundaryEdges disjoint_shell_deep disjoint_boundary_shell disjoint_boundary_deep
   ShellSites_subset_interior DeepSites_subset_interior DeepSites_card mem_DeepSites_iff
   site_trichotomy boundaryEdgeFace boundaryEdgeApex boundaryEdgeApex_mem_boundary_or_shell
   boundaryPrev isRawOOOEars seven_le_boundary)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (ownerStep ownerPrev)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (dddFaces)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (extractCentralPatchData shellRing dihedralShellRing dihedralShellIdx
   centralPatch_size_eq_shellCount boundaryEdgeFace_injective_of_clean
   outsideFace_injective supIdx outsideFace_directedEdges boundaryEdgeFace_directedEdges
   clean_outer_fan_structure ownerStep_val ownerStep_add)
open DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec
  (K301LocalState k301LocalAt k301LocalAt_fst k301LocalAt_step k301ValidStep
   E1StepTrace buildE1StepTrace e1PhaseAt e1ProxAt e1MoveAt e1MoveAt_mem_edgeMoves6)
open DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge
  (canonicalCoreCover shellCount_pos_of_residual canonicalDihedralWord)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction
  (dpShift canonicalDihedralWord_getD canonicalDihedralWord_length canonicalDihedralWord_sum_of_clean)
open DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring
  (SymFaceDesc SymBndDesc BndMatchesSymDesc cleanCycleSymDescs earFu0
   linkORB301 linkBefDesc301 linkAftDesc301 linkRunDescs linkSymDescs
   dssSymDesc earSymDescs sddSymDescs dddSymDescs ordStepSymDescs capStepSymDescs
   Skel301CleanMatch)
open DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring
  (capCycleSymDescs Skel301CapMatch E1MoveTrace excisedCycleSymDescs Skel301ExcisedMatch)
open DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch
  (bndMatchesSymDesc_of_mirror_false buildE1OffMoves buildE1CutEpMoves buildE1MoveTrace)
open DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonBijection
  (canonFaceType301 FaceIso301 CleanSkel301Iso skel301CleanMatch_of_iso
   CapSkel301Iso skel301CapMatch_of_iso ExcisedSkel301Iso skel301ExcisedMatch_of_iso)

open scoped BigOperators Classical


private theorem cap_linkP {K capIdx : Nat} (hKPos : 0 < K) (hCapLt : capIdx < K) (j : Fin (K + 2)) :
    let M := K + 2
    let iP (j : Nat) := if j < capIdx then (j + K - 1) % K else if j = capIdx then (capIdx + K - 1) % K else if j = capIdx + 1 then capIdx else if j = capIdx + 2 then 0 else ((j - 2) + K - 1) % K
    let iC (j : Nat) := if j < capIdx then j else if j = capIdx then capIdx else if j = capIdx + 1 then 0 else if j = capIdx + 2 then capIdx else j - 2
    let iN (j : Nat) := if j < capIdx then (j + 1) % K else if j = capIdx then 0 else if j = capIdx + 1 then capIdx else if j = capIdx + 2 then (capIdx + 1) % K else ((j - 2) + 1) % K
    let cP (j : Nat) := decide (j = capIdx + 2)
    let cC (j : Nat) := decide (j = capIdx + 1 ∨ j = capIdx + 2)
    let cN (j : Nat) := decide (j = capIdx ∨ j = capIdx + 1)
    let oL (j : Nat) : Int := if j = capIdx + 1 then 1 else if j = capIdx + 2 then 2 else 0
    let oR (j : Nat) : Int := if j = capIdx then 1 else if j = capIdx + 1 then 2 else if j = capIdx + 2 then 3 else 0
    let cSc (j : Nat) : Int := if j = capIdx + 1 then 1 else if j = capIdx + 2 then 2 else 0
    let cSn (j : Nat) : Int := if j = capIdx then 1 else if j = capIdx + 1 then 2 else 0
    let hP (j : Nat) := decide (j ≠ capIdx + 2)
    let hC (j : Nat) := decide (j ≠ capIdx + 1)
    let hN (j : Nat) := decide (j ≠ capIdx)
    let jP := (j.val + M - 1) % M
    cC j.val = cN jP ∧ (cP j.val || cC j.val) = cN jP ∧ (cN jP = true → oR jP = oL j.val) ∧
    hP j.val = hC jP ∧ (hP j.val = true → iP j.val = iC jP) ∧
    hN jP = hC j.val ∧ (hN jP = true → iN jP = iC j.val) ∧ cSn jP = cSc j.val := by
  intro M iP iC iN cP cC cN oL oR cSc cSn hP hC hN jP
  have hj := j.isLt
  have hJP : jP = if j.val = 0 then K + 1 else j.val - 1 := by
    dsimp [jP, M]; split_ifs with h0
    · rw [h0, Nat.zero_add]; exact Nat.mod_eq_of_lt (Nat.lt_succ_self _)
    · rw [show j.val + (K + 1) = (j.val - 1) + (K + 2) by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
  have hModDec (a : Nat) (ha : a < K) : (a + K - 1) % K = if a = 0 then K - 1 else a - 1 := by
    split_ifs with h0
    · rw [h0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    · rw [show a + K - 1 = (a - 1) + K by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
  have hI_eq (x : Nat) (hx : x < K + 2) : iC x = if x = capIdx + 1 then 0 else if x = capIdx + 2 then capIdx else if x ≤ capIdx then x else x - 2 := by
    dsimp only [iC]; split_ifs <;> omega
  have hIP_eq (x : Nat) (hx : x < K + 2) : iP x = if x = capIdx + 1 then capIdx else if x = capIdx + 2 then 0 else if x = 0 then K - 1 else if x ≤ capIdx then x - 1 else x - 3 := by
    dsimp only [iP]
    by_cases a1 : x < capIdx
    · rw [ite_eq_left a1, hModDec x (by omega)]; split_ifs <;> omega
    · rw [ite_eq_right a1]
      by_cases a2 : x = capIdx
      · rw [ite_eq_left a2, hModDec capIdx hCapLt]; split_ifs <;> omega
      · rw [ite_eq_right a2]
        by_cases a3 : x = capIdx + 1
        · rw [ite_eq_left a3, ite_eq_left a3]
        · rw [ite_eq_right a3, ite_eq_right a3]
          by_cases a4 : x = capIdx + 2
          · rw [ite_eq_left a4, ite_eq_left a4]
          · rw [ite_eq_right a4, ite_eq_right a4, hModDec (x - 2) (by omega)]; split_ifs <;> omega
  have hIN_eq (x : Nat) (hx : x < K + 2) : iN x = if x = capIdx then 0 else if x = capIdx + 1 then capIdx else if x = capIdx + 2 then (capIdx + 1) % K else if x ≤ capIdx then (x + 1) % K else (x - 1) % K := by
    dsimp only [iN]
    by_cases a1 : x < capIdx
    · rw [ite_eq_left a1]; split_ifs <;> omega
    · rw [ite_eq_right a1]
      by_cases a2 : x = capIdx
      · rw [ite_eq_left a2, ite_eq_left a2]
      · rw [ite_eq_right a2, ite_eq_right a2]
        by_cases a3 : x = capIdx + 1
        · rw [ite_eq_left a3, ite_eq_left a3]
        · rw [ite_eq_right a3, ite_eq_right a3]
          by_cases a4 : x = capIdx + 2
          · rw [ite_eq_left a4, ite_eq_left a4]
          · rw [ite_eq_right a4, ite_eq_right a4, ite_eq_right (by omega : ¬(x ≤ capIdx))]; congr 1; omega
  have hC1 : cC j.val = cN jP := by dsimp only [cC, cN]; rw [hJP]; apply decide_eq_decide.mpr; split_ifs <;> omega
  refine ⟨hC1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [cP, cC, cN]; rw [hJP]; apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, decide_eq_true_eq]; split_ifs <;> omega
  · intro h; dsimp only [cN, oR, oL] at h ⊢; rw [hJP] at h ⊢; rw [decide_eq_true_eq] at h; split_ifs at h ⊢ <;> omega
  · dsimp only [hP, hC]; rw [hJP]; apply decide_eq_decide.mpr; split_ifs <;> omega
  · intro h; rw [hIP_eq j.val hj, hI_eq jP (Nat.mod_lt _ (by omega))]; dsimp only [hP] at h; rw [decide_eq_true_eq] at h
    by_cases h0 : j.val = 0
    · have hJP0 : jP = K + 1 := by rw [hJP, ite_eq_left h0]
      rw [hJP0]
      by_cases c1 : capIdx = 0
      · rw [h0, c1]; simp only [show ¬(0 = 0 + 1) by omega, show ¬(0 = 0 + 2) by omega, ↓reduceIte]; split_ifs <;> omega
      · rw [h0]; simp only [show ¬(0 = capIdx + 1) by omega, show ¬(0 = capIdx + 2) by omega, ↓reduceIte]
        by_cases c2 : capIdx = K - 1
        · rw [ite_eq_right (by omega : ¬(K + 1 = capIdx + 1)), ite_eq_left (by omega : K + 1 = capIdx + 2)]; exact c2.symm
        · rw [ite_eq_right (by omega : ¬(K + 1 = capIdx + 1)), ite_eq_right (by omega : ¬(K + 1 = capIdx + 2)), ite_eq_right (by omega : ¬(K + 1 ≤ capIdx))]; omega
    · have hJPs : jP = j.val - 1 := by rw [hJP, ite_eq_right h0]
      rw [hJPs]
      by_cases a1 : j.val ≤ capIdx
      · rw [ite_eq_right (by omega : ¬(j.val = capIdx + 1)), ite_eq_right (by omega : ¬(j.val = capIdx + 2)), ite_eq_right h0, ite_eq_left a1,
            ite_eq_right (by omega : ¬(j.val - 1 = capIdx + 1)), ite_eq_right (by omega : ¬(j.val - 1 = capIdx + 2)), ite_eq_left (by omega : j.val - 1 ≤ capIdx)]
      · by_cases a2 : j.val = capIdx + 1
        · rw [ite_eq_left a2, ite_eq_right (by omega : ¬(j.val - 1 = capIdx + 1)), ite_eq_right (by omega : ¬(j.val - 1 = capIdx + 2)), ite_eq_left (by omega : j.val - 1 ≤ capIdx)]; omega
        · by_cases a3 : j.val = capIdx + 2
          · exact absurd a3 h
          · by_cases a4 : j.val = capIdx + 3
            · rw [ite_eq_right a2, ite_eq_right a3, ite_eq_right h0, ite_eq_right a1, ite_eq_right (by omega : ¬(j.val - 1 = capIdx + 1)), ite_eq_left (by omega : j.val - 1 = capIdx + 2)]; omega
            · rw [ite_eq_right a2, ite_eq_right a3, ite_eq_right h0, ite_eq_right a1, ite_eq_right (by omega : ¬(j.val - 1 = capIdx + 1)), ite_eq_right (by omega : ¬(j.val - 1 = capIdx + 2)), ite_eq_right (by omega : ¬(j.val - 1 ≤ capIdx))]; omega
  · dsimp only [hN, hC]; rw [hJP]; apply decide_eq_decide.mpr; split_ifs <;> omega
  · intro h; rw [hIN_eq jP (Nat.mod_lt _ (by omega)), hI_eq j.val hj]; dsimp only [hN] at h; rw [decide_eq_true_eq] at h
    by_cases h0 : j.val = 0
    · have hJP0 : jP = K + 1 := by rw [hJP, ite_eq_left h0]
      rw [hJP0] at h ⊢; rw [h0]
      simp only [show ¬(0 = capIdx + 1) by omega, show ¬(0 = capIdx + 2) by omega, show 0 ≤ capIdx by omega, ↓reduceIte]
      by_cases c1 : capIdx = 0
      · rw [c1]; by_cases cK : K = 1
        · rw [cK]; rfl
        · rw [ite_eq_right (by omega : ¬(K + 1 = 0)), ite_eq_right (by omega : ¬(K + 1 = 0 + 1)), ite_eq_right (by omega : ¬(K + 1 = 0 + 2)), ite_eq_right (by omega : ¬(K + 1 ≤ 0)), show K + 1 - 1 = K by omega, Nat.mod_self]
      · by_cases c2 : capIdx = K - 1
        · rw [ite_eq_right (by omega : ¬(K + 1 = capIdx)), ite_eq_right (by omega : ¬(K + 1 = capIdx + 1)), ite_eq_left (by omega : K + 1 = capIdx + 2), show capIdx + 1 = K by omega, Nat.mod_self]
        · rw [ite_eq_right (by omega : ¬(K + 1 = capIdx)), ite_eq_right (by omega : ¬(K + 1 = capIdx + 1)), ite_eq_right (by omega : ¬(K + 1 = capIdx + 2)), ite_eq_right (by omega : ¬(K + 1 ≤ capIdx)), show K + 1 - 1 = K by omega, Nat.mod_self]
    · have hJPs : jP = j.val - 1 := by rw [hJP, ite_eq_right h0]
      rw [hJPs] at h ⊢
      by_cases a1 : j.val ≤ capIdx
      · rw [ite_eq_right h, ite_eq_right (by omega : ¬(j.val - 1 = capIdx + 1)), ite_eq_right (by omega : ¬(j.val - 1 = capIdx + 2)), ite_eq_left (by omega : j.val - 1 ≤ capIdx),
            ite_eq_right (by omega : ¬(j.val = capIdx + 1)), ite_eq_right (by omega : ¬(j.val = capIdx + 2)), ite_eq_left a1, show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt (by omega)]
      · by_cases a2 : j.val = capIdx + 1
        · exact absurd (by omega : j.val - 1 = capIdx) h
        · by_cases a3 : j.val = capIdx + 2
          · rw [ite_eq_right h, ite_eq_left (by omega : j.val - 1 = capIdx + 1), ite_eq_right a2, ite_eq_left a3]
          · by_cases a4 : j.val = capIdx + 3
            · rw [ite_eq_right h, ite_eq_right (by omega : ¬(j.val - 1 = capIdx + 1)), ite_eq_left (by omega : j.val - 1 = capIdx + 2), ite_eq_right a2, ite_eq_right a3, ite_eq_right a1, Nat.mod_eq_of_lt (by omega : capIdx + 1 < K)]; omega
            · rw [ite_eq_right h, ite_eq_right (by omega : ¬(j.val - 1 = capIdx + 1)), ite_eq_right (by omega : ¬(j.val - 1 = capIdx + 2)), ite_eq_right (by omega : ¬(j.val - 1 ≤ capIdx)), ite_eq_right a2, ite_eq_right a3, ite_eq_right a1, show j.val - 1 - 1 = j.val - 2 by omega, Nat.mod_eq_of_lt (by omega)]
  · dsimp only [cSn, cSc]; rw [hJP]; split_ifs <;> omega

private theorem cap_face_iso_cap {D : C30} {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    {sk : Skel301} {hKFull : shellCount D = sk.K + 2} {shift capIdx diag : Nat}
    {hWF : checkSkel301D3WF sk 3 = true}
    (align : D3CapGeomAlign D hT ha0 sk hKFull shift capIdx diag hWF)
    (hKPos : 0 < sk.K)
    (sRing : Fin (sk.K + 2) → Fin D.m) (hSRingS : ∀ j, sRing j ∈ ShellSites D)
    (hSRingEq : ∀ j : Fin (sk.K + 2), sRing j = cRing D hT ha0 hKFull shift j)
    (bOf : Nat → Fin D.B) (ssoF : Fin (sk.K + 2) → D.Face)
    (hSsoDir : ∀ j : Fin (sk.K + 2), dirE (ssoF j) =
      {(sRing ⟨(j.val + 1) % (sk.K + 2), Nat.mod_lt _ (by omega)⟩, sRing j),
       (sRing j, D.boundary.owner (bOf j.val)),
       (D.boundary.owner (bOf j.val), sRing ⟨(j.val + 1) % (sk.K + 2), Nat.mod_lt _ (by omega)⟩)})
    (hDssTy : ∀ u, canonFaceType301 D (align.dssFace u) = 2)
    (hSsoTy : ∀ j, canonFaceType301 D (ssoF j) = 5)
    (hCapATy : canonFaceType301 D align.capFaceA = 6) (hCapBTy : canonFaceType301 D align.capFaceB = 6)
    (vRole : Fin D.m → V301) (odInt : Fin D.m × Fin D.m → Int)
    (hOdNoZ : ∀ a b, a ∈ ShellSites D ∨ a ∈ BoundarySites D → b ∈ ShellSites D ∨ b ∈ BoundarySites D → odInt (a, b) = 0)
    (q : Nat) (hq : q < 2) :
    let K := sk.K; let hCapLt := align.hCapLt
    let i2fC t := if t ≤ capIdx then t else t + 2
    let sI := sRing ⟨capIdx, by omega⟩; let sA := sRing ⟨capIdx + 1, by omega⟩; let sB := sRing ⟨capIdx + 2, by omega⟩
    let sN := sRing ⟨i2fC ((capIdx + 1) % K), by dsimp [i2fC, K]; have := Nat.mod_lt (capIdx + 1) hKPos; split_ifs <;> omega⟩
    let d := (if diag == 0 then
        [⟨vRole sI, vRole sB, vRole sN, 6, 5, vRole sB, vRole sN, 0, false, 0, 0, 6, 2, vRole sN, vRole sI, 0, 6, 6, vRole sI, vRole sB, 0⟩,
         ⟨vRole sI, vRole sA, vRole sB, 6, 5, vRole sA, vRole sB, 0, false, 0, 0, 6, 6, vRole sB, vRole sI, 0, 6, 5, vRole sI, vRole sA, 0⟩]
      else
        [⟨vRole sI, vRole sA, vRole sN, 6, 6, vRole sA, vRole sN, 0, false, 0, 0, 6, 2, vRole sN, vRole sI, 0, 6, 5, vRole sI, vRole sA, 0⟩,
         ⟨vRole sA, vRole sB, vRole sN, 6, 5, vRole sB, vRole sN, 0, false, 0, 0, 6, 6, vRole sN, vRole sA, 0, 6, 5, vRole sA, vRole sB, 0⟩] : List SymFaceDesc)
    FaceIso301 D vRole odInt (fun _ => 0) (fun _ => 0) none (if q = 0 then align.capFaceA else align.capFaceB) (d.getD q default) := by
  intro K hCapLt i2fC sI sA sB sN d
  let M := K + 2
  have hSRingF : ∀ j, cRing D hT ha0 hKFull shift j = sRing j := fun j => (hSRingEq j).symm
  have hc := align.hCap_dir; dsimp only at hc; simp only [hSRingF] at hc
  have hDssC := align.hDSS_dir ⟨capIdx, hCapLt⟩; dsimp only at hDssC; simp only [hSRingF] at hDssC
  have hO0 := hSsoDir ⟨capIdx, by omega⟩
  rw [show (⟨(capIdx + 1) % M, _⟩ : Fin M) = ⟨capIdx + 1, by omega⟩ from Fin.ext (Nat.mod_eq_of_lt (by omega))] at hO0
  have hO1 := hSsoDir ⟨capIdx + 1, by omega⟩
  rw [show (⟨(capIdx + 1 + 1) % M, _⟩ : Fin M) = ⟨capIdx + 2, by omega⟩ from Fin.ext (Nat.mod_eq_of_lt (by omega))] at hO1
  have hO2 := hSsoDir ⟨capIdx + 2, by omega⟩
  rw [show (⟨(capIdx + 2 + 1) % M, _⟩ : Fin M) = ⟨i2fC ((capIdx + 1) % K), by dsimp [i2fC, K]; have := Nat.mod_lt (capIdx + 1) hKPos; split_ifs <;> omega⟩ from Fin.ext (by
    dsimp [i2fC]; by_cases c : capIdx + 1 < K
    · rw [Nat.mod_eq_of_lt c, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
    · rw [show capIdx + 1 = K by omega, Nat.mod_self, ite_eq_left (Nat.zero_le _), show capIdx + 2 + 1 = M by omega, Nat.mod_self])] at hO2
  have hSh (j : Fin M) : sRing j ∈ ShellSites D ∨ sRing j ∈ BoundarySites D := Or.inl (hSRingS j)
  have hInt (j : Fin M) : sRing j ∈ D.interiorSites := ShellSites_subset_interior D (hSRingS j)
  rcases align.hDiag01 with hd | hd
  · subst hd; simp only [↓reduceIte] at hc; dsimp only [d]
    simp only [show ((0 : Nat) == 0) = true from rfl, ↓reduceIte]
    match q with
    | 0 => simp only [List.getD_cons_zero, ↓reduceIte]; exact faceIso301_of_int D vRole odInt _ _ _ hc.1 (by rw [hO2]; simp only [Finset.mem_insert, Finset.mem_singleton, i2fC]; exact Or.inl rfl) (by rw [hDssC]; simp) (by rw [hc.2]; simp) (Or.inl (hInt _)) (Or.inl (hInt _)) (Or.inl (hInt _)) rfl rfl rfl ⟨hCapATy, hCapATy, hCapATy⟩ ⟨hSsoTy _, hDssTy _, hCapBTy⟩ ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ ⟨hOdNoZ _ _ (hSh _) (hSh _), hOdNoZ _ _ (hSh _) (hSh _), hOdNoZ _ _ (hSh _) (hSh _)⟩ ⟨rfl, rfl, rfl⟩
    | 1 => simp only [List.getD_cons_succ, List.getD_cons_zero, one_ne_zero, ↓reduceIte]; exact faceIso301_of_int D vRole odInt _ _ _ hc.2 (by rw [hO1]; simp) (by rw [hc.1]; simp) (by rw [hO0]; simp) (Or.inl (hInt _)) (Or.inl (hInt _)) (Or.inl (hInt _)) rfl rfl rfl ⟨hCapBTy, hCapBTy, hCapBTy⟩ ⟨hSsoTy _, hCapATy, hSsoTy _⟩ ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ ⟨hOdNoZ _ _ (hSh _) (hSh _), hOdNoZ _ _ (hSh _) (hSh _), hOdNoZ _ _ (hSh _) (hSh _)⟩ ⟨rfl, rfl, rfl⟩
    | _ + 2 => omega
  · subst hd; simp only [one_ne_zero, ↓reduceIte] at hc; dsimp only [d]
    simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    match q with
    | 0 => simp only [List.getD_cons_zero, ↓reduceIte]; exact faceIso301_of_int D vRole odInt _ _ _ hc.1 (by rw [hc.2]; simp) (by rw [hDssC]; simp) (by rw [hO0]; simp) (Or.inl (hInt _)) (Or.inl (hInt _)) (Or.inl (hInt _)) rfl rfl rfl ⟨hCapATy, hCapATy, hCapATy⟩ ⟨hCapBTy, hDssTy _, hSsoTy _⟩ ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ ⟨hOdNoZ _ _ (hSh _) (hSh _), hOdNoZ _ _ (hSh _) (hSh _), hOdNoZ _ _ (hSh _) (hSh _)⟩ ⟨rfl, rfl, rfl⟩
    | 1 => simp only [List.getD_cons_succ, List.getD_cons_zero, one_ne_zero, ↓reduceIte]; exact faceIso301_of_int D vRole odInt _ _ _ hc.2 (by rw [hO2]; simp only [Finset.mem_insert, Finset.mem_singleton, i2fC]; exact Or.inl rfl) (by rw [hc.1]; simp) (by rw [hO1]; simp) (Or.inl (hInt _)) (Or.inl (hInt _)) (Or.inl (hInt _)) rfl rfl rfl ⟨hCapBTy, hCapBTy, hCapBTy⟩ ⟨hSsoTy _, hCapATy, hSsoTy _⟩ ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ ⟨hOdNoZ _ _ (hSh _) (hSh _), hOdNoZ _ _ (hSh _) (hSh _), hOdNoZ _ _ (hSh _) (hSh _)⟩ ⟨rfl, rfl, rfl⟩
    | _ + 2 => omega

private theorem cap_step_len_eq {D : C30} {sk : Skel301}
    (P3 : Skel301D3Props sk 3) (hEarsEmpty : sk.ears = #[]) (hKpEq : sk.Kp = sk.K)
    (hI2fId : ∀ u < sk.K, sk.i2f.getD u 0 = u) (capIdx diag : Nat) (hCapLt : capIdx < sk.K)
    (w : List Nat) (hWLen : w.length = sk.K + 2)
    (ssoF : Fin (sk.K + 2) → D.Face)
    (oAAt oBAt : ∀ j : Fin (sk.K + 2), Fin (w.getD j.val 0) → Fin D.B)
    (fanF : ∀ j : Fin (sk.K + 2), Fin (w.getD j.val 0) → D.Face)
    (dddFace : Fin sk.dddEdgeNbrs.size → D.Face)
    (sddFace : (i : Fin sk.K) → Fin (sk.sddEdgeNbrs.getD i.val #[]).size → D.Face)
    (dssFace : Fin sk.K → D.Face) (capFaceA capFaceB : D.Face) (u : Nat) (hu : u < sk.K) :
    let K := sk.K; let M := K + 2; let hMPos : 0 < M := by omega
    let i2fC t := if t ≤ capIdx then t else t + 2
    let lkF (j : Fin M) : List D.Face :=
      ssoF j :: ((List.ofFn fun q : Fin (befEdgeCount (w.getD j.val 0)) => fanF j ⟨if w.getD j.val 0 = 1 then 0 else q.val + 1, bef_idx_lt q.isLt⟩) ++
        (List.ofFn fun q : Fin (aftEdgeCount (w.getD ((j.val + 1) % M) 0)) => fanF ⟨(j.val + 1) % M, Nat.mod_lt _ hMPos⟩ ⟨0, aft_pos_of_lt q.isLt⟩))
    let lkK (j : Fin M) : List (Fin D.B × Fin D.B) :=
      (List.ofFn fun q : Fin (befEdgeCount (w.getD j.val 0)) => let r : Fin (w.getD j.val 0) := ⟨if w.getD j.val 0 = 1 then 0 else q.val + 1, bef_idx_lt q.isLt⟩; (oAAt j r, oBAt j r)) ++
        (List.ofFn fun q : Fin (aftEdgeCount (w.getD ((j.val + 1) % M) 0)) => let r : Fin (w.getD ((j.val + 1) % M) 0) := ⟨0, aft_pos_of_lt q.isLt⟩; (oAAt ⟨(j.val + 1) % M, Nat.mod_lt _ hMPos⟩ r, oBAt ⟨(j.val + 1) % M, Nat.mod_lt _ hMPos⟩ r))
    let stepFC t := if ht : t < K then
      let sdd := List.ofFn fun j : Fin (sk.sddEdgeNbrs.getD t #[]).size => sddFace ⟨t, ht⟩ j
      let dss := [dssFace ⟨t, ht⟩]
      if t = capIdx then sdd ++ dss ++ [capFaceA, capFaceB] ++ lkF ⟨capIdx, by omega⟩ ++ lkF ⟨capIdx + 1, by omega⟩ ++ lkF ⟨capIdx + 2, by omega⟩
      else sdd ++ dss ++ lkF ⟨i2fC t, by dsimp [i2fC]; split_ifs <;> omega⟩
    else []
    let stepKC t := if ht : t < K then
      if t = capIdx then lkK ⟨capIdx, by omega⟩ ++ lkK ⟨capIdx + 1, by omega⟩ ++ lkK ⟨capIdx + 2, by omega⟩
      else lkK ⟨i2fC t, by dsimp [i2fC]; split_ifs <;> omega⟩
    else []
    let m0 (n : Nat) := List.replicate n (false, (0 : Int), (0 : Int))
    let dPair := let pCur := u % K; let pPrev := (pCur + K - 1) % K; let pNxt := (pCur + 1) % K
      let sc := k301LocalAt w (i2fC u); let sn := k301LocalAt w (i2fC ((u + 1) % K))
      if u == capIdx then capStepSymDescs sk 3 pPrev pCur pNxt sc (k301LocalAt w (capIdx + 1)) (k301LocalAt w (capIdx + 2)) sn diag
      else ordStepSymDescs sk 3 0 pPrev pCur pNxt sc sn (false, 0) (false, 0) (m0 (befEdgeCount sc.1)) (m0 (aftEdgeCount sn.1)) none
    let _ := dddFace
    (stepFC u).length = dPair.1.length ∧ (stepKC u).length = dPair.2.length := by
  intro K M hMPos i2fC lkF lkK stepFC stepKC m0 dPair _
  have hMod1 : (capIdx + 1) % M = capIdx + 1 := Nat.mod_eq_of_lt (by omega)
  have hMod2 : (capIdx + 1 + 1) % M = capIdx + 2 := Nat.mod_eq_of_lt (by omega)
  have hMod3 : i2fC ((capIdx + 1) % K) = (capIdx + 2 + 1) % M := by
    dsimp [i2fC]; by_cases c : capIdx + 1 < K
    · rw [Nat.mod_eq_of_lt c, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
    · rw [show capIdx + 1 = K by omega, Nat.mod_self, ite_eq_left (Nat.zero_le _), show capIdx + 2 + 1 = M by omega, Nat.mod_self]
  have hModN (hnc : u ≠ capIdx) : i2fC ((u + 1) % K) = (i2fC u + 1) % M := by
    dsimp [i2fC]; by_cases h1 : u < capIdx
    · rw [Nat.mod_eq_of_lt (by omega : u + 1 < K), ite_eq_left (by omega), ite_eq_left (by omega), Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right (by omega : ¬ u ≤ capIdx)]
      by_cases h3 : u + 1 < K
      · rw [Nat.mod_eq_of_lt h3, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
      · rw [show u + 1 = K by omega, Nat.mod_self, ite_eq_left (Nat.zero_le _), show u + 2 + 1 = M by omega, Nat.mod_self]
  constructor
  · dsimp [stepFC, lkF, dPair]; rw [dite_eq_left hu]
    by_cases hC : u = capIdx
    · subst hC; dsimp only [capStepSymDescs]
      simp only [↓reduceIte, beq_self_eq_true, sddSymDescs, linkSymDescs, linkRunDescs,
        List.length_append, List.length_cons, List.length_nil, List.length_ofFn, List.length_map,
        List.length_zipIdx, List.length_zip, linkBefDesc_len, linkAftDesc_len, List.length_replicate,
        min_self, k301LocalAt_fst, hMod1, hMod2, Array.length_toList, i2fC, le_refl]
      rw [show u % sk.K = u from Nat.mod_eq_of_lt hu,
        show (if (u + 1) % sk.K ≤ u then (u + 1) % sk.K else (u + 1) % sk.K + 2) = (u + 2 + 1) % M from hMod3]
      cases (diag == 0) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
    · have hBeq : (u == capIdx) = false := beq_eq_false_iff_ne.mpr hC
      simp only [hC, ↓reduceIte, hBeq, Bool.false_eq_true]
      dsimp only [ordStepSymDescs]
      have hEFu : (mkSkelMeta301 sk 3).earFu.contains u = false :=
        Bool.eq_false_iff.mpr fun h => by
          have := (ear_mem_iff (sk := sk) (m := 3) u).1.mp h; simp [hEarsEmpty] at this
      have hEFm : (mkSkelMeta301 sk 3).earFm.contains u = false :=
        Bool.eq_false_iff.mpr fun h => by
          have := (ear_mem_iff (sk := sk) (m := 3) u).2.1.mp h; simp [hEarsEmpty] at this
      have hDss := (dssAtFull_spec P3).1 u (hKpEq ▸ hu); rw [hI2fId u hu] at hDss
      rw [show u % K = u from Nat.mod_eq_of_lt hu, hEFu, hEFm, hDss]
      simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, sddSymDescs, linkSymDescs, linkRunDescs,
        List.length_append, List.length_cons, List.length_nil, List.length_ofFn, List.length_map,
        List.length_zipIdx, List.length_zip, linkBefDesc_len, linkAftDesc_len, List.length_replicate,
        min_self, k301LocalAt_fst, Array.length_toList, m0]
      rw [hModN hC]; simp only [Nat.add_zero]
  · dsimp [stepKC, lkK, dPair]; rw [dite_eq_left hu]
    by_cases hC : u = capIdx
    · subst hC; dsimp only [capStepSymDescs]
      simp only [↓reduceIte, beq_self_eq_true, linkSymDescs, linkRunDescs,
        List.length_append, List.length_ofFn, List.length_map, List.length_zipIdx, List.length_zip,
        linkBefDesc_len, linkAftDesc_len, List.length_replicate, min_self, k301LocalAt_fst, hMod1, hMod2, i2fC, le_refl]
      rw [show (if (u + 1) % sk.K ≤ u then (u + 1) % sk.K else (u + 1) % sk.K + 2) = (u + 2 + 1) % M from hMod3]
    · have hBeq : (u == capIdx) = false := beq_eq_false_iff_ne.mpr hC
      simp only [hC, ↓reduceIte, hBeq, Bool.false_eq_true]
      dsimp only [ordStepSymDescs]
      simp only [linkSymDescs, linkRunDescs,
        List.length_append, List.length_ofFn, List.length_map, List.length_zipIdx, List.length_zip,
        linkBefDesc_len, linkAftDesc_len, List.length_replicate, min_self, k301LocalAt_fst, m0]
      rw [hModN hC]

private theorem getD_append_lt {α : Type*} (l1 l2 : List α) (d : α) (i : Nat) (h : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  rw [List.getD_eq_getElem _ d (by rw [List.length_append]; omega), List.getElem_append_left h, ← List.getD_eq_getElem _ d h]

private theorem getD_append_ge {α : Type*} (l1 l2 : List α) (d : α) (i : Nat) (h : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  by_cases hl : i < (l1 ++ l2).length
  · rw [List.getD_eq_getElem _ d hl, List.getElem_append_right h, ← List.getD_eq_getElem _ d (by rw [List.length_append] at hl; omega)]
  · rw [List.getD_eq_default _ d (by omega), List.getD_eq_default _ d (by rw [List.length_append] at hl; omega)]

private theorem cap_vsi_eq (meta_ : SkelMeta301) (K capIdx diag : Nat) (w : List Nat) :
    let i2fC t := if t ≤ capIdx then t else t + 2
    let iC j := if j < capIdx then j else if j = capIdx then capIdx else if j = capIdx + 1 then 0 else if j = capIdx + 2 then capIdx else j - 2
    let vsi j := if j = capIdx + 1 then meta_.svCap 1 (w.getD j 0) diag
      else if j = capIdx + 2 then meta_.svCap 2 (w.getD j 0) diag else meta_.sv (iC j) (w.getD j 0)
    (∀ t < K, vsi (i2fC t) = meta_.sv t (w.getD (i2fC t) 0)) ∧
    vsi (capIdx + 1) = meta_.svCap 1 (w.getD (capIdx + 1) 0) diag ∧
    vsi (capIdx + 2) = meta_.svCap 2 (w.getD (capIdx + 2) 0) diag := by
  intro i2fC iC vsi
  refine ⟨fun t ht => ?_, by dsimp [vsi]; simp, by dsimp [vsi]; simp only [show capIdx + 2 ≠ capIdx + 1 by omega, ↓reduceIte]⟩
  dsimp only [vsi, iC, i2fC]
  by_cases h : t ≤ capIdx
  · simp only [h, show ¬(t = capIdx + 1) by omega, show ¬(t = capIdx + 2) by omega, ↓reduceIte]
    by_cases hlt : t < capIdx
    · simp only [hlt, ↓reduceIte]
    · simp only [show t = capIdx by omega, lt_irrefl, ↓reduceIte]
  · simp only [h, show ¬(t + 2 = capIdx + 1) by omega, show ¬(t + 2 = capIdx + 2) by omega,
      show ¬(t + 2 < capIdx) by omega, show ¬(t + 2 = capIdx) by omega, ↓reduceIte, Nat.add_sub_cancel]

private theorem linkSymDescs_len0 (meta_ : SkelMeta301) (gMode iPrev iCur iNxt : Nat)
    (vsi vsn : V301) (sc sn : Nat × Nat) (ftIn : Nat)
    (isCapPrev isCapCur isCapNxt : Bool) (capOLPos capORPos capSideCur capSideNxt : Int)
    (hasPrev hasCur hasNxt : Bool) :
    let d := linkSymDescs meta_ 0 gMode iPrev iCur iNxt vsi vsn sc sn ftIn isCapPrev isCapCur isCapNxt capOLPos capORPos capSideCur capSideNxt hasPrev hasCur hasNxt (false, 0) (false, 0) (List.replicate (befEdgeCount sc.1) (false, (0 : Int), (0 : Int))) (List.replicate (aftEdgeCount sn.1) (false, (0 : Int), (0 : Int)))
    d.1.length = 1 + befEdgeCount sc.1 + aftEdgeCount sn.1 ∧
    d.2.length = befEdgeCount sc.1 + aftEdgeCount sn.1 := by
  simp [linkSymDescs, linkRunDescs, linkBefDesc_len, linkAftDesc_len]
  omega

private theorem getD_append3_rel {α β : Type} (da : α) (db : β) (P : α → β → Prop)
    (a0 a1 a2 : List α) (b0 b1 b2 : List β)
    (hs0 : b0.length = a0.length) (hs1 : b1.length = a1.length)
    (h0 : ∀ q < a0.length, P (a0.getD q da) (b0.getD q db))
    (h1 : ∀ q < a1.length, P (a1.getD q da) (b1.getD q db))
    (h2 : ∀ q < a2.length, P (a2.getD q da) (b2.getD q db))
    (r : Nat) (hr : r < a0.length + a1.length + a2.length) :
    P ((a0 ++ a1 ++ a2).getD r da) ((b0 ++ b1 ++ b2).getD r db) := by
  by_cases c0 : r < a0.length
  · rw [getD_append_lt _ _ da r (by rw [List.length_append]; omega), getD_append_lt _ _ da r c0,
      getD_append_lt _ _ db r (by rw [List.length_append, hs0, hs1]; omega), getD_append_lt _ _ db r (hs0 ▸ c0)]
    exact h0 r c0
  · by_cases c1 : r < a0.length + a1.length
    · rw [getD_append_lt _ _ da r (by rw [List.length_append]; omega), getD_append_ge _ _ da r (by omega),
        getD_append_lt _ _ db r (by rw [List.length_append, hs0, hs1]; omega), getD_append_ge _ _ db r (by omega), hs0]
      exact h1 (r - a0.length) (by omega)
    · rw [getD_append_ge _ _ da r (by rw [List.length_append]; omega),
        getD_append_ge _ _ db r (by rw [List.length_append, hs0, hs1]; omega), List.length_append, List.length_append, hs0, hs1]
      exact h2 (r - (a0.length + a1.length)) (by omega)

private theorem getD_append6_rel {α β : Type} (da : α) (db : β) (P : α → β → Prop)
    (a0 a1 a2 a3 a4 a5 : List α) (b0 b1 b2 b3 b4 b5 : List β)
    (hs0 : b0.length = a0.length) (hs1 : b1.length = a1.length)
    (hs2 : b2.length = a2.length) (hs3 : b3.length = a3.length) (hs4 : b4.length = a4.length)
    (h0 : ∀ q < a0.length, P (a0.getD q da) (b0.getD q db))
    (h1 : ∀ q < a1.length, P (a1.getD q da) (b1.getD q db))
    (h2 : ∀ q < a2.length, P (a2.getD q da) (b2.getD q db))
    (h3 : ∀ q < a3.length, P (a3.getD q da) (b3.getD q db))
    (h4 : ∀ q < a4.length, P (a4.getD q da) (b4.getD q db))
    (h5 : ∀ q < a5.length, P (a5.getD q da) (b5.getD q db))
    (r : Nat) (hr : r < a0.length + a1.length + a2.length + a3.length + a4.length + a5.length) :
    P ((a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5).getD r da) ((b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5).getD r db) := by
  have h12 : (b0 ++ b1 ++ b2).length = (a0 ++ a1 ++ a2).length := by simp [hs0, hs1, hs2]
  have hr' : r < (a0 ++ a1 ++ a2).length + a3.length + (a4 ++ a5).length := by simp; omega
  have hA : a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 = (a0 ++ a1 ++ a2) ++ a3 ++ (a4 ++ a5) := by simp [List.append_assoc]
  have hB : b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 = (b0 ++ b1 ++ b2) ++ b3 ++ (b4 ++ b5) := by simp [List.append_assoc]
  rw [hA, hB]
  refine getD_append3_rel da db P (a0 ++ a1 ++ a2) a3 (a4 ++ a5) (b0 ++ b1 ++ b2) b3 (b4 ++ b5) h12 hs3
    (fun q hq => getD_append3_rel da db P a0 a1 a2 b0 b1 b2 hs0 hs1 h0 h1 h2 q (by simp at hq; omega))
    h3
    (fun q hq => by
      by_cases c : q < a4.length
      · rw [getD_append_lt _ _ da q c, getD_append_lt _ _ db q (hs4 ▸ c)]; exact h4 q c
      · rw [getD_append_ge _ _ da q (by omega), getD_append_ge _ _ db q (by omega), hs4]
        exact h5 (q - a4.length) (by simp at hq; omega))
    r hr'

private theorem cap_ord_idx (K capIdx t : Nat) (ht : t < K) (hC : t ≠ capIdx) (hCapLt : capIdx < K) :
    let M := K + 2
    let i2fC x := if x ≤ capIdx then x else x + 2
    let iP j := if j < capIdx then (j + K - 1) % K else if j = capIdx then (capIdx + K - 1) % K else if j = capIdx + 1 then capIdx else if j = capIdx + 2 then 0 else ((j - 2) + K - 1) % K
    let iC j := if j < capIdx then j else if j = capIdx then capIdx else if j = capIdx + 1 then 0 else if j = capIdx + 2 then capIdx else j - 2
    let iN j := if j < capIdx then (j + 1) % K else if j = capIdx then 0 else if j = capIdx + 1 then 0 else if j = capIdx + 2 then (capIdx + 1) % K else ((j - 2) + 1) % K
    i2fC ((t + 1) % K) = (i2fC t + 1) % M ∧ iP (i2fC t) = (t + K - 1) % K ∧ iC (i2fC t) = t ∧ iN (i2fC t) = (t + 1) % K ∧ i2fC t ≠ capIdx ∧ i2fC t ≠ capIdx + 1 ∧ i2fC t ≠ capIdx + 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; by_cases h1 : t < capIdx
    · rw [Nat.mod_eq_of_lt (by omega : t + 1 < K), ite_eq_left (by omega), ite_eq_left (by omega), Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right (by omega : ¬ t ≤ capIdx)]
      by_cases h3 : t + 1 < K
      · rw [Nat.mod_eq_of_lt h3, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
      · rw [show t + 1 = K by omega, Nat.mod_self, ite_eq_left (Nat.zero_le _), show t + 2 + 1 = K + 2 by omega, Nat.mod_self]
  · dsimp only; by_cases h1 : t < capIdx
    · simp only [show t ≤ capIdx by omega, h1, ↓reduceIte]
    · simp only [show ¬(t ≤ capIdx) by omega, show ¬(t + 2 < capIdx) by omega, show t + 2 ≠ capIdx by omega, show t + 2 ≠ capIdx + 1 by omega, show t + 2 ≠ capIdx + 2 by omega, ↓reduceIte, Nat.add_sub_cancel]
  · dsimp only; by_cases h1 : t < capIdx
    · simp only [show t ≤ capIdx by omega, h1, ↓reduceIte]
    · simp only [show ¬(t ≤ capIdx) by omega, show ¬(t + 2 < capIdx) by omega, show t + 2 ≠ capIdx by omega, show t + 2 ≠ capIdx + 1 by omega, show t + 2 ≠ capIdx + 2 by omega, ↓reduceIte, Nat.add_sub_cancel]
  · dsimp only; by_cases h1 : t < capIdx
    · simp only [show t ≤ capIdx by omega, h1, ↓reduceIte]
    · simp only [show ¬(t ≤ capIdx) by omega, show ¬(t + 2 < capIdx) by omega, show t + 2 ≠ capIdx by omega, show t + 2 ≠ capIdx + 1 by omega, show t + 2 ≠ capIdx + 2 by omega, ↓reduceIte, Nat.add_sub_cancel]
  · dsimp only; split_ifs <;> omega
  · dsimp only; split_ifs <;> omega
  · dsimp only; split_ifs <;> omega

private noncomputable def cap_pack {D : C30} {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}

    {hClean : oooBoundaryEdges D = ∅} {sk : Skel301} {hKFull : shellCount D = sk.K + 2}
    {shift capIdx diag : Nat} {hWF : checkSkel301D3WF sk 3 = true}
    (align : D3CapGeomAlign D hT ha0 sk hKFull shift capIdx diag hWF)
    (P3 : Skel301D3Props sk 3) (hKPos : 0 < sk.K) (hKpEq : sk.Kp = sk.K) (hI2fId : ∀ u < sk.K, sk.i2f.getD u 0 = u)
    (w : List Nat) (hWLen : w.length = sk.K + 2) (hWSum : w.sum = D.B)
    (sRing : Fin (sk.K + 2) → Fin D.m) (hSRingEq : ∀ j, sRing j = cRing D hT ha0 hKFull shift j)
    (ssoF : Fin (sk.K + 2) → D.Face) (hSsoInj : Function.Injective ssoF)
    (oAAt oBAt : ∀ j : Fin (sk.K + 2), Fin (w.getD j.val 0) → Fin D.B)
    (fanF : ∀ j : Fin (sk.K + 2), Fin (w.getD j.val 0) → D.Face)
    (hFanEq : ∀ j r, fanF j r = boundaryEdgeFace D (oAAt j r))
    (hOAInj : ∀ (j1 j2 : Fin (sk.K + 2)) (r1 : Fin (w.getD j1.val 0)) (r2 : Fin (w.getD j2.val 0)), oAAt j1 r1 = oAAt j2 r2 → j1 = j2 ∧ r1.val = r2.val)
    (vRole : Fin D.m → V301) (odInt : Fin D.m × Fin D.m → Int)
    (hOdAnti : ∀ e : Fin D.m × Fin D.m, odInt e.swap = -odInt e)
    (hDR : ∀ dj : Fin sk.d, vRole (align.deepBij dj).val = (mkSkelMeta301 sk 3).dv.getD dj.val default)
    (hCoreShell : ∀ t : Fin sk.K, vRole (cRing D hT ha0 hKFull shift ⟨if t.val ≤ capIdx then t.val else t.val + 2, by have := t.isLt; split_ifs <;> omega⟩) =
      (mkSkelMeta301 sk 3).sv t.val (w.getD (if t.val ≤ capIdx then t.val else t.val + 2) 0))
    (hTipA : vRole (cRing D hT ha0 hKFull shift ⟨capIdx + 1, by have := align.hCapLt; omega⟩) = (mkSkelMeta301 sk 3).svCap 1 (w.getD (capIdx + 1) 0) diag)
    (hTipB : vRole (cRing D hT ha0 hKFull shift ⟨capIdx + 2, by have := align.hCapLt; omega⟩) = (mkSkelMeta301 sk 3).svCap 2 (w.getD (capIdx + 2) 0) diag)
    (hDddIso : ∀ j : Fin sk.dddEdgeNbrs.size, FaceIso301 D vRole odInt (fun _ => 0) (fun _ => 0) none (align.dddFace j) ((dddSymDescs (mkSkelMeta301 sk 3) sk).getD j.val default))
    (hSddIso : ∀ (i : Fin sk.K) (j : Fin (sk.sddEdgeNbrs.getD i.val #[]).size),
      FaceIso301 D vRole odInt (fun _ => 0) (fun _ => 0) none (align.sddFace i j)
        ((sddSymDescs (mkSkelMeta301 sk 3) sk i.val ((mkSkelMeta301 sk 3).sv i.val (w.getD (if i.val ≤ capIdx then i.val else i.val + 2) 0))).getD j.val default))
    (hDssIso : ∀ u : Fin sk.Kp, FaceIso301 D vRole odInt (fun _ => 0) (fun _ => 0) none (align.dssFace ⟨u.val, hKpEq ▸ u.isLt⟩)
      (dssSymDesc (mkSkelMeta301 sk 3) sk u.val
        ((mkSkelMeta301 sk 3).sv (sk.i2f.getD u.val 0 % sk.K) (w.getD (if sk.i2f.getD u.val 0 % sk.K ≤ capIdx then sk.i2f.getD u.val 0 % sk.K else sk.i2f.getD u.val 0 % sk.K + 2) 0))
        ((mkSkelMeta301 sk 3).sv (sk.i2f.getD ((u.val + 1) % sk.Kp) 0 % sk.K) (w.getD (if sk.i2f.getD ((u.val + 1) % sk.Kp) 0 % sk.K ≤ capIdx then sk.i2f.getD ((u.val + 1) % sk.Kp) 0 % sk.K else sk.i2f.getD ((u.val + 1) % sk.Kp) 0 % sk.K + 2) 0))
        (if u.val = capIdx then 6 else 5)))
    (hCapFIso : ∀ q, q < 2 →
      let K := sk.K; let hCapLt := align.hCapLt; let i2fC t := if t ≤ capIdx then t else t + 2
      let sI := sRing ⟨capIdx, by omega⟩; let sA := sRing ⟨capIdx + 1, by omega⟩; let sB := sRing ⟨capIdx + 2, by omega⟩
      let sN := sRing ⟨i2fC ((capIdx + 1) % K), by dsimp [i2fC, K]; have := Nat.mod_lt (capIdx + 1) hKPos; split_ifs <;> omega⟩
      let d := (if diag == 0 then
          [⟨vRole sI, vRole sB, vRole sN, 6, 5, vRole sB, vRole sN, 0, false, 0, 0, 6, 2, vRole sN, vRole sI, 0, 6, 6, vRole sI, vRole sB, 0⟩,
           ⟨vRole sI, vRole sA, vRole sB, 6, 5, vRole sA, vRole sB, 0, false, 0, 0, 6, 6, vRole sB, vRole sI, 0, 6, 5, vRole sI, vRole sA, 0⟩]
        else
          [⟨vRole sI, vRole sA, vRole sN, 6, 6, vRole sA, vRole sN, 0, false, 0, 0, 6, 2, vRole sN, vRole sI, 0, 6, 5, vRole sI, vRole sA, 0⟩,
           ⟨vRole sA, vRole sB, vRole sN, 6, 5, vRole sB, vRole sN, 0, false, 0, 0, 6, 6, vRole sN, vRole sA, 0, 6, 5, vRole sA, vRole sB, 0⟩] : List SymFaceDesc)
      FaceIso301 D vRole odInt (fun _ => 0) (fun _ => 0) none (if q = 0 then align.capFaceA else align.capFaceB) (d.getD q default))
    (hLkFIso : ∀ (j : Fin (sk.K + 2)) q (hq : q < 1 + befEdgeCount (w.getD j.val 0) + aftEdgeCount (w.getD ((j.val + 1) % (sk.K + 2)) 0)),
      let K := sk.K; let M := K + 2; let hMPos : 0 < M := by omega
      let iP (j : Nat) := if j < capIdx then (j + K - 1) % K else if j = capIdx then (capIdx + K - 1) % K else if j = capIdx + 1 then capIdx else if j = capIdx + 2 then 0 else ((j - 2) + K - 1) % K
      let iC (j : Nat) := if j < capIdx then j else if j = capIdx then capIdx else if j = capIdx + 1 then 0 else if j = capIdx + 2 then capIdx else j - 2
      let iN (j : Nat) := if j < capIdx then (j + 1) % K else if j = capIdx then 0 else if j = capIdx + 1 then 0 else if j = capIdx + 2 then (capIdx + 1) % K else ((j - 2) + 1) % K
      let cP (j : Nat) := decide (j = capIdx + 2)
      let cC (j : Nat) := decide (j = capIdx + 1 ∨ j = capIdx + 2)
      let cN (j : Nat) := decide (j = capIdx ∨ j = capIdx + 1)
      let oL (j : Nat) : Int := if j = capIdx + 1 then 1 else if j = capIdx + 2 then 2 else 0
      let oR (j : Nat) : Int := if j = capIdx then 1 else if j = capIdx + 1 then 2 else if j = capIdx + 2 then 3 else 0
      let cSc (j : Nat) : Int := if j = capIdx + 1 then 1 else if j = capIdx + 2 then 2 else 0
      let cSn (j : Nat) : Int := if j = capIdx then 1 else if j = capIdx + 1 then 2 else 0
      let hP (j : Nat) := decide (j ≠ capIdx + 2)
      let hC (j : Nat) := decide (j ≠ capIdx + 1)
      let hN (j : Nat) := decide (j ≠ capIdx ∧ j ≠ capIdx + 1)
      let vsiAt (j : Fin M) : V301 :=
        if j.val = capIdx + 1 then (mkSkelMeta301 sk 3).svCap 1 (w.getD j.val 0) diag
        else if j.val = capIdx + 2 then (mkSkelMeta301 sk 3).svCap 2 (w.getD j.val 0) diag
        else (mkSkelMeta301 sk 3).sv (iC j.val) (w.getD j.val 0)
      let ftIn (j : Fin M) : Nat := if j.val = capIdx ∨ j.val = capIdx + 1 ∨ j.val = capIdx + 2 then 6 else 2
      let jN : Fin M := ⟨(j.val + 1) % M, Nat.mod_lt _ hMPos⟩
      let lkF := ssoF j :: ((List.ofFn fun q : Fin (befEdgeCount (w.getD j.val 0)) => fanF j ⟨if w.getD j.val 0 = 1 then 0 else q.val + 1, bef_idx_lt q.isLt⟩) ++
        (List.ofFn fun q : Fin (aftEdgeCount (w.getD ((j.val + 1) % M) 0)) => fanF jN ⟨0, aft_pos_of_lt q.isLt⟩))
      let d := linkSymDescs (mkSkelMeta301 sk 3) 0 3 (iP j.val) (iC j.val) (iN j.val) (vsiAt j) (vsiAt jN)
        (k301LocalAt w j.val) (k301LocalAt w jN.val) (ftIn j) (cP j.val) (cC j.val) (cN j.val) (oL j.val) (oR j.val) (cSc j.val) (cSn j.val)
        (hP j.val) (hC j.val) (hN j.val) (false, 0) (false, 0)
        (List.replicate (befEdgeCount (w.getD j.val 0)) (false, 0, 0))
        (List.replicate (aftEdgeCount (w.getD ((j.val + 1) % M) 0)) (false, 0, 0))
      FaceIso301 D vRole odInt (fun _ => 0) (fun _ => 0) none (lkF[q]'(by dsimp [lkF]; simp only [List.length_append, List.length_ofFn]; dsimp only [K, M]; omega)) (d.1.getD q default))
    (hLkBIso : ∀ (j : Fin (sk.K + 2)) q (hq : q < befEdgeCount (w.getD j.val 0) + aftEdgeCount (w.getD ((j.val + 1) % (sk.K + 2)) 0)),
      let K := sk.K; let M := K + 2; let hMPos : 0 < M := by omega
      let iP (j : Nat) := if j < capIdx then (j + K - 1) % K else if j = capIdx then (capIdx + K - 1) % K else if j = capIdx + 1 then capIdx else if j = capIdx + 2 then 0 else ((j - 2) + K - 1) % K
      let iC (j : Nat) := if j < capIdx then j else if j = capIdx then capIdx else if j = capIdx + 1 then 0 else if j = capIdx + 2 then capIdx else j - 2
      let iN (j : Nat) := if j < capIdx then (j + 1) % K else if j = capIdx then 0 else if j = capIdx + 1 then 0 else if j = capIdx + 2 then (capIdx + 1) % K else ((j - 2) + 1) % K
      let cP (j : Nat) := decide (j = capIdx + 2)
      let cC (j : Nat) := decide (j = capIdx + 1 ∨ j = capIdx + 2)
      let cN (j : Nat) := decide (j = capIdx ∨ j = capIdx + 1)
      let oL (j : Nat) : Int := if j = capIdx + 1 then 1 else if j = capIdx + 2 then 2 else 0
      let oR (j : Nat) : Int := if j = capIdx then 1 else if j = capIdx + 1 then 2 else if j = capIdx + 2 then 3 else 0
      let cSc (j : Nat) : Int := if j = capIdx + 1 then 1 else if j = capIdx + 2 then 2 else 0
      let cSn (j : Nat) : Int := if j = capIdx then 1 else if j = capIdx + 1 then 2 else 0
      let hP (j : Nat) := decide (j ≠ capIdx + 2)
      let hC (j : Nat) := decide (j ≠ capIdx + 1)
      let hN (j : Nat) := decide (j ≠ capIdx ∧ j ≠ capIdx + 1)
      let vsiAt (j : Fin M) : V301 :=
        if j.val = capIdx + 1 then (mkSkelMeta301 sk 3).svCap 1 (w.getD j.val 0) diag
        else if j.val = capIdx + 2 then (mkSkelMeta301 sk 3).svCap 2 (w.getD j.val 0) diag
        else (mkSkelMeta301 sk 3).sv (iC j.val) (w.getD j.val 0)
      let ftIn (j : Fin M) : Nat := if j.val = capIdx ∨ j.val = capIdx + 1 ∨ j.val = capIdx + 2 then 6 else 2
      let jN : Fin M := ⟨(j.val + 1) % M, Nat.mod_lt _ hMPos⟩
      let lkK : List (Fin D.B × Fin D.B) :=
        (List.ofFn fun q : Fin (befEdgeCount (w.getD j.val 0)) => let r : Fin (w.getD j.val 0) := ⟨if w.getD j.val 0 = 1 then 0 else q.val + 1, bef_idx_lt q.isLt⟩; (oAAt j r, oBAt j r)) ++
        (List.ofFn fun q : Fin (aftEdgeCount (w.getD ((j.val + 1) % M) 0)) => let r : Fin (w.getD ((j.val + 1) % M) 0) := ⟨0, aft_pos_of_lt q.isLt⟩; (oAAt jN r, oBAt jN r))
      let d := linkSymDescs (mkSkelMeta301 sk 3) 0 3 (iP j.val) (iC j.val) (iN j.val) (vsiAt j) (vsiAt jN)
        (k301LocalAt w j.val) (k301LocalAt w jN.val) (ftIn j) (cP j.val) (cC j.val) (cN j.val) (oL j.val) (oR j.val) (cSc j.val) (cSn j.val)
        (hP j.val) (hC j.val) (hN j.val) (false, 0) (false, 0)
        (List.replicate (befEdgeCount (w.getD j.val 0)) (false, 0, 0))
        (List.replicate (aftEdgeCount (w.getD ((j.val + 1) % M) 0)) (false, 0, 0))
      let e := lkK[q]'(by dsimp [lkK]; simp only [List.length_append, List.length_ofFn]; exact hq)
      d.2.getD q default = ⟨vRole (D.boundary.owner e.1), vRole (D.boundary.owner e.2), false, 0, 0⟩ ∧ e.2 = D.boundary.next e.1)
    (hDddTy : ∀ j, canonFaceType301 D (align.dddFace j) = 1)
    (hSddTy : ∀ i j, canonFaceType301 D (align.sddFace i j) = 3)
    (hDssTy : ∀ u, canonFaceType301 D (align.dssFace u) = 2)
    (hSsoTy : ∀ j, canonFaceType301 D (ssoF j) = 5)
    (hFanTy : ∀ j r, canonFaceType301 D (fanF j r) = 4)
    (hCapATy : canonFaceType301 D align.capFaceA = 6) (hCapBTy : canonFaceType301 D align.capFaceB = 6)
    (hwEq : w = canonicalDihedralWord D hT ha0 hKFull shift false) :
    CapSkel301Iso D hT ha0 sk 3 hKFull shift false capIdx diag := by
  let K := sk.K; let M := K + 2; have hMPos : 0 < M := by omega
  have hCapLt : capIdx < K := align.hCapLt
  let meta_ := mkSkelMeta301 sk 3
  let i2fC t := if t ≤ capIdx then t else t + 2
  let lkF (j : Fin M) : List D.Face :=
    ssoF j :: ((List.ofFn fun q : Fin (befEdgeCount (w.getD j.val 0)) => fanF j ⟨if w.getD j.val 0 = 1 then 0 else q.val + 1, bef_idx_lt q.isLt⟩) ++
      (List.ofFn fun q : Fin (aftEdgeCount (w.getD ((j.val + 1) % M) 0)) => fanF ⟨(j.val + 1) % M, Nat.mod_lt _ hMPos⟩ ⟨0, aft_pos_of_lt q.isLt⟩))
  let lkK (j : Fin M) : List (Fin D.B × Fin D.B) :=
    (List.ofFn fun q : Fin (befEdgeCount (w.getD j.val 0)) => let r : Fin (w.getD j.val 0) := ⟨if w.getD j.val 0 = 1 then 0 else q.val + 1, bef_idx_lt q.isLt⟩; (oAAt j r, oBAt j r)) ++
      (List.ofFn fun q : Fin (aftEdgeCount (w.getD ((j.val + 1) % M) 0)) => let r : Fin (w.getD ((j.val + 1) % M) 0) := ⟨0, aft_pos_of_lt q.isLt⟩; (oAAt ⟨(j.val + 1) % M, Nat.mod_lt _ hMPos⟩ r, oBAt ⟨(j.val + 1) % M, Nat.mod_lt _ hMPos⟩ r))
  let stepFC t := if ht : t < K then
    let sdd := List.ofFn fun j : Fin (sk.sddEdgeNbrs.getD t #[]).size => align.sddFace ⟨t, ht⟩ j
    let dss := [align.dssFace ⟨t, ht⟩]
    if t = capIdx then sdd ++ dss ++ [align.capFaceA, align.capFaceB] ++ lkF ⟨capIdx, by omega⟩ ++ lkF ⟨capIdx + 1, by omega⟩ ++ lkF ⟨capIdx + 2, by omega⟩
    else sdd ++ dss ++ lkF ⟨i2fC t, by dsimp [i2fC]; split_ifs <;> omega⟩
  else []
  let stepKC t := if ht : t < K then
    if t = capIdx then lkK ⟨capIdx, by omega⟩ ++ lkK ⟨capIdx + 1, by omega⟩ ++ lkK ⟨capIdx + 2, by omega⟩
    else lkK ⟨i2fC t, by dsimp [i2fC]; split_ifs <;> omega⟩
  else []
  let fList := List.ofFn align.dddFace ++ (List.range K).flatMap stepFC
  let kList := (List.range K).flatMap stepKC
  have hDeepC : deepCount D = sk.d := by
    rw [deepCount, ← Fintype.card_coe]
    exact (Fintype.card_congr align.deepBij).symm.trans (Fintype.card_fin sk.d)
  have ⟨hFLenEq, hKLenEq, hFCard, hKCard, hFNodup, hKNodup⟩ := cap_counts_nodup P3 hClean align.hEarsEmpty hKpEq hI2fId hKFull capIdx diag hCapLt hDeepC w hWLen hWSum ssoF hSsoInj oAAt oBAt fanF hFanEq hOAInj align.dddFace align.hDDD_eq (fun a b _ => Fin.ext (by have := P3.hDDDLe; omega)) align.sddFace align.hSDD_inj align.dssFace align.hDSS_inj align.capFaceA align.capFaceB align.hCap_ne hDddTy hSddTy hDssTy hSsoTy hFanTy hCapATy hCapBTy
  have hStepLen u hu := cap_step_len_eq P3 align.hEarsEmpty hKpEq hI2fId capIdx diag hCapLt w hWLen ssoF oAAt oBAt fanF align.dddFace align.sddFace align.dssFace align.capFaceA align.capFaceB u hu
  let m0 (n : Nat) := List.replicate n (false, (0 : Int), (0 : Int))
  let stepPair (t : Nat) :=
    let pCur := t % K; let pPrev := (pCur + K - 1) % K; let pNxt := (pCur + 1) % K
    let sc := k301LocalAt w (i2fC t); let sn := k301LocalAt w (i2fC ((t + 1) % K))
    if t == capIdx then capStepSymDescs sk 3 pPrev pCur pNxt sc (k301LocalAt w (capIdx + 1)) (k301LocalAt w (capIdx + 2)) sn diag
    else ordStepSymDescs sk 3 0 pPrev pCur pNxt sc sn (false, 0) (false, 0) (m0 (befEdgeCount sc.1)) (m0 (aftEdgeCount sn.1)) none
  have hCycEq : capCycleSymDescs sk 3 w capIdx diag = (dddSymDescs meta_ sk ++ (List.range K).flatMap (fun t => (stepPair t).1), (List.range K).flatMap (fun t => (stepPair t).2)) := rfl
  let faceBij := Equiv.symm (Equiv.ofBijective (fun i : Fin (capCycleSymDescs sk 3 w capIdx diag).1.length => fList[i.val]'(hFLenEq.symm ▸ i.isLt))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h => Fin.ext (Fin.mk.inj (List.nodup_iff_injective_getElem.mp hFNodup (a₁ := ⟨a.val, hFLenEq.symm ▸ a.isLt⟩) (a₂ := ⟨b.val, hFLenEq.symm ▸ b.isLt⟩) h)), by rw [Fintype.card_fin, ← hFLenEq, hFCard]⟩))
  let bndBij := Equiv.symm (Equiv.ofBijective (fun i : Fin (capCycleSymDescs sk 3 w capIdx diag).2.length => (kList[i.val]'(hKLenEq.symm ▸ i.isLt)).1)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h => Fin.ext (Fin.mk.inj (List.nodup_iff_injective_getElem.mp hKNodup (a₁ := ⟨a.val, by rw [List.length_map, hKLenEq]; exact a.isLt⟩) (a₂ := ⟨b.val, by rw [List.length_map, hKLenEq]; exact b.isLt⟩) (by simpa only [List.getElem_map] using h))), by rw [Fintype.card_fin, ← hKLenEq, hKCard]⟩))
  let eF : Fin (capCycleSymDescs sk 3 w capIdx diag).1.length ≃ Fin (capCycleSymDescs sk 3 (canonicalDihedralWord D hT ha0 hKFull shift false) capIdx diag).1.length :=
    Equiv.cast (congrArg (fun x => Fin (capCycleSymDescs sk 3 x capIdx diag).1.length) hwEq)
  let eB : Fin (capCycleSymDescs sk 3 w capIdx diag).2.length ≃ Fin (capCycleSymDescs sk 3 (canonicalDihedralWord D hT ha0 hKFull shift false) capIdx diag).2.length :=
    Equiv.cast (congrArg (fun x => Fin (capCycleSymDescs sk 3 x capIdx diag).2.length) hwEq)
  exact {
    vRole := vRole, odInt := odInt, hOdAnti := hOdAnti, deepBij := align.deepBij, hDeepRole := hDR,
    hCoreShellRole := fun t => by rw [← hwEq]; exact hCoreShell t,
    hTipARole := fun _ => by rw [← hwEq]; exact hTipA,
    hTipBRole := fun _ => by rw [← hwEq]; exact hTipB,
    faceBij := faceBij.trans eF, bndBij := bndBij.trans eB,
    hFaceIso := fun f => by
      have hInv := faceBij.symm_apply_apply f
      set q := (faceBij f).val; have hq : q < fList.length := hFLenEq.symm ▸ (faceBij f).isLt
      suffices hAll : ∀ i (hi : i < fList.length), FaceIso301 D vRole odInt (fun _ => 0) (fun _ => 0) none (fList[i]'hi) ((capCycleSymDescs sk 3 w capIdx diag).1.getD i default) by
        have h := hAll q hq; rw [show fList[q]'hq = f from hInv, List.getD_eq_getElem _ (default : SymFaceDesc) (faceBij f).isLt] at h
        have hCast : (faceBij.trans eF f).val = q := by dsimp [eF, Equiv.trans]; subst hwEq; rfl
        rw [← List.getD_eq_getElem _ (default : SymFaceDesc) (faceBij.trans eF f).isLt]
        rw [List.getD_eq_getElem _ (default : SymFaceDesc) (faceBij.trans eF f).isLt]
        simpa only [← hwEq, hCast] using h
      intro i hi; rw [hCycEq]
      by_cases c0 : i < sk.dddEdgeNbrs.size
      · have hDddSz : (dddSymDescs meta_ sk).length = sk.dddEdgeNbrs.size := by simp [dddSymDescs]
        rw [show fList[i]'hi = align.dddFace ⟨i, c0⟩ by dsimp [fList]; rw [List.getElem_append_left (by simp; exact c0)]; simp,
          List.getD_eq_getElem _ _ (by rw [List.length_append, hDddSz]; omega),
          List.getElem_append_left (by rw [hDddSz]; exact c0),
          ← List.getD_eq_getElem _ _ (by rw [hDddSz]; exact c0)]
        exact hDddIso ⟨i, c0⟩
      · have hDddSz : (dddSymDescs meta_ sk).length = sk.dddEdgeNbrs.size := by simp [dddSymDescs]
        have hLt2 : i - sk.dddEdgeNbrs.size < ((List.range K).flatMap stepFC).length := by dsimp [fList] at hi; rw [List.length_append, List.length_ofFn] at hi; omega
        obtain ⟨t, r, ht, hr, hqEq, hVal⟩ := flatMap_range_split stepFC K (i - sk.dddEdgeNbrs.size) hLt2
        have hSumEq : ((List.range t).map fun u => (stepFC u).length).sum = ((List.range t).map fun u => (stepPair u).1.length).sum :=
          congrArg List.sum (List.ext_getElem (by simp) fun u h1 _ => by
            simp only [List.length_map, List.length_range] at h1
            simp only [List.getElem_map, List.getElem_range]
            exact (hStepLen u (by omega)).1)
        have hD : ((List.range K).flatMap fun u => (stepPair u).1).getD (i - sk.dddEdgeNbrs.size) default = (stepPair t).1.getD r default := by
          rw [hqEq, hSumEq, flatMap_range_getElem (fun u => (stepPair u).1) K t r ht (((hStepLen t ht).1) ▸ hr)]
        have hGetR : (dddSymDescs meta_ sk ++ (List.range K).flatMap fun u => (stepPair u).1).getD i default =
            ((List.range K).flatMap fun u => (stepPair u).1).getD (i - sk.dddEdgeNbrs.size) default := by
          have hiR : i < (dddSymDescs meta_ sk ++ (List.range K).flatMap fun u => (stepPair u).1).length := by rw [hFLenEq, hCycEq] at hi; exact hi
          rw [List.getD_eq_getElem _ _ hiR, List.getElem_append_right (by rw [hDddSz]; omega)]
          simp only [hDddSz]
          rw [← List.getD_eq_getElem _ _ (by rw [List.length_append, hDddSz] at hiR; omega)]
        rw [show fList[i]'hi = (stepFC t)[r]'hr by dsimp [fList]; rw [List.getElem_append_right (by simp; omega)]; simpa [List.length_ofFn] using hVal, hGetR, hD]
        have hLkSz (j : Fin M) : (lkF j).length = 1 + befEdgeCount (w.getD j.val 0) + aftEdgeCount (w.getD ((j.val + 1) % M) 0) := by
          dsimp [lkF]; simp only [List.length_append, List.length_ofFn]; omega
        simp only [stepFC, dite_eq_left ht] at hr ⊢; dsimp only [stepPair]
        have hSddSz : (List.ofFn fun j : Fin (sk.sddEdgeNbrs.getD t #[]).size => align.sddFace ⟨t, ht⟩ j).length = (sk.sddEdgeNbrs.getD t #[]).size := List.length_ofFn
        have hSddDSz : (sddSymDescs meta_ sk t (meta_.sv t (w.getD (i2fC t) 0))).length = (sk.sddEdgeNbrs.getD t #[]).size := by simp [sddSymDescs]
        by_cases hC : t = capIdx
        have hMod1 : (t + 1) % M = t + 1 := Nat.mod_eq_of_lt (by omega)
        have hMod2 : (t + 1 + 1) % M = t + 2 := Nat.mod_eq_of_lt (by omega)
        have hMod3 : i2fC ((t + 1) % K) = (t + 2 + 1) % M := by
          dsimp [i2fC]; by_cases c : t + 1 < K
          · rw [Nat.mod_eq_of_lt c, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
          · rw [show t + 1 = K by omega, Nat.mod_self, ite_eq_left (Nat.zero_le _), show t + 2 + 1 = M by omega, Nat.mod_self]
        subst hC
        simp only [↓reduceIte, beq_self_eq_true, capStepSymDescs] at hr ⊢
        simp only [show t % K = t from Nat.mod_eq_of_lt ht, show i2fC t = t from ite_eq_left (le_refl t)]
        have hSddDSz' : (sddSymDescs meta_ sk t (meta_.sv t (k301LocalAt w t).1)).length = (sk.sddEdgeNbrs.getD t #[]).size := by simp [sddSymDescs]
        let fSss : List SymFaceDesc := if diag == 0 then
            [⟨meta_.sv t (k301LocalAt w t).1, meta_.svCap 2 (k301LocalAt w (t + 2)).1 diag, meta_.sv ((t + 1) % K) (k301LocalAt w (i2fC ((t + 1) % K))).1, 6, 5, meta_.svCap 2 (k301LocalAt w (t + 2)).1 diag, meta_.sv ((t + 1) % K) (k301LocalAt w (i2fC ((t + 1) % K))).1, 0, false, 0, 0, 6, 2, meta_.sv ((t + 1) % K) (k301LocalAt w (i2fC ((t + 1) % K))).1, meta_.sv t (k301LocalAt w t).1, 0, 6, 6, meta_.sv t (k301LocalAt w t).1, meta_.svCap 2 (k301LocalAt w (t + 2)).1 diag, 0⟩,
             ⟨meta_.sv t (k301LocalAt w t).1, meta_.svCap 1 (k301LocalAt w (t + 1)).1 diag, meta_.svCap 2 (k301LocalAt w (t + 2)).1 diag, 6, 5, meta_.svCap 1 (k301LocalAt w (t + 1)).1 diag, meta_.svCap 2 (k301LocalAt w (t + 2)).1 diag, 0, false, 0, 0, 6, 6, meta_.svCap 2 (k301LocalAt w (t + 2)).1 diag, meta_.sv t (k301LocalAt w t).1, 0, 6, 5, meta_.sv t (k301LocalAt w t).1, meta_.svCap 1 (k301LocalAt w (t + 1)).1 diag, 0⟩]
          else
            [⟨meta_.sv t (k301LocalAt w t).1, meta_.svCap 1 (k301LocalAt w (t + 1)).1 diag, meta_.sv ((t + 1) % K) (k301LocalAt w (i2fC ((t + 1) % K))).1, 6, 6, meta_.svCap 1 (k301LocalAt w (t + 1)).1 diag, meta_.sv ((t + 1) % K) (k301LocalAt w (i2fC ((t + 1) % K))).1, 0, false, 0, 0, 6, 2, meta_.sv ((t + 1) % K) (k301LocalAt w (i2fC ((t + 1) % K))).1, meta_.sv t (k301LocalAt w t).1, 0, 6, 5, meta_.sv t (k301LocalAt w t).1, meta_.svCap 1 (k301LocalAt w (t + 1)).1 diag, 0⟩,
             ⟨meta_.svCap 1 (k301LocalAt w (t + 1)).1 diag, meta_.svCap 2 (k301LocalAt w (t + 2)).1 diag, meta_.sv ((t + 1) % K) (k301LocalAt w (i2fC ((t + 1) % K))).1, 6, 5, meta_.svCap 2 (k301LocalAt w (t + 2)).1 diag, meta_.sv ((t + 1) % K) (k301LocalAt w (i2fC ((t + 1) % K))).1, 0, false, 0, 0, 6, 6, meta_.sv ((t + 1) % K) (k301LocalAt w (i2fC ((t + 1) % K))).1, meta_.svCap 1 (k301LocalAt w (t + 1)).1 diag, 0, 6, 5, meta_.svCap 1 (k301LocalAt w (t + 1)).1 diag, meta_.svCap 2 (k301LocalAt w (t + 2)).1 diag, 0⟩]
        have hSssSz : fSss.length = 2 := by dsimp [fSss]; cases (diag == 0) <;> rfl
        let pL1 := linkSymDescs meta_ 0 3 ((t + K - 1) % K) t 0 (meta_.sv t (k301LocalAt w t).1) (meta_.svCap 1 (k301LocalAt w (t + 1)).1 diag) (k301LocalAt w t) (k301LocalAt w (t + 1)) 6 false false true 0 1 0 1 true true false (false, 0) (false, 0) (m0 (befEdgeCount (k301LocalAt w t).1)) (m0 (aftEdgeCount (k301LocalAt w (t + 1)).1))
        let pL2 := linkSymDescs meta_ 0 3 t 0 0 (meta_.svCap 1 (k301LocalAt w (t + 1)).1 diag) (meta_.svCap 2 (k301LocalAt w (t + 2)).1 diag) (k301LocalAt w (t + 1)) (k301LocalAt w (t + 2)) 6 false true true 1 2 1 2 true false false (false, 0) (false, 0) (m0 (befEdgeCount (k301LocalAt w (t + 1)).1)) (m0 (aftEdgeCount (k301LocalAt w (t + 2)).1))
        let pL3 := linkSymDescs meta_ 0 3 0 t ((t + 1) % K) (meta_.svCap 2 (k301LocalAt w (t + 2)).1 diag) (meta_.sv ((t + 1) % K) (k301LocalAt w (i2fC ((t + 1) % K))).1) (k301LocalAt w (t + 2)) (k301LocalAt w (i2fC ((t + 1) % K))) 6 true true false 2 3 2 0 false true true (false, 0) (false, 0) (m0 (befEdgeCount (k301LocalAt w (t + 2)).1)) (m0 (aftEdgeCount (k301LocalAt w (i2fC ((t + 1) % K))).1))
        have hD1Sz : pL1.1.length = (lkF ⟨t, by omega⟩).length := by dsimp only [pL1]; rw [hLkSz, hMod1]; simpa only [k301LocalAt_fst, m0] using (linkSymDescs_len0 meta_ 3 ((t + K - 1) % K) t 0 _ _ (k301LocalAt w t) (k301LocalAt w (t + 1)) 6 false false true 0 1 0 1 true true false).1
        have hD2Sz : pL2.1.length = (lkF ⟨t + 1, by omega⟩).length := by dsimp only [pL2]; rw [hLkSz, hMod2]; simpa only [k301LocalAt_fst, m0] using (linkSymDescs_len0 meta_ 3 t 0 0 _ _ (k301LocalAt w (t + 1)) (k301LocalAt w (t + 2)) 6 false true true 1 2 1 2 true false false).1
        have hD3Sz : pL3.1.length = (lkF ⟨t + 2, by omega⟩).length := by dsimp only [pL3]; rw [hLkSz, ← hMod3]; simpa only [k301LocalAt_fst, m0] using (linkSymDescs_len0 meta_ 3 0 t ((t + 1) % K) _ _ (k301LocalAt w (t + 2)) (k301LocalAt w (i2fC ((t + 1) % K))) 6 true true false 2 3 2 0 false true true).1
        let sddL := List.ofFn fun j : Fin (sk.sddEdgeNbrs.getD t #[]).size => align.sddFace ⟨t, ht⟩ j
        let sddD := sddSymDescs meta_ sk t (meta_.sv t (k301LocalAt w t).1)
        let dssD := dssSymDesc meta_ sk t (meta_.sv t (k301LocalAt w t).1) (meta_.sv ((t + 1) % K) (k301LocalAt w (i2fC ((t + 1) % K))).1) 6
        have hSddDSz'' : sddD.length = (sk.sddEdgeNbrs.getD t #[]).size := hSddDSz'
        have hLenL : (sddL ++ [align.dssFace ⟨t, ht⟩] ++ [align.capFaceA, align.capFaceB] ++ lkF ⟨t, by omega⟩ ++ lkF ⟨t + 1, by omega⟩ ++ lkF ⟨t + 2, by omega⟩).length =
            (sk.sddEdgeNbrs.getD t #[]).size + 3 + (lkF ⟨t, by omega⟩).length + (lkF ⟨t + 1, by omega⟩).length + (lkF ⟨t + 2, by omega⟩).length := by
          dsimp only [sddL]; simp only [List.length_append, List.length_cons, List.length_nil, hSddSz]
        have hLenR : (sddD ++ [dssD] ++ fSss ++ pL1.1 ++ pL2.1 ++ pL3.1).length =
            (sk.sddEdgeNbrs.getD t #[]).size + 3 + (lkF ⟨t, by omega⟩).length + (lkF ⟨t + 1, by omega⟩).length + (lkF ⟨t + 2, by omega⟩).length := by
          rw [List.length_append, List.length_append, List.length_append, List.length_append, List.length_append,
            hSddDSz'', List.length_singleton, hSssSz, hD1Sz, hD2Sz, hD3Sz]
        have hRLen : r < (sk.sddEdgeNbrs.getD t #[]).size + 3 + (lkF ⟨t, by omega⟩).length + (lkF ⟨t + 1, by omega⟩).length + (lkF ⟨t + 2, by omega⟩).length := by
          rw [← hLenL]; exact hr
        change FaceIso301 D vRole odInt (fun _ => 0) (fun _ => 0) none ((sddL ++ [align.dssFace ⟨t, ht⟩] ++ [align.capFaceA, align.capFaceB] ++ lkF ⟨t, by omega⟩ ++ lkF ⟨t + 1, by omega⟩ ++ lkF ⟨t + 2, by omega⟩)[r]'hr)
          ((sddD ++ [dssD] ++ fSss ++ pL1.1 ++ pL2.1 ++ pL3.1).getD r default)
        let dF : D.Face := align.dssFace ⟨t, ht⟩
        rw [← List.getD_eq_getElem _ dF hr]
        have hVsi := cap_vsi_eq meta_ K t diag w; dsimp only at hVsi
        have hSv0 : (if t = t + 1 then meta_.svCap 1 (w.getD t 0) diag else if t = t + 2 then meta_.svCap 2 (w.getD t 0) diag else meta_.sv (if t < t then t else t) (w.getD t 0)) = meta_.sv t (w.getD t 0) := by simp
        have hSv1 := hVsi.2.1
        have hSv2 := hVsi.2.2
        have hSvN := hVsi.1 ((t + 1) % K) (Nat.mod_lt _ hKPos)
        refine getD_append6_rel dF default (FaceIso301 D vRole odInt (fun _ => 0) (fun _ => 0) none)
          sddL [align.dssFace ⟨t, ht⟩] [align.capFaceA, align.capFaceB] (lkF ⟨t, by omega⟩) (lkF ⟨t + 1, by omega⟩) (lkF ⟨t + 2, by omega⟩)
          sddD [dssD] fSss pL1.1 pL2.1 pL3.1
          (by rw [hSddDSz'']; dsimp only [sddL]; rw [hSddSz]) rfl (by rw [hSssSz]; rfl) hD1Sz hD2Sz
          ?_ ?_ ?_ ?_ ?_ ?_ r (by dsimp only [sddL]; rw [hSddSz]; simp only [List.length_cons, List.length_nil]; omega)
        · intro q hq; dsimp only [sddL] at hq ⊢; rw [hSddSz] at hq
          rw [List.getD_eq_getElem _ dF (by rw [hSddSz]; exact hq), List.getElem_ofFn]
          simpa only [sddD, k301LocalAt_fst, le_refl, ↓reduceIte] using hSddIso ⟨t, ht⟩ ⟨q, hq⟩
        · intro q hq; simp only [List.length_singleton] at hq
          have hq0 : q = 0 := by omega
          subst hq0
          simp only [List.getD_cons_zero]
          have hDI := hDssIso ⟨t, Nat.lt_of_lt_of_eq ht hKpEq.symm⟩
          have hNxt : (t + 1) % sk.Kp = (t + 1) % K := congrArg (fun x => (t + 1) % x) hKpEq
          have hI2fN : sk.i2f.getD ((t + 1) % K) 0 = (t + 1) % K := hI2fId ((t + 1) % K) (Nat.mod_lt _ hKPos)
          rw [hNxt, hI2fId t ht, hI2fN] at hDI
          simp only [↓reduceIte, Nat.mod_eq_of_lt (show t < sk.K from ht),
            Nat.mod_eq_of_lt (show (t + 1) % K < sk.K from Nat.mod_lt _ hKPos), le_refl] at hDI
          simpa only [dssD, k301LocalAt_fst, i2fC] using hDI
        · intro q hq; simp only [List.length_cons, List.length_nil] at hq
          have hCF := hCapFIso q hq
          have hW0 : meta_.sv t (k301LocalAt w t).1 = vRole (sRing ⟨t, by omega⟩) := by
            rw [k301LocalAt_fst, hSRingEq]; simpa only [le_refl, ↓reduceIte] using (hCoreShell ⟨t, ht⟩).symm
          have hW1 : meta_.svCap 1 (k301LocalAt w (t + 1)).1 diag = vRole (sRing ⟨t + 1, by omega⟩) := by rw [k301LocalAt_fst, hSRingEq]; exact hTipA.symm
          have hW2 : meta_.svCap 2 (k301LocalAt w (t + 2)).1 diag = vRole (sRing ⟨t + 2, by omega⟩) := by rw [k301LocalAt_fst, hSRingEq]; exact hTipB.symm
          have hWN : meta_.sv ((t + 1) % K) (k301LocalAt w (i2fC ((t + 1) % K))).1 = vRole (sRing ⟨i2fC ((t + 1) % K), by dsimp [i2fC, K, M]; have := Nat.mod_lt (t + 1) hKPos; split_ifs <;> omega⟩) := by
            rw [k301LocalAt_fst, hSRingEq]; exact (hCoreShell ⟨(t + 1) % K, Nat.mod_lt _ hKPos⟩).symm
          have hR : q = 0 ∨ q = 1 := by omega
          rcases hR with rfl | rfl
          · simp only [List.getD_cons_zero, ↓reduceIte] at hCF ⊢
            dsimp only [fSss]; cases hdg : (diag == 0) <;> simp only [hdg, ↓reduceIte, Bool.false_eq_true, List.getD_cons_zero] at hCF ⊢ <;> simpa only [hW0, hW1, hW2, hWN, i2fC, K] using hCF
          · simp only [List.getD_cons_succ, List.getD_cons_zero, one_ne_zero, ↓reduceIte] at hCF ⊢
            dsimp only [fSss]; cases hdg : (diag == 0) <;> simp only [hdg, ↓reduceIte, Bool.false_eq_true, List.getD_cons_succ, List.getD_cons_zero] at hCF ⊢ <;> simpa only [hW0, hW1, hW2, hWN, i2fC, K] using hCF
        · intro q hq; rw [List.getD_eq_getElem _ dF hq]
          have hL := hLkFIso ⟨t, by omega⟩ q (by rw [← hLkSz]; exact hq)
          dsimp only [pL1]; rw [k301LocalAt_fst, k301LocalAt_fst]
          dsimp only [K, M, meta_, lkF] at hMod1 hSv0 hSv1 hL ⊢
          simpa only [lt_irrefl, show t ≠ t + 1 by omega, show t ≠ t + 2 by omega, show ¬(t = t + 1) by omega, show ¬(t = t + 2) by omega,
            true_or, or_self, and_self, and_false, false_and, ne_eq, not_false_eq_true, not_true_eq_false, hMod1, decide_false, decide_true, ↓reduceIte, hSv0, hSv1, m0] using hL
        · intro q hq; rw [List.getD_eq_getElem _ dF hq]
          have hL := hLkFIso ⟨t + 1, by omega⟩ q (by rw [← hLkSz]; exact hq)
          dsimp only [pL2]; rw [k301LocalAt_fst, k301LocalAt_fst]
          dsimp only [K, M, meta_, lkF] at hMod2 hSv1 hSv2 hL ⊢
          simpa only [show ¬(t + 1 < t) by omega, show t + 1 ≠ t by omega, show t + 1 ≠ t + 2 by omega, show t + 2 ≠ t + 1 by omega,
            show ¬(t + 1 = t) by omega, show ¬(t + 1 = t + 2) by omega, true_or, or_true, false_and, and_false,
            ne_eq, not_false_eq_true, not_true_eq_false, hMod2, decide_false, decide_true, ↓reduceIte, hSv1, hSv2, m0] using hL
        · intro q hq; rw [List.getD_eq_getElem _ dF hq]
          have hL := hLkFIso ⟨t + 2, by omega⟩ q (by rw [← hLkSz]; exact hq)
          dsimp only [pL3]; rw [k301LocalAt_fst, k301LocalAt_fst]
          dsimp only [K, M, meta_, lkF] at hMod3 hSv2 hSvN hL ⊢
          simp only [hMod3.symm] at hL ⊢
          dsimp only [i2fC] at hSvN hL ⊢
          simpa only [show ¬(t + 2 < t) by omega, show t + 2 ≠ t by omega, show t + 2 ≠ t + 1 by omega,
            show ¬(t + 2 = t) by omega, show ¬(t + 2 = t + 1) by omega, true_or, or_true, or_self, false_and, and_false, and_self,
            ne_eq, not_false_eq_true, not_true_eq_false, decide_false, decide_true, ↓reduceIte, hSv2, hSvN, m0] using hL
        · have hBeq : (t == capIdx) = false := beq_eq_false_iff_ne.mpr hC
          have hEFu : meta_.earFu.contains t = false := Bool.eq_false_iff.mpr fun h => by have := (ear_mem_iff (sk := sk) (m := 3) t).1.mp h; simp [align.hEarsEmpty] at this
          have hEFm : meta_.earFm.contains t = false := Bool.eq_false_iff.mpr fun h => by have := (ear_mem_iff (sk := sk) (m := 3) t).2.1.mp h; simp [align.hEarsEmpty] at this
          have hDss := (dssAtFull_spec P3).1 t (hKpEq ▸ ht); rw [hI2fId t ht] at hDss
          have hFt : meta_.ssoInnerFt.getD t 2 = 2 := by dsimp only [meta_] at hEFu hEFm ⊢; rw [ssoInnerFt_spec ht]; simp only [hEFu, hEFm, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hModN, hiP, hiC, hiN, hne0, hne1, hne2⟩ := cap_ord_idx K capIdx t ht hC hCapLt
          have hModN' : i2fC ((t + 1) % K) = (i2fC t + 1) % M := hModN
          simp only [hC, ↓reduceIte, hBeq, Bool.false_eq_true, ordStepSymDescs] at hr ⊢
          rw [show t % K = t from Nat.mod_eq_of_lt ht, hEFu, hEFm, hDss, hFt]
          simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.append_nil]
          let dF : D.Face := align.dssFace ⟨t, ht⟩
          have hLenLN : ((List.ofFn fun j : Fin (sk.sddEdgeNbrs.getD t #[]).size => align.sddFace ⟨t, ht⟩ j) ++ [align.dssFace ⟨t, ht⟩] ++ lkF ⟨i2fC t, by dsimp [i2fC]; split_ifs <;> omega⟩).length =
              (sk.sddEdgeNbrs.getD t #[]).size + 1 + (lkF ⟨i2fC t, by dsimp [i2fC]; split_ifs <;> omega⟩).length := by
            simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn]
          have hLenLk : (linkSymDescs meta_ 0 3 ((t + K - 1) % K) t ((t + 1) % K)
              (meta_.sv t (k301LocalAt w (i2fC t)).1) (meta_.sv ((t + 1) % K) (k301LocalAt w (i2fC ((t + 1) % K))).1)
              (k301LocalAt w (i2fC t)) (k301LocalAt w (i2fC ((t + 1) % K))) 2 false false false 0 0 0 0 true true true (false, 0) (false, 0)
              (m0 (befEdgeCount (k301LocalAt w (i2fC t)).1)) (m0 (aftEdgeCount (k301LocalAt w (i2fC ((t + 1) % K))).1))).1.length =
              (lkF ⟨i2fC t, by dsimp [i2fC]; split_ifs <;> omega⟩).length := by
            rw [hLkSz, ← hModN']; simpa only [k301LocalAt_fst, m0] using (linkSymDescs_len0 meta_ 3 ((t + K - 1) % K) t ((t + 1) % K) _ _ (k301LocalAt w (i2fC t)) (k301LocalAt w (i2fC ((t + 1) % K))) 2 false false false 0 0 0 0 true true true).1
          rw [← List.getD_eq_getElem _ dF hr]
          have hSddDSzN : (sddSymDescs (mkSkelMeta301 sk 3) sk t ((mkSkelMeta301 sk 3).sv t (w.getD (i2fC t) 0))).length = (sk.sddEdgeNbrs.getD t #[]).size := hSddDSz
          by_cases a1 : r < (sk.sddEdgeNbrs.getD t #[]).size
          · rw [getD_append_lt _ _ dF r (by simp only [List.length_append, List.length_ofFn]; omega),
              getD_append_lt _ _ dF r (by rw [hSddSz]; exact a1),
              getD_append_lt _ _ default r (by simp only [List.length_append, k301LocalAt_fst, hSddDSzN]; omega),
              getD_append_lt _ _ default r (by rw [k301LocalAt_fst, hSddDSzN]; exact a1)]
            rw [List.getD_eq_getElem _ dF (by rw [hSddSz]; exact a1), List.getElem_ofFn]
            simpa only [k301LocalAt_fst, i2fC] using hSddIso ⟨t, ht⟩ ⟨r, a1⟩
          · by_cases a2 : r < (sk.sddEdgeNbrs.getD t #[]).size + 1
            · have hr0 : r = (sk.sddEdgeNbrs.getD t #[]).size := by omega
              subst hr0
              rw [getD_append_lt _ _ dF _ (by simp only [List.length_append, List.length_cons, List.length_ofFn]; omega),
                getD_append_ge _ _ dF _ (by rw [hSddSz]),
                getD_append_lt _ _ default _ (by simp only [List.length_append, List.length_cons, k301LocalAt_fst, hSddDSzN]; omega),
                getD_append_ge _ _ default _ (by rw [k301LocalAt_fst, hSddDSzN])]
              simp only [hSddSz, k301LocalAt_fst, hSddDSzN, Nat.sub_self, List.getD_cons_zero]
              have hDI := hDssIso ⟨t, Nat.lt_of_lt_of_eq ht hKpEq.symm⟩
              have hNxt : (t + 1) % sk.Kp = (t + 1) % K := congrArg (fun x => (t + 1) % x) hKpEq
              have hI2fN : sk.i2f.getD ((t + 1) % K) 0 = (t + 1) % K := hI2fId ((t + 1) % K) (Nat.mod_lt _ hKPos)
              rw [hNxt, hI2fId t ht, hI2fN] at hDI
              simp only [hC, ↓reduceIte, Nat.mod_eq_of_lt (show t < sk.K from ht),
                Nat.mod_eq_of_lt (show (t + 1) % K < sk.K from Nat.mod_lt _ hKPos)] at hDI
              simpa only [i2fC] using hDI
            · have hqL : r - ((sk.sddEdgeNbrs.getD t #[]).size + 1) < (lkF ⟨i2fC t, by dsimp [i2fC]; split_ifs <;> omega⟩).length := by rw [hLenLN] at hr; omega
              have hL := hLkFIso ⟨i2fC t, by dsimp [i2fC]; split_ifs <;> omega⟩ (r - ((sk.sddEdgeNbrs.getD t #[]).size + 1)) (by rw [← hLkSz]; exact hqL)
              rw [getD_append_ge _ _ dF r (by rw [List.length_append, List.length_cons, List.length_nil, hSddSz]; omega),
                getD_append_ge _ _ default r (by rw [List.length_append, List.length_cons, List.length_nil, k301LocalAt_fst, hSddDSzN]; omega)]
              simp only [List.length_append, List.length_cons, List.length_nil, hSddSz, k301LocalAt_fst, hSddDSzN]
              rw [show r - ((sk.sddEdgeNbrs.getD t #[]).size + (0 + 1)) = r - ((sk.sddEdgeNbrs.getD t #[]).size + 1) by omega,
                List.getD_eq_getElem _ dF hqL]
              have hSvN := (cap_vsi_eq meta_ K capIdx diag w).1 ((t + 1) % K) (Nat.mod_lt _ hKPos); dsimp only at hSvN
              change (if (t + 1) % K ≤ capIdx then (t + 1) % K else (t + 1) % K + 2) = (i2fC t + 1) % M at hModN
              simp only [hModN] at hSvN
              dsimp only [K, M, meta_, i2fC] at hModN' hSvN hiP hiC hiN hne0 hne1 hne2 hL ⊢
              rw [hModN']
              rw [hiP, hiC, hiN] at hL
              simp only [eq_false hne0, eq_false hne1, eq_false hne2, decide_eq_true hne1, decide_eq_true hne2, decide_eq_true (And.intro hne0 hne1), decide_false, or_self, ↓reduceIte] at hL ⊢
              dsimp only [lkF] at hL ⊢
              simpa only [k301LocalAt_fst, hSvN, m0] using hL,
    hBndIso := fun k => by
      have hInv := bndBij.symm_apply_apply k
      set q := (bndBij k).val; have hq : q < kList.length := hKLenEq.symm ▸ (bndBij k).isLt
      suffices hAll : ∀ i (hi : i < kList.length), let (oa, ob) := kList[i]'hi
          (capCycleSymDescs sk 3 w capIdx diag).2.getD i default = ⟨vRole (D.boundary.owner oa), vRole (D.boundary.owner ob), false, 0, 0⟩ ∧ ob = D.boundary.next oa by
        have h := hAll q hq
        cases hK : kList[q]'hq with
        | mk oa ob =>
          rw [hK] at h; dsimp only at h
          have hOa : oa = k := by have := congrArg Prod.fst hK; exact this.symm.trans hInv
          subst oa
          have hCast : (bndBij.trans eB k).val = q := by dsimp [eB, Equiv.trans]; subst hwEq; rfl
          have h1' : (capCycleSymDescs sk 3 (canonicalDihedralWord D hT ha0 hKFull shift false) capIdx diag).2.getD (bndBij.trans eB k).val default =
              ⟨vRole (D.boundary.owner k), vRole (D.boundary.owner (D.boundary.next k)), false, 0, 0⟩ := by
            rw [hCast, ← h.2]; simpa only [← hwEq] using h.1
          rw [List.getD_eq_getElem _ (default : SymBndDesc) (bndBij.trans eB k).isLt] at h1'
          exact ⟨congrArg SymBndDesc.oa h1', congrArg SymBndDesc.ob h1', congrArg SymBndDesc.isCut h1',
            congrArg SymBndDesc.wi h1', congrArg SymBndDesc.wj h1', fun hf => nomatch hf⟩
      intro i hi; rw [hCycEq]; obtain ⟨t, r, ht, hr, hqEq, hVal⟩ := flatMap_range_split stepKC K i hi
      have hSumEq : ((List.range t).map fun u => (stepKC u).length).sum = ((List.range t).map fun u => (stepPair u).2.length).sum :=
        congrArg List.sum (List.ext_getElem (by simp only [List.length_map, List.length_range]) fun u h1 _ => by
          simp only [List.length_map, List.length_range] at h1
          simp only [List.getElem_map, List.getElem_range]
          exact (hStepLen u (by omega)).2)
      have hD : ((List.range K).flatMap fun u => (stepPair u).2).getD i default = (stepPair t).2.getD r default := by
        rw [hqEq, hSumEq, flatMap_range_getElem (fun u => (stepPair u).2) K t r ht (((hStepLen t ht).2) ▸ hr)]
      rw [hVal, hD]
      have hLkKSz (j : Fin M) : (lkK j).length = befEdgeCount (w.getD j.val 0) + aftEdgeCount (w.getD ((j.val + 1) % M) 0) := by dsimp [lkK]; simp
      simp only [stepKC, dite_eq_left ht] at hr ⊢; dsimp only [stepPair]
      by_cases hC : t = capIdx
      · subst hC
        have hMod1 : (t + 1) % M = t + 1 := Nat.mod_eq_of_lt (by omega)
        have hMod2 : (t + 1 + 1) % M = t + 2 := Nat.mod_eq_of_lt (by omega)
        have hMod3 : i2fC ((t + 1) % K) = (t + 2 + 1) % M := by
          dsimp [i2fC]; by_cases c : t + 1 < K
          · rw [Nat.mod_eq_of_lt c, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
          · rw [show t + 1 = K by omega, Nat.mod_self, ite_eq_left (Nat.zero_le _), show t + 2 + 1 = M by omega, Nat.mod_self]
        simp only [↓reduceIte, beq_self_eq_true, capStepSymDescs] at hr ⊢
        have hB1Sz : (linkSymDescs meta_ 0 3 ((t + K - 1) % K) t 0 (meta_.sv t (w.getD t 0)) (meta_.svCap 1 (w.getD (t + 1) 0) diag) (k301LocalAt w t) (k301LocalAt w (t + 1)) 6 false false true 0 1 0 1 true true false (false, 0) (false, 0) (m0 (befEdgeCount (w.getD t 0))) (m0 (aftEdgeCount (w.getD (t + 1) 0)))).2.length = (lkK ⟨t, by omega⟩).length := by
          rw [hLkKSz, hMod1]; simpa only [k301LocalAt_fst, m0] using (linkSymDescs_len0 meta_ 3 ((t + K - 1) % K) t 0 _ _ (k301LocalAt w t) (k301LocalAt w (t + 1)) 6 false false true 0 1 0 1 true true false).2
        have hB2Sz : (linkSymDescs meta_ 0 3 t 0 0 (meta_.svCap 1 (w.getD (t + 1) 0) diag) (meta_.svCap 2 (w.getD (t + 2) 0) diag) (k301LocalAt w (t + 1)) (k301LocalAt w (t + 2)) 6 false true true 1 2 1 2 true false false (false, 0) (false, 0) (m0 (befEdgeCount (w.getD (t + 1) 0))) (m0 (aftEdgeCount (w.getD (t + 2) 0)))).2.length = (lkK ⟨t + 1, by omega⟩).length := by
          rw [hLkKSz, hMod2]; simpa only [k301LocalAt_fst, m0] using (linkSymDescs_len0 meta_ 3 t 0 0 _ _ (k301LocalAt w (t + 1)) (k301LocalAt w (t + 2)) 6 false true true 1 2 1 2 true false false).2
        have hB3Sz : (linkSymDescs meta_ 0 3 0 t ((t + 1) % K) (meta_.svCap 2 (w.getD (t + 2) 0) diag) (meta_.sv ((t + 1) % K) (w.getD (i2fC ((t + 1) % K)) 0)) (k301LocalAt w (t + 2)) (k301LocalAt w (i2fC ((t + 1) % K))) 6 true true false 2 3 2 0 false true true (false, 0) (false, 0) (m0 (befEdgeCount (w.getD (t + 2) 0))) (m0 (aftEdgeCount (w.getD (i2fC ((t + 1) % K)) 0)))).2.length = (lkK ⟨t + 2, by omega⟩).length := by
          rw [hLkKSz, ← hMod3]; simpa only [k301LocalAt_fst, m0] using (linkSymDescs_len0 meta_ 3 0 t ((t + 1) % K) _ _ (k301LocalAt w (t + 2)) (k301LocalAt w (i2fC ((t + 1) % K))) 6 true true false 2 3 2 0 false true true).2
        have hVsi := cap_vsi_eq meta_ K t diag w; dsimp only at hVsi
        have hSv0 : (if t = t + 1 then meta_.svCap 1 (w.getD t 0) diag else if t = t + 2 then meta_.svCap 2 (w.getD t 0) diag else meta_.sv (if t < t then t else t) (w.getD t 0)) = meta_.sv t (w.getD t 0) := by simp
        have hSv1 := hVsi.2.1
        have hSv2 := hVsi.2.2
        have hSvN := hVsi.1 ((t + 1) % K) (Nat.mod_lt _ hKPos)
        let dK : Fin D.B × Fin D.B := (k, k)
        rw [← List.getD_eq_getElem _ dK hr]
        simp only [List.length_append] at hr
        simp only [Nat.mod_eq_of_lt ht, k301LocalAt_fst, i2fC, le_refl, ↓reduceIte]
        refine getD_append3_rel dK default
          (fun e d => d = ⟨vRole (D.boundary.owner e.1), vRole (D.boundary.owner e.2), false, 0, 0⟩ ∧ e.2 = D.boundary.next e.1)
          (lkK ⟨t, by omega⟩) (lkK ⟨t + 1, by omega⟩) (lkK ⟨t + 2, by omega⟩) _ _ _ hB1Sz hB2Sz ?_ ?_ ?_ r hr
        · intro q hq; rw [List.getD_eq_getElem _ dK hq]
          have hL := hLkBIso ⟨t, by omega⟩ q (by rw [← hLkKSz]; exact hq)
          dsimp only [K, M, meta_, lkK] at hMod1 hSv0 hSv1 hL ⊢
          simpa only [lt_irrefl, show t ≠ t + 1 by omega, show t ≠ t + 2 by omega, show ¬(t = t + 1) by omega, show ¬(t = t + 2) by omega,
            true_or, or_self, and_self, and_false, false_and, ne_eq, not_false_eq_true, not_true_eq_false, hMod1, decide_false, decide_true, ↓reduceIte, hSv0, hSv1, m0] using hL
        · intro q hq; rw [List.getD_eq_getElem _ dK hq]
          have hL := hLkBIso ⟨t + 1, by omega⟩ q (by rw [← hLkKSz]; exact hq)
          dsimp only [K, M, meta_, lkK] at hMod2 hSv1 hSv2 hL ⊢
          simpa only [show ¬(t + 1 < t) by omega, show t + 1 ≠ t by omega, show t + 1 ≠ t + 2 by omega, show t + 2 ≠ t + 1 by omega,
            show ¬(t + 1 = t) by omega, show ¬(t + 1 = t + 2) by omega, true_or, or_true, false_and, and_false,
            ne_eq, not_false_eq_true, not_true_eq_false, hMod2, decide_false, decide_true, ↓reduceIte, hSv1, hSv2, m0] using hL
        · intro q hq; rw [List.getD_eq_getElem _ dK hq]
          have hL := hLkBIso ⟨t + 2, by omega⟩ q (by rw [← hLkKSz]; exact hq)
          dsimp only [K, M, meta_, lkK] at hMod3 hSv2 hSvN hL ⊢
          simp only [hMod3.symm] at hL ⊢
          dsimp only [i2fC] at hSvN hL ⊢
          simpa only [show ¬(t + 2 < t) by omega, show t + 2 ≠ t by omega, show t + 2 ≠ t + 1 by omega,
            show ¬(t + 2 = t) by omega, show ¬(t + 2 = t + 1) by omega, true_or, or_true, or_self, false_and, and_false, and_self,
            ne_eq, not_false_eq_true, not_true_eq_false, decide_false, decide_true, ↓reduceIte, hSv2, hSvN, m0] using hL
      · have hBeq : (t == capIdx) = false := beq_eq_false_iff_ne.mpr hC
        obtain ⟨hModN, hiP, hiC, hiN, hne0, hne1, hne2⟩ := cap_ord_idx K capIdx t ht hC hCapLt
        have hModN' : i2fC ((t + 1) % K) = (i2fC t + 1) % M := hModN
        simp only [hC, ↓reduceIte, hBeq, Bool.false_eq_true, ordStepSymDescs] at hr ⊢
        have hL := hLkBIso ⟨i2fC t, by dsimp [i2fC]; split_ifs <;> omega⟩ r (by rw [← hLkKSz]; exact hr)
        have hEFu : meta_.earFu.contains t = false := Bool.eq_false_iff.mpr fun h => by have := (ear_mem_iff (sk := sk) (m := 3) t).1.mp h; simp [align.hEarsEmpty] at this
        have hEFm : meta_.earFm.contains t = false := Bool.eq_false_iff.mpr fun h => by have := (ear_mem_iff (sk := sk) (m := 3) t).2.1.mp h; simp [align.hEarsEmpty] at this
        have hFt : meta_.ssoInnerFt.getD t 2 = 2 := by dsimp only [meta_] at hEFu hEFm ⊢; rw [ssoInnerFt_spec ht]; simp only [hEFu, hEFm, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        have hSvN := (cap_vsi_eq meta_ K capIdx diag w).1 ((t + 1) % K) (Nat.mod_lt _ hKPos); dsimp only at hSvN
        change (if (t + 1) % K ≤ capIdx then (t + 1) % K else (t + 1) % K + 2) = (i2fC t + 1) % M at hModN
        simp only [hModN] at hSvN
        dsimp only [K, M, meta_, i2fC] at hSvN
        dsimp only [K, M, i2fC] at hModN' hiP hiC hiN hne0 hne1 hne2 hL ⊢
        rw [hModN']
        simp only [hiP, hiC, hiN] at hL
        simp only [eq_false hne0, eq_false hne1, eq_false hne2, decide_eq_true hne1, decide_eq_true hne2, decide_eq_true (And.intro hne0 hne1), decide_false, or_self, ↓reduceIte] at hL ⊢
        dsimp only [lkK] at hL ⊢
        dsimp only [meta_] at hFt
        rw [Nat.mod_eq_of_lt (show t < sk.K from ht)]
        simpa only [hFt, k301LocalAt_fst, hSvN, m0] using hL }

private theorem cap_linkEq (meta_ : SkelMeta301) {K : Nat} (hKPos : 0 < K) (capIdx : Nat) (w : List Nat)
    (vsiAt : Fin (K + 2) → V301) (ftIn : Fin (K + 2) → Nat) (j : Fin (K + 2)) :
    let M := K + 2; let hMPos : 0 < M := by omega
    let iP (x : Nat) := if x < capIdx then (x + K - 1) % K else if x = capIdx then (capIdx + K - 1) % K else if x = capIdx + 1 then capIdx else if x = capIdx + 2 then 0 else ((x - 2) + K - 1) % K
    let iC (x : Nat) := if x < capIdx then x else if x = capIdx then capIdx else if x = capIdx + 1 then 0 else if x = capIdx + 2 then capIdx else x - 2
    let iN' (x : Nat) := if x < capIdx then (x + 1) % K else if x = capIdx then 0 else if x = capIdx + 1 then capIdx else if x = capIdx + 2 then (capIdx + 1) % K else ((x - 2) + 1) % K
    let iN (x : Nat) := if x < capIdx then (x + 1) % K else if x = capIdx then 0 else if x = capIdx + 1 then 0 else if x = capIdx + 2 then (capIdx + 1) % K else ((x - 2) + 1) % K
    let cP (x : Nat) := decide (x = capIdx + 2)
    let cC (x : Nat) := decide (x = capIdx + 1 ∨ x = capIdx + 2)
    let cN (x : Nat) := decide (x = capIdx ∨ x = capIdx + 1)
    let oL (x : Nat) : Int := if x = capIdx + 1 then 1 else if x = capIdx + 2 then 2 else 0
    let oR (x : Nat) : Int := if x = capIdx then 1 else if x = capIdx + 1 then 2 else if x = capIdx + 2 then 3 else 0
    let cSc (x : Nat) : Int := if x = capIdx + 1 then 1 else if x = capIdx + 2 then 2 else 0
    let cSn (x : Nat) : Int := if x = capIdx then 1 else if x = capIdx + 1 then 2 else 0
    let hP (x : Nat) := decide (x ≠ capIdx + 2)
    let hC (x : Nat) := decide (x ≠ capIdx + 1)
    let hN' (x : Nat) := decide (x ≠ capIdx)
    let hN (x : Nat) := decide (x ≠ capIdx ∧ x ≠ capIdx + 1)
    let jN : Fin M := ⟨(j.val + 1) % M, Nat.mod_lt _ hMPos⟩
    linkSymDescs meta_ 0 3 (iP j.val) (iC j.val) (iN' j.val) (vsiAt j) (vsiAt jN)
      (k301LocalAt w j.val) (k301LocalAt w jN.val) (ftIn j) (cP j.val) (cC j.val) (cN j.val) (oL j.val) (oR j.val) (cSc j.val) (cSn j.val)
      (hP j.val) (hC j.val) (hN' j.val) (false, 0) (false, 0)
      (List.replicate (befEdgeCount (w.getD j.val 0)) (false, 0, 0))
      (List.replicate (aftEdgeCount (w.getD ((j.val + 1) % M) 0)) (false, 0, 0)) =
    linkSymDescs meta_ 0 3 (iP j.val) (iC j.val) (iN j.val) (vsiAt j) (vsiAt jN)
      (k301LocalAt w j.val) (k301LocalAt w jN.val) (ftIn j) (cP j.val) (cC j.val) (cN j.val) (oL j.val) (oR j.val) (cSc j.val) (cSn j.val)
      (hP j.val) (hC j.val) (hN j.val) (false, 0) (false, 0)
      (List.replicate (befEdgeCount (w.getD j.val 0)) (false, 0, 0))
      (List.replicate (aftEdgeCount (w.getD ((j.val + 1) % M) 0)) (false, 0, 0)) := by
  intro M hMPos iP iC iN' iN cP cC cN oL oR cSc cSn hP hC hN' hN jN
  dsimp only [linkSymDescs, linkAftDesc301]
  by_cases h1 : j.val = capIdx + 1
  · have hcN : cN j.val = true := by dsimp [cN]; simp [h1]
    rw [hcN]; simp only [SkelMeta301.o3, Bool.true_or, ↓reduceIte]
  · have hi : iN' j.val = iN j.val := by dsimp [iN', iN]; simp only [h1, ↓reduceIte]
    have hh : hN' j.val = hN j.val := by dsimp [hN', hN]; apply decide_eq_decide.mpr; exact ⟨fun h => ⟨h, h1⟩, fun h => h.1⟩
    rw [hi, hh]

private theorem cap_hFIn {D : C30} {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    {sk : Skel301} {hKFull : shellCount D = sk.K + 2} {shift capIdx diag : Nat}
    {hWF : checkSkel301D3WF sk 3 = true}
    (align : D3CapGeomAlign D hT ha0 sk hKFull shift capIdx diag hWF)
    (hKPos : 0 < sk.K) (hDssTy : ∀ u, canonFaceType301 D (align.dssFace u) = 2)
    (hCapATy : canonFaceType301 D align.capFaceA = 6) (hCapBTy : canonFaceType301 D align.capFaceB = 6) :
    let M := sk.K + 2; let hMPos : 0 < M := by omega
    let sRing (j : Fin M) := cRing D hT ha0 hKFull shift j
    let ftIn (j : Fin M) : Nat := if j.val = capIdx ∨ j.val = capIdx + 1 ∨ j.val = capIdx + 2 then 6 else 2
    ∀ j : Fin M, ∃ fO : D.Face, (sRing j, sRing ⟨(j.val + 1) % M, Nat.mod_lt _ hMPos⟩) ∈ dirE fO ∧ canonFaceType301 D fO = ftIn j := by
  intro M hMPos sRing ftIn j
  have hCapLt := align.hCapLt
  have hCapN : (capIdx + 2 + 1) % M = (if (capIdx + 1) % sk.K ≤ capIdx then (capIdx + 1) % sk.K else (capIdx + 1) % sk.K + 2) := by
    by_cases c : capIdx + 1 < sk.K
    · rw [Nat.mod_eq_of_lt c, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
    · rw [show capIdx + 1 = sk.K by omega, Nat.mod_self, ite_eq_left (Nat.zero_le _), show capIdx + 2 + 1 = M by omega, Nat.mod_self]
  by_cases hL1 : j.val = capIdx
  · have hc := align.hCap_dir; dsimp only at hc
    have hSrJ : sRing j = cRing D hT ha0 hKFull shift ⟨capIdx, by omega⟩ := congrArg (cRing D hT ha0 hKFull shift) (Fin.ext hL1)
    have hSrN : sRing ⟨(j.val + 1) % M, Nat.mod_lt _ hMPos⟩ = cRing D hT ha0 hKFull shift ⟨capIdx + 1, by omega⟩ := congrArg (cRing D hT ha0 hKFull shift) (Fin.ext (by dsimp only; rw [hL1, Nat.mod_eq_of_lt (by omega)]))
    rcases align.hDiag01 with hd | hd <;> simp only [hd, ↓reduceIte, one_ne_zero] at hc
    · exact ⟨align.capFaceB, by rw [hc.2, hSrJ, hSrN]; simp, hCapBTy.trans (by simp [ftIn, hL1])⟩
    · exact ⟨align.capFaceA, by rw [hc.1, hSrJ, hSrN]; simp, hCapATy.trans (by simp [ftIn, hL1])⟩
  · by_cases hL2 : j.val = capIdx + 1
    · have hc := align.hCap_dir; dsimp only at hc
      have hSrJ : sRing j = cRing D hT ha0 hKFull shift ⟨capIdx + 1, by omega⟩ := congrArg (cRing D hT ha0 hKFull shift) (Fin.ext hL2)
      have hSrN : sRing ⟨(j.val + 1) % M, Nat.mod_lt _ hMPos⟩ = cRing D hT ha0 hKFull shift ⟨capIdx + 2, by omega⟩ := congrArg (cRing D hT ha0 hKFull shift) (Fin.ext (by dsimp only; rw [hL2, Nat.mod_eq_of_lt (by omega)]))
      rcases align.hDiag01 with hd | hd <;> simp only [hd, ↓reduceIte, one_ne_zero] at hc <;>
        exact ⟨align.capFaceB, by rw [hc.2, hSrJ, hSrN]; simp, hCapBTy.trans (by simp [ftIn, hL2])⟩
    · by_cases hL3 : j.val = capIdx + 2
      · have hc := align.hCap_dir; dsimp only at hc
        have hSrJ : sRing j = cRing D hT ha0 hKFull shift ⟨capIdx + 2, by omega⟩ := congrArg (cRing D hT ha0 hKFull shift) (Fin.ext hL3)
        have hSrN : sRing ⟨(j.val + 1) % M, Nat.mod_lt _ hMPos⟩ = cRing D hT ha0 hKFull shift ⟨if (capIdx + 1) % sk.K ≤ capIdx then (capIdx + 1) % sk.K else (capIdx + 1) % sk.K + 2, by have := Nat.mod_lt (capIdx + 1) hKPos; split_ifs <;> omega⟩ := congrArg (cRing D hT ha0 hKFull shift) (Fin.ext (by rw [hL3]; exact hCapN))
        rcases align.hDiag01 with hd | hd <;> simp only [hd, ↓reduceIte, one_ne_zero] at hc
        · exact ⟨align.capFaceA, by rw [hc.1, hSrJ, hSrN]; simp, hCapATy.trans (by simp [ftIn, hL3])⟩
        · exact ⟨align.capFaceB, by rw [hc.2, hSrJ, hSrN]; simp, hCapBTy.trans (by simp [ftIn, hL3])⟩
      · let iC := if j.val < capIdx then j.val else if j.val = capIdx then capIdx else if j.val = capIdx + 1 then 0 else if j.val = capIdx + 2 then capIdx else j.val - 2
        let t : Fin sk.K := ⟨iC, by dsimp [iC]; have := j.isLt; split_ifs <;> omega⟩
        have hIdxJ : (if t.val ≤ capIdx then t.val else t.val + 2) = j.val := by dsimp [t, iC]; split_ifs <;> omega
        have hIdxN : (if (t.val + 1) % sk.K ≤ capIdx then (t.val + 1) % sk.K else (t.val + 1) % sk.K + 2) = (j.val + 1) % M := by
          by_cases hlt : j.val < capIdx
          · have htV : t.val = j.val := ite_eq_left hlt
            rw [htV, Nat.mod_eq_of_lt (by omega : j.val + 1 < sk.K), ite_eq_left (by omega), Nat.mod_eq_of_lt (by omega)]
          · have htV : t.val = j.val - 2 := by dsimp [t, iC]; simp only [hlt, hL1, hL2, hL3, ↓reduceIte]
            rw [htV]
            by_cases h3 : j.val - 2 + 1 < sk.K
            · rw [Nat.mod_eq_of_lt h3, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            · rw [show j.val - 2 + 1 = sk.K by omega, Nat.mod_self, ite_eq_left (Nat.zero_le _), show j.val + 1 = M by omega, Nat.mod_self]
        refine ⟨align.dssFace t, ?_, (hDssTy t).trans (by simp [ftIn, hL1, hL2, hL3])⟩
        rw [align.hDSS_dir t]; dsimp only
        have hSrJ : sRing j = cRing D hT ha0 hKFull shift ⟨if t.val ≤ capIdx then t.val else t.val + 2, by have := t.isLt; split_ifs <;> omega⟩ := congrArg (cRing D hT ha0 hKFull shift) (Fin.ext hIdxJ.symm)
        have hSrN : sRing ⟨(j.val + 1) % M, Nat.mod_lt _ hMPos⟩ = cRing D hT ha0 hKFull shift ⟨if (t.val + 1) % sk.K ≤ capIdx then (t.val + 1) % sk.K else (t.val + 1) % sk.K + 2, by have := Nat.mod_lt (t.val + 1) hKPos; split_ifs <;> omega⟩ := congrArg (cRing D hT ha0 hKFull shift) (Fin.ext hIdxN.symm)
        rw [hSrJ, hSrN]; simp

/-- **Single-cap (`c2 = 1`) `CapSkel301Iso` constructor (`mirror = false`).** -/
noncomputable def capSkel301Iso_of_cover (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅) (sk : Skel301) (hKFull : shellCount D = sk.K + 2)
    (shift capIdx diag : Nat) (hWF : checkSkel301D3WF sk 3 = true)
    (align : D3CapGeomAlign D hT ha0 sk hKFull shift capIdx diag hWF) :
    CapSkel301Iso D hT ha0 sk 3 hKFull shift false capIdx diag :=
  let P3 := skel301D3Props_of_wf hWF; let meta_ := mkSkelMeta301 sk 3
  let K := sk.K; let M := K + 2
  have hKPos : 0 < K := by have := P3.hK; omega
  have hMPos : 0 < M := by omega
  have hCapLt : capIdx < K := align.hCapLt
  have hKpEq : sk.Kp = K := by have := P3.hKpAdd; rw [align.hEarsEmpty] at this; simpa using this
  have hI2fId u (hu : u < K) : sk.i2f.getD u 0 = u := by
    have hGe : ∀ a, a < K → a ≤ sk.i2f.getD a 0 := fun a ha => by
      induction a with | zero => omega | succ k ih => have := P3.hI2fMono k (k + 1) (Nat.lt_succ_self k) (hKpEq ▸ ha); have := ih (by omega); omega
    have hLe : ∀ d, d < K → sk.i2f.getD (K - 1 - d) 0 ≤ K - 1 - d := fun d hd => by
      induction d with
      | zero => rw [Nat.sub_zero]; have := P3.hI2fLt (K - 1) (by rw [hKpEq]; omega); omega
      | succ m ih => have := P3.hI2fMono (K - 1 - (m + 1)) (K - 1 - m) (by omega) (by rw [hKpEq]; omega); have := ih (by omega); omega
    have := hGe u hu; have := hLe (K - 1 - u) (by omega); rw [show K - 1 - (K - 1 - u) = u by omega] at this; omega
  let w := canonicalDihedralWord D hT ha0 hKFull shift false
  have hWLen : w.length = M := canonicalDihedralWord_length D hT ha0 hKFull shift false
  have hWSum : w.sum = D.B := canonicalDihedralWord_sum_of_clean D hT ha0 hClean hKFull shift false
  have hBPos : 0 < D.B := by have := seven_le_boundary D; omega
  let sRing (j : Fin M) := cRing D hT ha0 hKFull shift j
  let bOf (j : Nat) := cBOf D hT ha0 hKFull shift j
  have hSRingInj := cRing_inj D hT ha0 hKFull shift
  have hSRingS := cRing_shell D hT ha0 hKFull shift
  let ssoF (j : Fin M) := (cPatch D hT ha0).outsideFace
    ((dihedralShellIdx hMPos shift false j).cast
      ((centralPatch_size_eq_shellCount (cPatch D hT ha0)).trans hKFull).symm)
  have hSsoDir := sso_dir_eq D hT ha0 hKFull shift
  have hSsoInj := sso_inj_of_dir hMPos sRing hSRingS hSRingInj bOf ssoF hSsoDir
  let oAAt (j : Fin M) (r : Fin (w.getD j.val 0)) := ownerStep D r.val (bOf ((j.val + M - 1) % M))
  let oBAt (j : Fin M) (r : Fin (w.getD j.val 0)) := D.boundary.next (oAAt j r)
  let fanF (j : Fin M) (r : Fin (w.getD j.val 0)) := boundaryEdgeFace D (oAAt j r)
  let part := clean_bnd_partition D hT ha0 hClean hKFull shift (by omega)
  have hStep := clean_outer_step D hT ha0 hClean hKFull shift
  have hWGetD (j : Fin M) : w.getD j.val 0 = fanDegree D (sRing j) :=
    canonicalDihedralWord_getD D hT ha0 hKFull shift false j.isLt
  have hFanDir (j : Fin M) (r : Fin (w.getD j.val 0)) : dirE (fanF j r) =
      {(sRing j, D.boundary.owner (oAAt j r)), (D.boundary.owner (oAAt j r), D.boundary.owner (oBAt j r)),
       (D.boundary.owner (oBAt j r), sRing j)} := by
    dsimp only [fanF, oAAt, oBAt]
    rw [(hStep j).2.2 r.val (Nat.lt_of_lt_of_eq r.isLt (hWGetD j))]
    ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hOAInj (j1 j2 : Fin M) (r1 : Fin (w.getD j1.val 0)) (r2 : Fin (w.getD j2.val 0)) (h : oAAt j1 r1 = oAAt j2 r2) : j1 = j2 ∧ r1.val = r2.val := by
    have hEq := (part.2 (oAAt j1 r1)).unique (show ownerStep D r1.val (bOf ((j1.val + M - 1) % M)) = oAAt j1 r1 from rfl) (y₁ := ⟨j1, ⟨r1.val, Nat.lt_of_lt_of_eq r1.isLt (hWGetD j1)⟩⟩) (y₂ := ⟨j2, ⟨r2.val, Nat.lt_of_lt_of_eq r2.isLt (hWGetD j2)⟩⟩) (show ownerStep D r2.val (bOf ((j2.val + M - 1) % M)) = oAAt j1 r1 from h.symm)
    exact ⟨congrArg Sigma.fst hEq, by have h1 := congrArg Sigma.fst hEq; dsimp at h1; cases h1; exact congrArg (fun p => p.2.val) hEq⟩
  let i2fC t := if t ≤ capIdx then t else t + 2
  let iP (j : Nat) := if j < capIdx then (j + K - 1) % K else if j = capIdx then (capIdx + K - 1) % K else if j = capIdx + 1 then capIdx else if j = capIdx + 2 then 0 else ((j - 2) + K - 1) % K
  let iC (j : Nat) := if j < capIdx then j else if j = capIdx then capIdx else if j = capIdx + 1 then 0 else if j = capIdx + 2 then capIdx else j - 2
  let iN (j : Nat) := if j < capIdx then (j + 1) % K else if j = capIdx then 0 else if j = capIdx + 1 then 0 else if j = capIdx + 2 then (capIdx + 1) % K else ((j - 2) + 1) % K
  let cP (j : Nat) := decide (j = capIdx + 2)
  let cC (j : Nat) := decide (j = capIdx + 1 ∨ j = capIdx + 2)
  let cN (j : Nat) := decide (j = capIdx ∨ j = capIdx + 1)
  let oL (j : Nat) : Int := if j = capIdx + 1 then 1 else if j = capIdx + 2 then 2 else 0
  let oR (j : Nat) : Int := if j = capIdx then 1 else if j = capIdx + 1 then 2 else if j = capIdx + 2 then 3 else 0
  let cSc (j : Nat) : Int := if j = capIdx + 1 then 1 else if j = capIdx + 2 then 2 else 0
  let cSn (j : Nat) : Int := if j = capIdx then 1 else if j = capIdx + 1 then 2 else 0
  let hP (j : Nat) := decide (j ≠ capIdx + 2)
  let hC (j : Nat) := decide (j ≠ capIdx + 1)
  let hN (j : Nat) := decide (j ≠ capIdx ∧ j ≠ capIdx + 1)
  let vsiAt (j : Fin M) : V301 :=
    if j.val = capIdx + 1 then meta_.svCap 1 (w.getD j.val 0) diag
    else if j.val = capIdx + 2 then meta_.svCap 2 (w.getD j.val 0) diag
    else meta_.sv (iC j.val) (w.getD j.val 0)
  let ftIn (j : Fin M) : Nat := if j.val = capIdx ∨ j.val = capIdx + 1 ∨ j.val = capIdx + 2 then 6 else 2
  have hLinkP := fun j : Fin M => cap_linkP hKPos hCapLt j
  let rD v := if h : ∃ dj : Fin sk.d, (align.deepBij dj).val = v then meta_.dv.getD (Classical.choose h).val default else default
  let rS v := if h : ∃ j : Fin M, sRing j = v then vsiAt (Classical.choose h) else default
  let rB k := if h : ∃ p : Σ j : Fin M, Fin (w.getD j.val 0), oAAt p.1 p.2 = k then
    let p := Classical.choose h
    if p.2.val = 0 then linkORB301 meta_ (iC ((p.1.val + M - 1) % M)) (k301LocalAt w ((p.1.val + M - 1) % M)) (k301LocalAt w p.1.val) (cC ((p.1.val + M - 1) % M)) (cN ((p.1.val + M - 1) % M)) (oR ((p.1.val + M - 1) % M)) (hC ((p.1.val + M - 1) % M))
    else meta_.o3 (if hC p.1.val then iC p.1.val else 0) (if p.2.val - 1 > 0 then 1 else 0) (if p.2.val - 1 < w.getD p.1.val 0 - 2 then 1 else 0) (cC p.1.val) (cSc p.1.val)
    else default
  let vRole := mkVRole301 D rD rS rB
  have hDR dj : vRole (align.deepBij dj).val = meta_.dv.getD dj.val default := by
    change mkVRole301 D rD rS rB (align.deepBij dj).val = _
    rw [mkVRole301_deep D rD rS rB (align.deepBij dj).property]; dsimp [rD]
    have hE : ∃ x, (align.deepBij x).val = (align.deepBij dj).val := ⟨dj, rfl⟩
    rw [dite_eq_left hE, align.deepBij.injective (Subtype.ext (Classical.choose_spec hE))]
  have hSR (j : Fin M) : vRole (sRing j) = vsiAt j := by
    change mkVRole301 D rD rS rB (sRing j) = _
    rw [mkVRole301_shell D rD rS rB (hSRingS j)]; dsimp [rS]
    have hE : ∃ x, sRing x = sRing j := ⟨j, rfl⟩
    rw [dite_eq_left hE, hSRingInj (Classical.choose_spec hE)]
  have hBRoleOA (j : Fin M) (r : Fin (w.getD j.val 0)) : vRole (D.boundary.owner (oAAt j r)) =
      oWithCut301 0 (if r.val = 0 then linkORB301 meta_ (iC ((j.val + M - 1) % M)) (k301LocalAt w ((j.val + M - 1) % M)) (k301LocalAt w j.val) (cC ((j.val + M - 1) % M)) (cN ((j.val + M - 1) % M)) (oR ((j.val + M - 1) % M)) (hC ((j.val + M - 1) % M))
        else meta_.o3 (if hC j.val then iC j.val else 0) (if r.val - 1 > 0 then 1 else 0) (if r.val - 1 < w.getD j.val 0 - 2 then 1 else 0) (cC j.val) (cSc j.val)) 0 := by
    change mkVRole301 D rD rS rB (D.boundary.owner (oAAt j r)) = _
    rw [mkVRole301_bnd D rD rS rB]; dsimp [rB, oWithCut301]
    have hE : ∃ p : Σ j0 : Fin M, Fin (w.getD j0.val 0), oAAt p.1 p.2 = oAAt j r := ⟨⟨j, r⟩, rfl⟩
    rw [dite_eq_left hE]
    have hEq : Classical.choose hE = ⟨j, r⟩ := by
      have ⟨hj, hr⟩ := hOAInj _ _ _ _ (Classical.choose_spec hE)
      cases hc : Classical.choose hE with | mk j' r' =>
      rw [hc] at hj hr; dsimp only at hj hr; subst hj; exact congrArg (Sigma.mk j') (Fin.ext hr)
    rw [hEq]
  have hBOfRole (j : Fin M) : vRole (D.boundary.owner (bOf j.val)) =
      oWithCut301 0 (linkORB301 meta_ (iC j.val) (k301LocalAt w j.val) (k301LocalAt w ((j.val + 1) % M)) (cC j.val) (cN j.val) (oR j.val) (hC j.val)) 0 :=
    cap_bOf_role hMPos meta_ w hWLen (hWSum ▸ hBPos) bOf oAAt
      (fun j' _ => ownerStep_zero_eq D _)
      (fun j' h0 => by have h1 := (hStep j').1; rw [← hWGetD j', h0, ownerStep_zero_eq] at h1; exact h1)
      iC cC cN oR hC (fun j => (hLinkP j).1) vRole
      (fun j' h => by simpa only [ite_true] using hBRoleOA j' ⟨0, h⟩) j
  have hDssTy u : canonFaceType301 D (align.dssFace u) = 2 := by obtain ⟨h01, h12, h02, _, _, _, _, _, _, hv⟩ := posTri_of_dir D (align.hDSS_dir u); exact (canonFaceType301_eq_of_types D _ h01 h12 h02 hv).2.2.1 (hSRingS _) (hSRingS _) (align.deepBij _).property
  have hSsoTy j : canonFaceType301 D (ssoF j) = 5 := by
    obtain ⟨h01, h12, h02, _, _, _, _, _, _, hv⟩ := posTri_of_dir D (hSsoDir j)
    have hv' : (ssoF j).val = {sRing ⟨(j.val + 1) % M, Nat.mod_lt _ hMPos⟩, D.boundary.owner (bOf j.val), sRing j} := by
      rw [hv]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => by rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl),
        fun h => by rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl)⟩
    exact (canonFaceType301_eq_of_types D _ h02 h12.symm h01 hv').2.2.2.2.1 (hSRingS _) (D.boundary.owner_boundary _) (hSRingS _)
  have hFanTy j r : canonFaceType301 D (fanF j r) = 4 := by obtain ⟨h01, h12, h02, _, _, _, _, _, _, hv⟩ := posTri_of_dir D (hFanDir j r); exact (canonFaceType301_eq_of_types D _ h01 h12 h02 hv).2.2.2.2.2 (hSRingS _) (D.boundary.owner_boundary _) (D.boundary.owner_boundary _)
  have hCapATy : canonFaceType301 D align.capFaceA = 6 := by have hc := align.hCap_dir; dsimp only at hc; split_ifs at hc <;> (obtain ⟨h01, h12, h02, _, _, _, _, _, _, hv⟩ := posTri_of_dir D hc.1; exact (canonFaceType301_eq_of_types D _ h01 h12 h02 hv).2.2.2.1 (hSRingS _) (hSRingS _) (hSRingS _))
  have hCapBTy : canonFaceType301 D align.capFaceB = 6 := by have hc := align.hCap_dir; dsimp only at hc; split_ifs at hc <;> (obtain ⟨h01, h12, h02, _, _, _, _, _, _, hv⟩ := posTri_of_dir D hc.2; exact (canonFaceType301_eq_of_types D _ h01 h12 h02 hv).2.2.2.1 (hSRingS _) (hSRingS _) (hSRingS _))
  have hDddTy j : canonFaceType301 D (align.dddFace j) = 1 := by obtain ⟨h01, h12, h02, _, _, _, _, _, _, hv⟩ := posTri_of_dir D (align.hDDD_dir j); exact (canonFaceType301_eq_of_types D _ h01 h12 h02 hv).1 (align.deepBij _).property (align.deepBij _).property (align.deepBij _).property
  have hSddTy i j : canonFaceType301 D (align.sddFace i j) = 3 := by obtain ⟨h01, h12, h02, _, _, _, _, _, _, hv⟩ := posTri_of_dir D (align.hSDD_dir i j); exact (canonFaceType301_eq_of_types D _ h01 h12 h02 hv).2.1 (hSRingS _) (align.deepBij _).property (align.deepBij _).property
  have hFIn := cap_hFIn align hKPos hDssTy hCapATy hCapBTy
  let hN' (j : Nat) := decide (j ≠ capIdx)
  let iN' (j : Nat) := if j < capIdx then (j + 1) % K else if j = capIdx then 0 else if j = capIdx + 1 then capIdx else if j = capIdx + 2 then (capIdx + 1) % K else ((j - 2) + 1) % K
  have hLinkEq := cap_linkEq meta_ hKPos capIdx w vsiAt ftIn
  have hCoreShell' (i : Fin sk.K) : vRole (sRing ⟨i2fC i.val, by dsimp [i2fC, K, M]; split_ifs <;> omega⟩) = meta_.sv i.val (w.getD (i2fC i.val) 0) := by
    rw [hSR]; dsimp only [vsiAt, iC, i2fC]
    by_cases h : i.val ≤ capIdx
    · simp only [h, show ¬(i.val = capIdx + 1) by omega, show ¬(i.val = capIdx + 2) by omega, ↓reduceIte]
      by_cases hlt : i.val < capIdx
      · simp only [hlt, ↓reduceIte]
      · simp only [show i.val = capIdx by omega, lt_irrefl, ↓reduceIte]
    · simp only [h, show ¬(i.val + 2 = capIdx + 1) by omega, show ¬(i.val + 2 = capIdx + 2) by omega,
        show ¬(i.val + 2 < capIdx) by omega, show ¬(i.val + 2 = capIdx) by omega, ↓reduceIte, Nat.add_sub_cancel]
  have hCent := central_sdd_dss_iso D sk 3 P3 vRole (fun _ => 0) (fun _ => 0) none align.deepBij
    (fun i => sRing ⟨i2fC i.val, by dsimp [i2fC, K, M]; split_ifs <;> omega⟩) (fun _ => hSRingS _)
    (fun a b h => Fin.ext (by have := congrArg Fin.val (hSRingInj h); dsimp [i2fC] at this; split_ifs at this <;> omega))
    (fun i => meta_.sv i.val (w.getD (i2fC i.val) 0)) hCoreShell' hDR
    align.dddFace align.hDDD_eq align.hDDD_dir align.sddFace
    (fun i j _ _ _ _ _ h => by have := align.hSDD_dir i j; rw [h] at this; exact this) align.hSDD_inj
    (fun u => align.dssFace ⟨u.val, Nat.lt_of_lt_of_eq u.isLt hKpEq⟩)
    (fun u => by
      have huK : u.val < K := Nat.lt_of_lt_of_eq u.isLt hKpEq
      have hNxt : (u.val + 1) % sk.Kp = (u.val + 1) % K := congrArg (fun x => (u.val + 1) % x) hKpEq
      have hI2fN : sk.i2f.getD ((u.val + 1) % K) 0 = (u.val + 1) % K := hI2fId ((u.val + 1) % K) (Nat.mod_lt _ hKPos)
      have := align.hDSS_dir ⟨u.val, huK⟩; dsimp only at this
      rw [hNxt, hI2fId u.val huK, hI2fN]
      simp only [Nat.mod_eq_of_lt (show u.val < sk.K from huK),
        Nat.mod_eq_of_lt (show (u.val + 1) % K < sk.K from Nat.mod_lt _ hKPos)]
      exact this)
    (fun u => if u.val = capIdx then 6 else 5)
    (fun u => by
      have huK : u.val < K := Nat.lt_of_lt_of_eq u.isLt hKpEq
      have hNxt : (u.val + 1) % sk.Kp = (u.val + 1) % K := congrArg (fun x => (u.val + 1) % x) hKpEq
      have hI2fN : sk.i2f.getD ((u.val + 1) % K) 0 = (u.val + 1) % K := hI2fId ((u.val + 1) % K) (Nat.mod_lt _ hKPos)
      rw [hNxt, hI2fId u.val huK, hI2fN]
      simp only [Nat.mod_eq_of_lt (show u.val < sk.K from huK),
        Nat.mod_eq_of_lt (show (u.val + 1) % K < sk.K from Nat.mod_lt _ hKPos)]
      by_cases hC : u.val = capIdx
      · rw [ite_eq_left hC]; have hc := align.hCap_dir; dsimp only at hc
        rcases align.hDiag01 with hd | hd <;> simp only [hd, ↓reduceIte, one_ne_zero] at hc
        · refine ⟨align.capFaceA, ?_, hCapATy⟩; rw [hc.1]; simp only [Finset.mem_insert, Finset.mem_singleton, sRing, i2fC, hC]; exact Or.inr (Or.inr (by simp only [le_refl, ↓reduceIte, K]))
        · refine ⟨align.capFaceA, ?_, hCapATy⟩; rw [hc.1]; simp only [Finset.mem_insert, Finset.mem_singleton, sRing, i2fC, hC]; exact Or.inr (Or.inr (by simp only [le_refl, ↓reduceIte, K]))
      · rw [ite_eq_right hC]
        refine ⟨ssoF ⟨i2fC u.val, by dsimp [i2fC, K]; split_ifs <;> omega⟩, ?_, hSsoTy _⟩
        rw [hSsoDir]; simp only [Finset.mem_insert, Finset.mem_singleton]
        refine Or.inl ?_
        have hEqN : i2fC ((u.val + 1) % K) = (i2fC u.val + 1) % M := by
          dsimp only [i2fC]
          by_cases h1 : u.val < capIdx
          · rw [Nat.mod_eq_of_lt (by omega : u.val + 1 < K), ite_eq_left (by omega), ite_eq_left (by omega), Nat.mod_eq_of_lt (by omega)]
          · rw [ite_eq_right (by omega : ¬ u.val ≤ capIdx)]
            by_cases h3 : u.val + 1 < K
            · rw [Nat.mod_eq_of_lt h3, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
            · rw [show u.val + 1 = K by omega, Nat.mod_self, ite_eq_left (Nat.zero_le _), show u.val + 2 + 1 = M by omega, Nat.mod_self]
        exact congrArg (fun x => (x, _)) (congrArg sRing (Fin.ext hEqN)))
  let odInt := mkOdInt301 D sk 3 hKPos (fun i => sRing ⟨i2fC i.val, by dsimp [i2fC]; split_ifs <;> omega⟩)
    (fun u => (align.deepBij ⟨sk.dssDeep.getD u.val 0 % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val)
  have hLink := link_cycle_iso_gen D vRole odInt (fun _ => 0) (fun _ => 0) none meta_ 0 3 (Or.inr rfl) hMPos w hWLen (hWSum ▸ hBPos)
    sRing hSRingS bOf (fun j => (hFIn j).choose) ftIn (fun j => (hFIn j).choose_spec) ssoF hSsoDir
    iP iC iN' cP cC cN oL oR cSc cSn hP hC hN' hLinkP vsiAt hSR hCent.2.1 oAAt oBAt fanF hFanDir
    (fun j h => ownerStep_zero_eq D _)
    (fun j h => by dsimp only [oAAt, oBAt]; rw [owner_next_eq_step, show w.getD j.val 0 - 1 + 1 = w.getD j.val 0 by omega, hWGetD j]; exact (hStep j).1)
    (fun j r h => owner_next_eq_step D _ r)
    (fun j h0 => by have h1 := (hStep j).1; rw [← hWGetD j, h0, ownerStep_zero_eq] at h1; exact h1)
    (fun _ => (false, 0)) (fun _ => (false, 0))
    (fun j => List.replicate (befEdgeCount (w.getD j 0)) (false, 0, 0))
    (fun j => List.replicate (aftEdgeCount (w.getD ((j + 1) % M) 0)) (false, 0, 0))
    (fun _ _ => by simp) (fun _ _ => by simp) (fun _ => 0) (Or.inl rfl) (fun _ => rfl)
    (fun _ _ _ => by simp [vertexCutFlags301]) (fun _ _ _ => by simp [vertexCutFlags301])
    (fun j r => Or.inl ⟨oAAt j r, rfl, rfl, by
      have hrLt := r.isLt
      split_ifs with h1 h2
      · simp only [h1, List.getD_eq_getElem?_getD, befEdgeCount, List.getElem?_replicate]; rfl
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
        rw [ite_eq_left (by
          have hGe2 : 2 ≤ w.getD j.val 0 := by omega
          have hEq : w.getD (((j.val + M - 1) % M + 1) % M) 0 = w.getD j.val 0 := by
            rw [Nat.mod_add_mod, show j.val + M - 1 + 1 = j.val + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          change 0 < aftEdgeCount (w.getD (((j.val + M - 1) % M + 1) % M) 0)
          rw [hEq]; unfold aftEdgeCount; rw [ite_eq_left hGe2]; omega)]; rfl
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
        rw [ite_eq_left (by
          change r.val - 1 < befEdgeCount (w.getD j.val 0)
          unfold befEdgeCount; rw [ite_eq_right (by simpa [beq_iff_eq] using h1), ite_eq_left (by omega)]; omega)]; rfl⟩) hBRoleOA hBOfRole
  cap_pack (hClean := hClean) align P3 hKPos hKpEq hI2fId w hWLen hWSum sRing (fun _ => rfl) ssoF hSsoInj oAAt oBAt fanF (fun _ _ => rfl) hOAInj
    vRole odInt hCent.1 hDR hCoreShell'
    (by rw [hSR]; dsimp only [vsiAt]; simp only [↓reduceIte]; rfl)
    (by rw [hSR]; dsimp only [vsiAt]; simp only [show capIdx + 2 ≠ capIdx + 1 by omega, ↓reduceIte]; rfl)
    hCent.2.2.1 hCent.2.2.2.1 hCent.2.2.2.2
    (cap_face_iso_cap align hKPos sRing hSRingS (fun _ => rfl) bOf ssoF hSsoDir hDssTy hSsoTy hCapATy hCapBTy vRole odInt hCent.2.1)
    (fun j q hq => by
      have hL := (hLink j).1 q (by simp only [linkSymDescs, List.length_cons, List.length_append, linkRunDescs, List.length_map, List.length_zipIdx, List.length_zip, linkBefDesc_len, linkAftDesc_len, List.length_replicate, k301LocalAt_fst, Nat.min_self]; dsimp only [K, M] at *; omega)
      have hE1 := congrArg (fun p => p.1.getD q default) (hLinkEq j)
      have hL' : FaceIso301 D vRole odInt (fun _ => 0) (fun _ => 0) none _ ((linkSymDescs meta_ 0 3 (iP j.val) (iC j.val) (iN j.val) (vsiAt j) (vsiAt ⟨(j.val + 1) % M, Nat.mod_lt _ hMPos⟩) (k301LocalAt w j.val) (k301LocalAt w ((j.val + 1) % M)) (ftIn j) (cP j.val) (cC j.val) (cN j.val) (oL j.val) (oR j.val) (cSc j.val) (cSn j.val) (hP j.val) (hC j.val) (hN j.val) (false, 0) (false, 0) (List.replicate (befEdgeCount (w.getD j.val 0)) (false, 0, 0)) (List.replicate (aftEdgeCount (w.getD ((j.val + 1) % M) 0)) (false, 0, 0))).1.getD q default) := hE1 ▸ hL
      dsimp only [K, M] at hq ⊢
      by_cases h0 : q = 0
      · subst h0; rw [dite_eq_left rfl] at hL'; rw [List.getElem_cons_zero]; exact hL'
      · rw [dite_eq_right h0] at hL'
        cases q with | zero => exact absurd rfl h0 | succ q1 =>
        rw [List.getElem_cons_succ]
        simp only [Nat.add_sub_cancel] at hL'
        by_cases hB : q1 < befEdgeCount (w.getD j.val 0)
        · rw [dite_eq_left hB] at hL'; rw [List.getElem_append_left (by rw [List.length_ofFn]; exact hB), List.getElem_ofFn]; exact hL'
        · rw [dite_eq_right hB] at hL'; rw [List.getElem_append_right (by rw [List.length_ofFn]; omega), List.getElem_ofFn]; exact hL')
    (fun j q hq => by
      have hL := (hLink j).2 q hq
      rw [hLinkEq j] at hL
      have hMv : (if q < befEdgeCount (w.getD j.val 0) then (List.replicate (befEdgeCount (w.getD j.val 0)) ((false, (0 : Int), (0 : Int)))).getD q default
          else (List.replicate (aftEdgeCount (w.getD ((j.val + 1) % M) 0)) ((false, (0 : Int), (0 : Int)))).getD (q - befEdgeCount (w.getD j.val 0)) default) = (false, 0, 0) := by
        by_cases hB : q < befEdgeCount (w.getD j.val 0)
        · rw [ite_eq_left hB, List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hB]; rfl
        · rw [ite_eq_right hB, List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left (by dsimp only [K, M] at hq ⊢; omega)]; rfl
      rw [hMv] at hL
      dsimp only [K, M] at hq ⊢
      by_cases hB : q < befEdgeCount (w.getD j.val 0)
      · rw [dite_eq_left hB] at hL; rw [List.getElem_append_left (by rw [List.length_ofFn]; exact hB), List.getElem_ofFn]; exact ⟨hL, rfl⟩
      · rw [dite_eq_right hB] at hL; rw [List.getElem_append_right (by rw [List.length_ofFn]; omega), List.getElem_ofFn]; exact ⟨hL, rfl⟩)
    hDddTy hSddTy hDssTy hSsoTy hFanTy hCapATy hCapBTy rfl

/-- **`Skel301CapMatch` exported directly from `capSkel301Iso_of_cover`.** -/
noncomputable def skel301CapMatch_of_cover (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅) (sk : Skel301) (hKFull : shellCount D = sk.K + 2)
    (shift capIdx diag : Nat) (hWF : checkSkel301D3WF sk 3 = true)
    (align : D3CapGeomAlign D hT ha0 sk hKFull shift capIdx diag hWF) :
    Skel301CapMatch D hT ha0 sk 3 hKFull shift false capIdx diag :=
  skel301CapMatch_of_iso (capSkel301Iso_of_cover D hT ha0 hClean sk hKFull shift capIdx diag hWF align)

private theorem excised_pref_le {K B0 : Nat} (hKPos : 0 < K) (word : List Nat) (hWLen : word.length = K) (hWSum : word.sum = B0) :
    let stepCnt := (List.range K).map fun j => stepBndEdgeCount (word.getD j 0) (word.getD ((j + 1) % K) 0)
    (∀ t < K, (stepCnt.take t).sum + stepBndEdgeCount (word.getD t 0) (word.getD ((t + 1) % K) 0) ≤ B0) ∧
    aftEdgeCount (word.getD 0 0) ≤ B0 := by
  intro stepCnt
  have hS : stepCnt.sum = B0 := by rw [step_edge_sum_eq hKPos word hWLen, hWSum]
  have hL : stepCnt.length = K := by simp [stepCnt]
  refine ⟨fun t ht => ?_, ?_⟩
  · have htL : t < stepCnt.length := by rw [hL]; exact ht
    have hG : stepCnt[t]'htL = stepBndEdgeCount (word.getD t 0) (word.getD ((t + 1) % K) 0) := by simp [stepCnt]
    have hTk : (stepCnt.take (t + 1)).sum ≤ stepCnt.sum := by
      have hEq := congrArg List.sum (List.take_append_drop (t + 1) stepCnt)
      rw [List.sum_append] at hEq; omega
    rw [List.take_succ_eq_append_getElem htL, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, hG, hS] at hTk
    exact hTk
  · have h0 : word.getD 0 0 ≤ word.sum := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (by rw [List.getD, List.getElem?_eq_getElem (by rw [hWLen]; exact hKPos)]; exact List.getElem_mem (by rw [hWLen]; exact hKPos))
    rw [hWSum] at h0; unfold aftEdgeCount; split_ifs <;> omega

private theorem e1ProxAt_mod (B0 cutPos e : Nat) : e1ProxAt B0 cutPos (e % B0) = e1ProxAt B0 cutPos e := by
  unfold e1ProxAt; simp only [Nat.mod_mod]

private theorem excised_eOf_inj {B cutPos : Nat} (hB7 : 7 ≤ B) (kEar k1 k2 : Fin B)
    (h1Ne : k1 ≠ kEar) (h2Ne : k2 ≠ kEar)
    (hEq : ((k1.val + B - (kEar.val + 1)) % B + (cutPos + 1) % (B - 1)) % (B - 1) =
           ((k2.val + B - (kEar.val + 1)) % B + (cutPos + 1) % (B - 1)) % (B - 1)) : k1 = k2 := by
  have hB0 : 0 < B - 1 := by omega
  have hAddInj (a b c m : Nat) (ha : a < m) (hb : b < m) (hc : c < m) (h : (a + c) % m = (b + c) % m) : a = b := by
    by_cases c1 : a + c < m <;> by_cases c2 : b + c < m
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h; omega
    · rw [Nat.mod_eq_of_lt c1, show b + c = (b + c - m) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [show a + c = (a + c - m) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt c2] at h; omega
    · rw [show a + c = (a + c - m) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          show b + c = (b + c - m) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
  have hLtB0 (k : Fin B) (hne : k ≠ kEar) : (k.val + B - (kEar.val + 1)) % B < B - 1 := by
    have hP : k.val ≠ kEar.val := fun h => hne (Fin.ext h)
    have := k.isLt; have := kEar.isLt
    by_cases c : kEar.val + 1 ≤ k.val
    · rw [show k.val + B - (kEar.val + 1) = (k.val - (kEar.val + 1)) + B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hMod := hAddInj _ _ _ (B - 1) (hLtB0 k1 h1Ne) (hLtB0 k2 h2Ne) (Nat.mod_lt (cutPos + 1) hB0) hEq
  have := k1.isLt; have := k2.isLt; have := kEar.isLt; apply Fin.ext
  by_cases c1 : kEar.val + 1 ≤ k1.val <;> by_cases c2 : kEar.val + 1 ≤ k2.val
  · rw [show k1.val + B - (kEar.val + 1) = (k1.val - (kEar.val + 1)) + B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), show k2.val + B - (kEar.val + 1) = (k2.val - (kEar.val + 1)) + B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hMod; omega
  · rw [show k1.val + B - (kEar.val + 1) = (k1.val - (kEar.val + 1)) + B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hMod; omega
  · rw [Nat.mod_eq_of_lt (by omega), show k2.val + B - (kEar.val + 1) = (k2.val - (kEar.val + 1)) + B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hMod; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hMod; omega

private theorem excised_eOf_geom (D : C30) (kEar : Fin D.B) (cutPos : Nat)
    (hB7 : 7 ≤ D.B) (hCutLt : cutPos < D.B - 1) :
    let B0 := D.B - 1
    let eOf (k : Fin D.B) := ((k.val + D.B - (kEar.val + 1)) % D.B + (cutPos + 1) % B0) % B0
    eOf (ownerPrev D kEar) = cutPos ∧ eOf (D.boundary.next kEar) = (cutPos + 1) % B0 := by
  intro B0 eOf
  have hPosPrev : ((ownerPrev D kEar).val + D.B - (kEar.val + 1)) % D.B = B0 - 1 := by
    have h1 : ((ownerPrev D kEar).val + 1) % D.B = kEar.val := by
      have := congrArg Fin.val (owner_next_prev D kEar)
      rw [show D.boundary.next (ownerPrev D kEar) = ownerStep D 1 (ownerPrev D kEar) by rw [← owner_next_eq_step D _ 0, ownerStep_zero_eq], ownerStep_val] at this; exact this
    have hp := (ownerPrev D kEar).isLt; have hk := kEar.isLt
    by_cases c : (ownerPrev D kEar).val + 1 < D.B
    · rw [Nat.mod_eq_of_lt c] at h1; rw [show (ownerPrev D kEar).val + D.B - (kEar.val + 1) = D.B - 2 by omega, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show (ownerPrev D kEar).val + 1 = D.B by omega, Nat.mod_self] at h1
      rw [← h1, show (ownerPrev D kEar).val + D.B - (0 + 1) = (D.B - 2) + D.B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨?_, ?_⟩
  · dsimp only [eOf]; rw [hPosPrev]
    by_cases c : cutPos + 1 < B0
    · rw [Nat.mod_eq_of_lt c, show B0 - 1 + (cutPos + 1) = cutPos + B0 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hCutLt]
    · rw [show cutPos + 1 = B0 by omega, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; omega
  · dsimp only [eOf]; have h1 : (D.boundary.next kEar).val = (kEar.val + 1) % D.B := by
      have := congrArg Fin.val (owner_next_eq_step D kEar 0); rw [ownerStep_zero_eq, ownerStep_val] at this; exact this
    have hP : ((D.boundary.next kEar).val + D.B - (kEar.val + 1)) % D.B = 0 := by
      rw [h1]; by_cases c : kEar.val + 1 < D.B
      · rw [Nat.mod_eq_of_lt c, show kEar.val + 1 + D.B - (kEar.val + 1) = D.B by omega, Nat.mod_self]
      · have := kEar.isLt; rw [show kEar.val + 1 = D.B by omega, Nat.mod_self, Nat.zero_add, Nat.sub_self, Nat.zero_mod]
    rw [hP, Nat.zero_add, Nat.mod_mod]

private theorem excised_psi_cancel (D : C30) (kEar : Fin D.B) (psiMode cutPos : Nat) (hPsiM : psiMode = 0 ∨ psiMode = 3)
    (hB7 : 7 ≤ D.B) (hCutLt : cutPos < D.B - 1) :
    let B0 := D.B - 1
    let eOf (k : Fin D.B) := ((k.val + D.B - (kEar.val + 1)) % D.B + (cutPos + 1) % B0) % B0
    let wiB (k : Fin D.B) : Int := if psiMode == 0 then 0 else (e1MoveAt B0 cutPos (eOf k)).wi
    let wjB (k : Fin D.B) : Int := if psiMode == 0 then 0 else (e1MoveAt B0 cutPos (eOf k)).wj
    let wiCut : Int := if psiMode == 0 then 0 else (e1MoveAt B0 cutPos cutPos).wi
    let wjCut : Int := if psiMode == 0 then 0 else (e1MoveAt B0 cutPos cutPos).wj
    psiMode = 0 ∨ (wjB (ownerPrev D (ownerPrev D kEar)) + wiCut = 0 ∧ wiB (D.boundary.next kEar) + wjCut = 0 ∧
      ∀ k : Fin D.B, k ≠ kEar → k ≠ ownerPrev D kEar → k ≠ D.boundary.next kEar → wiB k + wjB (ownerPrev D k) = 0) := by
  intro B0 eOf wiB wjB wiCut wjCut
  have hB0Pos : 0 < B0 := by omega
  rcases hPsiM with rfl | rfl; · exact Or.inl rfl
  right; simp only [wiB, wjB, wiCut, wjCut, show ((3 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hEOfPrev, hEOfNext⟩ : eOf (ownerPrev D kEar) = cutPos ∧ eOf (D.boundary.next kEar) = (cutPos + 1) % B0 :=
    excised_eOf_geom D kEar cutPos hB7 hCutLt
  have hCutMv : (e1MoveAt B0 cutPos cutPos).wi = 1 ∧ (e1MoveAt B0 cutPos cutPos).wj = 1 := by simp [e1MoveAt]
  have hNxtMv : (e1MoveAt B0 cutPos ((cutPos + 1) % B0)).wi = -1 := by
    unfold e1MoveAt
    have hne : (cutPos + 1) % B0 ≠ cutPos := by by_cases c : cutPos + 1 < B0 <;> [ (rw [Nat.mod_eq_of_lt c]; omega) ; (rw [show cutPos + 1 = B0 by omega, Nat.mod_self]; omega) ]
    have hne2 : ((cutPos + 1) % B0 + 1) % B0 ≠ cutPos := by rw [Nat.mod_add_mod]; by_cases c : cutPos + 2 < B0 <;> [ (rw [Nat.mod_eq_of_lt c]; omega) ; (rw [show cutPos + 2 = B0 + (cutPos + 2 - B0) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega) ]
    rw [ite_eq_right (by simpa [beq_iff_eq] using hne), ite_eq_right (by simpa [beq_iff_eq] using hne2), ite_eq_left (by simp)]
  have hEOfStep (k : Fin D.B) (h1 : k ≠ kEar) (h3 : k ≠ D.boundary.next kEar) : (eOf (ownerPrev D k) + 1) % B0 = eOf k := by
    dsimp [eOf]; have := (ownerPrev D k).isLt; have := k.isLt; have := kEar.isLt
    have hP : (ownerPrev D k).val = (k.val + D.B - 1) % D.B := by rw [← boundaryPrev_eq_ownerPrev]; rfl
    have hNe0 : (k.val + D.B - (kEar.val + 1)) % D.B ≠ 0 := by
      intro hz; apply h3; apply Fin.ext
      have hNxtV := congrArg Fin.val (owner_next_eq_step D kEar 0); rw [ownerStep_zero_eq, ownerStep_val] at hNxtV
      by_cases c : kEar.val + 1 ≤ k.val
      · rw [show k.val + D.B - (kEar.val + 1) = (k.val - (kEar.val + 1)) + D.B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hz
        rw [hNxtV, Nat.mod_eq_of_lt (by omega)]; omega
      · by_cases c2 : k.val = 0 ∧ kEar.val + 1 = D.B
        · rw [hNxtV, c2.2, Nat.mod_self, c2.1]
        · rw [Nat.mod_eq_of_lt (by omega)] at hz; omega
    have hStepD : ((ownerPrev D k).val + D.B - (kEar.val + 1)) % D.B + 1 = (k.val + D.B - (kEar.val + 1)) % D.B := by
      have hModEq : (((ownerPrev D k).val + D.B - (kEar.val + 1)) % D.B + 1) % D.B = (k.val + D.B - (kEar.val + 1)) % D.B := by
        have hPV : (ownerPrev D k).val = if 1 ≤ k.val then k.val - 1 else D.B - 1 := by
          rw [hP]; by_cases ck : 1 ≤ k.val
          · rw [ite_eq_left ck, show k.val + D.B - 1 = (k.val - 1) + D.B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · have hk0 : k.val = 0 := by omega
            rw [ite_eq_right ck, hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_add_mod, hPV]
        by_cases ck : 1 ≤ k.val
        · rw [ite_eq_left ck, show k.val - 1 + D.B - (kEar.val + 1) + 1 = k.val + D.B - (kEar.val + 1) by omega]
        · have hk0 : k.val = 0 := by omega
          rw [ite_eq_right ck, hk0, show D.B - 1 + D.B - (kEar.val + 1) + 1 = (0 + D.B - (kEar.val + 1)) + D.B by omega, Nat.add_mod_right]
      have hLt : ((ownerPrev D k).val + D.B - (kEar.val + 1)) % D.B + 1 < D.B := by
        have := Nat.mod_lt ((ownerPrev D k).val + D.B - (kEar.val + 1)) (by omega : 0 < D.B)
        by_contra hge; have heq : ((ownerPrev D k).val + D.B - (kEar.val + 1)) % D.B + 1 = D.B := by omega
        rw [heq, Nat.mod_self] at hModEq; exact hNe0 hModEq.symm
      rw [Nat.mod_eq_of_lt hLt] at hModEq; exact hModEq
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show ((ownerPrev D k).val + D.B - (kEar.val + 1)) % D.B + (cutPos + 1) % B0 + 1 = (((ownerPrev D k).val + D.B - (kEar.val + 1)) % D.B + 1) + (cutPos + 1) % B0 by omega, hStepD]
  have hP2 : (eOf (ownerPrev D (ownerPrev D kEar)) + 1) % B0 = cutPos := by
    rw [← hEOfPrev]; exact hEOfStep (ownerPrev D kEar)
      (by intro h; have := congrArg D.boundary.next h; rw [owner_next_prev] at this; exact owner_ne_next D kEar this)
      (by intro h; have h2 := congrArg D.boundary.next h
          rw [owner_next_prev, show D.boundary.next (D.boundary.next kEar) = ownerStep D 2 kEar by rw [← owner_next_eq_step D kEar 1, ← owner_next_eq_step D kEar 0, ownerStep_zero_eq]] at h2
          exact owner_ne_step2 D kEar h2)
  refine ⟨?_, ?_, ?_⟩
  · rw [hCutMv.1]; unfold e1MoveAt
    rw [ite_eq_right (by intro he; have he' := beq_iff_eq.mp he; rw [he'] at hP2; by_cases c : cutPos + 1 < B0 <;> [ (rw [Nat.mod_eq_of_lt c] at hP2; omega) ; (rw [show cutPos + 1 = B0 by omega, Nat.mod_self] at hP2; omega) ]),
      ite_eq_left (by simp [hP2])]; rfl
  · rw [hCutMv.2, hEOfNext, hNxtMv]; rfl
  · intro k h1 h2 h3
    have hS := hEOfStep k h1 h3
    have hNe1 : eOf k ≠ cutPos := fun hEq => h2 (excised_eOf_inj hB7 kEar k (ownerPrev D kEar) h1 (fun h => by have := congrArg D.boundary.next h; rw [owner_next_prev] at this; exact owner_ne_next D kEar this) (hEq.trans hEOfPrev.symm))
    have hNe2 : eOf k ≠ (cutPos + 1) % B0 := fun hEq => h3 (excised_eOf_inj hB7 kEar k (D.boundary.next kEar) h1 (owner_ne_next D kEar).symm (hEq.trans hEOfNext.symm))
    have hNe3 : eOf (ownerPrev D k) ≠ cutPos := fun hEq => by
      have hOP : ownerPrev D k = ownerPrev D kEar := excised_eOf_inj hB7 kEar (ownerPrev D k) (ownerPrev D kEar)
        (fun h => h3 (by rw [← h, owner_next_prev]))
        (fun h => by have := congrArg D.boundary.next h; rw [owner_next_prev] at this; exact owner_ne_next D kEar this)
        (hEq.trans hEOfPrev.symm)
      have := congrArg D.boundary.next hOP; rw [owner_next_prev, owner_next_prev] at this; exact h1 this
    have hNe4 : (eOf (ownerPrev D k) + 1) % B0 ≠ cutPos := by rwa [hS]
    unfold e1MoveAt
    split_ifs <;> simp_all [beq_iff_eq]

private noncomputable def excised_pack (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (sk : Skel301) (modeId psiMode : Nat) (hK : shellCount D = sk.K) (skShift : Nat)
    (hWF : checkSkel301D3WF sk modeId = true) (kEar : Fin D.B) (hEar : isRawOOOEars D kEar)
    (word : List Nat) (tCut rCut cutPos : Nat)
    (align : D3ExcisedGeomAlign D hT ha0 sk modeId hK skShift hWF kEar hEar word tCut rCut cutPos)
    (e1Tr : E1StepTrace) (tr : E1MoveTrace sk.K 1 psiMode word e1Tr)
    (wiB wjB : Fin D.B → Int) (wiCut wjCut : Int)
    (hPsiC : psiMode = 0 ∨ (wjB (ownerPrev D (ownerPrev D kEar)) + wiCut = 0 ∧ wiB (D.boundary.next kEar) + wjCut = 0 ∧
      ∀ k : Fin D.B, k ≠ kEar → k ≠ ownerPrev D kEar → k ≠ D.boundary.next kEar → wiB k + wjB (ownerPrev D k) = 0))
    (oAAt oBAt : ∀ j : Fin sk.K, Fin (word.getD j.val 0) → Fin D.B)
    (hOBA : ∀ (j : Fin sk.K) (r : Fin (word.getD j.val 0)),
      oBAt j r = if j.val = tCut ∧ r.val = rCut then ownerStep D 2 (ownerPrev D kEar) else D.boundary.next (oAAt j r))
    (hOA_dir : ∀ (j : Fin sk.K) (r : Fin (word.getD j.val 0)),
      oAAt j r = ownerStep D (if j.val = tCut ∧ rCut < r.val then r.val + 1 else r.val)
        (cBOf D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift false) ((j.val + sk.K - 1) % sk.K)))
    (vRole : Fin D.m → V301) (odInt : Fin D.m × Fin D.m → Int)
    (hOdAnti : ∀ e : Fin D.m × Fin D.m, odInt e.swap = -odInt e)
    (hDeepRole : ∀ dj : Fin sk.d, vRole (align.deepBij dj).val = (mkSkelMeta301 sk modeId).dv.getD dj.val default)
    (hShellRole : ∀ t : Fin sk.K,
      vRole (cRing D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift false) t) =
        (mkSkelMeta301 sk modeId).sv ((earFu0 sk modeId + t.val) % sk.K) (word.getD t.val 0))
    (fList : List D.Face) (kList : List (Fin D.B × Fin D.B × Bool × Int × Int))
    (hFLen : fList.length = (excisedCycleSymDescs sk modeId psiMode word tr).1.length)
    (hFND : fList.Nodup)
    (hFCnt0 : fList.length = sk.dddEdgeNbrs.size + (if sk.dddEdgeNbrs.size = 1 then 3 else 4) + sk.K + sk.K + word.sum)
    (hFDS : ∀ f ∈ fList, ∃ v ∈ f.val, v ∈ DeepSites D ∨ v ∈ ShellSites D)
    (hFIso : ∀ i (hi : i < fList.length),
      FaceIso301 D vRole odInt wiB wjB (some (kEar, wiCut, wjCut)) (fList[i]'hi)
        ((excisedCycleSymDescs sk modeId psiMode word tr).1.getD i default))
    (hKLen : kList.length = (excisedCycleSymDescs sk modeId psiMode word tr).2.length)
    (hKCnt0 : kList.length = word.sum)
    (hKND : (kList.map Prod.fst).Nodup)
    (hKSpec : ∀ i (hi : i < kList.length), let (oa, ob, ic, wi, wj) := kList[i]'hi
      (∃ p : (j : Fin sk.K) × Fin (word.getD j.val 0), oAAt p.1 p.2 = oa ∧ oBAt p.1 p.2 = ob) ∧
      (excisedCycleSymDescs sk modeId psiMode word tr).2.getD i default = ⟨vRole (D.boundary.owner oa), vRole (D.boundary.owner ob), ic, wi, wj⟩ ∧
      ((∃ k, ob = D.boundary.next oa ∧ oa = k ∧ (ic, wi, wj) = (false, wiB k, wjB k)) ∨
       (∃ kE wiC wjC, some (kEar, wiCut, wjCut) = some (kE, wiC, wjC) ∧ oa = ownerPrev D kE ∧ ob = ownerStep D 2 (ownerPrev D kE) ∧ (ic, wi, wj) = (true, wiC, wjC)))) :
    ExcisedSkel301Iso D hT ha0 sk modeId psiMode 1 hK skShift false kEar hEar word e1Tr tr := by
  let P3 := skel301D3Props_of_wf hWF
  have hB7 : 7 ≤ D.B := seven_le_boundary D
  let B0 := D.B - 1
  have hNotEarF f (hf : f ∈ fList) : f ≠ boundaryEdgeFace D kEar := by
    intro rfl
    obtain ⟨v, hv, hvt⟩ := hFDS _ hf
    have hB := rawEar_all_bnd D hEar v hv
    exact hvt.elim (fun d => (site_not_others D).2.2 hB |>.1 d) (fun s => (site_not_others D).2.2 hB |>.2 s)
  have hDeepC : deepCount D = sk.d := by
    rw [deepCount, ← Fintype.card_coe]
    exact (Fintype.card_congr align.deepBij).symm.trans (Fintype.card_fin sk.d)
  have hFCard : fList.length = Fintype.card {f : D.Face // f ∈ (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar)} := by
    have hDLe : sk.dddEdgeNbrs.size ≤ 1 := P3.hDDDLe
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      d3_euler_clean_faces D hK hDeepC P3.hd (by rw [ddd_card_eq_size P3 align.dddFace align.hDDD_eq]; exact P3.hDDDLe),
      ddd_card_eq_size P3 align.dddFace align.hDDD_eq, hFCnt0, align.hWSum]; split_ifs <;> omega
  let S := ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar)
  have hSCard : Fintype.card (Option {k : Fin D.B // k ∈ S}) = B0 := by
    have hNe : ownerPrev D kEar ≠ kEar := fun h => by have := congrArg D.boundary.next h; rw [owner_next_prev] at this; exact owner_ne_next D kEar this
    rw [Fintype.card_option, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hNe, Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; dsimp [B0]; omega
  let fFun : Fin (excisedCycleSymDescs sk modeId psiMode word tr).1.length → {f : D.Face // f ∈ (Finset.univ : Finset D.Face).erase (boundaryEdgeFace D kEar)} :=
    fun i => ⟨fList[i.val]'(hFLen.symm ▸ i.isLt), Finset.mem_erase.mpr ⟨hNotEarF _ (List.getElem_mem _), Finset.mem_univ _⟩⟩
  let faceBij := Equiv.symm (Equiv.ofBijective fFun
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h => Fin.ext (Fin.mk.inj (List.nodup_iff_injective_getElem.mp hFND (a₁ := ⟨a.val, hFLen.symm ▸ a.isLt⟩) (a₂ := ⟨b.val, hFLen.symm ▸ b.isLt⟩) (congrArg Subtype.val h))), by rw [Fintype.card_fin, ← hFLen, hFCard]⟩))
  let kFun : Fin (excisedCycleSymDescs sk modeId psiMode word tr).2.length → Option {k : Fin D.B // k ∈ S} :=
    fun i => let oa := (kList[i.val]'(hKLen.symm ▸ i.isLt)).1
      if h : oa = ownerPrev D kEar then none else some ⟨oa, Finset.mem_erase.mpr ⟨h, Finset.mem_erase.mpr ⟨by
        obtain ⟨⟨j, r⟩, ho, _⟩ := (hKSpec i.val (hKLen.symm ▸ i.isLt)).1
        have ho' := (hOA_dir j r).symm.trans ho
        intro hEq; have hnc : ¬(j.val = tCut ∧ r.val = rCut) := fun hc => h (ho'.symm.trans ((align.hFanDir j r.val r.isLt).1 hc))
        exact ((align.hFanDir j r.val r.isLt).2.1 hnc).1 (ho'.trans hEq), Finset.mem_univ _⟩⟩⟩
  have hKFunEq (i : Fin (excisedCycleSymDescs sk modeId psiMode word tr).2.length) :
      (kFun i = none ∧ (kList[i.val]'(hKLen.symm ▸ i.isLt)).1 = ownerPrev D kEar) ∨
      (∃ s, kFun i = some s ∧ s.val = (kList[i.val]'(hKLen.symm ▸ i.isLt)).1) := by
    dsimp only [kFun]
    split
    · rename_i h; exact Or.inl ⟨rfl, h⟩
    · exact Or.inr ⟨_, rfl, rfl⟩
  let bndBij := Equiv.symm (Equiv.ofBijective kFun
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h => by
      have hEq : (kList[a.val]'(hKLen.symm ▸ a.isLt)).1 = (kList[b.val]'(hKLen.symm ▸ b.isLt)).1 := by
        rcases hKFunEq a with ⟨ha, haE⟩ | ⟨sa, ha, haE⟩ <;> rcases hKFunEq b with ⟨hb, hbE⟩ | ⟨sb, hb, hbE⟩
        · exact haE.trans hbE.symm
        · rw [ha, hb] at h; cases h
        · rw [ha, hb] at h; cases h
        · rw [ha, hb] at h; exact haE.symm.trans ((congrArg Subtype.val (Option.some.inj h)).trans hbE)
      exact Fin.ext (Fin.mk.inj (List.nodup_iff_injective_getElem.mp hKND (a₁ := ⟨a.val, by rw [List.length_map, hKLen]; exact a.isLt⟩) (a₂ := ⟨b.val, by rw [List.length_map, hKLen]; exact b.isLt⟩) (by simpa only [List.getElem_map] using hEq))),
      by rw [Fintype.card_fin, ← hKLen, hKCnt0, align.hWSum, hSCard]⟩))
  exact {
    vRole := vRole
    odInt := odInt
    hOdAnti := hOdAnti
    wiBnd := wiB
    wjBnd := wjB
    wiCut := wiCut
    wjCut := wjCut
    hPsiCancel := hPsiC
    deepBij := align.deepBij
    hDeepRole := hDeepRole
    hShellRole := hShellRole
    faceBij := faceBij
    bndBij := bndBij
    hFaceIso := fun f => by
      have hInv := congrArg Subtype.val (faceBij.symm_apply_apply f)
      have hIso := hFIso (faceBij f).val (hFLen.symm ▸ (faceBij f).isLt)
      rwa [show fList[(faceBij f).val]'_ = f.val from hInv, List.getD_eq_getElem _ _ (faceBij f).isLt] at hIso
    hBndIso := fun k => by
      have hInv : kFun (bndBij (some k)) = some k := bndBij.symm_apply_apply (some k)
      set q := (bndBij (some k)).val; have hq : q < kList.length := hKLen.symm ▸ (bndBij (some k)).isLt
      have hK1 : (kList[q]'hq).1 = k.val := by
        rcases hKFunEq (bndBij (some k)) with ⟨hN, _⟩ | ⟨s, hS', hE⟩
        · rw [hN] at hInv; cases hInv
        · rw [hS'] at hInv; exact hE.symm.trans (congrArg Subtype.val (Option.some.inj hInv))
      have hSp := hKSpec q hq; rw [List.getD_eq_getElem _ _ (bndBij (some k)).isLt] at hSp
      rcases hSp.2.2 with ⟨k0, hob, hoa, hmv⟩ | ⟨kE, _, _, hc, hoa, _, _⟩
      · have hk0 : k0 = k.val := hoa.symm.trans hK1
        subst hk0
        rcases Prod.mk.inj hmv with ⟨h1, h23⟩
        rcases Prod.mk.inj h23 with ⟨h2, h3⟩
        rw [hSp.2.1, hob, hoa, h1, h2, h3]
        exact bndMatchesSymDesc_of_mirror_false D vRole wiB wjB k.val _ rfl rfl rfl rfl rfl
      · exfalso
        have hEqK : k.val = ownerPrev D kEar := by
          have hoa' : (kList[q]'hq).1 = ownerPrev D kE := by simpa only [List.get_eq_getElem] using hoa
          rw [← hK1, hoa']; cases Option.some.inj hc; rfl
        exact (Finset.mem_erase.mp k.property).1 hEqK
    hCutIso := by
      have hInv : kFun (bndBij none) = none := bndBij.symm_apply_apply none
      set q := (bndBij none).val; have hq : q < kList.length := hKLen.symm ▸ (bndBij none).isLt
      have hK1 : (kList[q]'hq).1 = ownerPrev D kEar := by
        rcases hKFunEq (bndBij none) with ⟨_, hE⟩ | ⟨s, hS', _⟩
        · exact hE
        · rw [hS'] at hInv; cases hInv
      have hSp := hKSpec q hq; rw [List.getD_eq_getElem _ _ (bndBij none).isLt] at hSp
      rcases hSp.2.2 with ⟨_, hob, hoa, _⟩ | ⟨kE, wiC, wjC, hc, hoa, hob, hmv⟩
      · exfalso; obtain ⟨⟨j, r⟩, ho, hoB⟩ := hSp.1
        have hnc : ¬(j.val = tCut ∧ r.val = rCut) := by
          intro c; rw [hOBA j r, ite_eq_left c] at hoB
          have h2 : ownerStep D 2 (ownerPrev D kEar) = D.boundary.next (ownerPrev D kEar) := hoB.trans (hob.trans (congrArg D.boundary.next hK1))
          rw [show ownerStep D 2 (ownerPrev D kEar) = D.boundary.next (D.boundary.next (ownerPrev D kEar)) by rw [← owner_next_eq_step, ← owner_next_eq_step, ownerStep_zero_eq]] at h2
          exact owner_ne_next D kEar (by rw [owner_next_prev] at h2; exact h2.symm)
        have ho' := (hOA_dir j r).symm.trans ho
        exact ((align.hFanDir j r.val r.isLt).2.1 hnc).2 (ho'.trans hK1)
      · obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj hc
        rcases Prod.mk.inj hmv with ⟨h1, h23⟩
        rcases Prod.mk.inj h23 with ⟨h2, h3⟩
        rw [hSp.2.1, hoa, hob, h1, h2, h3]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩ }

/-- **Excised-ear (`e1 = 1`) `ExcisedSkel301Iso` constructor (`mirror = false`, `psiMode ∈ {0, 3}`).** -/
noncomputable def excisedSkel301Iso_of_cover (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (sk : Skel301) (modeId psiMode : Nat) (hPsiM : psiMode = 0 ∨ psiMode = 3)
    (hK : shellCount D = sk.K) (skShift : Nat) (hWF : checkSkel301D3WF sk modeId = true)
    (kEar : Fin D.B) (hEar : isRawOOOEars D kEar)
    (word : List Nat) (tCut rCut cutPos : Nat)
    (align : D3ExcisedGeomAlign D hT ha0 sk modeId hK skShift hWF kEar hEar word tCut rCut cutPos) :
    let B0 := D.B - 1
    let hB3 : 3 ≤ B0 := by have := seven_le_boundary D; omega
    let stepCnt := (List.range sk.K).map fun j => stepBndEdgeCount (word.getD j 0) (word.getD ((j + 1) % sk.K) 0)
    let hCutLt : cutPos < B0 := by rw [align.hCutEq]; exact Nat.mod_lt _ (by omega)
    let tr := buildE1MoveTrace sk.K psiMode B0 cutPos word hB3 hCutLt hPsiM stepCnt (by simp [stepCnt])
      (by rw [step_edge_sum_eq (by have := (skel301D3Props_of_wf hWF).hK; omega) word align.hWLen, align.hWSum])
      (fun t ht => by simp [stepCnt, List.getD, ht, k301LocalAt_fst, stepBndEdgeCount])
    let psiM : PsiMode := if psiMode == 0 then .off else .cutEp
    ExcisedSkel301Iso D hT ha0 sk modeId psiMode 1 hK skShift false kEar hEar word (buildE1StepTrace true psiM B0 cutPos stepCnt) tr := by
  intro B0 hB3 stepCnt hCutLt tr psiM
  let P3 := skel301D3Props_of_wf hWF; have hKPos : 0 < sk.K := by have := P3.hK; omega
  have hB0Pos : 0 < B0 := by omega
  have hB7 : 7 ≤ D.B := seven_le_boundary D
  let dpSh := dpShift sk.K (earFu0 sk modeId) skShift false
  let bOf j := cBOf D hT ha0 hK dpSh j
  have hWSumPos : 0 < word.sum := by rw [align.hWSum]; omega
  let eOf (k : Fin D.B) := ((k.val + D.B - (kEar.val + 1)) % D.B + (cutPos + 1) % B0) % B0
  let wiB (k : Fin D.B) : Int := if psiMode == 0 then 0 else (e1MoveAt B0 cutPos (eOf k)).wi
  let wjB (k : Fin D.B) : Int := if psiMode == 0 then 0 else (e1MoveAt B0 cutPos (eOf k)).wj
  let wiCut : Int := if psiMode == 0 then 0 else (e1MoveAt B0 cutPos cutPos).wi
  let wjCut : Int := if psiMode == 0 then 0 else (e1MoveAt B0 cutPos cutPos).wj
  let cutV (k : Fin D.B) : Nat := if psiMode == 0 then 0 else e1ProxAt B0 cutPos (eOf k)
  let oAAt (j : Fin sk.K) (r : Fin (word.getD j.val 0)) := ownerStep D (if j.val = tCut ∧ rCut < r.val then r.val + 1 else r.val) (bOf ((j.val + sk.K - 1) % sk.K))
  let oBAt (j : Fin sk.K) (r : Fin (word.getD j.val 0)) := if j.val = tCut ∧ r.val = rCut then ownerStep D 2 (ownerPrev D kEar) else D.boundary.next (oAAt j r)
  let fanF (j : Fin sk.K) (r : Fin (word.getD j.val 0)) := if j.val = tCut ∧ r.val = rCut then align.chordFace else boundaryEdgeFace D (oAAt j r)
  obtain ⟨hEOfPrev, hEOfNext⟩ : eOf (ownerPrev D kEar) = cutPos ∧ eOf (D.boundary.next kEar) = (cutPos + 1) % B0 :=
    excised_eOf_geom D kEar cutPos hB7 hCutLt
  have hEOfSurv (j : Fin sk.K) (r : Fin (word.getD j.val 0)) (hnc : ¬(j.val = tCut ∧ r.val = rCut)) : eOf (oAAt j r) = e1EdgeIdx B0 word j.val r.val := by
    dsimp [eOf, oAAt]; rw [align.hSurvPos j r.val r.isLt hnc]
    calc ((e1EdgeIdx B0 word j.val r.val + B0 - (cutPos + 1) % B0) % B0 + (cutPos + 1) % B0) % B0
        = (e1EdgeIdx B0 word j.val r.val + B0) % B0 := by
            have := Nat.mod_lt (cutPos + 1) hB0Pos; have := Nat.mod_lt (e1EdgeIdx B0 word j.val r.val) hB0Pos
            rw [show e1EdgeIdx B0 word j.val r.val = ((word.take j.val).sum + r.val + B0 - aftEdgeCount (word.getD 0 0)) % B0 from rfl]
            rw [Nat.mod_add_mod]
            rw [show ((word.take j.val).sum + r.val + B0 - aftEdgeCount (word.getD 0 0)) % B0 + B0 - (cutPos + 1) % B0 + (cutPos + 1) % B0 =
                ((word.take j.val).sum + r.val + B0 - aftEdgeCount (word.getD 0 0)) % B0 + B0 by omega]
      _ = e1EdgeIdx B0 word j.val r.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hB0Pos)]
  have hEOfCut (j : Fin sk.K) (r : Fin (word.getD j.val 0)) (hc : j.val = tCut ∧ r.val = rCut) : eOf (oAAt j r) = cutPos := by
    dsimp only [oAAt]; rw [(align.hFanDir j r.val r.isLt).1 hc, hEOfPrev]
  have hEOfAll (j : Fin sk.K) (r : Fin (word.getD j.val 0)) : eOf (oAAt j r) = e1EdgeIdx B0 word j.val r.val := by
    by_cases hc : j.val = tCut ∧ r.val = rCut
    · rcases hc with ⟨h1, h2⟩
      have hT := congrArg (fun x => (word.take x).sum) h1
      exact (hEOfCut j r ⟨h1, h2⟩).trans (align.hCutEq.trans (by dsimp only [e1EdgeIdx]; rw [hT, h2]))
    · exact hEOfSurv j r hc
  have hStepCut (j : Fin sk.K) (r : Nat) (h : r + 1 < word.getD j.val 0) : oBAt j ⟨r, by omega⟩ = oAAt j ⟨r + 1, h⟩ := by
    dsimp [oAAt, oBAt]; by_cases hc : j.val = tCut ∧ r = rCut
    · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, by omega⟩, show ownerPrev D kEar = oAAt j ⟨r, by omega⟩ from ((align.hFanDir j r (by omega)).1 hc).symm]
      dsimp [oAAt]; rw [ite_eq_right (by omega : ¬(j.val = tCut ∧ rCut < r)), show r + 1 + 1 = r + 2 by omega, ownerStep_add]
    · rw [ite_eq_right hc, owner_next_eq_step]; congr 1; split_ifs <;> omega
  have hOAInj : ∀ (j1 j2 : Fin sk.K) (r1 : Fin (word.getD j1.val 0)) (r2 : Fin (word.getD j2.val 0)), oAAt j1 r1 = oAAt j2 r2 → j1 = j2 ∧ r1.val = r2.val := by
    intro j1 j2 r1 r2 h
    by_cases c1 : j1.val = tCut ∧ r1.val = rCut <;> by_cases c2 : j2.val = tCut ∧ r2.val = rCut
    · exact ⟨Fin.ext (c1.1.trans c2.1.symm), c1.2.trans c2.2.symm⟩
    · exact absurd (h.symm.trans ((align.hFanDir j1 r1.val r1.isLt).1 c1)) ((align.hFanDir j2 r2.val r2.isLt).2.1 c2).2
    · exact absurd (h.trans ((align.hFanDir j2 r2.val r2.isLt).1 c2)) ((align.hFanDir j1 r1.val r1.isLt).2.1 c1).2
    · have hMem : oAAt j1 r1 ∈ ((Finset.univ : Finset (Fin D.B)).erase kEar).erase (ownerPrev D kEar) :=
        Finset.mem_erase.mpr ⟨((align.hFanDir j1 r1.val r1.isLt).2.1 c1).2, Finset.mem_erase.mpr ⟨((align.hFanDir j1 r1.val r1.isLt).2.1 c1).1, Finset.mem_univ _⟩⟩
      obtain ⟨_, _, hUniq⟩ := align.hSurvBndUniq _ hMem
      have heq := (hUniq ⟨j1, r1⟩ ⟨c1, rfl⟩).trans (hUniq ⟨j2, r2⟩ ⟨c2, h.symm⟩).symm
      exact ⟨congrArg Sigma.fst heq, by have h1 := congrArg Sigma.fst heq; dsimp at h1; cases h1; exact congrArg (fun p => p.2.val) heq⟩
  have hFanInj : ∀ (j1 j2 : Fin sk.K) (r1 : Fin (word.getD j1.val 0)) (r2 : Fin (word.getD j2.val 0)), fanF j1 r1 = fanF j2 r2 → j1 = j2 ∧ r1.val = r2.val := by
    intro j1 j2 r1 r2 h
    have hDir1 := (align.hFanDir j1 r1.val r1.isLt).2.2; have hDir2 := (align.hFanDir j2 r2.val r2.isLt).2.2
    have hEq : ({(cRing D hT ha0 hK dpSh j1, D.boundary.owner (oAAt j1 r1)), (D.boundary.owner (oAAt j1 r1), D.boundary.owner (oBAt j1 r1)), (D.boundary.owner (oBAt j1 r1), cRing D hT ha0 hK dpSh j1)} : Finset _) =
        {(cRing D hT ha0 hK dpSh j2, D.boundary.owner (oAAt j2 r2)), (D.boundary.owner (oAAt j2 r2), D.boundary.owner (oBAt j2 r2)), (D.boundary.owner (oBAt j2 r2), cRing D hT ha0 hK dpSh j2)} := by
      have h1 : dirE (fanF j1 r1) = _ := hDir1; have h2 : dirE (fanF j2 r2) = _ := hDir2
      rw [← h1, h, h2]
    have hMem : (D.boundary.owner (oAAt j1 r1), D.boundary.owner (oBAt j1 r1)) ∈ ({(cRing D hT ha0 hK dpSh j2, D.boundary.owner (oAAt j2 r2)), (D.boundary.owner (oAAt j2 r2), D.boundary.owner (oBAt j2 r2)), (D.boundary.owner (oBAt j2 r2), cRing D hT ha0 hK dpSh j2)} : Finset _) := by rw [← hEq]; simp
    have hNS : cRing D hT ha0 hK dpSh j2 ∉ BoundarySites D := (site_not_others D).2.1 (cRing_shell D hT ha0 hK dpSh j2) |>.2
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hMem
    rcases hMem with ⟨hA, _⟩ | ⟨hA, _⟩ | ⟨_, hB⟩
    · exact absurd (hA ▸ D.boundary.owner_boundary (oAAt j1 r1)) hNS
    · exact hOAInj j1 j2 r1 r2 (D.owner_injective hA)
    · exact absurd (hB ▸ D.boundary.owner_boundary (oBAt j1 r1)) hNS
  have hPref := excised_pref_le hKPos word align.hWLen align.hWSum
  have hE0 := pref_mod_e1EdgeIdx hKPos hB0Pos word align.hWLen align.hWSum
  have hCVO' : ∀ j : Fin sk.K, cutV (bOf j.val) = (tr.psOr j.val).2 := fun j => by
      dsimp [cutV, tr, buildE1MoveTrace]; rcases hPsiM with rfl | rfl; · simp
      have hNZ : ∃ q < sk.K, word.getD q 0 ≠ 0 := by
        by_contra h; push Not at h
        have : word.sum = 0 := List.sum_eq_zero fun x hx => by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
          have := h i (show i < sk.K by rw [← align.hWLen]; exact hi); simpa [List.getD, hi] using this
        omega
      obtain ⟨d, _, hdNZ, hdZero⟩ := exists_nz_after hKPos word hNZ ((j.val + 1) % sk.K)
      let jT : Fin sk.K := ⟨((j.val + 1) % sk.K + d) % sk.K, Nat.mod_lt _ hKPos⟩
      have hWalk : ∀ m ≤ d, bOf ((j.val + 1 + m - 1) % sk.K) = bOf j.val ∧
          e1EdgeIdx B0 word ((j.val + 1 + m) % sk.K) 0 = e1EdgeIdx B0 word ((j.val + 1) % sk.K) 0 := by
        intro m hm; induction m with
        | zero => exact ⟨by rw [show j.val + 1 + 0 - 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt], by simp⟩
        | succ k ih =>
          have hk := ih (Nat.le_of_succ_le hm)
          set u := (j.val + 1 + k) % sk.K
          have huLt : u < sk.K := Nat.mod_lt _ hKPos
          have hWz : word.getD u 0 = 0 := by rw [show u = ((j.val + 1) % sk.K + k) % sk.K by simp [u, Nat.add_mod]]; exact hdZero k (by omega)
          have hNeC : u ≠ tCut := fun he => by subst he; have := align.hRcutLt; omega
          have hP : (u + sk.K - 1) % sk.K = (j.val + 1 + k - 1) % sk.K := by
            have hAdd : j.val + 1 + k - 1 + 1 = j.val + 1 + k := by omega
            rw [show u = ((j.val + 1 + k - 1) + 1) % sk.K by dsimp [u]; rw [hAdd]]
            exact pred_mod_eq hKPos
          have hB' : bOf u = bOf j.val := by
            have hSt := align.hBndStep ⟨u, huLt⟩; rw [ite_eq_right hNeC, hWz] at hSt
            dsimp only at hSt; rw [ownerStep_zero_eq] at hSt
            change bOf ((u + sk.K - 1) % sk.K) = bOf u at hSt; rw [hP] at hSt; exact hSt.symm.trans hk.1
          have hWStep : (word.take ((u + 1) % sk.K)).sum % B0 = (word.take u).sum % B0 := by
            by_cases hL : u + 1 < sk.K
            · rw [Nat.mod_eq_of_lt hL, List.take_succ_eq_append_getElem (by rw [align.hWLen]; exact huLt), List.sum_append, List.sum_cons, List.sum_nil, add_zero]
              have : word[u]'(by rw [align.hWLen]; exact huLt) = 0 := by simpa [List.getD, show u < word.length by rw [align.hWLen]; exact huLt] using hWz
              rw [this, add_zero]
            · have hU : u + 1 = sk.K := by omega
              rw [hU, Nat.mod_self, List.take_zero, List.sum_nil]
              have hS : (word.take u).sum = B0 := by
                have := List.take_succ_eq_append_getElem (l := word) (i := u) (by rw [align.hWLen]; exact huLt)
                rw [hU, List.take_of_length_le (by rw [align.hWLen])] at this
                have hv : word[u]'(by rw [align.hWLen]; exact huLt) = 0 := by simpa [List.getD, show u < word.length by rw [align.hWLen]; exact huLt] using hWz
                have hs := congrArg List.sum this; rw [List.sum_append, List.sum_cons, List.sum_nil, add_zero, hv, add_zero, align.hWSum] at hs; exact hs.symm
              rw [hS, Nat.mod_self, Nat.zero_mod]
          have hE' : e1EdgeIdx B0 word ((u + 1) % sk.K) 0 = e1EdgeIdx B0 word u 0 := by
            dsimp [e1EdgeIdx]
            have hAftLe : aftEdgeCount (word.getD 0 0) ≤ B0 := by
              have h0 : word.getD 0 0 ≤ word.sum := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (by rw [List.getD, List.getElem?_eq_getElem (by rw [align.hWLen]; exact hKPos)]; exact List.getElem_mem (by rw [align.hWLen]; exact hKPos))
              rw [align.hWSum] at h0; unfold aftEdgeCount; split_ifs <;> omega
            rw [Nat.add_zero, Nat.add_zero, Nat.add_sub_assoc hAftLe, Nat.add_sub_assoc hAftLe, Nat.add_mod, hWStep, ← Nat.add_mod]
          rw [show j.val + 1 + (k + 1) - 1 = j.val + 1 + k by omega, show j.val + 1 + (k + 1) = j.val + 1 + k + 1 by omega]
          exact ⟨hB', by rw [show (j.val + 1 + k + 1) % sk.K = (u + 1) % sk.K by simp [u, Nat.add_mod]]; exact hE'.trans hk.2⟩
      have hJP : (jT.val + sk.K - 1) % sk.K = (j.val + 1 + d - 1) % sk.K := by
        have hAdd : j.val + 1 + d - 1 + 1 = j.val + 1 + d := by omega
        rw [show jT.val = ((j.val + 1 + d - 1) + 1) % sk.K by dsimp [jT]; rw [Nat.mod_add_mod, hAdd]]
        exact pred_mod_eq hKPos
      have hOA0T : oAAt jT ⟨0, Nat.pos_of_ne_zero (by dsimp [jT]; exact hdNZ)⟩ = bOf j.val := by
        dsimp [oAAt]; rw [ite_eq_right (by simp), ownerStep_zero_eq, hJP]; exact (hWalk d le_rfl).1
      have hOA0T' : bOf j.val = oAAt jT ⟨0, Nat.pos_of_ne_zero (by dsimp [jT]; exact hdNZ)⟩ := hOA0T.symm
      rw [hOA0T', hEOfAll]
      simp only [show ((3 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      have hEqJ : jT.val = (j.val + 1 + d) % sk.K := by dsimp [jT]; simp [Nat.add_mod]
      rw [hEqJ, (hWalk d le_rfl).2, ← hE0.1 j.val j.isLt]
      dsimp only [stepCnt]; rw [k301LocalAt_fst]; exact e1ProxAt_mod B0 cutPos _
  have hOBL' : ∀ (j : Fin sk.K) (h : 0 < word.getD j.val 0), oBAt j ⟨word.getD j.val 0 - 1, by omega⟩ = bOf j.val := fun j h => by
      dsimp only [oBAt, bOf]; by_cases hc : j.val = tCut ∧ word.getD j.val 0 - 1 = rCut
      · rw [ite_eq_left hc, ← align.hBndStep j, ite_eq_left hc.1]
        have hF := (align.hFanDir j (word.getD j.val 0 - 1) (by omega)).1 hc; rw [ite_eq_right (by omega)] at hF
        rw [show word.getD j.val 0 + 1 = (word.getD j.val 0 - 1) + 2 by omega, ← ownerStep_add, hF]
      · rw [ite_eq_right hc, owner_next_eq_step, ← align.hBndStep j]; congr 1
        by_cases ht : j.val = tCut
        · rw [ite_eq_left ht]
          have hRLt : rCut < word.getD j.val 0 := ht ▸ align.hRcutLt
          by_cases hgt : rCut < word.getD j.val 0 - 1
          · rw [ite_eq_left ⟨ht, hgt⟩]; dsimp only; omega
          · exact absurd ⟨ht, by omega⟩ hc
        · rw [ite_eq_right ht, ite_eq_right (by simp [ht])]; dsimp only; omega
  have hCore := ord_cycle_iso_core D hT ha0 sk modeId psiMode hPsiM hK skShift hWF word align.hWLen hWSumPos align.toD3CleanCoreAlign
    wiB wjB (some (kEar, wiCut, wjCut)) tr.psIn tr.psOr tr.mBef tr.mAft
    (fun j hj => by dsimp [tr, buildE1MoveTrace]; rcases hPsiM with rfl | rfl <;> simp [buildE1OffMoves_len, buildE1CutEpMoves_len, k301LocalAt_fst])
    (fun j hj => by dsimp [tr, buildE1MoveTrace]; rcases hPsiM with rfl | rfl <;> simp [buildE1OffMoves_len, buildE1CutEpMoves_len, k301LocalAt_fst])
    cutV hCVO' oAAt oBAt fanF
    (fun j r => (align.hFanDir j r.val r.isLt).2.2)
    (fun j h => by dsimp [oAAt]; rw [ite_eq_right (by simp), ownerStep_zero_eq])
    hOBL'
    hStepCut
    (fun j h0 => by
      have hSt := align.hBndStep j; rw [h0] at hSt
      have hne : j.val ≠ tCut := fun h => by subst h; have := align.hRcutLt; rw [h0] at this; exact absurd this (Nat.not_lt_zero _)
      rw [ite_eq_right hne] at hSt; dsimp only at hSt; rw [ownerStep_zero_eq] at hSt; exact hSt)
    (fun j q hq => by
      have hLe : (stepCnt.take j.val).sum + befEdgeCount (word.getD j.val 0) ≤ B0 := by
        have h1 : (stepCnt.take j.val).sum + stepBndEdgeCount (word.getD j.val 0) (word.getD ((j.val + 1) % sk.K) 0) ≤ B0 := hPref.1 j.val j.isLt
        unfold stepBndEdgeCount at h1; omega
      have hV := vertexCutFlags301_eq_of_moves psiMode hPsiM B0 cutPos (stepCnt.take j.val).sum hB3 hCutLt (befEdgeCount (word.getD j.val 0)) hLe
      rcases hPsiM with rfl | rfl
      · simp [tr, buildE1MoveTrace, vertexCutFlags301]
      · simp only [tr, buildE1MoveTrace, k301LocalAt_fst, show ((3 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        have hEqA : ((stepCnt.take j.val).sum + q) % B0 = e1EdgeIdx B0 word j.val (if word.getD j.val 0 = 1 then 0 else q + 1) := by
          by_cases h1 : word.getD j.val 0 = 1
          · rw [ite_eq_left h1]; have hq0 : q = 0 := by rw [h1] at hq; dsimp [befEdgeCount] at hq; omega
            rw [hq0, Nat.add_zero]; exact hE0.2.1 j.val j.isLt h1
          · have h2 : 2 ≤ word.getD j.val 0 := by unfold befEdgeCount at hq; rw [ite_eq_right (by simpa [beq_iff_eq] using h1)] at hq; split_ifs at hq <;> omega
            have hqLt : q + 1 < word.getD j.val 0 := by unfold befEdgeCount at hq; rw [ite_eq_right (by simpa [beq_iff_eq] using h1), ite_eq_left h2] at hq; omega
            rw [ite_eq_right h1]; exact hE0.2.2 j.val j.isLt h2 (q + 1) (by omega) hqLt
        have hV0 := hV q (by omega); have hV1 := hV (q + 1) (by omega)
        simp only [show ((3 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hV0 hV1
        refine ⟨?_, ?_⟩
        · rw [hV0]; dsimp only [cutV]; rw [hEOfAll]; simp only [show ((3 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]; rw [← hEqA, e1ProxAt_mod]
        · rw [hV1]
          by_cases hLast : q + 1 = befEdgeCount (word.getD j.val 0)
          · have hPos : 0 < word.getD j.val 0 := by
              by_contra h0; have hz : word.getD j.val 0 = 0 := by omega
              rw [hz] at hq; simp [befEdgeCount] at hq
            have hEqR : (⟨if word.getD j.val 0 = 1 then 0 else q + 1, bef_idx_lt hq⟩ : Fin (word.getD j.val 0)) = ⟨word.getD j.val 0 - 1, by omega⟩ := Fin.ext (by
              dsimp only
              by_cases h1 : word.getD j.val 0 = 1
              · rw [ite_eq_left h1, h1]
              · have h2 : 2 ≤ word.getD j.val 0 := by omega
                have hB : befEdgeCount (word.getD j.val 0) = word.getD j.val 0 - 1 := by unfold befEdgeCount; rw [ite_eq_right (by simpa [beq_iff_eq] using h1), ite_eq_left h2]
                rw [ite_eq_right h1, hLast, hB])
            rw [hEqR, hOBL' j hPos, hCVO' j]
            dsimp only [tr, buildE1MoveTrace, k301LocalAt_fst]
            rw [hLast]; simp only [show ((3 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, k301LocalAt_fst]
          · have h1 : word.getD j.val 0 ≠ 1 := fun he => by rw [he] at hq hLast; dsimp [befEdgeCount] at hq hLast; omega
            have h2 : 2 ≤ word.getD j.val 0 := by unfold befEdgeCount at hq; rw [ite_eq_right (by simpa [beq_iff_eq] using h1)] at hq; split_ifs at hq <;> omega
            have hq2 : q + 2 < word.getD j.val 0 := by unfold befEdgeCount at hq hLast; rw [ite_eq_right (by simpa [beq_iff_eq] using h1), ite_eq_left h2] at hq hLast; omega
            have hEqB : ((stepCnt.take j.val).sum + (q + 1)) % B0 = e1EdgeIdx B0 word j.val (q + 2) := by
              rw [show (stepCnt.take j.val).sum + (q + 1) = (stepCnt.take j.val).sum + q + 1 by omega, Nat.add_mod, hEqA, ite_eq_right h1, ← Nat.add_mod]
              unfold e1EdgeIdx; have := hPref.2; congr 1; omega
            have hOB := hStepCut j (q + 1) hq2
            rw [show oBAt j ⟨if word.getD j.val 0 = 1 then 0 else q + 1, bef_idx_lt hq⟩ = oAAt j ⟨q + 2, hq2⟩ by simpa only [h1, ↓reduceIte] using hOB]
            dsimp only [cutV]; rw [hEOfAll]; simp only [show ((3 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]; rw [← hEqB, e1ProxAt_mod])
    (fun j q hq => by
      have hLe : (stepCnt.take j.val).sum + befEdgeCount (word.getD j.val 0) + aftEdgeCount (word.getD ((j.val + 1) % sk.K) 0) ≤ B0 := by
        have h1 : (stepCnt.take j.val).sum + stepBndEdgeCount (word.getD j.val 0) (word.getD ((j.val + 1) % sk.K) 0) ≤ B0 := hPref.1 j.val j.isLt
        unfold stepBndEdgeCount at h1; omega
      have hV := vertexCutFlags301_eq_of_moves psiMode hPsiM B0 cutPos ((stepCnt.take j.val).sum + befEdgeCount (word.getD j.val 0)) hB3 hCutLt (aftEdgeCount (word.getD ((j.val + 1) % sk.K) 0)) hLe
      rcases hPsiM with rfl | rfl
      · simp [tr, buildE1MoveTrace, vertexCutFlags301]
      · simp only [tr, buildE1MoveTrace, k301LocalAt_fst, show ((3 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        have hq0 : q = 0 := by unfold aftEdgeCount at hq; split_ifs at hq <;> omega
        subst hq0
        have hV0 := hV 0 (by omega); have hV1 := hV 1 (by omega)
        simp only [show ((3 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hV0 hV1
        have hEqA : ((stepCnt.take j.val).sum + befEdgeCount (word.getD j.val 0)) % B0 = e1EdgeIdx B0 word ((j.val + 1) % sk.K) 0 := hE0.1 j.val j.isLt
        have hEqB : ((stepCnt.take j.val).sum + befEdgeCount (word.getD j.val 0) + 1) % B0 = e1EdgeIdx B0 word ((j.val + 1) % sk.K) 1 := by
          rw [Nat.add_mod, hEqA, ← Nat.add_mod]
          unfold e1EdgeIdx; have := hPref.2; congr 1; omega
        refine ⟨?_, ?_⟩
        · rw [hV0]; dsimp only [cutV]; rw [hEOfAll]; simp only [show ((3 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]; rw [← hEqA, e1ProxAt_mod]
        · rw [hV1]
          have hGe2 : 2 ≤ word.getD ((j.val + 1) % sk.K) 0 := by unfold aftEdgeCount at hq; split_ifs at hq <;> omega
          have hOB := hStepCut ⟨(j.val + 1) % sk.K, Nat.mod_lt _ hKPos⟩ 0 (by dsimp only; omega)
          rw [show oBAt ⟨(j.val + 1) % sk.K, Nat.mod_lt _ hKPos⟩ ⟨0, aft_pos_of_lt hq⟩ = oAAt ⟨(j.val + 1) % sk.K, Nat.mod_lt _ hKPos⟩ ⟨1, show 1 < word.getD ((j.val + 1) % sk.K) 0 by omega⟩ from hOB]
          dsimp only [cutV]; rw [hEOfAll]; simp only [show ((3 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]; rw [← hEqB, e1ProxAt_mod])
    (fun j r => by
      have hMv := buildE1Moves_getD psiMode B0 cutPos hPsiM
      have hIdx : ∃ e < B0, e % B0 = e1EdgeIdx B0 word j.val r.val ∧
          (if word.getD j.val 0 = 1 then (tr.mBef j.val).getD 0 default
            else if r.val = 0 then (tr.mAft ((j.val + sk.K - 1) % sk.K)).getD 0 default
            else (tr.mBef j.val).getD (r.val - 1) default) =
          if psiMode == 0 then (decide (e = cutPos), 0, 0) else let m := e1MoveAt B0 cutPos e; (m.isCut, m.wi, m.wj) := by
        by_cases h1 : word.getD j.val 0 = 1
        · have hB1 : befEdgeCount (word.getD j.val 0) = 1 := by rw [h1]; decide
          have hr0 : r.val = 0 := by have := r.isLt; omega
          have hLt : (stepCnt.take j.val).sum < B0 := by
            have hP : (stepCnt.take j.val).sum + stepBndEdgeCount (word.getD j.val 0) (word.getD ((j.val + 1) % sk.K) 0) ≤ B0 := hPref.1 j.val j.isLt
            unfold stepBndEdgeCount at hP; omega
          refine ⟨(stepCnt.take j.val).sum, hLt, by rw [hr0]; exact hE0.2.1 j.val j.isLt h1, ?_⟩
          simp only [h1, ↓reduceIte, tr, buildE1MoveTrace, k301LocalAt_fst]
          rcases hPsiM with rfl | rfl <;> simpa [befEdgeCount] using hMv 1 (stepCnt.take j.val).sum 0 (by omega)
        · by_cases hr0 : r.val = 0
          · set jp := (j.val + sk.K - 1) % sk.K
            have hjpLt : jp < sk.K := Nat.mod_lt _ hKPos
            have hNxtJ : (jp + 1) % sk.K = j.val := by dsimp [jp]; rw [Nat.mod_add_mod, show j.val + sk.K - 1 + 1 = j.val + sk.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
            have hGe2 : 2 ≤ word.getD j.val 0 := by have := r.isLt; omega
            have hAftPos : 0 < aftEdgeCount (word.getD j.val 0) := by unfold aftEdgeCount; rw [ite_eq_left hGe2]; omega
            have hLt : (stepCnt.take jp).sum + befEdgeCount (word.getD jp 0) < B0 := by
              have hP : (stepCnt.take jp).sum + stepBndEdgeCount (word.getD jp 0) (word.getD ((jp + 1) % sk.K) 0) ≤ B0 := hPref.1 jp hjpLt
              unfold stepBndEdgeCount at hP; rw [hNxtJ] at hP; omega
            refine ⟨(stepCnt.take jp).sum + befEdgeCount (word.getD jp 0), hLt, ?_, ?_⟩
            · rw [hr0]; have := hE0.1 jp hjpLt; rwa [hNxtJ] at this
            · simp only [h1, hr0, ↓reduceIte, tr, buildE1MoveTrace, k301LocalAt_fst, hNxtJ]
              simpa only [Nat.add_zero] using hMv (aftEdgeCount (word.getD j.val 0)) ((stepCnt.take jp).sum + befEdgeCount (word.getD jp 0)) 0 hAftPos
          · have hGe2 : 2 ≤ word.getD j.val 0 := by have := r.isLt; omega
            have hBLt : r.val - 1 < befEdgeCount (word.getD j.val 0) := by unfold befEdgeCount; have := r.isLt; rw [ite_eq_right (by simpa [beq_iff_eq] using h1), ite_eq_left hGe2]; omega
            have hLt : (stepCnt.take j.val).sum + (r.val - 1) < B0 := by
              have hP : (stepCnt.take j.val).sum + stepBndEdgeCount (word.getD j.val 0) (word.getD ((j.val + 1) % sk.K) 0) ≤ B0 := hPref.1 j.val j.isLt
              unfold stepBndEdgeCount at hP; omega
            refine ⟨(stepCnt.take j.val).sum + (r.val - 1), hLt, hE0.2.2 j.val j.isLt hGe2 r.val (by omega) r.isLt, ?_⟩
            simp only [h1, hr0, ↓reduceIte, tr, buildE1MoveTrace, k301LocalAt_fst]
            exact hMv (befEdgeCount (word.getD j.val 0)) (stepCnt.take j.val).sum (r.val - 1) hBLt
      obtain ⟨e, heLt, heEq, hMvEq⟩ := hIdx
      have heVal : e = eOf (oAAt j r) := by rw [hEOfAll, ← heEq, Nat.mod_eq_of_lt heLt]
      by_cases hc : j.val = tCut ∧ r.val = rCut
      · refine Or.inr ⟨kEar, wiCut, wjCut, rfl, (align.hFanDir j r.val r.isLt).1 hc, by dsimp [oBAt]; rw [ite_eq_left hc], ?_⟩
        rw [hMvEq, heVal, hEOfCut j r hc]; rcases hPsiM with rfl | rfl <;> simp [wiCut, wjCut, e1MoveAt]
      · refine Or.inl ⟨oAAt j r, by dsimp [oBAt]; rw [ite_eq_right hc], rfl, ?_⟩
        have hNe : eOf (oAAt j r) ≠ cutPos := fun hEq =>
          ((align.hFanDir j r.val r.isLt).2.1 hc).2
            (excised_eOf_inj hB7 kEar (oAAt j r) (ownerPrev D kEar) ((align.hFanDir j r.val r.isLt).2.1 hc).1
              (fun h => by have := congrArg D.boundary.next h; rw [owner_next_prev] at this; exact owner_ne_next D kEar this)
              (hEq.trans hEOfPrev.symm))
        rw [hMvEq, heVal]; rcases hPsiM with rfl | rfl
        · simp [wiB, wjB, hNe]
        · dsimp only [wiB, wjB]; simp only [show ((3 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
          have hCutF : (e1MoveAt B0 cutPos (eOf (oAAt j r))).isCut = false := by
            unfold e1MoveAt; rw [ite_eq_right (by simpa [beq_iff_eq] using hNe)]; split_ifs <;> rfl
          rw [hCutF])
    hOAInj hFanInj (excisedCycleSymDescs sk modeId psiMode word tr).1 (excisedCycleSymDescs sk modeId psiMode word tr).2 rfl rfl
  let vRole := Classical.choose hCore
  let odInt := Classical.choose (Classical.choose_spec hCore)
  let fList := Classical.choose (Classical.choose_spec (Classical.choose_spec hCore))
  let kList := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hCore)))
  have hS := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hCore)))
  have hFLen : fList.length = (excisedCycleSymDescs sk modeId psiMode word tr).1.length := hS.2.2.2.1
  have hFND : fList.Nodup := hS.2.2.2.2.1
  have hFCnt0 : fList.length = sk.dddEdgeNbrs.size + (if sk.dddEdgeNbrs.size = 1 then 3 else 4) + sk.K + sk.K + word.sum := hS.2.2.2.2.2.1
  have hFDS := hS.2.2.2.2.2.2.1
  have hFIso := hS.2.2.2.2.2.2.2.1
  have hKLen : kList.length = (excisedCycleSymDescs sk modeId psiMode word tr).2.length := hS.2.2.2.2.2.2.2.2.1
  have hKCnt0 : kList.length = word.sum := hS.2.2.2.2.2.2.2.2.2.1
  have hKND : (kList.map Prod.fst).Nodup := hS.2.2.2.2.2.2.2.2.2.2.1
  have hKSpec := hS.2.2.2.2.2.2.2.2.2.2.2
  have hPsiC := excised_psi_cancel D kEar psiMode cutPos hPsiM hB7 hCutLt
  exact excised_pack D hT ha0 sk modeId psiMode hK skShift hWF kEar hEar word tCut rCut cutPos align
    (buildE1StepTrace true psiM B0 cutPos stepCnt) tr wiB wjB wiCut wjCut hPsiC oAAt oBAt (fun _ _ => rfl) (fun _ _ => rfl)
    vRole odInt hS.1 hS.2.1 hS.2.2.1 fList kList hFLen hFND hFCnt0 hFDS hFIso hKLen hKCnt0 hKND hKSpec

/-- **`Skel301ExcisedMatch` exported directly from `excisedSkel301Iso_of_cover`.** -/
noncomputable def skel301ExcisedMatch_of_cover (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (sk : Skel301) (modeId psiMode : Nat) (hPsiM : psiMode = 0 ∨ psiMode = 3)
    (hK : shellCount D = sk.K) (skShift : Nat) (hWF : checkSkel301D3WF sk modeId = true)
    (kEar : Fin D.B) (hEar : isRawOOOEars D kEar)
    (word : List Nat) (tCut rCut cutPos : Nat)
    (align : D3ExcisedGeomAlign D hT ha0 sk modeId hK skShift hWF kEar hEar word tCut rCut cutPos) :
    let B0 := D.B - 1
    let hB3 : 3 ≤ B0 := by have := seven_le_boundary D; omega
    let stepCnt := (List.range sk.K).map fun j => stepBndEdgeCount (word.getD j 0) (word.getD ((j + 1) % sk.K) 0)
    let hCutLt : cutPos < B0 := by rw [align.hCutEq]; exact Nat.mod_lt _ (by omega)
    let tr := buildE1MoveTrace sk.K psiMode B0 cutPos word hB3 hCutLt hPsiM stepCnt (by simp [stepCnt])
      (by rw [step_edge_sum_eq (by have := (skel301D3Props_of_wf hWF).hK; omega) word align.hWLen, align.hWSum])
      (fun t ht => by simp [stepCnt, List.getD, ht, k301LocalAt_fst, stepBndEdgeCount])
    let psiM : PsiMode := if psiMode == 0 then .off else .cutEp
    Skel301ExcisedMatch D hT ha0 sk modeId psiMode 1 hK skShift false kEar hEar word (buildE1StepTrace true psiM B0 cutPos stepCnt) tr :=
  skel301ExcisedMatch_of_iso (excisedSkel301Iso_of_cover D hT ha0 sk modeId psiMode hPsiM hK skShift hWF kEar hEar word tCut rCut cutPos align)

end

end DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso
