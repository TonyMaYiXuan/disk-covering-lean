module

public import DiskCovering.N30.Lower.Residual.PartitionTree.CoverIsoCore


namespace DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso

@[expose] public section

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

theorem ord_cycle_bOf_role {D : C30} {vRole : Fin D.m → V301}
    (meta_ : SkelMeta301) (psiMode : Nat) {K : Nat} (hKPos : 0 < K) (fu0 : Nat)
    (word : List Nat) (hWLen : word.length = K) (hWSum : 0 < word.sum)
    (bOf : Nat → Fin D.B) (cutV : Fin D.B → Nat)
    (oAAt : ∀ j : Fin K, Fin (word.getD j.val 0) → Fin D.B)
    (hOA0 : ∀ (j : Fin K) (h : 0 < word.getD j.val 0), oAAt j ⟨0, h⟩ = bOf ((j.val + K - 1) % K))
    (hB0Eq : ∀ (j : Fin K), word.getD j.val 0 = 0 → bOf ((j.val + K - 1) % K) = bOf j.val)
    (hBRoleOA : ∀ (j : Fin K) (r : Fin (word.getD j.val 0)), vRole (D.boundary.owner (oAAt j r)) =
      oWithCut301 psiMode (if r.val = 0 then
          linkORB301 meta_ ((fu0 + (j.val + K - 1) % K) % K) (k301LocalAt word ((j.val + K - 1) % K)) (k301LocalAt word j.val) false false 0 true
        else meta_.o3 ((fu0 + j.val) % K) (if r.val - 1 > 0 then 1 else 0) (if r.val - 1 < word.getD j.val 0 - 2 then 1 else 0) false 0)
        (if psiMode == 3 then cutVOf301 (cutV (oAAt j r)) else 0)) :
    ∀ j : Fin K, vRole (D.boundary.owner (bOf j.val)) =
      oWithCut301 psiMode (linkORB301 meta_ ((fu0 + j.val) % K) (k301LocalAt word j.val) (k301LocalAt word ((j.val + 1) % K)) false false 0 true)
        (if psiMode == 3 then cutVOf301 (cutV (bOf j.val)) else 0) := by
  have hNZ : ∃ j < K, word.getD j 0 ≠ 0 := by
    by_contra h; push Not at h
    have hZ : word.sum = 0 := List.sum_eq_zero fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have := h i (show i < K by rw [show K = word.length from hWLen.symm]; exact hi)
      simpa [List.getD, hi] using this
    omega
  intro j
  obtain ⟨d, _, hdNZ, hdZero⟩ := exists_nz_after hKPos word hNZ ((j.val + 1) % K)
  let jT : Fin K := ⟨((j.val + 1) % K + d) % K, Nat.mod_lt _ hKPos⟩
  have hWalk : ∀ r ≤ d, bOf ((j.val + 1 + r - 1) % K) = bOf j.val ∧
      linkORB301 meta_ ((fu0 + (j.val + 1 + r - 1) % K) % K) (k301LocalAt word ((j.val + 1 + r - 1) % K)) (k301LocalAt word ((j.val + 1 + r) % K)) false false 0 true =
      linkORB301 meta_ ((fu0 + j.val) % K) (k301LocalAt word j.val) (k301LocalAt word ((j.val + 1) % K)) false false 0 true := by
    intro r hr; induction r with
    | zero => simp [Nat.mod_eq_of_lt j.isLt]
    | succ m ih =>
      have hm := ih (Nat.le_of_succ_le hr)
      have hIdx : (j.val + 1 + m) % K = ((j.val + 1) % K + m) % K := by simp [Nat.add_mod]
      have hWz : word.getD ((j.val + 1 + m) % K) 0 = 0 := by rw [hIdx]; exact hdZero m (by omega)
      have hP : ((j.val + 1 + m) % K + K - 1) % K = (j.val + 1 + m - 1) % K := by
        rw [show j.val + 1 + m = (j.val + 1 + m - 1) + 1 by omega]; exact pred_mod_eq hKPos
      have hB' : bOf ((j.val + 1 + m) % K) = bOf j.val := by
        have hb := hB0Eq ⟨(j.val + 1 + m) % K, Nat.mod_lt _ hKPos⟩ hWz
        change bOf (((j.val + 1 + m) % K + K - 1) % K) = bOf ((j.val + 1 + m) % K) at hb
        rw [hP] at hb; exact hb.symm.trans hm.1
      have hSt := k301LocalAt_step hWSum (show (j.val + 1 + m - 1) % K < word.length by rw [hWLen]; exact Nat.mod_lt _ hKPos)
      have hN : ((j.val + 1 + m - 1) % K + 1) % K = (j.val + 1 + m) % K := by
        rw [Nat.mod_add_mod, show j.val + 1 + m - 1 + 1 = j.val + 1 + m by omega]
      have hLk : linkORB301 meta_ ((fu0 + (j.val + 1 + m) % K) % K) (k301LocalAt word ((j.val + 1 + m) % K)) (k301LocalAt word ((j.val + 1 + m + 1) % K)) false false 0 true =
          linkORB301 meta_ ((fu0 + (j.val + 1 + m - 1) % K) % K) (k301LocalAt word ((j.val + 1 + m - 1) % K)) (k301LocalAt word ((j.val + 1 + m) % K)) false false 0 true := by
        rw [← hN]; exact (linkORB_eq_next_of_zero meta_ (by rw [hWLen] at hSt; exact hSt) (by rw [k301LocalAt_fst, hN]; exact hWz)).symm
      rw [show j.val + 1 + (m + 1) - 1 = j.val + 1 + m by omega, show j.val + 1 + (m + 1) = j.val + 1 + m + 1 by omega]
      exact ⟨hB', hLk.trans hm.2⟩
  have hwD := hWalk d le_rfl
  have hJP : (jT.val + K - 1) % K = (j.val + 1 + d - 1) % K := by
    have h1 : jT.val = ((j.val + 1 + d - 1) + 1) % K := by
      dsimp [jT]; rw [show j.val + 1 + d - 1 + 1 = j.val + 1 + d by omega]; simp [Nat.add_mod]
    rw [h1]; exact pred_mod_eq hKPos
  have hOA : oAAt jT ⟨0, Nat.pos_of_ne_zero (by dsimp [jT]; exact hdNZ)⟩ = bOf j.val := by
    rw [hOA0 jT _, hJP]; exact hwD.1
  have hEq2 : jT.val = (j.val + 1 + d) % K := by dsimp [jT]; simp [Nat.add_mod]
  calc vRole (D.boundary.owner (bOf j.val))
      = vRole (D.boundary.owner (oAAt jT ⟨0, Nat.pos_of_ne_zero (by dsimp [jT]; exact hdNZ)⟩)) := by rw [hOA]
    _ = oWithCut301 psiMode (linkORB301 meta_ ((fu0 + (jT.val + K - 1) % K) % K) (k301LocalAt word ((jT.val + K - 1) % K)) (k301LocalAt word jT.val) false false 0 true)
          (if psiMode == 3 then cutVOf301 (cutV (oAAt jT ⟨0, Nat.pos_of_ne_zero (by dsimp [jT]; exact hdNZ)⟩)) else 0) := by
          rw [hBRoleOA jT ⟨0, _⟩, ite_eq_left rfl]
    _ = _ := by rw [hOA, hJP, hEq2, hwD.2]

theorem ord_cycle_sso_opp {D : C30} {sk : Skel301} {modeId : Nat}
    (P3 : Skel301D3Props sk modeId) (hKPos : 0 < sk.K)
    (sRing : Fin sk.K → Fin D.m) (hSRingS : ∀ j, sRing j ∈ ShellSites D)
    (deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D})
    (dssFace : Fin sk.Kp → D.Face) (earFace : Fin sk.ears.size → D.Face)
    (hDSS_dir : ∀ u : Fin sk.Kp,
      let sAt idx := sRing ⟨(idx + sk.K - earFu0 sk modeId % sk.K) % sk.K, Nat.mod_lt _ hKPos⟩
      let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val
      dirE (dssFace u) = {(sAt (sk.i2f.getD u.val 0), sAt (sk.i2f.getD ((u.val + 1) % sk.Kp) 0)),
        (sAt (sk.i2f.getD ((u.val + 1) % sk.Kp) 0), z (sk.dssDeep.getD u.val 0)),
        (z (sk.dssDeep.getD u.val 0), sAt (sk.i2f.getD u.val 0))})
    (hEar_dir : ∀ e : Fin sk.ears.size,
      let (rep, fm) := sk.ears[e]
      let sAt idx := sRing ⟨(idx + sk.K - earFu0 sk modeId % sk.K) % sk.K, Nat.mod_lt _ hKPos⟩
      dirE (earFace e) = {(sAt (sk.i2f.getD rep 0), sAt fm),
        (sAt fm, sAt (sk.i2f.getD ((rep + 1) % sk.Kp) 0)),
        (sAt (sk.i2f.getD ((rep + 1) % sk.Kp) 0), sAt (sk.i2f.getD rep 0))}) :
    let meta_ := mkSkelMeta301 sk modeId
    let fu0 := earFu0 sk modeId
    ∀ j : Fin sk.K, ∃ fO : D.Face,
      (sRing j, sRing ⟨(j.val + 1) % sk.K, Nat.mod_lt _ hKPos⟩) ∈ dirE fO ∧
      canonFaceType301 D fO = meta_.ssoInnerFt.getD ((fu0 + j.val) % sk.K) 2 := by
  intro meta_ fu0 j
  let sAt idx := sRing ⟨(idx + sk.K - fu0 % sk.K) % sk.K, Nat.mod_lt _ hKPos⟩
  have hSAtEq (t : Fin sk.K) : sAt ((fu0 + t.val) % sk.K) = sRing t :=
    congrArg sRing (Fin.ext (add_mod_sub_cancel hKPos t.isLt))
  let pCur := (fu0 + j.val) % sk.K
  have hpLt : pCur < sk.K := Nat.mod_lt _ hKPos
  rw [ssoInnerFt_spec hpLt]
  change ∃ fO, _ ∧ _ = if meta_.earFu.contains pCur || meta_.earFm.contains pCur then 6 else 2
  have hEx := dss_eq_zero_or_ear P3 j.isLt pCur rfl
  by_cases hU : meta_.earFu.contains pCur = true
  · obtain ⟨e, he⟩ := hEx.2.1 hU; simp only [hU, Bool.true_or, ↓reduceIte]
    have hEarP := P3.hEars sk.ears[e] (Array.getElem_mem_toList e.isLt)
    have hNxt : (fu0 + (j.val + 1) % sk.K) % sk.K = sk.ears[e].2 := by
      have h1 : (fu0 + (j.val + 1) % sk.K) % sk.K = (pCur + 1) % sk.K := by
        rw [Nat.add_mod_mod, show fu0 + (j.val + 1) = (fu0 + j.val) + 1 by omega, Nat.mod_add_mod]
      exact h1.trans ((congrArg (fun x => (x + 1) % sk.K) he.symm).trans hEarP.2.1.symm)
    have ha : sAt (sk.i2f.getD sk.ears[e].1 0) = sRing j := (congrArg sAt he).trans (hSAtEq j)
    have hb : sAt sk.ears[e].2 = sRing ⟨(j.val + 1) % sk.K, Nat.mod_lt _ hKPos⟩ :=
      (congrArg sAt hNxt.symm).trans (hSAtEq ⟨(j.val + 1) % sk.K, Nat.mod_lt _ hKPos⟩)
    have hDir := hEar_dir e; dsimp only at hDir
    refine ⟨earFace e, ?_, ?_⟩
    · rw [hDir]; exact Finset.mem_insert.mpr (Or.inl (Prod.ext ha.symm hb.symm))
    · obtain ⟨h01, h12, h02, _, _, _, _, _, _, hv⟩ := posTri_of_dir D hDir
      exact (canonFaceType301_eq_of_types D _ h01 h12 h02 hv).2.2.2.1 (hSRingS _) (hSRingS _) (hSRingS _)
  · by_cases hM : meta_.earFm.contains pCur = true
    · obtain ⟨e, he⟩ := hEx.1 hM; simp only [hM, Bool.or_true, ↓reduceIte]
      have hNxt : (fu0 + (j.val + 1) % sk.K) % sk.K = sk.i2f.getD ((sk.ears[e].1 + 1) % sk.Kp) 0 := by
        have hP : sk.i2f.getD ((sk.ears[e].1 + 1) % sk.Kp) 0 = (sk.ears[e].2 + 1) % sk.K :=
          (P3.hEars sk.ears[e] (Array.getElem_mem_toList e.isLt)).2.2
        rw [he] at hP
        calc (fu0 + (j.val + 1) % sk.K) % sk.K = (fu0 + (j.val + 1)) % sk.K := by rw [Nat.add_mod_mod]
          _ = ((fu0 + j.val) % sk.K + 1) % sk.K := by rw [show fu0 + (j.val + 1) = (fu0 + j.val) + 1 by omega, Nat.mod_add_mod]
          _ = _ := hP.symm
      have ha : sAt sk.ears[e].2 = sRing j := (congrArg sAt he).trans (hSAtEq j)
      have hb : sAt (sk.i2f.getD ((sk.ears[e].1 + 1) % sk.Kp) 0) = sRing ⟨(j.val + 1) % sk.K, Nat.mod_lt _ hKPos⟩ :=
        (congrArg sAt hNxt.symm).trans (hSAtEq ⟨(j.val + 1) % sk.K, Nat.mod_lt _ hKPos⟩)
      have hDir := hEar_dir e; dsimp only at hDir
      refine ⟨earFace e, ?_, ?_⟩
      · rw [hDir]; exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (Prod.ext ha.symm hb.symm)))
      · obtain ⟨h01, h12, h02, _, _, _, _, _, _, hv⟩ := posTri_of_dir D hDir
        exact (canonFaceType301_eq_of_types D _ h01 h12 h02 hv).2.2.2.1 (hSRingS _) (hSRingS _) (hSRingS _)
    · have hUF : meta_.earFu.contains pCur = false := Bool.eq_false_iff.mpr hU
      have hMF : meta_.earFm.contains pCur = false := Bool.eq_false_iff.mpr hM
      simp only [hUF, hMF, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨u, huE, _⟩ := hEx.2.2 hUF hMF
      have hNFe : (sk.ears.toList.map fun p => sk.i2f.getD p.1 0).contains (sk.i2f.getD u.val 0) = false :=
        Bool.eq_false_iff.mpr fun hc => hU ((ear_mem_iff pCur).1.mpr (huE ▸ List.contains_iff_mem.mp hc))
      have hSucc := i2f_succ_of_non_ear P3 u.isLt hNFe
      have hNxt : (fu0 + (j.val + 1) % sk.K) % sk.K = sk.i2f.getD ((u.val + 1) % sk.Kp) 0 := by
        calc (fu0 + (j.val + 1) % sk.K) % sk.K = (fu0 + (j.val + 1)) % sk.K := by rw [Nat.add_mod_mod]
          _ = ((fu0 + j.val) % sk.K + 1) % sk.K := by rw [show fu0 + (j.val + 1) = (fu0 + j.val) + 1 by omega, Nat.mod_add_mod]
          _ = (sk.i2f.getD u.val 0 + 1) % sk.K := by rw [show (fu0 + j.val) % sk.K = pCur from rfl, ← huE]
          _ = _ := hSucc.symm
      have ha : sAt (sk.i2f.getD u.val 0) = sRing j := (congrArg sAt huE).trans (hSAtEq j)
      have hb : sAt (sk.i2f.getD ((u.val + 1) % sk.Kp) 0) = sRing ⟨(j.val + 1) % sk.K, Nat.mod_lt _ hKPos⟩ :=
        (congrArg sAt hNxt.symm).trans (hSAtEq ⟨(j.val + 1) % sk.K, Nat.mod_lt _ hKPos⟩)
      have hDir := hDSS_dir u; dsimp only at hDir
      refine ⟨dssFace u, ?_, ?_⟩
      · rw [hDir]; exact Finset.mem_insert.mpr (Or.inl (Prod.ext ha.symm hb.symm))
      · obtain ⟨h01, h12, h02, _, _, _, _, _, _, hv⟩ := posTri_of_dir D hDir
        exact (canonFaceType301_eq_of_types D _ h01 h12 h02 hv).2.2.1 (hSRingS _) (hSRingS _) (deepBij _).property

theorem ord_cycle_dss_opp {D : C30} {sk : Skel301} {modeId : Nat}
    (P3 : Skel301D3Props sk modeId) (hKPos : 0 < sk.K)
    (sRing : Fin sk.K → Fin D.m) (hSRingS : ∀ j, sRing j ∈ ShellSites D)
    (bOf : Nat → Fin D.B) (ssoF : Fin sk.K → D.Face)
    (hSsoDir : ∀ j : Fin sk.K, dirE (ssoF j) =
      {(sRing ⟨(j.val + 1) % sk.K, Nat.mod_lt _ hKPos⟩, sRing j), (sRing j, D.boundary.owner (bOf j.val)),
       (D.boundary.owner (bOf j.val), sRing ⟨(j.val + 1) % sk.K, Nat.mod_lt _ hKPos⟩)})
    (earFace : Fin sk.ears.size → D.Face)
    (hEar_dir : ∀ e : Fin sk.ears.size,
      let (rep, fm) := sk.ears[e]
      let sAt idx := sRing ⟨(idx + sk.K - earFu0 sk modeId % sk.K) % sk.K, Nat.mod_lt _ hKPos⟩
      dirE (earFace e) = {(sAt (sk.i2f.getD rep 0), sAt fm),
        (sAt fm, sAt (sk.i2f.getD ((rep + 1) % sk.Kp) 0)),
        (sAt (sk.i2f.getD ((rep + 1) % sk.Kp) 0), sAt (sk.i2f.getD rep 0))}) :
    let fu0 := earFu0 sk modeId
    let sAt (i : Fin sk.K) := sRing ⟨(i.val + sk.K - fu0 % sk.K) % sk.K, Nat.mod_lt _ hKPos⟩
    ∀ u : Fin sk.Kp, ∃ fO : D.Face,
      (sAt ⟨sk.i2f.getD ((u.val + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ hKPos⟩,
       sAt ⟨sk.i2f.getD u.val 0 % sk.K, Nat.mod_lt _ hKPos⟩) ∈ dirE fO ∧
      canonFaceType301 D fO = if (sk.ears.toList.map (·.1)).contains u.val then 6 else 5 := by
  intro fu0 sAt u
  have hKpPos : 0 < sk.Kp := by have := P3.hKp; omega
  have huF := P3.hI2fLt u.val u.isLt; have huN := P3.hI2fLt ((u.val + 1) % sk.Kp) (Nat.mod_lt _ hKpPos)
  by_cases hEarU : (sk.ears.toList.map (·.1)).contains u.val = true
  · obtain ⟨p, hp, hp1⟩ := List.mem_map.mp (List.contains_iff_mem.mp hEarU)
    obtain ⟨k, hk, hkp⟩ := List.mem_iff_getElem.mp hp
    let e : Fin sk.ears.size := ⟨k, by simpa using hk⟩
    have he1 : sk.ears[e].1 = u.val := by
      have hkp' : sk.ears[e] = p := by simpa [e] using hkp
      rw [hkp']; exact hp1
    rw [ite_eq_left hEarU]
    have hDir := hEar_dir e; dsimp only at hDir
    have ha : sRing ⟨(sk.i2f.getD sk.ears[e].1 0 + sk.K - fu0 % sk.K) % sk.K, Nat.mod_lt _ hKPos⟩ =
        sAt ⟨sk.i2f.getD u.val 0 % sk.K, Nat.mod_lt _ hKPos⟩ :=
      congrArg sRing (Fin.ext (by dsimp only; rw [show sk.i2f.getD sk.ears[e].1 0 = sk.i2f.getD u.val 0 from congrArg (sk.i2f.getD · 0) he1, Nat.mod_eq_of_lt huF]))
    have hb : sRing ⟨(sk.i2f.getD ((sk.ears[e].1 + 1) % sk.Kp) 0 + sk.K - fu0 % sk.K) % sk.K, Nat.mod_lt _ hKPos⟩ =
        sAt ⟨sk.i2f.getD ((u.val + 1) % sk.Kp) 0 % sk.K, Nat.mod_lt _ hKPos⟩ :=
      congrArg sRing (Fin.ext (by dsimp only; rw [show sk.i2f.getD ((sk.ears[e].1 + 1) % sk.Kp) 0 = sk.i2f.getD ((u.val + 1) % sk.Kp) 0 from congrArg (fun x => sk.i2f.getD ((x + 1) % sk.Kp) 0) he1, Nat.mod_eq_of_lt huN]))
    refine ⟨earFace e, ?_, ?_⟩
    · rw [hDir]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Prod.ext hb.symm ha.symm)))
    · obtain ⟨h01, h12, h02, _, _, _, _, _, _, hv⟩ := posTri_of_dir D hDir
      exact (canonFaceType301_eq_of_types D _ h01 h12 h02 hv).2.2.2.1 (hSRingS _) (hSRingS _) (hSRingS _)
  · have hEF : (sk.ears.toList.map (·.1)).contains u.val = false := Bool.eq_false_iff.mpr hEarU
    rw [ite_eq_right (by rw [hEF]; decide)]
    have hNFu : (sk.ears.toList.map fun p => sk.i2f.getD p.1 0).contains (sk.i2f.getD u.val 0) = false :=
      Bool.eq_false_iff.mpr fun hc => by
        obtain ⟨p, hp, he⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
        have h1 := P3.i2fInj (P3.hEars p hp).1 u.isLt he
        exact hEarU (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨p, hp, h1⟩))
    have hSucc := i2f_succ_of_non_ear P3 u.isLt hNFu
    let j : Fin sk.K := ⟨(sk.i2f.getD u.val 0 + sk.K - fu0 % sk.K) % sk.K, Nat.mod_lt _ hKPos⟩
    have hJN : (j.val + 1) % sk.K = (sk.i2f.getD ((u.val + 1) % sk.Kp) 0 + sk.K - fu0 % sk.K) % sk.K := by
      have h1 : (fu0 + j.val) % sk.K = sk.i2f.getD u.val 0 := mod_add_sub_eq hKPos huF
      have h2 : (fu0 + (j.val + 1) % sk.K) % sk.K = (sk.i2f.getD u.val 0 + 1) % sk.K := by
        calc (fu0 + (j.val + 1) % sk.K) % sk.K = (fu0 + (j.val + 1)) % sk.K := by rw [Nat.add_mod_mod]
          _ = ((fu0 + j.val) % sk.K + 1) % sk.K := by rw [show fu0 + (j.val + 1) = (fu0 + j.val) + 1 by omega, Nat.mod_add_mod]
          _ = (sk.i2f.getD u.val 0 + 1) % sk.K := by rw [h1]
      have h3 := congrArg (fun x => (x + sk.K - fu0 % sk.K) % sk.K) h2
      rwa [add_mod_sub_cancel hKPos (Nat.mod_lt _ hKPos), ← hSucc] at h3
    have hA : (⟨(j.val + 1) % sk.K, Nat.mod_lt _ hKPos⟩ : Fin sk.K) =
        ⟨(sk.i2f.getD ((u.val + 1) % sk.Kp) 0 % sk.K + sk.K - fu0 % sk.K) % sk.K, Nat.mod_lt _ hKPos⟩ :=
      Fin.ext (by rw [Nat.mod_eq_of_lt huN]; exact hJN)
    have hB : j = ⟨(sk.i2f.getD u.val 0 % sk.K + sk.K - fu0 % sk.K) % sk.K, Nat.mod_lt _ hKPos⟩ :=
      Fin.ext (by dsimp [j]; rw [Nat.mod_eq_of_lt huF])
    refine ⟨ssoF j, ?_, ?_⟩
    · rw [hSsoDir j]; exact Finset.mem_insert.mpr (Or.inl (Prod.ext (congrArg sRing hA.symm) (congrArg sRing hB.symm)))
    · obtain ⟨h01, h12, h02, _, _, _, _, _, _, hv⟩ := posTri_of_dir D (hSsoDir j)
      have hv' : (ssoF j).val = {sRing ⟨(j.val + 1) % sk.K, Nat.mod_lt _ hKPos⟩, D.boundary.owner (bOf j.val), sRing j} := by
        rw [hv]; exact congrArg (insert _) (Finset.pair_comm _ _)
      exact (canonFaceType301_eq_of_types D _ h02 h12.symm h01 hv').2.2.2.2.1 (hSRingS _) (D.boundary.owner_boundary _) (hSRingS _)

set_option maxHeartbeats 400000 in
theorem ord_cycle_ear_spec {D : C30} {sk : Skel301} {modeId : Nat}
    (P3 : Skel301D3Props sk modeId) (hKPos : 0 < sk.K)
    (vRole : Fin D.m → V301) (odInt : Fin D.m × Fin D.m → Int)
    (wiB wjB : Fin D.B → Int) (cutOpt : Option (Fin D.B × Int × Int))
    (word : List Nat)
    (sRing : Fin sk.K → Fin D.m) (hSRingS : ∀ j, sRing j ∈ ShellSites D)
    (bOf : Nat → Fin D.B) (ssoF : Fin sk.K → D.Face)
    (hSsoDir : ∀ j : Fin sk.K, dirE (ssoF j) =
      {(sRing ⟨(j.val + 1) % sk.K, Nat.mod_lt _ hKPos⟩, sRing j), (sRing j, D.boundary.owner (bOf j.val)),
       (D.boundary.owner (bOf j.val), sRing ⟨(j.val + 1) % sk.K, Nat.mod_lt _ hKPos⟩)})
    (deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D})
    (dssFace : Fin sk.Kp → D.Face) (earFace : Fin sk.ears.size → D.Face)
    (hDSS_dir : ∀ u : Fin sk.Kp,
      let sAt idx := sRing ⟨(idx + sk.K - earFu0 sk modeId % sk.K) % sk.K, Nat.mod_lt _ hKPos⟩
      let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val
      dirE (dssFace u) = {(sAt (sk.i2f.getD u.val 0), sAt (sk.i2f.getD ((u.val + 1) % sk.Kp) 0)),
        (sAt (sk.i2f.getD ((u.val + 1) % sk.Kp) 0), z (sk.dssDeep.getD u.val 0)),
        (z (sk.dssDeep.getD u.val 0), sAt (sk.i2f.getD u.val 0))})
    (hEar_dir : ∀ e : Fin sk.ears.size,
      let (rep, fm) := sk.ears[e]
      let sAt idx := sRing ⟨(idx + sk.K - earFu0 sk modeId % sk.K) % sk.K, Nat.mod_lt _ hKPos⟩
      dirE (earFace e) = {(sAt (sk.i2f.getD rep 0), sAt fm),
        (sAt fm, sAt (sk.i2f.getD ((rep + 1) % sk.Kp) 0)),
        (sAt (sk.i2f.getD ((rep + 1) % sk.Kp) 0), sAt (sk.i2f.getD rep 0))})
    (hSR : ∀ j : Fin sk.K, vRole (sRing j) = (mkSkelMeta301 sk modeId).sv ((earFu0 sk modeId + j.val) % sk.K) (word.getD j.val 0))
    (hOdNoZ : ∀ a b, a ∈ ShellSites D ∨ a ∈ BoundarySites D → b ∈ ShellSites D ∨ b ∈ BoundarySites D → odInt (a, b) = 0)
    (hDssI : ∀ u : Fin sk.Kp, FaceIso301 D vRole odInt wiB wjB cutOpt (dssFace u)
      (dssSymDesc (mkSkelMeta301 sk modeId) sk u.val
        ((mkSkelMeta301 sk modeId).sv ((sk.i2f.getD u.val 0 % sk.K + sk.K - earFu0 sk modeId % sk.K) % sk.K |> fun j => (earFu0 sk modeId + j) % sk.K) (word.getD ((sk.i2f.getD u.val 0 % sk.K + sk.K - earFu0 sk modeId % sk.K) % sk.K) 0))
        ((mkSkelMeta301 sk modeId).sv ((sk.i2f.getD ((u.val + 1) % sk.Kp) 0 % sk.K + sk.K - earFu0 sk modeId % sk.K) % sk.K |> fun j => (earFu0 sk modeId + j) % sk.K) (word.getD ((sk.i2f.getD ((u.val + 1) % sk.Kp) 0 % sk.K + sk.K - earFu0 sk modeId % sk.K) % sk.K) 0))
        (if (sk.ears.toList.map (·.1)).contains u.val then 6 else 5)))
    (hDssTy : ∀ u, canonFaceType301 D (dssFace u) = 2)
    (hSsoTy : ∀ j, canonFaceType301 D (ssoF j) = 5)
    (hEarTy : ∀ e, canonFaceType301 D (earFace e) = 6)
    (t : Nat) (ht : t < sk.K) :
    let meta_ := mkSkelMeta301 sk modeId; let K := sk.K; let fu0 := earFu0 sk modeId
    let pCur := (fu0 + t) % K; let pPrev := (pCur + K - 1) % K; let pNxt := (pCur + 1) % K
    let sc := k301LocalAt word t; let sn := k301LocalAt word ((t + 1) % K)
    let earOpt := match meta_.ears.toList.find? (fun (_, _, fm, _) => fm == pCur) with
      | some (rep, _, _, _) => some (rep, word.getD (if t == 0 then K - 1 else t - 1) 0) | none => none
    let stepEar : List D.Face :=
      match meta_.ears.toList.find? (fun (_, _, fm, _) => fm == pCur) with
      | some (_, _, _, _) =>
        if h : ∃ e : Fin sk.ears.size, sk.ears[e].2 = pCur then
          let e := Classical.choose h
          [dssFace ⟨sk.ears[e].1, (P3.hEars _ (Array.getElem_mem_toList e.isLt)).1⟩, earFace e]
        else []
      | none => []
    let descs := match earOpt with | none => [] | some (rep, gf) => earSymDescs meta_ sk rep (meta_.sv pPrev gf) (meta_.sv pCur sc.1) (meta_.sv pNxt sn.1)
    stepEar.length = descs.length ∧
    ∀ q (hq : q < stepEar.length), FaceIso301 D vRole odInt wiB wjB cutOpt (stepEar[q]'hq) (descs.getD q default) := by
  intro meta_ K fu0 pCur pPrev pNxt sc sn earOpt stepEar descs
  have hpLt : pCur < K := Nat.mod_lt _ hKPos
  let sAt (i : Fin K) := sRing ⟨(i.val + K - fu0 % K) % K, Nat.mod_lt _ hKPos⟩
  have hSAtS i : sAt i ∈ ShellSites D := hSRingS _
  have hSRSAt (i : Fin K) : vRole (sAt i) = meta_.sv i.val (word.getD ((i.val + K - fu0 % K) % K) 0) := by
    have := hSR ⟨(i.val + K - fu0 % K) % K, Nat.mod_lt _ hKPos⟩; rwa [mod_add_sub_eq hKPos i.isLt] at this
  dsimp [stepEar, descs, earOpt]
  by_cases hM : meta_.earFm.contains pCur = true
  · obtain ⟨e, he⟩ := (dss_eq_zero_or_ear P3 ht pCur rfl).1 hM
    have hf : meta_.ears.toList.find? (fun (_, _, fm, _) => fm == pCur) =
        some (sk.ears[e].1, sk.i2f.getD sk.ears[e].1 0, sk.ears[e].2, sk.i2f.getD ((sk.ears[e].1 + 1) % sk.Kp) 0) :=
      (ear_find_eq P3).1 e he
    have hExE : ∃ e0 : Fin sk.ears.size, sk.ears[e0.val].2 = pCur := ⟨e, he⟩
    have hEc : Classical.choose hExE = e := ear_fm_inj P3 ((Classical.choose_spec hExE).trans he.symm)
    rw [hf]; dsimp only; rw [dite_eq_left hExE]
    have hPairFn : ∀ c : Fin sk.ears.size, c = e →
        [dssFace ⟨sk.ears[c.val].1, (P3.hEars _ (Array.getElem_mem_toList c.isLt)).1⟩, earFace c] =
        [dssFace ⟨sk.ears[e].1, (P3.hEars _ (Array.getElem_mem_toList e.isLt)).1⟩, earFace e] :=
      fun c hc => by subst hc; rfl
    rw [hPairFn _ hEc]
    refine ⟨rfl, fun q hq => ?_⟩
    have hRepLt := (P3.hEars _ (Array.getElem_mem_toList e.isLt)).1
    have hEarU : (sk.ears.toList.map (·.1)).contains sk.ears[e].1 = true :=
      List.contains_iff_mem.mpr (List.mem_map.mpr ⟨sk.ears[e], Array.getElem_mem_toList e.isLt, rfl⟩)
    have hRepP : sk.i2f.getD sk.ears[e].1 0 = pPrev := by
      have hP : (sk.i2f.getD sk.ears[e].1 0 + 1) % K = sk.ears[e].2 :=
        ((P3.hEars sk.ears[e] (Array.getElem_mem_toList e.isLt)).2.1).symm
      rw [he] at hP; have := congrArg (fun x => (x + K - 1) % K) hP
      rw [pred_mod_eq hKPos] at this
      have hLT : sk.i2f.getD sk.ears[e].1 0 < K := P3.hI2fLt sk.ears[e].1 hRepLt
      rw [Nat.mod_eq_of_lt hLT] at this; exact this
    have hNxtP : sk.i2f.getD ((sk.ears[e].1 + 1) % sk.Kp) 0 = pNxt := by
      have hP : sk.i2f.getD ((sk.ears[e].1 + 1) % sk.Kp) 0 = (sk.ears[e].2 + 1) % K :=
        (P3.hEars sk.ears[e] (Array.getElem_mem_toList e.isLt)).2.2
      rwa [he] at hP
    have hGF : (if t == 0 then K - 1 else t - 1) = (t + K - 1) % K := by
      by_cases h0 : t = 0
      · subst h0; simp [Nat.mod_eq_of_lt (by omega : K - 1 < K)]
      · simp only [beq_iff_eq, h0, ↓reduceIte]
        rw [show t + K - 1 = (t - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hSubP : (pPrev + K - fu0 % K) % K = (t + K - 1) % K := by
      have hPrevEq : pPrev = (fu0 + (t + K - 1) % K) % K := by
        dsimp [pPrev, pCur]
        have h1 : ((fu0 + t) % K + K - 1) % K = (fu0 + t + K - 1) % K := by
          rw [show (fu0 + t) % K + K - 1 = (fu0 + t) % K + (K - 1) by omega,
            Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show fu0 + t + (K - 1) = fu0 + t + K - 1 by omega]
        rw [h1, Nat.add_mod_mod, show fu0 + (t + K - 1) = fu0 + t + K - 1 by omega]
      rw [hPrevEq]; exact add_mod_sub_cancel hKPos (Nat.mod_lt _ hKPos)
    have hSubC : (pCur + K - fu0 % K) % K = t := add_mod_sub_cancel hKPos ht
    have hSubN : (pNxt + K - fu0 % K) % K = (t + 1) % K := by
      have h1 : (fu0 + (t + 1) % K) % K = pNxt := by
        calc (fu0 + (t + 1) % K) % K = (fu0 + (t + 1)) % K := by rw [Nat.add_mod_mod]
          _ = ((fu0 + t) % K + 1) % K := by rw [show fu0 + (t + 1) = (fu0 + t) + 1 by omega, Nat.mod_add_mod]
      rw [← h1]; exact add_mod_sub_cancel hKPos (Nat.mod_lt _ hKPos)
    have hRepFLt := P3.hI2fLt _ hRepLt
    have hNxtFLt := P3.hI2fLt _ (Nat.mod_lt (sk.ears[e].1 + 1) (by have := P3.hKp; omega))
    cases q with
    | zero =>
      have hc := hDssI ⟨sk.ears[e].1, hRepLt⟩
      simp only [hEarU, ↓reduceIte] at hc
      change FaceIso301 D vRole odInt wiB wjB cutOpt (dssFace ⟨sk.ears[e].1, hRepLt⟩)
        (dssSymDesc meta_ sk sk.ears[e].1 (meta_.sv pPrev (word.getD (if t == 0 then K - 1 else t - 1) 0)) (meta_.sv pNxt sn.1) 6)
      have hPR : pPrev < K := Nat.mod_lt _ hKPos
      have hNR : pNxt < K := Nat.mod_lt _ hKPos
      rw [hRepP, hNxtP, Nat.mod_eq_of_lt hPR, Nat.mod_eq_of_lt hNR,
        mod_add_sub_eq (s := fu0) hKPos hPR, mod_add_sub_eq (s := fu0) hKPos hNR,
        hSubP, hSubN, ← hGF, ← k301LocalAt_fst word ((t + 1) % K)] at hc
      exact hc
    | succ q1 =>
      cases q1 with
      | zero =>
        have hDir := hEar_dir e; dsimp only at hDir
        have hDssE := hDSS_dir ⟨sk.ears[e].1, hRepLt⟩; dsimp only at hDssE
        have hE1 : sRing ⟨(sk.i2f.getD sk.ears[e].1 0 + K - fu0 % K) % K, Nat.mod_lt _ hKPos⟩ = sAt ⟨pPrev, Nat.mod_lt _ hKPos⟩ :=
          congrArg sRing (Fin.ext (by dsimp only; rw [hRepP]))
        have hE2 : sRing ⟨(sk.ears[e].2 + K - fu0 % K) % K, Nat.mod_lt _ hKPos⟩ = sAt ⟨pCur, hpLt⟩ :=
          congrArg sRing (Fin.ext (by dsimp only; rw [he]))
        have hE3 : sRing ⟨(sk.i2f.getD ((sk.ears[e].1 + 1) % sk.Kp) 0 + K - fu0 % K) % K, Nat.mod_lt _ hKPos⟩ = sAt ⟨pNxt, Nat.mod_lt _ hKPos⟩ :=
          congrArg sRing (Fin.ext (by dsimp only; rw [hNxtP]))
        have hJp : sAt ⟨pPrev, Nat.mod_lt _ hKPos⟩ = sRing ⟨(t + K - 1) % K, Nat.mod_lt _ hKPos⟩ := congrArg sRing (Fin.ext hSubP)
        have hJm : sAt ⟨pCur, hpLt⟩ = sRing ⟨t, ht⟩ := congrArg sRing (Fin.ext hSubC)
        have hJv : sAt ⟨pNxt, Nat.mod_lt _ hKPos⟩ = sRing ⟨(t + 1) % K, Nat.mod_lt _ hKPos⟩ := congrArg sRing (Fin.ext hSubN)
        have hO1 := hSsoDir ⟨t, ht⟩
        have hO2 := hSsoDir ⟨(t + K - 1) % K, Nat.mod_lt _ hKPos⟩
        rw [show (⟨((t + K - 1) % K + 1) % K, Nat.mod_lt _ hKPos⟩ : Fin K) = ⟨t, ht⟩ from Fin.ext (prev_next_mod hKPos ht)] at hO2
        have hDir' : dirE (earFace e) = {(sAt ⟨pPrev, Nat.mod_lt _ hKPos⟩, sAt ⟨pCur, hpLt⟩), (sAt ⟨pCur, hpLt⟩, sAt ⟨pNxt, Nat.mod_lt _ hKPos⟩), (sAt ⟨pNxt, Nat.mod_lt _ hKPos⟩, sAt ⟨pPrev, Nat.mod_lt _ hKPos⟩)} := by
          rw [hDir]; rw [hE1, hE2, hE3]
        have hF1 : (sAt ⟨pNxt, Nat.mod_lt _ hKPos⟩, sAt ⟨pCur, hpLt⟩) ∈ dirE (ssoF ⟨t, ht⟩) := by
          rw [hJm, hJv, hO1]; exact Finset.mem_insert_self _ _
        have hF2 : (sAt ⟨pPrev, Nat.mod_lt _ hKPos⟩, sAt ⟨pNxt, Nat.mod_lt _ hKPos⟩) ∈ dirE (dssFace ⟨sk.ears[e].1, hRepLt⟩) := by
          rw [hDssE]; exact Finset.mem_insert.mpr (Or.inl (Prod.ext hE1.symm hE3.symm))
        have hF3 : (sAt ⟨pCur, hpLt⟩, sAt ⟨pPrev, Nat.mod_lt _ hKPos⟩) ∈ dirE (ssoF ⟨(t + K - 1) % K, Nat.mod_lt _ hKPos⟩) := by
          rw [hJm, hJp, hO2]; exact Finset.mem_insert_self _ _
        exact faceIso301_of_int D vRole odInt wiB wjB cutOpt hDir' hF1 hF2 hF3
          (Or.inl (ShellSites_subset_interior D (hSAtS _))) (Or.inl (ShellSites_subset_interior D (hSAtS _))) (Or.inl (ShellSites_subset_interior D (hSAtS _)))
          (by dsimp only [earSymDescs, List.getD]; simp only [Nat.zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; rw [hSRSAt, hSubP, hGF]; rfl)
          (by dsimp only [earSymDescs, List.getD]; simp only [Nat.zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; rw [hSRSAt, hSubC, ← k301LocalAt_fst word t])
          (by dsimp only [earSymDescs, List.getD]; simp only [Nat.zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; rw [hSRSAt, hSubN, ← k301LocalAt_fst word ((t + 1) % K)])
          ⟨hEarTy e, hEarTy e, hEarTy e⟩ ⟨hSsoTy _, hDssTy _, hSsoTy _⟩ ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
          ⟨hOdNoZ _ _ (Or.inl (hSAtS _)) (Or.inl (hSAtS _)), hOdNoZ _ _ (Or.inl (hSAtS _)) (Or.inl (hSAtS _)), hOdNoZ _ _ (Or.inl (hSAtS _)) (Or.inl (hSAtS _))⟩ ⟨rfl, rfl, rfl⟩
      | succ _ => simp at hq
  · have hMF : meta_.earFm.contains pCur = false := Bool.eq_false_iff.mpr hM
    have hf : meta_.ears.toList.find? (fun (_, _, fm, _) => fm == pCur) = none :=
      (ear_find_eq P3).2 (Bool.eq_false_iff.mpr fun hc => hM ((ear_mem_iff pCur).2.1.mpr (List.contains_iff_mem.mp hc)))
    rw [hf]; simp

theorem ord_cycle_step_len_iso {D : C30} {sk : Skel301} {modeId psiMode : Nat}
    (P3 : Skel301D3Props sk modeId) (hKPos : 0 < sk.K)
    (vRole : Fin D.m → V301) (odInt : Fin D.m × Fin D.m → Int)
    (wiB wjB : Fin D.B → Int) (cutOpt : Option (Fin D.B × Int × Int))
    (word : List Nat) (psIn psOr : Nat → Bool × Nat) (mBef mAft : Nat → List (Bool × Int × Int))
    (hMBefL : ∀ j < sk.K, (mBef j).length = befEdgeCount (word.getD j 0))
    (hMAftL : ∀ j < sk.K, (mAft j).length = aftEdgeCount (word.getD ((j + 1) % sk.K) 0))
    (sRing : Fin sk.K → Fin D.m) (hSRingS : ∀ j, sRing j ∈ ShellSites D)
    (bOf : Nat → Fin D.B) (ssoF : Fin sk.K → D.Face)
    (hSsoDir : ∀ j : Fin sk.K, dirE (ssoF j) =
      {(sRing ⟨(j.val + 1) % sk.K, Nat.mod_lt _ hKPos⟩, sRing j), (sRing j, D.boundary.owner (bOf j.val)),
       (D.boundary.owner (bOf j.val), sRing ⟨(j.val + 1) % sk.K, Nat.mod_lt _ hKPos⟩)})
    (deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D})
    (sddFace : (i : Fin sk.K) → Fin (sk.sddEdgeNbrs.getD i.val #[]).size → D.Face)
    (dssFace : Fin sk.Kp → D.Face) (earFace : Fin sk.ears.size → D.Face)
    (oAAt oBAt : ∀ j : Fin sk.K, Fin (word.getD j.val 0) → Fin D.B)
    (fanF : ∀ j : Fin sk.K, Fin (word.getD j.val 0) → D.Face)
    (hDSS_dir : ∀ u : Fin sk.Kp,
      let sAt idx := sRing ⟨(idx + sk.K - earFu0 sk modeId % sk.K) % sk.K, Nat.mod_lt _ hKPos⟩
      let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val
      dirE (dssFace u) = {(sAt (sk.i2f.getD u.val 0), sAt (sk.i2f.getD ((u.val + 1) % sk.Kp) 0)),
        (sAt (sk.i2f.getD ((u.val + 1) % sk.Kp) 0), z (sk.dssDeep.getD u.val 0)),
        (z (sk.dssDeep.getD u.val 0), sAt (sk.i2f.getD u.val 0))})
    (hEar_dir : ∀ e : Fin sk.ears.size,
      let (rep, fm) := sk.ears[e]
      let sAt idx := sRing ⟨(idx + sk.K - earFu0 sk modeId % sk.K) % sk.K, Nat.mod_lt _ hKPos⟩
      dirE (earFace e) = {(sAt (sk.i2f.getD rep 0), sAt fm),
        (sAt fm, sAt (sk.i2f.getD ((rep + 1) % sk.Kp) 0)),
        (sAt (sk.i2f.getD ((rep + 1) % sk.Kp) 0), sAt (sk.i2f.getD rep 0))})
    (hSR : ∀ j : Fin sk.K, vRole (sRing j) = (mkSkelMeta301 sk modeId).sv ((earFu0 sk modeId + j.val) % sk.K) (word.getD j.val 0))
    (hOdNoZ : ∀ a b, a ∈ ShellSites D ∨ a ∈ BoundarySites D → b ∈ ShellSites D ∨ b ∈ BoundarySites D → odInt (a, b) = 0)
    (hSddI : ∀ (i : Fin sk.K) (j : Fin (sk.sddEdgeNbrs.getD i.val #[]).size),
      FaceIso301 D vRole odInt wiB wjB cutOpt (sddFace i j)
        ((sddSymDescs (mkSkelMeta301 sk modeId) sk i.val ((mkSkelMeta301 sk modeId).sv i.val (word.getD ((i.val + sk.K - earFu0 sk modeId % sk.K) % sk.K) 0))).getD j.val default))
    (hDssI : ∀ u : Fin sk.Kp, FaceIso301 D vRole odInt wiB wjB cutOpt (dssFace u)
      (dssSymDesc (mkSkelMeta301 sk modeId) sk u.val
        ((mkSkelMeta301 sk modeId).sv ((sk.i2f.getD u.val 0 % sk.K + sk.K - earFu0 sk modeId % sk.K) % sk.K |> fun j => (earFu0 sk modeId + j) % sk.K) (word.getD ((sk.i2f.getD u.val 0 % sk.K + sk.K - earFu0 sk modeId % sk.K) % sk.K) 0))
        ((mkSkelMeta301 sk modeId).sv ((sk.i2f.getD ((u.val + 1) % sk.Kp) 0 % sk.K + sk.K - earFu0 sk modeId % sk.K) % sk.K |> fun j => (earFu0 sk modeId + j) % sk.K) (word.getD ((sk.i2f.getD ((u.val + 1) % sk.Kp) 0 % sk.K + sk.K - earFu0 sk modeId % sk.K) % sk.K) 0))
        (if (sk.ears.toList.map (·.1)).contains u.val then 6 else 5)))
    (hLink : ∀ (j : Fin sk.K),
      let meta_ := mkSkelMeta301 sk modeId; let K := sk.K; let fu0 := earFu0 sk modeId
      let jN : Fin K := ⟨(j.val + 1) % K, Nat.mod_lt _ hKPos⟩
      let d := linkSymDescs meta_ psiMode modeId ((fu0 + (j.val + K - 1) % K) % K) ((fu0 + j.val) % K) ((fu0 + (j.val + 1) % K) % K)
        (meta_.sv ((fu0 + j.val) % K) (word.getD j.val 0)) (meta_.sv ((fu0 + jN.val) % K) (word.getD jN.val 0))
        (k301LocalAt word j.val) (k301LocalAt word jN.val) (meta_.ssoInnerFt.getD ((fu0 + j.val) % K) 2)
        false false false 0 0 0 0 true true true (psIn j.val) (psOr j.val) (mBef j.val) (mAft j.val)
      (∀ q (hq : q < d.1.length),
        FaceIso301 D vRole odInt wiB wjB cutOpt
          (if h0 : q = 0 then ssoF j
           else if hB : q - 1 < befEdgeCount (word.getD j.val 0) then fanF j ⟨if word.getD j.val 0 = 1 then 0 else q - 1 + 1, bef_idx_lt hB⟩
           else fanF jN ⟨0, aft_pos_of_lt (show q - 1 - befEdgeCount (word.getD j.val 0) < aftEdgeCount (word.getD jN.val 0) by
                                dsimp only [d, linkSymDescs] at hq
                                simp only [List.length_cons, List.length_append, linkRunDescs, List.length_map, List.length_zipIdx, List.length_zip, linkBefDesc_len, linkAftDesc_len, hMBefL j.val j.isLt, hMAftL j.val j.isLt, k301LocalAt_fst, Nat.min_self] at hq
                                have hEq : word.getD ((j.val + 1) % K) 0 = word.getD jN.val 0 := rfl; rw [hEq] at hq; omega)⟩)
          (d.1.getD q default)) ∧
      (∀ q (hq : q < befEdgeCount (word.getD j.val 0) + aftEdgeCount (word.getD jN.val 0)),
        d.2.getD q default =
          if hB : q < befEdgeCount (word.getD j.val 0) then
            let r : Fin (word.getD j.val 0) := ⟨if word.getD j.val 0 = 1 then 0 else q + 1, bef_idx_lt hB⟩
            ⟨vRole (D.boundary.owner (oAAt j r)), vRole (D.boundary.owner (oBAt j r)),
              ((mBef j.val).getD q default).1, ((mBef j.val).getD q default).2.1, ((mBef j.val).getD q default).2.2⟩
          else
            let r : Fin (word.getD jN.val 0) := ⟨0, aft_pos_of_lt (show q - befEdgeCount (word.getD j.val 0) < aftEdgeCount (word.getD jN.val 0) by omega)⟩
            ⟨vRole (D.boundary.owner (oAAt jN r)), vRole (D.boundary.owner (oBAt jN r)),
              ((mAft j.val).getD (q - befEdgeCount (word.getD j.val 0)) default).1,
              ((mAft j.val).getD (q - befEdgeCount (word.getD j.val 0)) default).2.1,
              ((mAft j.val).getD (q - befEdgeCount (word.getD j.val 0)) default).2.2⟩))
    (hDssTy : ∀ u, canonFaceType301 D (dssFace u) = 2)
    (hSsoTy : ∀ j, canonFaceType301 D (ssoF j) = 5)
    (hEarTy : ∀ e, canonFaceType301 D (earFace e) = 6)
    (t : Nat) (ht : t < sk.K) :
    let meta_ := mkSkelMeta301 sk modeId; let K := sk.K; let fu0 := earFu0 sk modeId
    let pCur := (fu0 + t) % K; let pPrev := (pCur + K - 1) % K; let pNxt := (pCur + 1) % K
    let sc := k301LocalAt word t; let sn := k301LocalAt word ((t + 1) % K)
    let earOpt := match meta_.ears.toList.find? (fun (x : Nat × Nat × Nat × Nat) => x.2.2.1 == pCur) with
      | some (rep, _, _, _) => some (rep, word.getD (if t == 0 then K - 1 else t - 1) 0) | none => none
    let stepSdd : List D.Face :=
      let i : Fin K := ⟨pCur, Nat.mod_lt _ hKPos⟩
      List.ofFn fun j : Fin (sk.sddEdgeNbrs.getD i.val #[]).size => sddFace i j
    let stepDss : List D.Face :=
      if meta_.earFu.contains pCur || meta_.earFm.contains pCur then []
      else match meta_.dssAtFull.getD pCur none with
        | none => []
        | some u => if hu : u < sk.Kp then [dssFace ⟨u, hu⟩] else []
    let stepLk : List D.Face :=
      let j : Fin K := ⟨t, ht⟩; let jN : Fin K := ⟨(t + 1) % K, Nat.mod_lt _ hKPos⟩
      ssoF j ::
        (List.ofFn fun q : Fin (befEdgeCount (word.getD t 0)) => fanF j ⟨if word.getD t 0 = 1 then 0 else q.val + 1, bef_idx_lt q.isLt⟩) ++
        (List.ofFn fun q : Fin (aftEdgeCount (word.getD jN.val 0)) => fanF jN ⟨0, aft_pos_of_lt q.isLt⟩)
    let stepEar : List D.Face :=
      match meta_.ears.toList.find? (fun (x : Nat × Nat × Nat × Nat) => x.2.2.1 == pCur) with
      | some (_, _, _, _) =>
        if h : ∃ e : Fin sk.ears.size, sk.ears[e].2 = pCur then
          let e := Classical.choose h
          [dssFace ⟨sk.ears[e].1, (P3.hEars _ (Array.getElem_mem_toList e.isLt)).1⟩, earFace e]
        else []
      | none => []
    let stepF := stepSdd ++ stepDss ++ stepLk ++ stepEar
    let stepK : List (Fin D.B × Fin D.B × (Bool × Int × Int)) :=
      let j : Fin K := ⟨t, ht⟩; let jN : Fin K := ⟨(t + 1) % K, Nat.mod_lt _ hKPos⟩
      (List.ofFn fun q : Fin (befEdgeCount (word.getD t 0)) =>
        let r : Fin (word.getD t 0) := ⟨if word.getD t 0 = 1 then 0 else q.val + 1, bef_idx_lt q.isLt⟩
        (oAAt j r, oBAt j r, (mBef t).getD q.val default)) ++
      (List.ofFn fun q : Fin (aftEdgeCount (word.getD jN.val 0)) =>
        let r : Fin (word.getD jN.val 0) := ⟨0, aft_pos_of_lt q.isLt⟩
        (oAAt jN r, oBAt jN r, (mAft t).getD q.val default))
    let o := ordStepSymDescs sk modeId psiMode pPrev pCur pNxt sc sn (psIn t) (psOr t) (mBef t) (mAft t) earOpt
    stepF.length = o.1.length ∧ stepK.length = o.2.length ∧
    (∀ q (hq : q < stepF.length), FaceIso301 D vRole odInt wiB wjB cutOpt (stepF[q]'hq) (o.1.getD q default)) ∧
    (∀ q (hq : q < stepK.length), o.2.getD q default = let (oa, ob, mv) := stepK[q]'hq; ⟨vRole (D.boundary.owner oa), vRole (D.boundary.owner ob), mv.1, mv.2.1, mv.2.2⟩) := by
  intro meta_ K fu0 pCur pPrev pNxt sc sn earOpt stepSdd stepDss stepLk stepEar stepF stepK o
  have hpLt : pCur < K := Nat.mod_lt _ hKPos
  have hLkL := hLink ⟨t, ht⟩; dsimp only at hLkL
  have hPrevEq : pPrev = (fu0 + (t + K - 1) % K) % K := by
    dsimp [pPrev, pCur]
    have h1 : ((fu0 + t) % K + K - 1) % K = (fu0 + t + K - 1) % K := by
      rw [show (fu0 + t) % K + K - 1 = (fu0 + t) % K + (K - 1) by omega,
        Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show fu0 + t + (K - 1) = fu0 + t + K - 1 by omega]
    rw [h1, show fu0 + (t + K - 1) % K = fu0 + (t + K - 1) % K from rfl,
      Nat.add_mod_mod, show fu0 + (t + K - 1) = fu0 + t + K - 1 by omega]
  have hNxtEq : pNxt = (fu0 + (t + 1) % K) % K := by
    calc pNxt = ((fu0 + t) % K + 1) % K := rfl
      _ = (fu0 + (t + 1)) % K := by rw [Nat.mod_add_mod, show fu0 + t + 1 = fu0 + (t + 1) by omega]
      _ = (fu0 + (t + 1) % K) % K := by rw [Nat.add_mod_mod]
  have hSddL : stepSdd.length = (sddSymDescs meta_ sk pCur (meta_.sv pCur sc.1)).length := by
    dsimp [stepSdd, sddSymDescs]; simp
  have hDssSpec : stepDss.length = (if meta_.earFu.contains pCur || meta_.earFm.contains pCur then [] else match meta_.dssAtFull.getD pCur none with | none => [] | some u => [dssSymDesc meta_ sk u (meta_.sv pCur sc.1) (meta_.sv pNxt sn.1) 5]).length ∧
      (∀ q (hq : q < stepDss.length), FaceIso301 D vRole odInt wiB wjB cutOpt (stepDss[q]'hq)
        ((if meta_.earFu.contains pCur || meta_.earFm.contains pCur then [] else match meta_.dssAtFull.getD pCur none with | none => [] | some u => [dssSymDesc meta_ sk u (meta_.sv pCur sc.1) (meta_.sv pNxt sn.1) 5]).getD q default)) := by
    dsimp [stepDss]
    cases hE : (meta_.earFu.contains pCur || meta_.earFm.contains pCur) with
    | true => simp
    | false =>
      have hEF : meta_.earFu.contains pCur = false ∧ meta_.earFm.contains pCur = false := Bool.or_eq_false_iff.mp hE
      obtain ⟨u, huE, huA⟩ := (dss_eq_zero_or_ear P3 ht pCur rfl).2.2 hEF.1 hEF.2
      have hNFu : (sk.ears.toList.map fun p => sk.i2f.getD p.1 0).contains (sk.i2f.getD u.val 0) = false :=
        Bool.eq_false_iff.mpr fun hc => by rw [huE] at hc; exact absurd ((ear_mem_iff pCur).1.mpr (List.contains_iff_mem.mp hc)) (by rw [hEF.1]; decide)
      have hNu : (sk.ears.toList.map (·.1)).contains u.val = false := Bool.eq_false_iff.mpr fun hc => by
        obtain ⟨p, hp, h1⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
        exact absurd (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨p, hp, congrArg (sk.i2f.getD · 0) h1⟩)) (by rw [hNFu]; decide)
      have hNxtE : sk.i2f.getD ((u.val + 1) % sk.Kp) 0 = pNxt := by
        rw [i2f_succ_of_non_ear P3 u.isLt hNFu, huE]
      have hSub1 : (pCur + K - fu0 % K) % K = t := add_mod_sub_cancel hKPos ht
      have hSub2 : (pNxt + K - fu0 % K) % K = (t + 1) % K := by
        rw [hNxtEq]; exact add_mod_sub_cancel hKPos (Nat.mod_lt _ hKPos)
      change (if false = true then [] else match meta_.dssAtFull.getD pCur none with | none => [] | some u => if hu : u < sk.Kp then [dssFace ⟨u, hu⟩] else []).length =
          (if false = true then [] else match meta_.dssAtFull.getD pCur none with | none => [] | some u => [dssSymDesc meta_ sk u (meta_.sv pCur sc.1) (meta_.sv pNxt sn.1) 5]).length ∧ _
      rw [huA]; simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left u.isLt, List.length_singleton]
      refine ⟨trivial, fun q hq => ?_⟩; have hq0 : q = 0 := by change q < 1 at hq; omega
      subst hq0
      have hc := hDssI u; rw [ite_eq_right (by rw [hNu]; decide)] at hc
      have hNR : pNxt < K := Nat.mod_lt _ hKPos
      dsimp only at hc
      rw [huE, hNxtE, Nat.mod_eq_of_lt hpLt, Nat.mod_eq_of_lt hNR,
        mod_add_sub_eq (s := fu0) hKPos hpLt, mod_add_sub_eq (s := fu0) hKPos hNR,
        hSub1, hSub2, ← k301LocalAt_fst word t, ← k301LocalAt_fst word ((t + 1) % K)] at hc
      exact hc
  have hEarSpec := ord_cycle_ear_spec P3 hKPos vRole odInt wiB wjB cutOpt word sRing hSRingS bOf ssoF hSsoDir deepBij dssFace earFace hDSS_dir hEar_dir hSR hOdNoZ hDssI hDssTy hSsoTy hEarTy t ht
  dsimp only at hEarSpec
  have hLkLen : stepLk.length = (linkSymDescs meta_ psiMode modeId pPrev pCur pNxt (meta_.sv pCur sc.1) (meta_.sv pNxt sn.1) sc sn (meta_.ssoInnerFt.getD pCur 2) false false false 0 0 0 0 true true true (psIn t) (psOr t) (mBef t) (mAft t)).1.length := by
    dsimp [stepLk, linkSymDescs]
    simp only [List.length_append, List.length_ofFn, linkRunDescs, List.length_map, List.length_zipIdx, List.length_zip, linkBefDesc_len, linkAftDesc_len, hMBefL t ht, hMAftL t ht, k301LocalAt_fst, sc, sn]
    rw [show K = sk.K from rfl]; simp only [min_self]
  have hKLen : stepK.length = (linkSymDescs meta_ psiMode modeId pPrev pCur pNxt (meta_.sv pCur sc.1) (meta_.sv pNxt sn.1) sc sn (meta_.ssoInnerFt.getD pCur 2) false false false 0 0 0 0 true true true (psIn t) (psOr t) (mBef t) (mAft t)).2.length := by
    dsimp [stepK, linkSymDescs]
    simp only [List.length_append, List.length_ofFn, linkRunDescs, List.length_map, List.length_zipIdx, List.length_zip, linkBefDesc_len, linkAftDesc_len, hMBefL t ht, hMAftL t ht, k301LocalAt_fst, sc, sn]
    rw [show K = sk.K from rfl]; simp only [min_self]
  refine ⟨by
      dsimp only [stepF, o, ordStepSymDescs]
      simp only [List.length_append]
      rw [hSddL, hDssSpec.1, hLkLen]
      exact congrArg _ hEarSpec.1,
    by dsimp only [o, ordStepSymDescs]; exact hKLen, fun q hq => ?_, fun q hq => ?_⟩
  · dsimp [stepF, o, ordStepSymDescs] at hq ⊢
    set dSdd := sddSymDescs (mkSkelMeta301 sk modeId) sk pCur ((mkSkelMeta301 sk modeId).sv pCur sc.1)
    set dDss := if (mkSkelMeta301 sk modeId).earFu.contains pCur || (mkSkelMeta301 sk modeId).earFm.contains pCur then [] else match (mkSkelMeta301 sk modeId).dssAtFull.getD pCur none with | none => [] | some u => [dssSymDesc (mkSkelMeta301 sk modeId) sk u ((mkSkelMeta301 sk modeId).sv pCur sc.1) ((mkSkelMeta301 sk modeId).sv pNxt sn.1) 5]
    set dLk := (linkSymDescs (mkSkelMeta301 sk modeId) psiMode modeId pPrev pCur pNxt ((mkSkelMeta301 sk modeId).sv pCur sc.1) ((mkSkelMeta301 sk modeId).sv pNxt sn.1) sc sn ((mkSkelMeta301 sk modeId).ssoInnerFt.getD pCur 2) false false false 0 0 0 0 true true true (psIn t) (psOr t) (mBef t) (mAft t)).1
    set dEar := match earOpt with | none => [] | some (rep, gf) => earSymDescs (mkSkelMeta301 sk modeId) sk rep ((mkSkelMeta301 sk modeId).sv pPrev gf) ((mkSkelMeta301 sk modeId).sv pCur sc.1) ((mkSkelMeta301 sk modeId).sv pNxt sn.1)
    change FaceIso301 D vRole odInt wiB wjB cutOpt ((stepSdd ++ stepDss ++ stepLk ++ stepEar)[q]'hq) ((dSdd ++ dDss ++ dLk ++ dEar).getD q default)
    have e1 : dSdd.length = stepSdd.length := hSddL.symm
    have e2 : dDss.length = stepDss.length := hDssSpec.1.symm
    have e3 : dLk.length = stepLk.length := hLkLen.symm
    have e4 : dEar.length = stepEar.length := hEarSpec.1.symm
    have hqD : q < (dSdd ++ dDss ++ dLk ++ dEar).length := by simp only [List.length_append, e1, e2, e3, e4]; simp only [List.length_append] at hq; exact hq
    rw [List.getD_eq_getElem _ _ hqD]
    by_cases c1 : q < stepSdd.length
    · rw [List.getElem_append_left (by simp only [List.length_append]; omega), List.getElem_append_left (by simp only [List.length_append]; omega), List.getElem_append_left c1,
          List.getElem_append_left (by simp only [List.length_append, e1, e2, e3]; omega), List.getElem_append_left (by simp only [List.length_append, e1, e2]; omega), List.getElem_append_left (by omega)]
      have hq' : q < (sk.sddEdgeNbrs.getD pCur #[]).size := by dsimp [stepSdd] at c1; simpa using c1
      have hS1 : stepSdd[q]'c1 = sddFace ⟨pCur, hpLt⟩ ⟨q, hq'⟩ := by dsimp [stepSdd]; simp
      rw [hS1]
      have hc := hSddI ⟨pCur, hpLt⟩ ⟨q, hq'⟩
      have hD' : dSdd[q]'(by omega) = dSdd.getD q default := (List.getD_eq_getElem _ _ (by omega)).symm
      rw [hD']
      rwa [show (pCur + K - fu0 % K) % K = t from add_mod_sub_cancel hKPos ht, ← k301LocalAt_fst word t] at hc
    · by_cases c2 : q < stepSdd.length + stepDss.length
      · rw [List.getElem_append_left (by simp only [List.length_append]; omega), List.getElem_append_left (by simp only [List.length_append]; omega), List.getElem_append_right (by omega),
            List.getElem_append_left (by simp only [List.length_append, e1, e2, e3]; omega), List.getElem_append_left (by simp only [List.length_append, e1, e2]; omega), List.getElem_append_right (by omega)]
        have hEq := hDssSpec.2 (q - stepSdd.length) (by omega)
        rw [List.getD_eq_getElem _ _ (by omega)] at hEq
        simpa only [e1] using hEq
      · by_cases c3 : q < stepSdd.length + stepDss.length + stepLk.length
        · have hq3 : q - (stepSdd.length + stepDss.length) < stepLk.length := by omega
          have hStepAt : (stepSdd ++ stepDss ++ stepLk ++ stepEar)[q]'hq = stepLk[q - (stepSdd.length + stepDss.length)]'hq3 := by
            rw [List.getElem_append_left (by simp only [List.length_append]; omega),
                List.getElem_append_right (by simp only [List.length_append]; omega)]
            simp only [List.length_append]
          have hDescAt : (dSdd ++ dDss ++ dLk ++ dEar)[q]'hqD = dLk[q - (dSdd.length + dDss.length)]'(by simp only [e1, e2, e3]; exact hq3) := by
            rw [List.getElem_append_left (by simp only [List.length_append, e1, e2, e3]; omega),
                List.getElem_append_right (by simp only [List.length_append, e1, e2]; omega)]
            simp only [List.length_append]
          rw [hStepAt, hDescAt]
          have hL := hLkL.1 (q - (stepSdd.length + stepDss.length)) (by
            have hqLk : q - (stepSdd.length + stepDss.length) < dLk.length := by rw [e3]; exact hq3
            dsimp only [dLk, K, fu0, pCur, sc, sn, meta_] at hqLk
            rw [hPrevEq, hNxtEq, k301LocalAt_fst, k301LocalAt_fst] at hqLk
            exact hqLk)
          have hLkEqGen : ∀ r (hr : r < stepLk.length), stepLk[r]'hr =
              (if h0 : r = 0 then ssoF ⟨t, ht⟩
               else if hB : r - 1 < befEdgeCount (word.getD t 0) then fanF ⟨t, ht⟩ ⟨if word.getD t 0 = 1 then 0 else r - 1 + 1, bef_idx_lt hB⟩
               else fanF ⟨(t + 1) % K, Nat.mod_lt _ hKPos⟩ ⟨0, aft_pos_of_lt (show r - 1 - befEdgeCount (word.getD t 0) < aftEdgeCount (word.getD ((t + 1) % K) 0) by
                 have hsz : stepLk.length = 1 + befEdgeCount (word.getD t 0) + aftEdgeCount (word.getD ((t + 1) % K) 0) := by
                   dsimp only [stepLk]; rw [List.cons_append]; simp only [List.length_cons, List.length_append, List.length_ofFn]; omega
                 omega)⟩) := by
            intro r hr
            have hLkDef : stepLk = ssoF ⟨t, ht⟩ ::
                ((List.ofFn fun i : Fin (befEdgeCount (word.getD t 0)) => fanF ⟨t, ht⟩ ⟨if word.getD t 0 = 1 then 0 else i.val + 1, bef_idx_lt i.isLt⟩) ++
                 (List.ofFn fun i : Fin (aftEdgeCount (word.getD ((t + 1) % K) 0)) => fanF ⟨(t + 1) % K, Nat.mod_lt _ hKPos⟩ ⟨0, aft_pos_of_lt i.isLt⟩)) := by
              dsimp only [stepLk]; exact List.cons_append
            have hr' : r < (ssoF ⟨t, ht⟩ ::
                ((List.ofFn fun i : Fin (befEdgeCount (word.getD t 0)) => fanF ⟨t, ht⟩ ⟨if word.getD t 0 = 1 then 0 else i.val + 1, bef_idx_lt i.isLt⟩) ++
                 (List.ofFn fun i : Fin (aftEdgeCount (word.getD ((t + 1) % K) 0)) => fanF ⟨(t + 1) % K, Nat.mod_lt _ hKPos⟩ ⟨0, aft_pos_of_lt i.isLt⟩))).length := by
              rwa [← hLkDef]
            rw [List.getElem_of_eq hLkDef hr']
            cases r with
            | zero => simp only [List.getElem_cons_zero, ↓reduceDIte]
            | succ r1 =>
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, List.getElem_cons_succ]
              by_cases hB : r1 < befEdgeCount (word.getD t 0)
              · rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hB), List.getElem_ofFn, dite_eq_left hB]
              · rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega), List.getElem_ofFn, dite_eq_right hB]
          have hLkEq := hLkEqGen (q - (stepSdd.length + stepDss.length)) hq3
          have hD' : dLk[q - (dSdd.length + dDss.length)]'(by simp only [e1, e2, e3]; exact hq3) = dLk.getD (q - (stepSdd.length + stepDss.length)) default := by
            simp only [e1, e2]; exact (List.getD_eq_getElem _ _ (by rw [e3]; exact hq3)).symm
          rw [hLkEq, hD']
          dsimp only [dLk, K, fu0, pCur, sc, sn, meta_] at hL ⊢
          simpa only [hPrevEq, hNxtEq, k301LocalAt_fst] using hL
        · rw [List.getElem_append_right (by simp only [List.length_append]; omega), List.getElem_append_right (by simp only [List.length_append, e1, e2, e3]; omega)]
          have hEq := hEarSpec.2 (q - (stepSdd.length + stepDss.length + stepLk.length)) (by simp only [List.length_append] at hq; omega)
          rw [List.getD_eq_getElem _ _ (by simp only [List.length_append] at hq; omega)] at hEq
          simp only [List.length_append, e1, e2, e3] at hEq ⊢
          exact hEq
  · have hq' : q < befEdgeCount (word.getD t 0) + aftEdgeCount (word.getD ((t + 1) % K) 0) := by
      dsimp [stepK] at hq; simpa using hq
    have hL := hLkL.2 q hq'
    rw [← hPrevEq, ← hNxtEq] at hL
    dsimp [stepK, o, ordStepSymDescs] at hq ⊢
    by_cases hB : q < befEdgeCount (word.getD t 0)
    · rw [dite_eq_left hB] at hL
      rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hB), List.getElem_ofFn]; dsimp only [K, fu0, pCur, sc, sn, meta_] at hL ⊢; simpa only [← hPrevEq, ← hNxtEq, k301LocalAt_fst] using hL
    · rw [dite_eq_right hB] at hL
      rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega), List.getElem_ofFn]
      simp only [List.length_ofFn]
      dsimp only [K, fu0, pCur, sc, sn, meta_] at hL ⊢
      simpa only [← hPrevEq, ← hNxtEq, k301LocalAt_fst] using hL

theorem ord_cycle_nodup_counts {D : C30} {sk : Skel301} {modeId : Nat}
    (P3 : Skel301D3Props sk modeId) (hKPos : 0 < sk.K)
    (word : List Nat) (hWLen : word.length = sk.K)
    (sRing : Fin sk.K → Fin D.m) (bOf : Nat → Fin D.B)
    (dddFace : Fin sk.dddEdgeNbrs.size → D.Face)
    (sddFace : (i : Fin sk.K) → Fin (sk.sddEdgeNbrs.getD i.val #[]).size → D.Face)
    (hSDD_inj : ∀ (i1 i2 : Fin sk.K) j1 j2, sddFace i1 j1 = sddFace i2 j2 → i1 = i2 ∧ j1.val = j2.val)
    (dssFace : Fin sk.Kp → D.Face) (hDSS_inj : Function.Injective dssFace)
    (earFace : Fin sk.ears.size → D.Face) (hEar_inj : Function.Injective earFace)
    (ssoF : Fin sk.K → D.Face) (hSsoInj : Function.Injective ssoF)
    (oAAt oBAt : ∀ j : Fin sk.K, Fin (word.getD j.val 0) → Fin D.B)
    (fanF : ∀ j : Fin sk.K, Fin (word.getD j.val 0) → D.Face)
    (hOAInj : ∀ (j1 j2 : Fin sk.K) (r1 : Fin (word.getD j1.val 0)) (r2 : Fin (word.getD j2.val 0)), oAAt j1 r1 = oAAt j2 r2 → j1 = j2 ∧ r1.val = r2.val)
    (hFanInj : ∀ (j1 j2 : Fin sk.K) (r1 : Fin (word.getD j1.val 0)) (r2 : Fin (word.getD j2.val 0)), fanF j1 r1 = fanF j2 r2 → j1 = j2 ∧ r1.val = r2.val)
    (hDddTy : ∀ j, canonFaceType301 D (dddFace j) = 1)
    (hSddTy : ∀ i j, canonFaceType301 D (sddFace i j) = 3)
    (hDssTy : ∀ u, canonFaceType301 D (dssFace u) = 2)
    (hEarTy : ∀ e, canonFaceType301 D (earFace e) = 6)
    (hSsoTy : ∀ j, canonFaceType301 D (ssoF j) = 5)
    (hFanTy : ∀ j r, canonFaceType301 D (fanF j r) = 4)
    (mBef mAft : Nat → List (Bool × Int × Int)) :
    let meta_ := mkSkelMeta301 sk modeId; let K := sk.K; let fu0 := earFu0 sk modeId
    let stepSdd (t : Nat) : List D.Face := if t < K then
      let i : Fin K := ⟨(fu0 + t) % K, Nat.mod_lt _ hKPos⟩
      List.ofFn fun j : Fin (sk.sddEdgeNbrs.getD i.val #[]).size => sddFace i j
    else []
    let stepDss (t : Nat) : List D.Face :=
      let pCur := (fu0 + t) % K
      if meta_.earFu.contains pCur || meta_.earFm.contains pCur then []
      else match meta_.dssAtFull.getD pCur none with
        | none => []
        | some u => if hu : u < sk.Kp then [dssFace ⟨u, hu⟩] else []
    let stepLk (t : Nat) : List D.Face := if ht : t < K then
      let j : Fin K := ⟨t, ht⟩; let jN : Fin K := ⟨(t + 1) % K, Nat.mod_lt _ hKPos⟩
      ssoF j ::
        (List.ofFn fun q : Fin (befEdgeCount (word.getD t 0)) => fanF j ⟨if word.getD t 0 = 1 then 0 else q.val + 1, bef_idx_lt q.isLt⟩) ++
        (List.ofFn fun q : Fin (aftEdgeCount (word.getD jN.val 0)) => fanF jN ⟨0, aft_pos_of_lt q.isLt⟩)
    else []
    let stepEar (t : Nat) : List D.Face :=
      let pCur := (fu0 + t) % K
      match meta_.ears.toList.find? (fun (x : Nat × Nat × Nat × Nat) => x.2.2.1 == pCur) with
      | some (_, _, _, _) =>
        if h : ∃ e : Fin sk.ears.size, sk.ears[e].2 = pCur then
          let e := Classical.choose h
          [dssFace ⟨sk.ears[e].1, (P3.hEars _ (Array.getElem_mem_toList e.isLt)).1⟩, earFace e]
        else []
      | none => []
    let stepF (t : Nat) := stepSdd t ++ stepDss t ++ stepLk t ++ stepEar t
    let fList := List.ofFn dddFace ++ (List.range K).flatMap stepF
    let stepK (t : Nat) : List (Fin D.B × Fin D.B × (Bool × Int × Int)) := if ht : t < K then
      let j : Fin K := ⟨t, ht⟩; let jN : Fin K := ⟨(t + 1) % K, Nat.mod_lt _ hKPos⟩
      (List.ofFn fun q : Fin (befEdgeCount (word.getD t 0)) =>
        let r : Fin (word.getD t 0) := ⟨if word.getD t 0 = 1 then 0 else q.val + 1, bef_idx_lt q.isLt⟩
        (oAAt j r, oBAt j r, (mBef t).getD q.val default)) ++
      (List.ofFn fun q : Fin (aftEdgeCount (word.getD jN.val 0)) =>
        let r : Fin (word.getD jN.val 0) := ⟨0, aft_pos_of_lt q.isLt⟩
        (oAAt jN r, oBAt jN r, (mAft t).getD q.val default))
    else []
    let kList := (List.range K).flatMap stepK
    fList.length = sk.dddEdgeNbrs.size + (if sk.dddEdgeNbrs.size = 1 then 3 else 4) + K + K + word.sum ∧
    kList.length = word.sum ∧ fList.Nodup ∧ (kList.map Prod.fst).Nodup := by
  intro meta_ K fu0 stepSdd stepDss stepLk stepEar stepF fList stepK kList
  have _ := (sRing, bOf)
  have hFCnt : fList.length = sk.dddEdgeNbrs.size + (if sk.dddEdgeNbrs.size = 1 then 3 else 4) + K + K + word.sum := by
    dsimp [fList]; simp only [List.length_append, List.length_ofFn, flatMap_length_eq]
    have hSum : ((List.range K).map fun t => (stepF t).length).sum =
        ((List.range K).map fun t => (sk.sddEdgeNbrs.getD ((fu0 + t) % K) #[]).size).sum +
        ((List.range K).map fun t => (if meta_.earFu.contains ((fu0 + t) % K) || meta_.earFm.contains ((fu0 + t) % K) then 0 else 1) + (if meta_.earFm.contains ((fu0 + t) % K) then 2 else 0)).sum +
        K + ((List.range K).map fun t => stepBndEdgeCount (word.getD t 0) (word.getD ((t + 1) % K) 0)).sum := by
      rw [list_range_sum_eq_finset_sum, list_range_sum_eq_finset_sum, list_range_sum_eq_finset_sum, list_range_sum_eq_finset_sum]
      have hSum1 : (∑ t : Fin K, (stepF t.val).length) =
          (∑ t : Fin K, ((sk.sddEdgeNbrs.getD ((fu0 + t.val) % K) #[]).size +
            ((if meta_.earFu.contains ((fu0 + t.val) % K) || meta_.earFm.contains ((fu0 + t.val) % K) then 0 else 1) +
             (if meta_.earFm.contains ((fu0 + t.val) % K) then 2 else 0)) +
            1 + stepBndEdgeCount (word.getD t.val 0) (word.getD ((t.val + 1) % K) 0))) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp [stepF, stepSdd, stepLk]
        simp only [ite_eq_left t.isLt, List.length_append, List.length_cons, List.length_ofFn]
        have hDE : (stepDss t.val).length =
            (if meta_.earFu.contains ((fu0 + t.val) % K) || meta_.earFm.contains ((fu0 + t.val) % K) then 0 else 1) := by
          dsimp only [stepDss]
          cases hE : (meta_.earFu.contains ((fu0 + t.val) % K) || meta_.earFm.contains ((fu0 + t.val) % K)) with
          | true => rfl
          | false =>
            have hEF := Bool.or_eq_false_iff.mp hE
            obtain ⟨u, _, huA⟩ := (dss_eq_zero_or_ear P3 t.isLt _ rfl).2.2 hEF.1 hEF.2
            change (if false = true then [] else match meta_.dssAtFull.getD ((fu0 + t.val) % K) none with | none => [] | some u => if hu : u < sk.Kp then [dssFace ⟨u, hu⟩] else []).length = 1
            rw [huA]; simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left u.isLt, List.length_singleton]
        have hEE : (stepEar t.val).length = (if meta_.earFm.contains ((fu0 + t.val) % K) then 2 else 0) := by
          dsimp only [stepEar]
          cases hM : meta_.earFm.contains ((fu0 + t.val) % K) with
          | true =>
            obtain ⟨e, he⟩ := (dss_eq_zero_or_ear P3 t.isLt _ rfl).1 hM
            have hf : meta_.ears.toList.find? (fun (x : Nat × Nat × Nat × Nat) => x.2.2.1 == (fu0 + t.val) % K) =
                some (sk.ears[e].1, sk.i2f.getD sk.ears[e].1 0, sk.ears[e].2, sk.i2f.getD ((sk.ears[e].1 + 1) % sk.Kp) 0) := (ear_find_eq P3).1 e he
            rw [hf]; dsimp only; rw [dite_eq_left ⟨e, he⟩]; rfl
          | false =>
            have hf : meta_.ears.toList.find? (fun (x : Nat × Nat × Nat × Nat) => x.2.2.1 == (fu0 + t.val) % K) = none :=
              (ear_find_eq P3).2 (Bool.eq_false_iff.mpr fun hc => absurd ((ear_mem_iff _).2.1.mpr (List.contains_iff_mem.mp hc)) (by rw [hM]; decide))
            rw [hf]; rfl
        rw [hDE, hEE, stepBndEdgeCount]; omega
      rw [hSum1]; simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rw [hSum, step_sdd_sum_rot P3 fu0, dss_ear_sum_eq P3 fu0, step_edge_sum_eq hKPos word hWLen]; omega
  have hKCnt : kList.length = word.sum := by
    dsimp [kList]; rw [flatMap_length_eq, ← step_edge_sum_eq hKPos word hWLen]
    refine congrArg List.sum (List.ext_getElem (by simp [K]) fun t h1 _ => ?_)
    have ht : t < K := by simpa using h1
    simp only [List.getElem_map, List.getElem_range]
    dsimp only [stepK]; rw [dite_eq_left ht]; simp [stepBndEdgeCount, K]
  have hStepND t (ht : t < K) : (stepF t).Nodup := by
    have h1 : (stepSdd t).Nodup := by
      dsimp [stepSdd]; rw [ite_eq_left ht]; exact List.nodup_ofFn.mpr fun a b h => Fin.ext (hSDD_inj _ _ _ _ h).2
    have h2 : (stepDss t).Nodup := by
      dsimp only [stepDss]
      by_cases hE : (meta_.earFu.contains ((fu0 + t) % K) || meta_.earFm.contains ((fu0 + t) % K)) = true
      · rw [ite_eq_left hE]; exact List.nodup_nil
      · rw [ite_eq_right hE]
        cases meta_.dssAtFull.getD ((fu0 + t) % K) none with
        | none => exact List.nodup_nil
        | some u =>
          dsimp only
          by_cases hu : u < sk.Kp
          · rw [dite_eq_left hu]; exact List.nodup_singleton _
          · rw [dite_eq_right hu]; exact List.nodup_nil
    have h3 : (stepLk t).Nodup := by
      dsimp [stepLk]; rw [dite_eq_left ht]; refine List.nodup_cons.mpr ⟨fun h => ?_, ?_⟩
      · rcases List.mem_append.mp h with h | h <;> (obtain ⟨_, he⟩ := List.mem_ofFn.mp h; have := congrArg (canonFaceType301 D) he; rw [hFanTy, hSsoTy] at this; omega)
      · refine List.nodup_append.mpr ⟨List.nodup_ofFn.mpr fun a b h => Fin.ext (by
          have := (hFanInj _ _ _ _ h).2; dsimp at this
          by_cases h1 : word.getD t 0 = 1
          · have hbe : befEdgeCount (word.getD t 0) = 1 := by rw [h1]; rfl
            have ha : a.val < 1 := hbe ▸ a.isLt
            have hb : b.val < 1 := hbe ▸ b.isLt
            omega
          · simp only [h1, ↓reduceIte] at this; omega),
          List.nodup_ofFn.mpr fun a b _ => Fin.ext (by have ha := a.isLt; have hb := b.isLt; unfold aftEdgeCount at ha hb; split_ifs at ha hb <;> omega),
          fun _ h1 _ h2 h => by
            obtain ⟨_, rfl⟩ := List.mem_ofFn.mp h1; obtain ⟨_, rfl⟩ := List.mem_ofFn.mp h2
            have hEq : t = (t + 1) % K := congrArg Fin.val (hFanInj _ _ _ _ h).1
            have hC : 1 < K := by have := P3.hK; omega
            by_cases hc : t + 1 < K
            · rw [Nat.mod_eq_of_lt hc] at hEq; omega
            · have : t + 1 = K := by omega
              rw [this, Nat.mod_self] at hEq; omega⟩
    have h4 : (stepEar t).Nodup := by
      dsimp [stepEar]; split <;> try simp
      split_ifs <;> simp
      intro h; have := congrArg (canonFaceType301 D) h; rw [hDssTy, hEarTy] at this; omega
    have hTySdd x (hx : x ∈ stepSdd t) : canonFaceType301 D x = 3 := by dsimp [stepSdd] at hx; rw [ite_eq_left ht] at hx; obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hx; exact hSddTy _ _
    have hTyDss x (hx : x ∈ stepDss t) : canonFaceType301 D x = 2 := by
      dsimp [stepDss] at hx
      by_cases hE : (meta_.earFu.contains ((fu0 + t) % K) || meta_.earFm.contains ((fu0 + t) % K)) = true
      · rw [ite_eq_left hE] at hx; simp at hx
      · rw [ite_eq_right hE] at hx
        cases hA : meta_.dssAtFull.getD ((fu0 + t) % K) none with
        | none => rw [hA] at hx; simp at hx
        | some u =>
          rw [hA] at hx; dsimp only at hx
          by_cases hu : u < sk.Kp
          · rw [dite_eq_left hu] at hx; simp only [List.mem_singleton] at hx; subst hx; exact hDssTy _
          · rw [dite_eq_right hu] at hx; simp at hx
    have hTyLk x (hx : x ∈ stepLk t) : canonFaceType301 D x = 4 ∨ canonFaceType301 D x = 5 := by
      dsimp [stepLk] at hx; rw [dite_eq_left ht] at hx; rcases List.mem_cons.mp hx with rfl | h
      · exact Or.inr (hSsoTy _)
      · rcases List.mem_append.mp h with h | h <;> (obtain ⟨_, rfl⟩ := List.mem_ofFn.mp h; exact Or.inl (hFanTy _ _))
    have hTyEar x (hx : x ∈ stepEar t) : canonFaceType301 D x = 2 ∨ canonFaceType301 D x = 6 := by
      dsimp [stepEar] at hx
      cases hF : meta_.ears.toList.find? (fun (x : Nat × Nat × Nat × Nat) => x.2.2.1 == (fu0 + t) % K) with
      | none => rw [hF] at hx; simp at hx
      | some _ =>
        rw [hF] at hx; dsimp only at hx
        by_cases hEx : ∃ e : Fin sk.ears.size, sk.ears[e.val].2 = (fu0 + t) % K
        · rw [dite_eq_left hEx] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact Or.inl (hDssTy _)
          · exact Or.inr (hEarTy _)
        · rw [dite_eq_right hEx] at hx; simp at hx
    refine nodup_append_ty (canonFaceType301 D) (nodup_append_ty (canonFaceType301 D) (nodup_append_ty (canonFaceType301 D) h1 h2 fun x hx y hy => by rw [hTySdd x hx, hTyDss y hy]; omega) h3 fun x hx y hy => ?_) h4 fun x hx y hy => ?_
    · rcases List.mem_append.mp hx with hx | hx <;> rcases hTyLk y hy with h4 | h5 <;> [ (rw [hTySdd x hx, h4]; omega) ; (rw [hTySdd x hx, h5]; omega) ; (rw [hTyDss x hx, h4]; omega) ; (rw [hTyDss x hx, h5]; omega) ]
    · rcases List.mem_append.mp hx with hx | hx <;> rcases hTyEar y hy with h2 | h6
      · rcases List.mem_append.mp hx with hx | hx
        · rw [hTySdd x hx, h2]; omega
        · dsimp [stepDss] at hx; dsimp [stepEar] at hy
          cases hF : meta_.ears.toList.find? (fun (x : Nat × Nat × Nat × Nat) => x.2.2.1 == (fu0 + t) % K) with
          | none => rw [hF] at hy; simp at hy
          | some _ =>
            have hM : meta_.earFm.contains ((fu0 + t) % K) = true := by
              by_contra hm
              have hnone := (ear_find_eq P3).2 (Bool.eq_false_iff.mpr fun hc => hm ((ear_mem_iff _).2.1.mpr (List.contains_iff_mem.mp hc)))
              exact Option.some_ne_none _ (hF.symm.trans hnone)
            rw [ite_eq_left (Bool.or_eq_true_iff.mpr (Or.inr hM))] at hx; simp at hx
      · rcases List.mem_append.mp hx with hx | hx <;> [ (rw [hTySdd x hx, h6]; omega) ; (rw [hTyDss x hx, h6]; omega) ]
      · rcases hTyLk x hx with h4 | h5 <;> [ (rw [h4, h2]; omega) ; (rw [h5, h2]; omega) ]
      · rcases hTyLk x hx with h4 | h5 <;> [ (rw [h4, h6]; omega) ; (rw [h5, h6]; omega) ]
  have hStepDisj t1 t2 (h1 : t1 < K) (h2 : t2 < K) (hne : t1 ≠ t2) x (hx1 : x ∈ stepF t1) (hx2 : x ∈ stepF t2) : False := by
    have hMem t (ht : t < K) y (hy : y ∈ stepF t) :
        (∃ j, y = sddFace ⟨(fu0 + t) % K, Nat.mod_lt _ hKPos⟩ j) ∨
        (∃ u : Fin sk.Kp, y = dssFace u ∧ ((sk.i2f.getD u.val 0 = (fu0 + t) % K ∧ meta_.earFu.contains ((fu0 + t) % K) = false) ∨ ∃ e : Fin sk.ears.size, sk.ears[e].1 = u.val ∧ sk.ears[e].2 = (fu0 + t) % K)) ∨
        y = ssoF ⟨t, ht⟩ ∨
        (∃ (j : Fin K) (r : Fin (word.getD j.val 0)), y = fanF j r ∧ ((j.val = t ∧ ¬(word.getD t 0 ≥ 2 ∧ r.val = 0)) ∨ (j.val = (t + 1) % K ∧ r.val = 0 ∧ word.getD j.val 0 ≥ 2))) ∨
        (∃ e : Fin sk.ears.size, y = earFace e ∧ sk.ears[e].2 = (fu0 + t) % K) := by
      dsimp [stepF] at hy
      rcases List.mem_append.mp hy with hy | hy
      · rcases List.mem_append.mp hy with hy | hy
        · rcases List.mem_append.mp hy with hy | hy
          · dsimp [stepSdd] at hy; rw [ite_eq_left ht] at hy; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy; exact Or.inl ⟨j, rfl⟩
          · dsimp [stepDss] at hy
            by_cases hE : (meta_.earFu.contains ((fu0 + t) % K) || meta_.earFm.contains ((fu0 + t) % K)) = true
            · rw [ite_eq_left hE] at hy; simp at hy
            · have hEF := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hE)
              obtain ⟨u, huE, huA⟩ := (dss_eq_zero_or_ear P3 ht _ rfl).2.2 hEF.1 hEF.2
              rw [ite_eq_right hE, huA] at hy; dsimp only at hy; rw [dite_eq_left u.isLt] at hy
              simp only [List.mem_singleton] at hy; exact Or.inr (Or.inl ⟨u, hy, Or.inl ⟨huE, hEF.1⟩⟩)
        · dsimp [stepLk] at hy; rw [dite_eq_left ht] at hy; rcases List.mem_cons.mp hy with rfl | hy
          · exact Or.inr (Or.inr (Or.inl rfl))
          · rcases List.mem_append.mp hy with hy | hy
            · obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hy
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨t, ht⟩, _, rfl, Or.inl ⟨rfl, fun ⟨hg, hr⟩ => by dsimp at hr; rw [ite_eq_right (by omega : word.getD t 0 ≠ 1)] at hr; omega⟩⟩)))
            · obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hy
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(t + 1) % K, Nat.mod_lt _ hKPos⟩, _, rfl, Or.inr ⟨rfl, rfl, by have := q.isLt; unfold aftEdgeCount at this; split_ifs at this <;> omega⟩⟩)))
      · dsimp [stepEar] at hy
        cases hF : meta_.ears.toList.find? (fun (x : Nat × Nat × Nat × Nat) => x.2.2.1 == (fu0 + t) % K) with
        | none => simp [hF] at hy
        | some _ =>
          simp only [hF] at hy
          by_cases hEx : ∃ e : Fin sk.ears.size, sk.ears[e.val].2 = (fu0 + t) % K
          · rw [dite_eq_left hEx] at hy
            rcases List.mem_cons.mp hy with rfl | hy
            · exact Or.inr (Or.inl ⟨_, rfl, Or.inr ⟨Classical.choose hEx, rfl, Classical.choose_spec hEx⟩⟩)
            · simp only [List.mem_singleton] at hy
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Classical.choose hEx, hy, Classical.choose_spec hEx⟩)))
          · rw [dite_eq_right hEx] at hy; simp at hy
    have hPNe : (fu0 + t1) % K ≠ (fu0 + t2) % K := fun he => hne (by
      have := congrArg (fun q => (q + K - fu0 % K) % K) he
      rw [add_mod_sub_cancel (s := fu0) hKPos h1, add_mod_sub_cancel (s := fu0) hKPos h2] at this
      exact this)
    rcases hMem t1 h1 x hx1 with ⟨j1, rfl⟩ | ⟨u1, rfl, hu1⟩ | rfl | ⟨j1, r1, rfl, hjr1⟩ | ⟨e1, rfl, he1⟩ <;>
    rcases hMem t2 h2 _ hx2 with ⟨j2, hEq⟩ | ⟨u2, hEq, hu2⟩ | hEq | ⟨j2, r2, hEq, hjr2⟩ | ⟨e2, hEq, he2⟩ <;>
    first
    | (have := congrArg (canonFaceType301 D) hEq; simp only [hSddTy, hDssTy, hSsoTy, hFanTy, hEarTy] at this; omega)
    | (exact hPNe (congrArg Fin.val (hSDD_inj _ _ _ _ hEq).1))
    | (have huE := hDSS_inj hEq; subst huE; rcases hu1 with ⟨a, hn⟩ | ⟨e1, a1, b1⟩ <;> rcases hu2 with ⟨b, hn'⟩ | ⟨e2, a2, b2⟩
       · exact hPNe (a.symm.trans b)
       · exact absurd ((ear_mem_iff ((fu0 + t1) % K)).1.mpr (List.mem_map.mpr ⟨sk.ears[e2], Array.getElem_mem_toList e2.isLt, by rw [a2, a]⟩)) (by rw [hn]; decide)
       · exact absurd ((ear_mem_iff ((fu0 + t2) % K)).1.mpr (List.mem_map.mpr ⟨sk.ears[e1], Array.getElem_mem_toList e1.isLt, by rw [a1, b]⟩)) (by rw [hn']; decide)
       · have : e1 = e2 := ear_fm_inj P3 (by
           have h1' := (P3.hEars sk.ears[e1] (Array.getElem_mem_toList e1.isLt)).2.1
           have h2' := (P3.hEars sk.ears[e2] (Array.getElem_mem_toList e2.isLt)).2.1
           rw [h1', h2', a1, a2])
         subst this; exact hPNe (b1.symm.trans b2))
    | (exact hne (congrArg Fin.val (hSsoInj hEq)))
    | (have ⟨hj, hr⟩ := hFanInj _ _ _ _ hEq
       rcases hjr1 with ⟨a1, b1⟩ | ⟨a1, b1, g1⟩ <;> rcases hjr2 with ⟨a2, b2⟩ | ⟨a2, b2, g2⟩
       · exact hne (a1.symm.trans ((congrArg Fin.val hj).trans a2))
       · exact b1 ⟨by rwa [← a1, hj], hr.trans b2⟩
       · exact b2 ⟨by rwa [← a2, ← hj], hr.symm.trans b1⟩
       · exact hne (succ_mod_cancel hKPos h1 h2 (a1.symm.trans ((congrArg Fin.val hj).trans a2))))
    | (exact hPNe (he1.symm.trans ((congrArg (fun e => sk.ears[e].2) (hEar_inj hEq)).trans he2)))
  have hFNodup : fList.Nodup := by
    refine nodup_append_ty (canonFaceType301 D)
      (List.nodup_ofFn.mpr fun a b _ => Fin.ext (by have := P3.hDDDLe; omega))
      (nodup_flatMap_range stepF K hStepND hStepDisj) fun x hx y hy => ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; rw [hDddTy]
    obtain ⟨t, ht, hyt⟩ := List.mem_flatMap.mp hy
    dsimp [stepF] at hyt; rcases List.mem_append.mp hyt with hyt | hyt
    · rcases List.mem_append.mp hyt with hyt | hyt
      · rcases List.mem_append.mp hyt with hyt | hyt
        · dsimp [stepSdd] at hyt; rw [ite_eq_left (List.mem_range.mp ht)] at hyt; obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hyt; rw [hSddTy]; omega
        · dsimp [stepDss] at hyt
          by_cases hE : (meta_.earFu.contains ((fu0 + t) % K) || meta_.earFm.contains ((fu0 + t) % K)) = true
          · rw [ite_eq_left hE] at hyt; simp at hyt
          · rw [ite_eq_right hE] at hyt
            cases hA : meta_.dssAtFull.getD ((fu0 + t) % K) none with
            | none => rw [hA] at hyt; simp at hyt
            | some u =>
              rw [hA] at hyt; dsimp only at hyt
              by_cases hu : u < sk.Kp
              · rw [dite_eq_left hu] at hyt; simp only [List.mem_singleton] at hyt; subst hyt; rw [hDssTy]; omega
              · rw [dite_eq_right hu] at hyt; simp at hyt
      · dsimp [stepLk] at hyt; rw [dite_eq_left (List.mem_range.mp ht)] at hyt; rcases List.mem_cons.mp hyt with rfl | hyt
        · rw [hSsoTy]; omega
        · rcases List.mem_append.mp hyt with hyt | hyt <;> (obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hyt; rw [hFanTy]; omega)
    · dsimp [stepEar] at hyt
      cases hF : meta_.ears.toList.find? (fun (x : Nat × Nat × Nat × Nat) => x.2.2.1 == (fu0 + t) % K) with
      | none => rw [hF] at hyt; simp at hyt
      | some _ =>
        rw [hF] at hyt; dsimp only at hyt
        by_cases hEx : ∃ e : Fin sk.ears.size, sk.ears[e.val].2 = (fu0 + t) % K
        · rw [dite_eq_left hEx] at hyt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hyt
          rcases hyt with rfl | rfl
          · rw [hDssTy]; omega
          · rw [hEarTy]; omega
        · rw [dite_eq_right hEx] at hyt; simp at hyt
  have hKNodup : (kList.map Prod.fst).Nodup := by
    dsimp [kList]; rw [List.map_flatMap]
    refine nodup_flatMap_range (fun t => (stepK t).map Prod.fst) K (fun t ht => ?_) (fun t1 t2 h1 h2 hne oa h1m h2m => ?_)
    · dsimp [stepK]; rw [dite_eq_left ht, List.map_append]
      refine List.nodup_append.mpr ⟨by rw [List.map_ofFn]; exact List.nodup_ofFn.mpr fun a b h => Fin.ext (by
          have := (hOAInj _ _ _ _ h).2; dsimp at this
          by_cases h1 : word.getD t 0 = 1
          · have hbe : befEdgeCount (word.getD t 0) = 1 := by rw [h1]; rfl
            have ha : a.val < 1 := hbe ▸ a.isLt
            have hb : b.val < 1 := hbe ▸ b.isLt
            omega
          · simp only [h1, ↓reduceIte] at this; omega),
        by rw [List.map_ofFn]; exact List.nodup_ofFn.mpr fun a b _ => Fin.ext (by have ha := a.isLt; have hb := b.isLt; unfold aftEdgeCount at ha hb; split_ifs at ha hb <;> omega),
        fun _ ha _ hb hEq => by
          rw [List.map_ofFn] at ha hb
          obtain ⟨q1, rfl⟩ := List.mem_ofFn.mp ha; obtain ⟨q2, rfl⟩ := List.mem_ofFn.mp hb
          have h := congrArg Fin.val (hOAInj _ _ _ _ hEq).1; dsimp at h
          have hC : 1 < K := by have := P3.hK; omega
          by_cases c : t + 1 < K
          · rw [Nat.mod_eq_of_lt c] at h; omega
          · rw [show t + 1 = K by omega, Nat.mod_self] at h; omega⟩
    · have hGet t (ht : t < K) (hx : oa ∈ (stepK t).map Prod.fst) : ∃ (j : Fin K) (r : Fin (word.getD j.val 0)), oAAt j r = oa ∧ ((j.val = t ∧ ¬(word.getD t 0 ≥ 2 ∧ r.val = 0)) ∨ (j.val = (t + 1) % K ∧ r.val = 0 ∧ word.getD j.val 0 ≥ 2)) := by
        dsimp [stepK] at hx; rw [dite_eq_left ht, List.map_append, List.map_ofFn, List.map_ofFn] at hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hx
          let r0 : Fin (word.getD t 0) := ⟨if word.getD t 0 = 1 then 0 else q.val + 1, bef_idx_lt q.isLt⟩
          exact ⟨⟨t, ht⟩, r0, rfl, Or.inl ⟨rfl, fun ⟨hg, hr⟩ => by dsimp [r0] at hr; rw [ite_eq_right (by omega : word.getD t 0 ≠ 1)] at hr; omega⟩⟩
        · obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hx
          let r0 : Fin (word.getD ((t + 1) % K) 0) := ⟨0, aft_pos_of_lt q.isLt⟩
          exact ⟨⟨(t + 1) % K, Nat.mod_lt _ hKPos⟩, r0, rfl, Or.inr ⟨rfl, rfl, by have := q.isLt; unfold aftEdgeCount at this; split_ifs at this <;> omega⟩⟩
      obtain ⟨j1, r1, ho1, hc1⟩ := hGet t1 h1 h1m; obtain ⟨j2, r2, ho2, hc2⟩ := hGet t2 h2 h2m
      have ⟨hj, hr⟩ := hOAInj _ _ _ _ (ho1.trans ho2.symm)
      rcases hc1 with ⟨a1, b1⟩ | ⟨a1, b1, g1⟩ <;> rcases hc2 with ⟨a2, b2⟩ | ⟨a2, b2, g2⟩
      · exact hne (a1.symm.trans ((congrArg Fin.val hj).trans a2))
      · exact b1 ⟨by rwa [← a1, hj], hr.trans b2⟩
      · exact b2 ⟨by rwa [← a2, ← hj], hr.symm.trans b1⟩
      · exact hne (succ_mod_cancel hKPos h1 h2 (a1.symm.trans ((congrArg Fin.val hj).trans a2)))
  exact ⟨hFCnt, hKCnt, hFNodup, hKNodup⟩

theorem flatMap_range_split {β : Type*} (f : Nat → List β) :
    ∀ (n q : Nat) (hq : q < ((List.range n).flatMap f).length),
      ∃ (t r : Nat), t < n ∧ ∃ (hr : r < (f t).length),
        q = ((List.range t).map (fun k => (f k).length)).sum + r ∧
        ((List.range n).flatMap f)[q]'hq = (f t)[r]'hr
  | 0, _, hq => by simp at hq
  | k + 1, q, hq => by
    have hEq : (List.range (k + 1)).flatMap f = (List.range k).flatMap f ++ f k := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hL : q < ((List.range k).flatMap f).length
    · obtain ⟨t, r, ht, hr, hqEq, hVal⟩ := flatMap_range_split f k q hL
      refine ⟨t, r, Nat.lt_succ_of_lt ht, hr, hqEq, ?_⟩
      simpa only [hEq, List.getElem_append_left hL] using hVal
    · have hR : q - ((List.range k).flatMap f).length < (f k).length := by
        rw [hEq, List.length_append] at hq; omega
      refine ⟨k, q - ((List.range k).flatMap f).length, Nat.lt_succ_self k, hR, by
        rw [← flatMap_length_eq]; omega, ?_⟩
      simp only [hEq, List.getElem_append_right (Nat.le_of_not_lt hL)]

theorem ord_cycle_iso_core (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (sk : Skel301) (modeId psiMode : Nat) (hPsiM : psiMode = 0 ∨ psiMode = 3)
    (hK : shellCount D = sk.K) (skShift : Nat) (hWF : checkSkel301D3WF sk modeId = true)
    (word : List Nat) (hWLen : word.length = sk.K) (hWSum : 0 < word.sum)
    (align : D3CleanCoreAlign D hT ha0 sk modeId hK skShift hWF)
    (wiB wjB : Fin D.B → Int) (cutOpt : Option (Fin D.B × Int × Int))
    (psIn psOr : Nat → Bool × Nat) (mBef mAft : Nat → List (Bool × Int × Int))
    (hMBefL : ∀ j < sk.K, (mBef j).length = befEdgeCount (word.getD j 0))
    (hMAftL : ∀ j < sk.K, (mAft j).length = aftEdgeCount (word.getD ((j + 1) % sk.K) 0))
    (cutV : Fin D.B → Nat)
    (hCVO : ∀ j : Fin sk.K, cutV (cBOf D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift false) j.val) = (psOr j.val).2)
    (oAAt oBAt : ∀ j : Fin sk.K, Fin (word.getD j.val 0) → Fin D.B)
    (fanF : ∀ j : Fin sk.K, Fin (word.getD j.val 0) → D.Face)
    (hFanD : ∀ (j : Fin sk.K) (r : Fin (word.getD j.val 0)),
      dirE (fanF j r) = {(cRing D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift false) j, D.boundary.owner (oAAt j r)),
        (D.boundary.owner (oAAt j r), D.boundary.owner (oBAt j r)),
        (D.boundary.owner (oBAt j r), cRing D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift false) j)})
    (hOA0 : ∀ (j : Fin sk.K) (h : 0 < word.getD j.val 0),
      oAAt j ⟨0, h⟩ = cBOf D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift false) ((j.val + sk.K - 1) % sk.K))
    (hOBL : ∀ (j : Fin sk.K) (h : 0 < word.getD j.val 0),
      oBAt j ⟨word.getD j.val 0 - 1, by omega⟩ = cBOf D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift false) j.val)
    (hStepO : ∀ (j : Fin sk.K) (r : Nat) (h : r + 1 < word.getD j.val 0), oBAt j ⟨r, by omega⟩ = oAAt j ⟨r + 1, h⟩)
    (hB0Eq : ∀ (j : Fin sk.K), word.getD j.val 0 = 0 →
      cBOf D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift false) ((j.val + sk.K - 1) % sk.K) =
        cBOf D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift false) j.val)
    (hCVBef' : ∀ (j : Fin sk.K) q (hq : q < befEdgeCount (word.getD j.val 0)),
      let r : Fin (word.getD j.val 0) := ⟨if word.getD j.val 0 = 1 then 0 else q + 1, bef_idx_lt hq⟩
      (vertexCutFlags301 psiMode (psIn j.val) (mBef j.val)).getD q 0 = (if psiMode == 3 then cutVOf301 (cutV (oAAt j r)) else 0) ∧
      (vertexCutFlags301 psiMode (psIn j.val) (mBef j.val)).getD (q + 1) 0 = (if psiMode == 3 then cutVOf301 (cutV (oBAt j r)) else 0))
    (hCVAft' : ∀ (j : Fin sk.K) q (hq : q < aftEdgeCount (word.getD ((j.val + 1) % sk.K) 0)),
      let jN : Fin sk.K := ⟨(j.val + 1) % sk.K, Nat.mod_lt _ (by have := (skel301D3Props_of_wf hWF).hK; omega)⟩
      let r : Fin (word.getD jN.val 0) := ⟨0, aft_pos_of_lt hq⟩
      (vertexCutFlags301 psiMode (psOr j.val) (mAft j.val)).getD q 0 = (if psiMode == 3 then cutVOf301 (cutV (oAAt jN r)) else 0) ∧
      (vertexCutFlags301 psiMode (psOr j.val) (mAft j.val)).getD (q + 1) 0 = (if psiMode == 3 then cutVOf301 (cutV (oBAt jN r)) else 0))
    (hEdgeM : ∀ (j : Fin sk.K) (r : Fin (word.getD j.val 0)),
      let mv := if word.getD j.val 0 = 1 then (mBef j.val).getD 0 default else if r.val = 0 then (mAft ((j.val + sk.K - 1) % sk.K)).getD 0 default else (mBef j.val).getD (r.val - 1) default
      (∃ k, oBAt j r = D.boundary.next (oAAt j r) ∧ oAAt j r = k ∧ mv = (false, wiB k, wjB k)) ∨
      (∃ kE wiC wjC, cutOpt = some (kE, wiC, wjC) ∧ oAAt j r = ownerPrev D kE ∧ oBAt j r = ownerStep D 2 (ownerPrev D kE) ∧ mv = (true, wiC, wjC)))
    (hOAInj : ∀ (j1 j2 : Fin sk.K) (r1 : Fin (word.getD j1.val 0)) (r2 : Fin (word.getD j2.val 0)), oAAt j1 r1 = oAAt j2 r2 → j1 = j2 ∧ r1.val = r2.val)
    (hFanInj : ∀ (j1 j2 : Fin sk.K) (r1 : Fin (word.getD j1.val 0)) (r2 : Fin (word.getD j2.val 0)), fanF j1 r1 = fanF j2 r2 → j1 = j2 ∧ r1.val = r2.val)
    (fDescs : List SymFaceDesc) (bDescs : List SymBndDesc)
    (hFD : fDescs =
      let meta_ := mkSkelMeta301 sk modeId; let K := sk.K; let fu0 := earFu0 sk modeId
      dddSymDescs meta_ sk ++ (List.range K).flatMap fun t =>
        let pCur := (fu0 + t) % K; let pPrev := (pCur + K - 1) % K; let pNxt := (pCur + 1) % K
        let sc := k301LocalAt word t; let sn := k301LocalAt word ((t + 1) % K)
        let earOpt := match meta_.ears.toList.find? (fun (_, _, fm, _) => fm == pCur) with
          | some (rep, _, _, _) => some (rep, word.getD (if t == 0 then K - 1 else t - 1) 0) | none => none
        (ordStepSymDescs sk modeId psiMode pPrev pCur pNxt sc sn (psIn t) (psOr t) (mBef t) (mAft t) earOpt).1)
    (hBD : bDescs =
      let meta_ := mkSkelMeta301 sk modeId; let K := sk.K; let fu0 := earFu0 sk modeId
      (List.range K).flatMap fun t =>
        let pCur := (fu0 + t) % K; let pPrev := (pCur + K - 1) % K; let pNxt := (pCur + 1) % K
        let sc := k301LocalAt word t; let sn := k301LocalAt word ((t + 1) % K)
        let earOpt := match meta_.ears.toList.find? (fun (_, _, fm, _) => fm == pCur) with
          | some (rep, _, _, _) => some (rep, word.getD (if t == 0 then K - 1 else t - 1) 0) | none => none
        (ordStepSymDescs sk modeId psiMode pPrev pCur pNxt sc sn (psIn t) (psOr t) (mBef t) (mAft t) earOpt).2) :
    let P3 := skel301D3Props_of_wf hWF
    let _hKPos : 0 < sk.K := by have := P3.hK; omega
    let dpSh := dpShift sk.K (earFu0 sk modeId) skShift false
    ∃ (vRole : Fin D.m → V301) (odInt : Fin D.m × Fin D.m → Int)
      (fList : List D.Face) (kList : List (Fin D.B × Fin D.B × (Bool × Int × Int))),
      (∀ e, odInt e.swap = -odInt e) ∧
      (∀ dj : Fin sk.d, vRole (align.deepBij dj).val = (mkSkelMeta301 sk modeId).dv.getD dj.val default) ∧
      (∀ t : Fin sk.K, vRole (cRing D hT ha0 hK dpSh t) = (mkSkelMeta301 sk modeId).sv ((earFu0 sk modeId + t.val) % sk.K) (word.getD t.val 0)) ∧
      fList.length = fDescs.length ∧ fList.Nodup ∧
      fList.length = sk.dddEdgeNbrs.size + (if sk.dddEdgeNbrs.size = 1 then 3 else 4) + sk.K + sk.K + word.sum ∧
      (∀ f ∈ fList, ∃ v ∈ f.val, v ∈ DeepSites D ∨ v ∈ ShellSites D) ∧
      (∀ q (hq : q < fList.length), FaceIso301 D vRole odInt wiB wjB cutOpt (fList[q]'hq) (fDescs.getD q default)) ∧
      kList.length = bDescs.length ∧ kList.length = word.sum ∧
      (kList.map Prod.fst).Nodup ∧
      (∀ q (hq : q < kList.length), let (oa, ob, mv) := kList[q]'hq
        (∃ p : Σ j : Fin sk.K, Fin (word.getD j.val 0), oAAt p.1 p.2 = oa ∧ oBAt p.1 p.2 = ob) ∧
        bDescs.getD q default = ⟨vRole (D.boundary.owner oa), vRole (D.boundary.owner ob), mv.1, mv.2.1, mv.2.2⟩ ∧
        ((∃ k, ob = D.boundary.next oa ∧ oa = k ∧ mv = (false, wiB k, wjB k)) ∨
         (∃ kE wiC wjC, cutOpt = some (kE, wiC, wjC) ∧ oa = ownerPrev D kE ∧ ob = ownerStep D 2 (ownerPrev D kE) ∧ mv = (true, wiC, wjC)))) := by
  intro P3 hKPos dpSh
  let meta_ := mkSkelMeta301 sk modeId; let K := sk.K; let fu0 := earFu0 sk modeId
  let sRing (j : Fin K) := cRing D hT ha0 hK dpSh j
  let bOf (j : Nat) := cBOf D hT ha0 hK dpSh j
  let sAt (i : Fin K) := sRing ⟨(i.val + K - fu0 % K) % K, Nat.mod_lt _ hKPos⟩
  have hSRingInj : Function.Injective sRing := cRing_inj D hT ha0 hK dpSh
  have hSRingS j : sRing j ∈ ShellSites D := cRing_shell D hT ha0 hK dpSh j
  have hSAtS i : sAt i ∈ ShellSites D := hSRingS _
  have hSAtInj : Function.Injective sAt := fun a b h => Fin.ext (by
    have hv := congrArg Fin.val (hSRingInj h); dsimp at hv
    have := congrArg (fun x => (fu0 + x) % K) hv
    have h1 (q : Nat) (hq : q < K) : (fu0 + (q + K - fu0 % K) % K) % K = q := mod_add_sub_eq hKPos hq
    rwa [h1 a.val a.isLt, h1 b.val b.isLt] at this)
  have hSsoDir' : ∀ j : Fin K, dirE ((cPatch D hT ha0).outsideFace
      ((dihedralShellIdx hKPos dpSh false j).cast ((centralPatch_size_eq_shellCount (cPatch D hT ha0)).trans hK).symm)) =
      {(sRing ⟨(j.val + 1) % K, Nat.mod_lt _ hKPos⟩, sRing j), (sRing j, D.boundary.owner (bOf j.val)),
       (D.boundary.owner (bOf j.val), sRing ⟨(j.val + 1) % K, Nat.mod_lt _ hKPos⟩)} := sso_dir_eq D hT ha0 hK dpSh
  let ssoF (j : Fin K) : D.Face := (cPatch D hT ha0).outsideFace
    ((dihedralShellIdx hKPos dpSh false j).cast ((centralPatch_size_eq_shellCount (cPatch D hT ha0)).trans hK).symm)
  have hSsoInj : Function.Injective ssoF := sso_inj_of_dir hKPos sRing hSRingS hSRingInj bOf ssoF hSsoDir'
  let rD v := if h : ∃ dj : Fin sk.d, (align.deepBij dj).val = v then meta_.dv.getD (Classical.choose h).val default else default
  let rS v := if h : ∃ j : Fin K, sRing j = v then meta_.sv ((fu0 + (Classical.choose h).val) % K) (word.getD (Classical.choose h).val 0) else default
  let rB k := if h : ∃ p : Σ j : Fin K, Fin (word.getD j.val 0), oAAt p.1 p.2 = k then
    let p := Classical.choose h
    oWithCut301 psiMode (if p.2.val = 0 then
        linkORB301 meta_ ((fu0 + (p.1.val + K - 1) % K) % K) (k301LocalAt word ((p.1.val + K - 1) % K)) (k301LocalAt word p.1.val) false false 0 true
      else meta_.o3 ((fu0 + p.1.val) % K) (if p.2.val - 1 > 0 then 1 else 0) (if p.2.val - 1 < word.getD p.1.val 0 - 2 then 1 else 0) false 0)
      (if psiMode == 3 then cutVOf301 (cutV k) else 0)
    else default
  let vRole := mkVRole301 D rD rS rB
  have hDR (dj : Fin sk.d) : vRole (align.deepBij dj).val = meta_.dv.getD dj.val default := by
    change mkVRole301 D rD rS rB (align.deepBij dj).val = _
    rw [mkVRole301_deep D rD rS rB (align.deepBij dj).property]; dsimp [rD]
    have hE : ∃ x : Fin sk.d, (align.deepBij x).val = (align.deepBij dj).val := ⟨dj, rfl⟩
    rw [dite_eq_left hE, align.deepBij.injective (Subtype.ext (Classical.choose_spec hE))]
  have hSR (j : Fin K) : vRole (sRing j) = meta_.sv ((fu0 + j.val) % K) (word.getD j.val 0) := by
    change mkVRole301 D rD rS rB (sRing j) = _
    rw [mkVRole301_shell D rD rS rB (hSRingS j)]; dsimp [rS]
    have hE : ∃ x : Fin K, sRing x = sRing j := ⟨j, rfl⟩
    rw [dite_eq_left hE, hSRingInj (Classical.choose_spec hE)]
  have hSRSAt (i : Fin K) : vRole (sAt i) = meta_.sv i.val (word.getD ((i.val + K - fu0 % K) % K) 0) := by
    have := hSR ⟨(i.val + K - fu0 % K) % K, Nat.mod_lt _ hKPos⟩; rwa [mod_add_sub_eq hKPos i.isLt] at this
  have hBRoleOA (j : Fin K) (r : Fin (word.getD j.val 0)) : vRole (D.boundary.owner (oAAt j r)) =
      oWithCut301 psiMode (if r.val = 0 then
          linkORB301 meta_ ((fu0 + (j.val + K - 1) % K) % K) (k301LocalAt word ((j.val + K - 1) % K)) (k301LocalAt word j.val) false false 0 true
        else meta_.o3 ((fu0 + j.val) % K) (if r.val - 1 > 0 then 1 else 0) (if r.val - 1 < word.getD j.val 0 - 2 then 1 else 0) false 0)
        (if psiMode == 3 then cutVOf301 (cutV (oAAt j r)) else 0) := by
    change mkVRole301 D rD rS rB (D.boundary.owner (oAAt j r)) = _
    rw [mkVRole301_bnd D rD rS rB]; dsimp [rB]
    have hE : ∃ p : Σ j0 : Fin K, Fin (word.getD j0.val 0), oAAt p.1 p.2 = oAAt j r := ⟨⟨j, r⟩, rfl⟩
    rw [dite_eq_left hE]
    have hEq : Classical.choose hE = ⟨j, r⟩ := by
      have ⟨hj, hr⟩ := hOAInj _ _ _ _ (Classical.choose_spec hE)
      cases hc : Classical.choose hE with | mk j' r' =>
      rw [hc] at hj hr; dsimp only at hj hr; subst hj; exact congrArg (Sigma.mk j') (Fin.ext hr)
    rw [hEq]
  have hBOfRole := ord_cycle_bOf_role meta_ psiMode hKPos fu0 word hWLen hWSum bOf cutV oAAt hOA0 hB0Eq hBRoleOA
  have hSsoOpp := ord_cycle_sso_opp P3 hKPos sRing hSRingS align.deepBij align.dssFace align.earFace align.hDSS_dir align.hEar_dir
  have hDssOpp := ord_cycle_dss_opp P3 hKPos sRing hSRingS bOf ssoF hSsoDir' align.earFace align.hEar_dir
  have hCent := central_sdd_dss_iso D sk modeId P3 vRole wiB wjB cutOpt align.deepBij sAt hSAtS hSAtInj
    (fun i => meta_.sv i.val (word.getD ((i.val + K - fu0 % K) % K) 0)) hSRSAt hDR
    align.dddFace align.hDDD_eq align.hDDD_dir align.sddFace
    (fun i j du dv fd fsv fsu h => by have hd := align.hSDD_dir i j; rw [h] at hd; dsimp only at hd; exact hd)
    align.hSDD_inj align.dssFace
    (fun u => by
      have hd := align.hDSS_dir u
      have huF : sk.i2f.getD u.val 0 < K := P3.hI2fLt u.val u.isLt
      have huN : sk.i2f.getD ((u.val + 1) % sk.Kp) 0 < K := P3.hI2fLt ((u.val + 1) % sk.Kp) (Nat.mod_lt _ (by have := P3.hKp; omega))
      have hA : sk.i2f.getD u.val 0 % sk.K = sk.i2f.getD u.val 0 := Nat.mod_eq_of_lt huF
      have hB : sk.i2f.getD ((u.val + 1) % sk.Kp) 0 % sk.K = sk.i2f.getD ((u.val + 1) % sk.Kp) 0 := Nat.mod_eq_of_lt huN
      dsimp only [sAt, sRing]; rw [hd]; congr 1
      · exact Prod.ext (congrArg (cRing D hT ha0 hK dpSh) (Fin.ext (by dsimp only; rw [hA])))
          (congrArg (cRing D hT ha0 hK dpSh) (Fin.ext (by dsimp only; rw [hB])))
      · congr 1
        · exact Prod.ext (congrArg (cRing D hT ha0 hK dpSh) (Fin.ext (by dsimp only; rw [hB]))) rfl
        · congr 1; exact Prod.ext rfl (congrArg (cRing D hT ha0 hK dpSh) (Fin.ext (by dsimp only; rw [hA]))))
    (fun u => if (sk.ears.toList.map (·.1)).contains u.val then 6 else 5) hDssOpp
  let odInt := mkOdInt301 D sk modeId hKPos sAt (fun u => (align.deepBij ⟨sk.dssDeep.getD u.val 0 % sk.d, Nat.mod_lt _ (by have := P3.hd; omega)⟩).val)
  have hLink := link_cycle_iso_gen D vRole odInt wiB wjB cutOpt meta_ psiMode modeId (P3.hm) hKPos word hWLen hWSum
    sRing hSRingS bOf (fun j => (hSsoOpp j).choose) (fun j => meta_.ssoInnerFt.getD ((fu0 + j.val) % K) 2)
    (fun j => (hSsoOpp j).choose_spec) ssoF hSsoDir'
    (fun j => (fu0 + (j + K - 1) % K) % K) (fun j => (fu0 + j) % K) (fun j => (fu0 + (j + 1) % K) % K)
    (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => true) (fun _ => true) (fun _ => true)
    (fun j => by
      have hP : ((j.val + K - 1) % K + 1) % K = j.val := prev_next_mod hKPos j.isLt
      exact ⟨rfl, rfl, (fun h => by cases h), rfl, fun _ => rfl, rfl, fun _ => by change (fu0 + ((j.val + K - 1) % K + 1) % K) % K = (fu0 + j.val) % K; rw [hP], rfl⟩)
    (fun j => meta_.sv ((fu0 + j.val) % K) (word.getD j.val 0)) hSR hCent.2.1
    oAAt oBAt fanF hFanD hOA0 hOBL hStepO hB0Eq psIn psOr mBef mAft hMBefL hMAftL cutV hPsiM hCVO hCVBef' hCVAft' hEdgeM hBRoleOA hBOfRole
  have hSddTy (i : Fin K) j : canonFaceType301 D (align.sddFace i j) = 3 := by
    obtain ⟨h01, h12, h02, _, _, _, _, _, _, hv⟩ := posTri_of_dir D (align.hSDD_dir i j)
    exact (canonFaceType301_eq_of_types D _ h01 h12 h02 hv).2.1 (hSAtS i) (align.deepBij _).property (align.deepBij _).property
  have hDssTy u : canonFaceType301 D (align.dssFace u) = 2 := by
    obtain ⟨h01, h12, h02, _, _, _, _, _, _, hv⟩ := posTri_of_dir D (align.hDSS_dir u)
    exact (canonFaceType301_eq_of_types D _ h01 h12 h02 hv).2.2.1 (hSRingS _) (hSRingS _) (align.deepBij _).property
  have hEarTy e : canonFaceType301 D (align.earFace e) = 6 := by
    obtain ⟨h01, h12, h02, _, _, _, _, _, _, hv⟩ := posTri_of_dir D (align.hEar_dir e)
    exact (canonFaceType301_eq_of_types D _ h01 h12 h02 hv).2.2.2.1 (hSRingS _) (hSRingS _) (hSRingS _)
  have hSsoTy j : canonFaceType301 D (ssoF j) = 5 := by
    obtain ⟨h01, h12, h02, _, _, _, _, _, _, hv⟩ := posTri_of_dir D (hSsoDir' j)
    have hv' : (ssoF j).val = {sRing ⟨(j.val + 1) % K, Nat.mod_lt _ hKPos⟩, D.boundary.owner (bOf j.val), sRing j} := by
      rw [hv]; exact congrArg (insert _) (Finset.pair_comm _ _)
    exact (canonFaceType301_eq_of_types D _ h02 h12.symm h01 hv').2.2.2.2.1 (hSRingS _) (D.boundary.owner_boundary _) (hSRingS _)
  have hFanTy j r : canonFaceType301 D (fanF j r) = 4 := by
    obtain ⟨h01, h12, h02, _, _, _, _, _, _, hv⟩ := posTri_of_dir D (hFanD j r)
    exact (canonFaceType301_eq_of_types D _ h01 h12 h02 hv).2.2.2.2.2 (hSRingS _) (D.boundary.owner_boundary _) (D.boundary.owner_boundary _)
  have hDssI' : ∀ u : Fin sk.Kp, FaceIso301 D vRole odInt wiB wjB cutOpt (align.dssFace u)
      (dssSymDesc meta_ sk u.val
        (meta_.sv ((sk.i2f.getD u.val 0 % K + K - fu0 % K) % K |> fun j => (fu0 + j) % K) (word.getD ((sk.i2f.getD u.val 0 % K + K - fu0 % K) % K) 0))
        (meta_.sv ((sk.i2f.getD ((u.val + 1) % sk.Kp) 0 % K + K - fu0 % K) % K |> fun j => (fu0 + j) % K) (word.getD ((sk.i2f.getD ((u.val + 1) % sk.Kp) 0 % K + K - fu0 % K) % K) 0))
        (if (sk.ears.toList.map (·.1)).contains u.val then 6 else 5)) := fun u => by
    have hc := hCent.2.2.2.2 u
    have h1 : (fu0 + (sk.i2f.getD u.val 0 % K + K - fu0 % K) % K) % K = sk.i2f.getD u.val 0 % K :=
      mod_add_sub_eq (s := fu0) hKPos (Nat.mod_lt (sk.i2f.getD u.val 0) hKPos)
    have h2 : (fu0 + (sk.i2f.getD ((u.val + 1) % sk.Kp) 0 % K + K - fu0 % K) % K) % K = sk.i2f.getD ((u.val + 1) % sk.Kp) 0 % K :=
      mod_add_sub_eq (s := fu0) hKPos (Nat.mod_lt (sk.i2f.getD ((u.val + 1) % sk.Kp) 0) hKPos)
    dsimp only at ⊢; rw [h1, h2]; exact hc
  let stepSdd (t : Nat) : List D.Face := if t < K then
    let i : Fin K := ⟨(fu0 + t) % K, Nat.mod_lt _ hKPos⟩
    List.ofFn fun j : Fin (sk.sddEdgeNbrs.getD i.val #[]).size => align.sddFace i j
  else []
  let stepDss (t : Nat) : List D.Face :=
    let pCur := (fu0 + t) % K
    if meta_.earFu.contains pCur || meta_.earFm.contains pCur then []
    else match meta_.dssAtFull.getD pCur none with
      | none => []
      | some u => if hu : u < sk.Kp then [align.dssFace ⟨u, hu⟩] else []
  let stepLk (t : Nat) : List D.Face := if ht : t < K then
    let j : Fin K := ⟨t, ht⟩; let jN : Fin K := ⟨(t + 1) % K, Nat.mod_lt _ hKPos⟩
    ssoF j ::
      (List.ofFn fun q : Fin (befEdgeCount (word.getD t 0)) => fanF j ⟨if word.getD t 0 = 1 then 0 else q.val + 1, bef_idx_lt q.isLt⟩) ++
      (List.ofFn fun q : Fin (aftEdgeCount (word.getD jN.val 0)) => fanF jN ⟨0, aft_pos_of_lt q.isLt⟩)
  else []
  let stepEar (t : Nat) : List D.Face :=
    let pCur := (fu0 + t) % K
    match meta_.ears.toList.find? (fun (x : Nat × Nat × Nat × Nat) => x.2.2.1 == pCur) with
    | some (_, _, _, _) =>
      if h : ∃ e : Fin sk.ears.size, sk.ears[e].2 = pCur then
        let e := Classical.choose h
        [align.dssFace ⟨sk.ears[e].1, (P3.hEars _ (Array.getElem_mem_toList e.isLt)).1⟩, align.earFace e]
      else []
    | none => []
  let stepF (t : Nat) := stepSdd t ++ stepDss t ++ stepLk t ++ stepEar t
  let dddL : List D.Face := List.ofFn align.dddFace
  let fList := dddL ++ (List.range K).flatMap stepF
  let stepK (t : Nat) : List (Fin D.B × Fin D.B × (Bool × Int × Int)) := if ht : t < K then
    let j : Fin K := ⟨t, ht⟩; let jN : Fin K := ⟨(t + 1) % K, Nat.mod_lt _ hKPos⟩
    (List.ofFn fun q : Fin (befEdgeCount (word.getD t 0)) =>
      let r : Fin (word.getD t 0) := ⟨if word.getD t 0 = 1 then 0 else q.val + 1, bef_idx_lt q.isLt⟩
      (oAAt j r, oBAt j r, (mBef t).getD q.val default)) ++
    (List.ofFn fun q : Fin (aftEdgeCount (word.getD jN.val 0)) =>
      let r : Fin (word.getD jN.val 0) := ⟨0, aft_pos_of_lt q.isLt⟩
      (oAAt jN r, oBAt jN r, (mAft t).getD q.val default))
  else []
  let kList := (List.range K).flatMap stepK
  have hStepFDef t (ht : t < K) : stepF t =
      (List.ofFn fun j : Fin (sk.sddEdgeNbrs.getD ((fu0 + t) % K) #[]).size => align.sddFace ⟨(fu0 + t) % K, Nat.mod_lt _ hKPos⟩ j) ++
      (if meta_.earFu.contains ((fu0 + t) % K) || meta_.earFm.contains ((fu0 + t) % K) then [] else match meta_.dssAtFull.getD ((fu0 + t) % K) none with | none => [] | some u => if hu : u < sk.Kp then [align.dssFace ⟨u, hu⟩] else []) ++
      (ssoF ⟨t, ht⟩ :: (List.ofFn fun q : Fin (befEdgeCount (word.getD t 0)) => fanF ⟨t, ht⟩ ⟨if word.getD t 0 = 1 then 0 else q.val + 1, bef_idx_lt q.isLt⟩) ++ (List.ofFn fun q : Fin (aftEdgeCount (word.getD ((t + 1) % K) 0)) => fanF ⟨(t + 1) % K, Nat.mod_lt _ hKPos⟩ ⟨0, aft_pos_of_lt q.isLt⟩)) ++
      (match meta_.ears.toList.find? (fun (x : Nat × Nat × Nat × Nat) => x.2.2.1 == (fu0 + t) % K) with | some (_, _, _, _) => if h : ∃ e : Fin sk.ears.size, sk.ears[e].2 = (fu0 + t) % K then [align.dssFace ⟨sk.ears[Classical.choose h].1, (P3.hEars _ (Array.getElem_mem_toList (Classical.choose h).isLt)).1⟩, align.earFace (Classical.choose h)] else [] | none => []) := by
    dsimp only [stepF, stepSdd, stepDss, stepLk, stepEar]; rw [ite_eq_left ht, dite_eq_left ht]
  have hStepKDef t (ht : t < K) : stepK t =
      (List.ofFn fun q : Fin (befEdgeCount (word.getD t 0)) =>
        let r0 : Fin (word.getD t 0) := ⟨if word.getD t 0 = 1 then 0 else q.val + 1, bef_idx_lt q.isLt⟩
        (oAAt ⟨t, ht⟩ r0, oBAt ⟨t, ht⟩ r0, (mBef t).getD q.val default)) ++
      (List.ofFn fun q : Fin (aftEdgeCount (word.getD ((t + 1) % K) 0)) =>
        let r0 : Fin (word.getD ((t + 1) % K) 0) := ⟨0, aft_pos_of_lt q.isLt⟩
        (oAAt ⟨(t + 1) % K, Nat.mod_lt _ hKPos⟩ r0, oBAt ⟨(t + 1) % K, Nat.mod_lt _ hKPos⟩ r0, (mAft t).getD q.val default)) := by
    dsimp only [stepK]; rw [dite_eq_left ht]
  have hStepLen t (ht : t < K) :
      let pCur := (fu0 + t) % K; let pPrev := (pCur + K - 1) % K; let pNxt := (pCur + 1) % K
      let sc := k301LocalAt word t; let sn := k301LocalAt word ((t + 1) % K)
      let earOpt := match meta_.ears.toList.find? (fun (x : Nat × Nat × Nat × Nat) => x.2.2.1 == pCur) with
        | some (rep, _, _, _) => some (rep, word.getD (if t == 0 then K - 1 else t - 1) 0) | none => none
      let o := ordStepSymDescs sk modeId psiMode pPrev pCur pNxt sc sn (psIn t) (psOr t) (mBef t) (mAft t) earOpt
      (stepF t).length = o.1.length ∧ (stepK t).length = o.2.length ∧
      (∀ q (hq : q < (stepF t).length), FaceIso301 D vRole odInt wiB wjB cutOpt ((stepF t)[q]'hq) (o.1.getD q default)) ∧
      (∀ q (hq : q < (stepK t).length), o.2.getD q default = let (oa, ob, mv) := (stepK t)[q]'hq; ⟨vRole (D.boundary.owner oa), vRole (D.boundary.owner ob), mv.1, mv.2.1, mv.2.2⟩) := by
    have h := ord_cycle_step_len_iso P3 hKPos vRole odInt wiB wjB cutOpt word psIn psOr mBef mAft hMBefL hMAftL sRing hSRingS bOf ssoF hSsoDir' align.deepBij align.sddFace align.dssFace align.earFace oAAt oBAt fanF align.hDSS_dir align.hEar_dir hSR hCent.2.1 hCent.2.2.2.1 hDssI'
      (fun j => ⟨(hLink j).1, fun q hq => by have hl := (hLink j).2 q hq; dsimp only at hl ⊢; split_ifs at hl ⊢ <;> exact hl⟩) hDssTy hSsoTy hEarTy t ht
    dsimp only at h
    have hEF : stepF t = _ := hStepFDef t ht
    have hEK : stepK t = _ := hStepKDef t ht
    refine ⟨?_, ?_, fun q hq => ?_, fun q hq => ?_⟩
    · rw [hEF]; exact h.1
    · rw [hEK]; exact h.2.1
    · have hEqF : ∀ (l₁ l₂ : List D.Face) (hl : l₁ = l₂) (h1 : q < l₁.length) (h2 : q < l₂.length), l₁[q]'h1 = l₂[q]'h2 := fun _ _ hl _ _ => by subst hl; rfl
      have hq' : q < _ := hEF ▸ hq
      rw [hEqF _ _ hEF hq hq']
      exact h.2.2.1 q hq'
    · have hEqK : ∀ (l₁ l₂ : List (Fin D.B × Fin D.B × (Bool × Int × Int))) (hl : l₁ = l₂) (h1 : q < l₁.length) (h2 : q < l₂.length), l₁[q]'h1 = l₂[q]'h2 := fun _ _ hl _ _ => by subst hl; rfl
      have hq' : q < _ := hEK ▸ hq
      rw [hEqK _ _ hEK hq hq']
      exact h.2.2.2 q hq'
  have hFLenEq : fList.length = fDescs.length := by
    have hDddSz : (dddSymDescs meta_ sk).length = sk.dddEdgeNbrs.size := by simp [dddSymDescs]
    rw [hFD]; dsimp [fList, dddL]; simp only [List.length_append, List.length_ofFn, flatMap_length_eq]
    rw [hDddSz]; congr 1; refine congrArg List.sum (List.ext_getElem (by simp only [List.length_map, List.length_range]; rfl) fun t h1 _ => ?_)
    have ht : t < K := by simp only [List.length_map, List.length_range] at h1; exact h1
    simp only [List.getElem_map, List.getElem_range]
    dsimp only [K, fu0, meta_] at *; exact (hStepLen t ht).1
  have hKLenEq : kList.length = bDescs.length := by
    rw [hBD]; dsimp [kList]; simp only [flatMap_length_eq]
    refine congrArg List.sum (List.ext_getElem (by simp only [List.length_map, List.length_range]; rfl) fun t h1 _ => ?_)
    have ht : t < K := by simp only [List.length_map, List.length_range] at h1; exact h1
    simp only [List.getElem_map, List.getElem_range]
    dsimp only [K, fu0, meta_] at *; exact (hStepLen t ht).2.1
  have ⟨hFCnt, hKCnt, hFNodup, hKNodup⟩ := ord_cycle_nodup_counts P3 hKPos word hWLen sRing bOf align.dddFace align.sddFace align.hSDD_inj align.dssFace align.hDSS_inj align.earFace align.hEar_inj ssoF hSsoInj oAAt oBAt fanF hOAInj hFanInj
    (fun j => by obtain ⟨h01, h12, h02, _, _, _, _, _, _, hv⟩ := posTri_of_dir D (align.hDDD_dir j); exact (canonFaceType301_eq_of_types D _ h01 h12 h02 hv).1 (align.deepBij _).property (align.deepBij _).property (align.deepBij _).property)
    hSddTy hDssTy hEarTy hSsoTy hFanTy mBef mAft
  refine ⟨vRole, odInt, fList, kList, hCent.1, hDR, hSR, hFLenEq, hFNodup, hFCnt, ?_, ?_, hKLenEq, hKCnt, hKNodup, ?_⟩
  · intro f hf; dsimp [fList, dddL] at hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hf
      obtain ⟨_, _, _, hv0, _, _, _, _, _, _⟩ := posTri_of_dir D (align.hDDD_dir j)
      exact ⟨_, hv0, Or.inl (align.deepBij _).property⟩
    · obtain ⟨t, ht, hft⟩ := List.mem_flatMap.mp hf; dsimp [stepF] at hft
      rcases List.mem_append.mp hft with hft | hft
      · rcases List.mem_append.mp hft with hft | hft
        · rcases List.mem_append.mp hft with hft | hft
          · dsimp [stepSdd] at hft; rw [ite_eq_left (List.mem_range.mp ht)] at hft; obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hft
            obtain ⟨_, _, _, hv0, _, _, _, _, _, _⟩ := posTri_of_dir D (align.hSDD_dir _ _); exact ⟨_, hv0, Or.inr (hSAtS _)⟩
          · dsimp [stepDss] at hft
            by_cases hE : (meta_.earFu.contains ((fu0 + t) % K) || meta_.earFm.contains ((fu0 + t) % K)) = true
            · rw [ite_eq_left hE] at hft; simp at hft
            · rw [ite_eq_right hE] at hft
              cases hA : meta_.dssAtFull.getD ((fu0 + t) % K) none with
              | none => rw [hA] at hft; simp at hft
              | some u =>
                rw [hA] at hft; dsimp only at hft
                by_cases hu : u < sk.Kp
                · rw [dite_eq_left hu] at hft; simp only [List.mem_singleton] at hft; subst hft
                  obtain ⟨_, _, _, hv0, _, _, _, _, _, _⟩ := posTri_of_dir D (align.hDSS_dir ⟨u, hu⟩)
                  exact ⟨_, hv0, Or.inr (hSRingS ⟨(sk.i2f.getD u 0 + K - fu0 % K) % K, Nat.mod_lt _ hKPos⟩)⟩
                · rw [dite_eq_right hu] at hft; simp at hft
        · dsimp [stepLk] at hft; rw [dite_eq_left (List.mem_range.mp ht)] at hft; rcases List.mem_cons.mp hft with rfl | hft
          · obtain ⟨_, _, _, hv0, _, _, _, _, _, _⟩ := posTri_of_dir D (hSsoDir' ⟨t, List.mem_range.mp ht⟩); exact ⟨_, hv0, Or.inr (hSRingS _)⟩
          · rcases List.mem_append.mp hft with hft | hft <;> (obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hft; obtain ⟨_, _, _, hv0, _, _, _, _, _, _⟩ := posTri_of_dir D (hFanD _ _); exact ⟨_, hv0, Or.inr (hSRingS _)⟩)
      · dsimp [stepEar] at hft
        cases hF : meta_.ears.toList.find? (fun (x : Nat × Nat × Nat × Nat) => x.2.2.1 == (fu0 + t) % K) with
        | none => simp [hF] at hft
        | some _ =>
          simp only [hF] at hft
          by_cases hEx : ∃ e : Fin sk.ears.size, sk.ears[e.val].2 = (fu0 + t) % K
          · rw [dite_eq_left hEx] at hft
            rcases List.mem_cons.mp hft with rfl | hft
            · obtain ⟨_, _, _, hv0, _, _, _, _, _, _⟩ := posTri_of_dir D (align.hDSS_dir _)
              exact ⟨_, hv0, Or.inr (hSRingS _)⟩
            · simp only [List.mem_singleton] at hft; subst hft
              obtain ⟨_, _, _, hv0, _, _, _, _, _, _⟩ := posTri_of_dir D (align.hEar_dir (Classical.choose hEx))
              exact ⟨_, hv0, Or.inr (hSRingS _)⟩
          · rw [dite_eq_right hEx] at hft; simp at hft
  · intro q hq; rw [hFD]; dsimp [fList, dddL] at hq ⊢
    by_cases c0 : q < sk.dddEdgeNbrs.size
    · rw [List.getElem_append_left (by simp [c0]), List.getElem_ofFn,
        List.getD_eq_getElem _ _ (by rw [hFLenEq, hFD] at hq; simpa using hq),
        List.getElem_append_left (by simp [dddSymDescs, c0])]
      have hc := hCent.2.2.1 ⟨q, c0⟩
      rw [List.getD_eq_getElem _ _ (by simp [dddSymDescs, c0])] at hc
      exact hc
    · rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega)]; simp only [List.length_ofFn]
      have hLt2 : q - sk.dddEdgeNbrs.size < ((List.range K).flatMap stepF).length := by simp only [List.length_append, List.length_ofFn] at hq; omega
      obtain ⟨t, r, ht, hr, hqEq, hVal⟩ := flatMap_range_split stepF K (q - sk.dddEdgeNbrs.size) hLt2
      rw [hVal]
      let gD (u : Nat) :=
        let pCur := (fu0 + u) % K; let pPrev := (pCur + K - 1) % K; let pNxt := (pCur + 1) % K
        let sc := k301LocalAt word u; let sn := k301LocalAt word ((u + 1) % K)
        let earOpt := match meta_.ears.toList.find? (fun (_, _, fm, _) => fm == pCur) with
          | some (rep, _, _, _) => some (rep, word.getD (if u == 0 then K - 1 else u - 1) 0) | none => none
        (ordStepSymDescs sk modeId psiMode pPrev pCur pNxt sc sn (psIn u) (psOr u) (mBef u) (mAft u) earOpt).1
      have hDddSz : (dddSymDescs meta_ sk).length = sk.dddEdgeNbrs.size := by simp [dddSymDescs]
      have hRhsLt : q - sk.dddEdgeNbrs.size < ((List.range sk.K).flatMap gD).length := by
        have h1 := hFLenEq; dsimp [fList, dddL] at h1; rw [hFD] at h1
        rw [List.length_append, List.length_append, List.length_ofFn, hDddSz] at h1
        simp only [List.length_append, List.length_ofFn] at hq
        have hGD : (List.range sk.K).flatMap gD = (List.range sk.K).flatMap (fun t =>
          let pCur := (earFu0 sk modeId + t) % sk.K; let pPrev := (pCur + sk.K - 1) % sk.K; let pNxt := (pCur + 1) % sk.K
          let sc := k301LocalAt word t; let sn := k301LocalAt word ((t + 1) % sk.K)
          let earOpt := match (mkSkelMeta301 sk modeId).ears.toList.find? (fun (_, _, fm, _) => fm == pCur) with
            | some (rep, _, _, _) => some (rep, word.getD (if t == 0 then sk.K - 1 else t - 1) 0) | none => none
          (ordStepSymDescs sk modeId psiMode pPrev pCur pNxt sc sn (psIn t) (psOr t) (mBef t) (mAft t) earOpt).1) := rfl
        rw [hGD]; omega
      have hFLenU u (hu : u < K) : (stepF u).length = (gD u).length := (hStepLen u hu).1
      have hSumEq : ((List.range t).map fun u => (stepF u).length).sum = ((List.range t).map fun u => (gD u).length).sum :=
        congrArg List.sum (List.ext_getElem (by simp) fun u h1 _ => by
          simp only [List.length_map, List.length_range] at h1
          simp only [List.getElem_map, List.getElem_range]
          exact hFLenU u (by omega))
      have hGetR : (dddSymDescs meta_ sk ++ (List.range sk.K).flatMap gD).getD q default = ((List.range sk.K).flatMap gD).getD (q - sk.dddEdgeNbrs.size) default := by
        have hqL : q < (dddSymDescs meta_ sk ++ (List.range sk.K).flatMap gD).length := by rw [List.length_append, hDddSz]; omega
        rw [List.getD_eq_getElem _ _ hqL, List.getElem_append_right (by rw [hDddSz]; omega)]
        have hIdx : q - (dddSymDescs meta_ sk).length = q - sk.dddEdgeNbrs.size := by rw [hDddSz]
        rw [List.getD_eq_getElem _ _ hRhsLt]; congr 1
      change FaceIso301 D vRole odInt wiB wjB cutOpt ((stepF t)[r]'hr) ((dddSymDescs meta_ sk ++ (List.range sk.K).flatMap gD).getD q default)
      rw [hGetR, hqEq, hSumEq, flatMap_range_getElem gD sk.K t r ht ((hFLenU t ht) ▸ hr)]
      exact (hStepLen t ht).2.2.1 r hr
  · intro q hq; obtain ⟨t, r, ht, hr, hqEq, hVal⟩ := flatMap_range_split stepK K q hq
    rw [hVal]
    let gB (u : Nat) :=
      let pCur := (fu0 + u) % K; let pPrev := (pCur + K - 1) % K; let pNxt := (pCur + 1) % K
      let sc := k301LocalAt word u; let sn := k301LocalAt word ((u + 1) % K)
      let earOpt := match meta_.ears.toList.find? (fun (x : Nat × Nat × Nat × Nat) => x.2.2.1 == pCur) with
        | some (rep, _, _, _) => some (rep, word.getD (if u == 0 then K - 1 else u - 1) 0) | none => none
      (ordStepSymDescs sk modeId psiMode pPrev pCur pNxt sc sn (psIn u) (psOr u) (mBef u) (mAft u) earOpt).2
    have hKLenU u (hu : u < K) : (stepK u).length = (gB u).length := (hStepLen u hu).2.1
    have hSumEq : ((List.range t).map fun u => (stepK u).length).sum = ((List.range t).map fun u => (gB u).length).sum :=
      congrArg List.sum (List.ext_getElem (by simp) fun u h1 _ => by
        simp only [List.length_map, List.length_range] at h1
        simp only [List.getElem_map, List.getElem_range]
        exact hKLenU u (by omega))
    have hD : ((List.range sk.K).flatMap gB).getD q default = (gB t).getD r default := by
      rw [hqEq, hSumEq, flatMap_range_getElem gB sk.K t r ht ((hKLenU t ht) ▸ hr)]
    have hStepKEq : stepK t =
        (List.ofFn fun q : Fin (befEdgeCount (word.getD t 0)) =>
          let r0 : Fin (word.getD t 0) := ⟨if word.getD t 0 = 1 then 0 else q.val + 1, bef_idx_lt q.isLt⟩
          (oAAt ⟨t, ht⟩ r0, oBAt ⟨t, ht⟩ r0, (mBef t).getD q.val default)) ++
        (List.ofFn fun q : Fin (aftEdgeCount (word.getD ((t + 1) % K) 0)) =>
          let r0 : Fin (word.getD ((t + 1) % K) 0) := ⟨0, aft_pos_of_lt q.isLt⟩
          (oAAt ⟨(t + 1) % K, Nat.mod_lt _ hKPos⟩ r0, oBAt ⟨(t + 1) % K, Nat.mod_lt _ hKPos⟩ r0, (mAft t).getD q.val default)) := by
      dsimp only [stepK]; rw [dite_eq_left ht]
    have hr' : r < (List.ofFn (fun q : Fin (befEdgeCount (word.getD t 0)) =>
          let r0 : Fin (word.getD t 0) := ⟨if word.getD t 0 = 1 then 0 else q.val + 1, bef_idx_lt q.isLt⟩
          (oAAt ⟨t, ht⟩ r0, oBAt ⟨t, ht⟩ r0, (mBef t).getD q.val default)) ++
        List.ofFn (fun q : Fin (aftEdgeCount (word.getD ((t + 1) % K) 0)) =>
          let r0 : Fin (word.getD ((t + 1) % K) 0) := ⟨0, aft_pos_of_lt q.isLt⟩
          (oAAt ⟨(t + 1) % K, Nat.mod_lt _ hKPos⟩ r0, oBAt ⟨(t + 1) % K, Nat.mod_lt _ hKPos⟩ r0, (mAft t).getD q.val default))).length := by
      rwa [← hStepKEq]
    have hVal' : (stepK t)[r]'hr =
        ((List.ofFn fun q : Fin (befEdgeCount (word.getD t 0)) =>
            let r0 : Fin (word.getD t 0) := ⟨if word.getD t 0 = 1 then 0 else q.val + 1, bef_idx_lt q.isLt⟩
            (oAAt ⟨t, ht⟩ r0, oBAt ⟨t, ht⟩ r0, (mBef t).getD q.val default)) ++
          (List.ofFn fun q : Fin (aftEdgeCount (word.getD ((t + 1) % K) 0)) =>
            let r0 : Fin (word.getD ((t + 1) % K) 0) := ⟨0, aft_pos_of_lt q.isLt⟩
            (oAAt ⟨(t + 1) % K, Nat.mod_lt _ hKPos⟩ r0, oBAt ⟨(t + 1) % K, Nat.mod_lt _ hKPos⟩ r0, (mAft t).getD q.val default)))[r]'hr' :=
      List.getElem_of_eq hStepKEq hr
    have hL := (hStepLen t ht).2.2.2 r hr
    rw [hVal'] at hL ⊢
    by_cases hB : r < befEdgeCount (word.getD t 0)
    · rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hB), List.getElem_ofFn] at hL ⊢
      refine ⟨⟨⟨⟨t, ht⟩, _⟩, rfl, rfl⟩, ?_, ?_⟩
      · rw [hBD, hD]; exact hL
      · have hEm := hEdgeM ⟨t, ht⟩ ⟨if word.getD t 0 = 1 then 0 else r + 1, bef_idx_lt hB⟩
        have hEqM : (if word.getD t 0 = 1 then (mBef t).getD 0 default else if (if word.getD t 0 = 1 then 0 else r + 1) = 0 then (mAft ((t + K - 1) % K)).getD 0 default else (mBef t).getD ((if word.getD t 0 = 1 then 0 else r + 1) - 1) default) = (mBef t).getD r default := by
          by_cases h1 : word.getD t 0 = 1
          · rw [ite_eq_left h1, show r = 0 by rw [h1] at hB; change r < 1 at hB; omega]
          · simp only [h1, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
        rwa [hEqM] at hEm
    · rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega), List.getElem_ofFn] at hL ⊢
      refine ⟨⟨⟨⟨(t + 1) % K, Nat.mod_lt _ hKPos⟩, _⟩, rfl, rfl⟩, ?_, ?_⟩
      · rw [hBD, hD]; exact hL
      · have hA : r - befEdgeCount (word.getD t 0) < aftEdgeCount (word.getD ((t + 1) % K) 0) := by simp only [List.length_append, List.length_ofFn] at hr'; omega
        have hGe2 : 2 ≤ word.getD ((t + 1) % K) 0 := by by_contra h; rw [aftEdgeCount, ite_eq_right (by omega : ¬(2 ≤ _))] at hA; omega
        have hQ0 : r - befEdgeCount (word.getD t 0) = 0 := by unfold aftEdgeCount at hA; rw [ite_eq_left hGe2] at hA; omega
        have hEm := hEdgeM ⟨(t + 1) % K, Nat.mod_lt _ hKPos⟩ ⟨0, aft_pos_of_lt hA⟩
        have hP : ((t + 1) % K + K - 1) % K = t := (pred_mod_eq hKPos (a := t)).trans (Nat.mod_eq_of_lt ht)
        dsimp only at hEm
        rw [ite_eq_right (by omega : word.getD ((t + 1) % K) 0 ≠ 1), ite_eq_left rfl, hP] at hEm
        simp only [List.length_ofFn, hQ0]
        exact hEm

theorem clean_bnd_iso_aux {D : C30} {vRole : Fin D.m → V301}
    {kList : List (Fin D.B × Fin D.B × (Bool × Int × Int))} {bDescs : List SymBndDesc}
    (hKLen : kList.length = bDescs.length)
    (hKSpec : ∀ q (hq : q < kList.length), let (oa, ob, mv) := kList[q]'hq
      bDescs.getD q default = ⟨vRole (D.boundary.owner oa), vRole (D.boundary.owner ob), mv.1, mv.2.1, mv.2.2⟩ ∧
      ((∃ k, ob = D.boundary.next oa ∧ oa = k ∧ mv = (false, 0, 0)) ∨ False))
    (bndBij : Fin D.B ≃ Fin bDescs.length)
    (hInv : ∀ k, (kList[(bndBij k).val]'(hKLen.symm ▸ (bndBij k).isLt)).1 = k) (k : Fin D.B) :
    let d := bDescs[(bndBij k).val]'(bndBij k).isLt
    d.oa = (if false then vRole (D.boundary.owner (D.boundary.next k)) else vRole (D.boundary.owner k)) ∧
    d.ob = (if false then vRole (D.boundary.owner k) else vRole (D.boundary.owner (D.boundary.next k))) ∧
    d.isCut = false ∧ d.wi = 0 ∧ d.wj = 0 ∧
    (false = true → vRole (D.boundary.owner k) = vRole (D.boundary.owner (D.boundary.next k))) := by
  have hSp := hKSpec (bndBij k).val (hKLen.symm ▸ (bndBij k).isLt)
  rcases hSp.2 with ⟨k0, hob, hoa, hmv⟩ | hf
  · have hK1 := hInv k
    have hD : bDescs[(bndBij k).val]'(bndBij k).isLt = bDescs.getD (bndBij k).val default :=
      (List.getD_eq_getElem bDescs default (bndBij k).isLt).symm
    dsimp only
    rw [hD, hSp.1]
    have hK1' : (kList.get ⟨(bndBij k).val, hKLen.symm ▸ (bndBij k).isLt⟩).1 = k := hK1
    have hOB' : (kList.get ⟨(bndBij k).val, hKLen.symm ▸ (bndBij k).isLt⟩).2.1 = D.boundary.next k :=
      hob.trans (congrArg D.boundary.next hK1)
    rw [hK1', hOB', hmv]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun h => by cases h⟩
  · exact False.elim hf

noncomputable def clean_pack {D : C30} {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    {sk : Skel301} {modeId : Nat} {hK : shellCount D = sk.K} {skShift : Nat}
    {hWF : checkSkel301D3WF sk modeId = true}
    (align : D3CleanCoreAlign D hT ha0 sk modeId hK skShift hWF)
    (P3 : Skel301D3Props sk modeId)
    (hWSum : (canonicalDihedralWord D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift false) false).sum = D.B)
    (vRole : Fin D.m → V301) (odInt : Fin D.m × Fin D.m → Int)
    (fList : List D.Face) (kList : List (Fin D.B × Fin D.B × (Bool × Int × Int)))
    (hS : let w := canonicalDihedralWord D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift false) false
      (∀ e : Fin D.m × Fin D.m, odInt e.swap = -odInt e) ∧
      (∀ dj : Fin sk.d, vRole (align.deepBij dj).val = (mkSkelMeta301 sk modeId).dv.getD dj.val default) ∧
      (∀ j : Fin sk.K, vRole (cRing D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift false) j) =
        (mkSkelMeta301 sk modeId).sv ((earFu0 sk modeId + j.val) % sk.K) (w.getD j.val 0)) ∧
      fList.length = (cleanCycleSymDescs sk modeId 0 w).1.length ∧ fList.Nodup ∧
      fList.length = sk.dddEdgeNbrs.size + (if sk.dddEdgeNbrs.size = 1 then 3 else 4) + sk.K + sk.K + w.sum ∧
      (∀ f ∈ fList, ∃ v ∈ f.val, v ∈ DeepSites D ∨ v ∈ ShellSites D) ∧
      (∀ q (hq : q < fList.length), FaceIso301 D vRole odInt (fun _ => 0) (fun _ => 0) none (fList[q]'hq) ((cleanCycleSymDescs sk modeId 0 w).1.getD q default)) ∧
      kList.length = (cleanCycleSymDescs sk modeId 0 w).2.length ∧ kList.length = w.sum ∧
      (kList.map Prod.fst).Nodup ∧
      (∀ q (hq : q < kList.length), let (oa, ob, mv) := kList[q]'hq
        (∃ _p : Σ j : Fin sk.K, Fin (w.getD j.val 0), True) ∧
        (cleanCycleSymDescs sk modeId 0 w).2.getD q default = ⟨vRole (D.boundary.owner oa), vRole (D.boundary.owner ob), mv.1, mv.2.1, mv.2.2⟩ ∧
        ((∃ k, ob = D.boundary.next oa ∧ oa = k ∧ mv = (false, 0, 0)) ∨
         (∃ kE wiC wjC, (none : Option (Fin D.B × Int × Int)) = some (kE, wiC, wjC) ∧ oa = ownerPrev D kE ∧ ob = ownerStep D 2 (ownerPrev D kE) ∧ mv = (true, wiC, wjC))))) :
    CleanSkel301Iso D hT ha0 sk modeId hK skShift false :=
  let w := canonicalDihedralWord D hT ha0 hK (dpShift sk.K (earFu0 sk modeId) skShift false) false
  have hFLen := hS.2.2.2.1; have hFND := hS.2.2.2.2.1; have hFCnt0 := hS.2.2.2.2.2.1
  have hFIso := hS.2.2.2.2.2.2.2.1; have hKLen := hS.2.2.2.2.2.2.2.2.1
  have hKCnt0 := hS.2.2.2.2.2.2.2.2.2.1; have hKND := hS.2.2.2.2.2.2.2.2.2.2.1
  have hKSpec := hS.2.2.2.2.2.2.2.2.2.2.2
  have hDeepC : deepCount D = sk.d := by
    rw [deepCount, ← Fintype.card_coe]
    exact (Fintype.card_congr align.deepBij).symm.trans (Fintype.card_fin sk.d)
  have hFCard : fList.length = Fintype.card D.Face := by
    rw [hFCnt0, hWSum, d3_euler_clean_faces D hK hDeepC P3.hd (by rw [ddd_card_eq_size P3 align.dddFace align.hDDD_eq]; exact P3.hDDDLe),
      ddd_card_eq_size P3 align.dddFace align.hDDD_eq]
    have := P3.hDDDLe; split_ifs <;> omega
  have hKCard : kList.length = Fintype.card (Fin D.B) := by rw [hKCnt0, hWSum, Fintype.card_fin]
  let faceBij := Equiv.symm (Equiv.ofBijective (fun i : Fin (cleanCycleSymDescs sk modeId 0 w).1.length => fList[i.val]'(hFLen.symm ▸ i.isLt))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h => Fin.ext (Fin.mk.inj (List.nodup_iff_injective_getElem.mp hFND (a₁ := ⟨a.val, hFLen.symm ▸ a.isLt⟩) (a₂ := ⟨b.val, hFLen.symm ▸ b.isLt⟩) h)), by rw [Fintype.card_fin, ← hFLen, hFCard]⟩))
  let bndBij := Equiv.symm (Equiv.ofBijective (fun i : Fin (cleanCycleSymDescs sk modeId 0 w).2.length => (kList[i.val]'(hKLen.symm ▸ i.isLt)).1)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h => Fin.ext (Fin.mk.inj (List.nodup_iff_injective_getElem.mp hKND (a₁ := ⟨a.val, by rw [List.length_map, hKLen]; exact a.isLt⟩) (a₂ := ⟨b.val, by rw [List.length_map, hKLen]; exact b.isLt⟩) (by simpa using h))), by rw [Fintype.card_fin, ← hKLen, hKCard]⟩))
  { vRole := vRole, odInt := odInt, hOdAnti := hS.1, deepBij := align.deepBij, hDeepRole := hS.2.1, hShellRole := hS.2.2.1,
    faceBij := faceBij, bndBij := bndBij,
    hFaceIso := fun f => by
      have hInv := faceBij.symm_apply_apply f
      have hIso := hFIso (faceBij f).val (hFLen.symm ▸ (faceBij f).isLt)
      rwa [show fList[(faceBij f).val]'_ = f from hInv, List.getD_eq_getElem _ _ (faceBij f).isLt] at hIso,
    hBndIso := fun k => clean_bnd_iso_aux hKLen
      (fun q hq => by
        have hSp := hKSpec q hq
        exact ⟨hSp.2.1, hSp.2.2.imp id (fun ⟨_, _, _, hc, _⟩ => by cases hc)⟩)
      bndBij (fun k0 => bndBij.symm_apply_apply k0) k }

noncomputable def cleanSkel301Iso_of_cover (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅) (sk : Skel301) (modeId : Nat) (hK : shellCount D = sk.K) (skShift : Nat)
    (hWF : checkSkel301D3WF sk modeId = true) (align : D3CleanCoreAlign D hT ha0 sk modeId hK skShift hWF) :
    CleanSkel301Iso D hT ha0 sk modeId hK skShift false :=
  let P3 := skel301D3Props_of_wf hWF
  let hKPos : 0 < sk.K := by have := P3.hK; omega
  let dpSh := dpShift sk.K (earFu0 sk modeId) skShift false
  let w := canonicalDihedralWord D hT ha0 hK dpSh false
  let hWLen := canonicalDihedralWord_length D hT ha0 hK dpSh false
  let hWSum : w.sum = D.B := canonicalDihedralWord_sum_of_clean D hT ha0 hClean hK dpSh false
  let hBPos : 0 < D.B := by have := seven_le_boundary D; omega
  let oAAt (j : Fin sk.K) (r : Fin (w.getD j.val 0)) := ownerStep D r.val (cBOf D hT ha0 hK dpSh ((j.val + sk.K - 1) % sk.K))
  let oBAt (j : Fin sk.K) (r : Fin (w.getD j.val 0)) := D.boundary.next (oAAt j r)
  let fanF (j : Fin sk.K) (r : Fin (w.getD j.val 0)) := boundaryEdgeFace D (oAAt j r)
  let part := clean_bnd_partition D hT ha0 hClean hK dpSh (by have := P3.hK; omega)
  have hStep := clean_outer_step D hT ha0 hClean hK dpSh
  have hWGetD (j : Fin sk.K) : w.getD j.val 0 = fanDegree D (cRing D hT ha0 hK dpSh j) :=
    canonicalDihedralWord_getD D hT ha0 hK dpSh false j.isLt
  have hFanDir : ∀ (j : Fin sk.K) (r : Fin (w.getD j.val 0)),
      dirE (fanF j r) = {(cRing D hT ha0 hK dpSh j, D.boundary.owner (oAAt j r)),
        (D.boundary.owner (oAAt j r), D.boundary.owner (oBAt j r)),
        (D.boundary.owner (oBAt j r), cRing D hT ha0 hK dpSh j)} := fun j r => by
    dsimp only [fanF, oAAt, oBAt]
    rw [(hStep j).2.2 r.val ((hWGetD j) ▸ r.isLt)]
    ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hOAInj (j1 j2 : Fin sk.K) (r1 : Fin (w.getD j1.val 0)) (r2 : Fin (w.getD j2.val 0)) (h : oAAt j1 r1 = oAAt j2 r2) : j1 = j2 ∧ r1.val = r2.val := by
    have hEq := (part.2 (oAAt j1 r1)).unique (show ownerStep D r1.val (cBOf D hT ha0 hK dpSh ((j1.val + sk.K - 1) % sk.K)) = oAAt j1 r1 from rfl) (y₁ := ⟨j1, ⟨r1.val, Nat.lt_of_lt_of_eq r1.isLt (hWGetD j1)⟩⟩) (y₂ := ⟨j2, ⟨r2.val, Nat.lt_of_lt_of_eq r2.isLt (hWGetD j2)⟩⟩) (show ownerStep D r2.val (cBOf D hT ha0 hK dpSh ((j2.val + sk.K - 1) % sk.K)) = oAAt j1 r1 from h.symm)
    exact ⟨congrArg Sigma.fst hEq, by have h1 := congrArg Sigma.fst hEq; dsimp at h1; cases h1; exact congrArg (fun p => p.2.val) hEq⟩
  have hCore := ord_cycle_iso_core D hT ha0 sk modeId 0 (Or.inl rfl) hK skShift hWF w hWLen (hWSum ▸ hBPos) align
    (fun _ => 0) (fun _ => 0) none (fun _ => (false, 0)) (fun _ => (false, 0))
    (fun t => List.replicate (befEdgeCount (w.getD t 0)) (false, 0, 0))
    (fun t => List.replicate (aftEdgeCount (w.getD ((t + 1) % sk.K) 0)) (false, 0, 0))
    (fun _ _ => by simp) (fun _ _ => by simp) (fun _ => 0) (fun _ => rfl)
    oAAt oBAt fanF hFanDir
    (fun j h => ownerStep_zero_eq D _)
    (fun j h => by dsimp only [oAAt, oBAt]; rw [owner_next_eq_step, show w.getD j.val 0 - 1 + 1 = w.getD j.val 0 by omega, hWGetD j]; exact (hStep j).1)
    (fun j r h => owner_next_eq_step D _ r)
    (fun j h0 => by have h1 := (hStep j).1; rw [← hWGetD j, h0, ownerStep_zero_eq] at h1; exact h1)
    (fun j q hq => by simp [vertexCutFlags301]) (fun j q hq => by simp [vertexCutFlags301])
    (fun j r => Or.inl ⟨oAAt j r, rfl, rfl, by
      by_cases h1 : w.getD j.val 0 = 1
      · rw [ite_eq_left h1, h1]; rfl
      · rw [ite_eq_right h1]; by_cases h0 : r.val = 0
        · rw [ite_eq_left h0]
          have hIdx : ((j.val + sk.K - 1) % sk.K + 1) % sk.K = j.val := by
            rw [Nat.mod_add_mod, show j.val + sk.K - 1 + 1 = j.val + sk.K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          rw [hIdx, aftEdgeCount, ite_eq_left (by have := r.isLt; omega)]; rfl
        · rw [ite_eq_right h0]
          have hLt : r.val - 1 < befEdgeCount (w.getD j.val 0) := by
            unfold befEdgeCount; have := r.isLt
            rw [ite_eq_right (by rw [beq_iff_eq]; exact h1), ite_eq_left (by omega)]; omega
          rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hLt), List.getElem_replicate]⟩)
    hOAInj
    (fun j1 j2 r1 r2 h => hOAInj j1 j2 r1 r2 (boundaryEdgeFace_injective_of_clean D hClean h))
    (cleanCycleSymDescs sk modeId 0 w).1 (cleanCycleSymDescs sk modeId 0 w).2
    (by simp only [cleanCycleSymDescs, earFu0, k301LocalAt_fst]; rfl)
    (by simp only [cleanCycleSymDescs, earFu0, k301LocalAt_fst]; rfl)
  let vRole := Classical.choose hCore
  let odInt := Classical.choose (Classical.choose_spec hCore)
  let fList := Classical.choose (Classical.choose_spec (Classical.choose_spec hCore))
  let kList := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hCore)))
  have hS := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hCore)))
  clean_pack align P3 hWSum vRole odInt fList kList
    ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1,
     hS.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.1,
     fun q hq => by
       have hSp := hS.2.2.2.2.2.2.2.2.2.2.2 q hq
       exact ⟨⟨hSp.1.choose, trivial⟩, hSp.2.1, hSp.2.2⟩⟩

/-- **`Skel301CleanMatch` exported directly from `cleanSkel301Iso_of_cover`.** -/
noncomputable def skel301CleanMatch_of_cover (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅) (sk : Skel301) (modeId : Nat) (hK : shellCount D = sk.K) (skShift : Nat)
    (hWF : checkSkel301D3WF sk modeId = true) (align : D3CleanCoreAlign D hT ha0 sk modeId hK skShift hWF) :
    Skel301CleanMatch D hT ha0 sk modeId 0 hK skShift false :=
  skel301CleanMatch_of_iso (cleanSkel301Iso_of_cover D hT ha0 hClean sk modeId hK skShift hWF align)

theorem cap_bOf_role {D : C30} {M : Nat} (hMPos : 0 < M)
    (meta_ : SkelMeta301) (w : List Nat) (hWLen : w.length = M) (hWSumPos : 0 < w.sum)
    (bOf : Nat → Fin D.B) (oAAt : ∀ j : Fin M, Fin (w.getD j.val 0) → Fin D.B)
    (hOA0 : ∀ (j : Fin M) (h : 0 < w.getD j.val 0), oAAt j ⟨0, h⟩ = bOf ((j.val + M - 1) % M))
    (hB0Eq : ∀ (j : Fin M), w.getD j.val 0 = 0 → bOf ((j.val + M - 1) % M) = bOf j.val)
    (iC : Nat → Nat) (cC cN : Nat → Bool) (oR : Nat → Int) (hC : Nat → Bool)
    (hLinkCN : ∀ j : Fin M, cC j.val = cN ((j.val + M - 1) % M))
    (vRole : Fin D.m → V301)
    (hBRoleOA0 : ∀ (j : Fin M) (h : 0 < w.getD j.val 0), vRole (D.boundary.owner (oAAt j ⟨0, h⟩)) =
      oWithCut301 0 (linkORB301 meta_ (iC ((j.val + M - 1) % M)) (k301LocalAt w ((j.val + M - 1) % M)) (k301LocalAt w j.val) (cC ((j.val + M - 1) % M)) (cN ((j.val + M - 1) % M)) (oR ((j.val + M - 1) % M)) (hC ((j.val + M - 1) % M))) 0)
    (j : Fin M) : vRole (D.boundary.owner (bOf j.val)) =
      oWithCut301 0 (linkORB301 meta_ (iC j.val) (k301LocalAt w j.val) (k301LocalAt w ((j.val + 1) % M)) (cC j.val) (cN j.val) (oR j.val) (hC j.val)) 0 := by
  have hNZ : ∃ q < M, w.getD q 0 ≠ 0 := by
    by_contra h; push Not at h
    have : w.sum = 0 := List.sum_eq_zero fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have := h i (show i < M by rw [← hWLen]; exact hi); simpa [List.getD, hi] using this
    omega
  obtain ⟨d, _, hdNZ, hdZero⟩ := exists_nz_after hMPos w hNZ ((j.val + 1) % M)
  let jT : Fin M := ⟨((j.val + 1) % M + d) % M, Nat.mod_lt _ hMPos⟩
  have hWalk : ∀ r ≤ d, bOf ((j.val + 1 + r - 1) % M) = bOf j.val ∧
      linkORB301 meta_ (iC ((j.val + 1 + r - 1) % M)) (k301LocalAt w ((j.val + 1 + r - 1) % M)) (k301LocalAt w ((j.val + 1 + r) % M)) (cC ((j.val + 1 + r - 1) % M)) (cN ((j.val + 1 + r - 1) % M)) (oR ((j.val + 1 + r - 1) % M)) (hC ((j.val + 1 + r - 1) % M)) =
      linkORB301 meta_ (iC j.val) (k301LocalAt w j.val) (k301LocalAt w ((j.val + 1) % M)) (cC j.val) (cN j.val) (oR j.val) (hC j.val) := by
    intro r hr; induction r with
    | zero => simp [Nat.mod_eq_of_lt j.isLt]
    | succ m ih =>
      have hm := ih (Nat.le_of_succ_le hr)
      have hIdx : (j.val + 1 + m) % M = ((j.val + 1) % M + m) % M := by simp [Nat.add_mod]
      have hWz : w.getD ((j.val + 1 + m) % M) 0 = 0 := by rw [hIdx]; exact hdZero m (by omega)
      have hP : ((j.val + 1 + m) % M + M - 1) % M = (j.val + 1 + m - 1) % M := by
        rw [show j.val + 1 + m = (j.val + 1 + m - 1) + 1 by omega]; exact pred_mod_eq hMPos
      have hB' : bOf ((j.val + 1 + m) % M) = bOf j.val := by
        have hb := hB0Eq ⟨(j.val + 1 + m) % M, Nat.mod_lt _ hMPos⟩ hWz
        rw [hP] at hb; exact hb.symm.trans hm.1
      have hSt := k301LocalAt_step hWSumPos (show (j.val + 1 + m - 1) % M < w.length by rw [hWLen]; exact Nat.mod_lt _ hMPos)
      have hN : ((j.val + 1 + m - 1) % M + 1) % M = (j.val + 1 + m) % M := by
        rw [Nat.mod_add_mod, show j.val + 1 + m - 1 + 1 = j.val + 1 + m by omega]
      have hStepEq := @linkORB_eq_next_of_zero meta_
        (iC ((j.val + 1 + m - 1) % M)) (iC ((j.val + 1 + m) % M))
        (k301LocalAt w ((j.val + 1 + m - 1) % M)) (k301LocalAt w ((j.val + 1 + m) % M)) (k301LocalAt w ((j.val + 1 + m + 1) % M))
        (cC ((j.val + 1 + m - 1) % M)) (cC ((j.val + 1 + m) % M)) (cN ((j.val + 1 + m) % M))
        (oR ((j.val + 1 + m - 1) % M)) (oR ((j.val + 1 + m) % M))
        (hC ((j.val + 1 + m - 1) % M)) (hC ((j.val + 1 + m) % M))
        (by rw [← hN]; simpa only [hWLen] using hSt) (by rw [k301LocalAt_fst]; exact hWz)
      have hCN := hLinkCN ⟨(j.val + 1 + m) % M, Nat.mod_lt _ hMPos⟩
      rw [hP] at hCN
      rw [show j.val + 1 + (m + 1) - 1 = j.val + 1 + m by omega, show j.val + 1 + (m + 1) = j.val + 1 + m + 1 by omega]
      exact ⟨hB', hStepEq.symm.trans (hCN ▸ hm.2)⟩
  have hwD := hWalk d le_rfl
  have hJP : (jT.val + M - 1) % M = (j.val + 1 + d - 1) % M := by
    have : jT.val = ((j.val + 1 + d - 1) + 1) % M := by dsimp [jT]; rw [show j.val + 1 + d - 1 + 1 = j.val + 1 + d by omega]; simp [Nat.add_mod]
    rw [this]; exact pred_mod_eq hMPos
  have hOA : oAAt jT ⟨0, Nat.pos_of_ne_zero (by dsimp [jT]; exact hdNZ)⟩ = bOf j.val := by
    rw [hOA0 jT _, hJP]; exact hwD.1
  rw [← hOA, hBRoleOA0 jT _, hJP, show jT.val = (j.val + 1 + d) % M by dsimp [jT]; simp [Nat.add_mod], hwD.2]

theorem cap_counts_nodup {D : C30} {sk : Skel301}
    (P3 : Skel301D3Props sk 3) (hClean : oooBoundaryEdges D = ∅)
    (hEarsEmpty : sk.ears = #[]) (hKpEq : sk.Kp = sk.K) (hI2fId : ∀ u < sk.K, sk.i2f.getD u 0 = u)
    (hKFull : shellCount D = sk.K + 2) (capIdx diag : Nat) (hCapLt : capIdx < sk.K)
    (hDeepC : deepCount D = sk.d) (w : List Nat) (hWLen : w.length = sk.K + 2) (hWSum : w.sum = D.B)
    (ssoF : Fin (sk.K + 2) → D.Face) (hSsoInj : Function.Injective ssoF)
    (oAAt oBAt : ∀ j : Fin (sk.K + 2), Fin (w.getD j.val 0) → Fin D.B)
    (fanF : ∀ j : Fin (sk.K + 2), Fin (w.getD j.val 0) → D.Face)
    (hFanEq : ∀ j r, fanF j r = boundaryEdgeFace D (oAAt j r))
    (hOAInj : ∀ (j1 j2 : Fin (sk.K + 2)) (r1 : Fin (w.getD j1.val 0)) (r2 : Fin (w.getD j2.val 0)), oAAt j1 r1 = oAAt j2 r2 → j1 = j2 ∧ r1.val = r2.val)
    (dddFace : Fin sk.dddEdgeNbrs.size → D.Face) (hDDD_eq : dddFaces D = Finset.univ.image dddFace) (hDDD_inj : Function.Injective dddFace)
    (sddFace : (i : Fin sk.K) → Fin (sk.sddEdgeNbrs.getD i.val #[]).size → D.Face)
    (hSDD_inj : ∀ (i1 i2 : Fin sk.K) j1 j2, sddFace i1 j1 = sddFace i2 j2 → i1 = i2 ∧ j1.val = j2.val)
    (dssFace : Fin sk.K → D.Face) (hDSS_inj : Function.Injective dssFace)
    (capFaceA capFaceB : D.Face) (hCap_ne : capFaceA ≠ capFaceB)
    (hDddTy : ∀ j, canonFaceType301 D (dddFace j) = 1)
    (hSddTy : ∀ i j, canonFaceType301 D (sddFace i j) = 3)
    (hDssTy : ∀ u, canonFaceType301 D (dssFace u) = 2)
    (hSsoTy : ∀ j, canonFaceType301 D (ssoF j) = 5)
    (hFanTy : ∀ j r, canonFaceType301 D (fanF j r) = 4)
    (hCapATy : canonFaceType301 D capFaceA = 6) (hCapBTy : canonFaceType301 D capFaceB = 6) :
    let K := sk.K; let M := K + 2
    let i2fC t := if t ≤ capIdx then t else t + 2
    let hMPos : 0 < M := by omega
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
    let fList := List.ofFn dddFace ++ (List.range K).flatMap stepFC
    let kList := (List.range K).flatMap stepKC
    fList.length = (capCycleSymDescs sk 3 w capIdx diag).1.length ∧
    kList.length = (capCycleSymDescs sk 3 w capIdx diag).2.length ∧
    fList.length = Fintype.card D.Face ∧ kList.length = Fintype.card (Fin D.B) ∧
    fList.Nodup ∧ (kList.map Prod.fst).Nodup := by
  intro K M i2fC hMPos lkF lkK stepFC stepKC fList kList
  have hKPos : 0 < K := by have := P3.hK; omega
  have hFanInj : ∀ (j1 j2 : Fin M) (r1 : Fin (w.getD j1.val 0)) (r2 : Fin (w.getD j2.val 0)), fanF j1 r1 = fanF j2 r2 → j1 = j2 ∧ r1.val = r2.val := fun j1 j2 r1 r2 h =>
    hOAInj j1 j2 r1 r2 (boundaryEdgeFace_injective_of_clean D hClean (by rwa [← hFanEq, ← hFanEq]))
  have hMod1 : (capIdx + 1) % M = capIdx + 1 := Nat.mod_eq_of_lt (by omega)
  have hMod2 : (capIdx + 1 + 1) % M = capIdx + 2 := Nat.mod_eq_of_lt (by omega)
  have hMod3 : i2fC ((capIdx + 1) % K) = (capIdx + 2 + 1) % M := by
    dsimp [i2fC]; by_cases c : capIdx + 1 < K
    · rw [Nat.mod_eq_of_lt c, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
    · rw [show capIdx + 1 = K by omega, Nat.mod_self, ite_eq_left (Nat.zero_le _), show capIdx + 2 + 1 = M by omega, Nat.mod_self]
  have hModN t (ht : t < K) (hnc : t ≠ capIdx) : i2fC ((t + 1) % K) = (i2fC t + 1) % M := by
    dsimp [i2fC]; by_cases h1 : t < capIdx
    · rw [Nat.mod_eq_of_lt (by omega : t + 1 < K), ite_eq_left (by omega), ite_eq_left (by omega), Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right (by omega : ¬ t ≤ capIdx)]
      by_cases h3 : t + 1 < K
      · rw [Nat.mod_eq_of_lt h3, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
      · rw [show t + 1 = K by omega, Nat.mod_self, ite_eq_left (Nat.zero_le _), show t + 2 + 1 = M by omega, Nat.mod_self]
  have hFLenEq : fList.length = (capCycleSymDescs sk 3 w capIdx diag).1.length := by
    dsimp [fList, capCycleSymDescs]; simp only [List.length_append, List.length_ofFn, flatMap_length_eq]
    have hDddSz : (dddSymDescs (mkSkelMeta301 sk 3) sk).length = sk.dddEdgeNbrs.size := by simp [dddSymDescs]
    rw [hDddSz]; congr 1; exact congrArg List.sum (List.ext_getElem (by simp [K]) fun t h1 _ => by
      have ht : t < K := by simpa using h1
      simp only [List.getElem_map, List.getElem_range]
      dsimp [stepFC, lkF]; rw [dite_eq_left ht]
      by_cases hC : t = capIdx
      · subst hC; dsimp only [capStepSymDescs]
        simp only [↓reduceIte, beq_self_eq_true, sddSymDescs, linkSymDescs, linkRunDescs,
          List.length_append, List.length_cons, List.length_nil, List.length_ofFn, List.length_map,
          List.length_zipIdx, List.length_zip, linkBefDesc_len, linkAftDesc_len, List.length_replicate,
          min_self, k301LocalAt_fst, hMod1, hMod2, Array.length_toList, le_refl]
        rw [show t % sk.K = t from Nat.mod_eq_of_lt ht,
          show (if (t + 1) % sk.K ≤ t then (t + 1) % sk.K else (t + 1) % sk.K + 2) = (t + 2 + 1) % M from hMod3]
        cases (diag == 0) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
      · have hBeq : (t == capIdx) = false := beq_eq_false_iff_ne.mpr hC
        simp only [hC, ↓reduceIte, hBeq, Bool.false_eq_true]
        dsimp only [ordStepSymDescs]
        have hEFu : (mkSkelMeta301 sk 3).earFu.contains t = false :=
          Bool.eq_false_iff.mpr fun h => by
            have := (ear_mem_iff (sk := sk) (m := 3) t).1.mp h; simp [hEarsEmpty] at this
        have hEFm : (mkSkelMeta301 sk 3).earFm.contains t = false :=
          Bool.eq_false_iff.mpr fun h => by
            have := (ear_mem_iff (sk := sk) (m := 3) t).2.1.mp h; simp [hEarsEmpty] at this
        have hDss := (dssAtFull_spec P3).1 t (hKpEq ▸ ht); rw [hI2fId t ht] at hDss
        rw [Nat.mod_eq_of_lt ht, hEFu, hEFm, hDss]
        simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          sddSymDescs, linkSymDescs, linkRunDescs,
          List.length_append, List.length_cons, List.length_nil, List.length_ofFn, List.length_map,
          List.length_zipIdx, List.length_zip, linkBefDesc_len, linkAftDesc_len, List.length_replicate,
          min_self, k301LocalAt_fst, Array.length_toList]
        rw [show (if (t + 1) % sk.K ≤ capIdx then (t + 1) % sk.K else (t + 1) % sk.K + 2) =
            ((if t ≤ capIdx then t else t + 2) + 1) % M from hModN t ht hC]
        dsimp only [i2fC]; omega)
  have hKLenEq : kList.length = (capCycleSymDescs sk 3 w capIdx diag).2.length := by
    dsimp [kList, capCycleSymDescs]; simp only [flatMap_length_eq]
    exact congrArg List.sum (List.ext_getElem (by simp [K]) fun t h1 _ => by
      have ht : t < K := by simpa using h1
      simp only [List.getElem_map, List.getElem_range]
      dsimp [stepKC, lkK]; rw [dite_eq_left ht]
      by_cases hC : t = capIdx
      · subst hC; dsimp only [capStepSymDescs]
        simp only [↓reduceIte, beq_self_eq_true, linkSymDescs, linkRunDescs,
          List.length_append, List.length_ofFn, List.length_map, List.length_zipIdx, List.length_zip,
          linkBefDesc_len, linkAftDesc_len, List.length_replicate, min_self, k301LocalAt_fst, hMod1, hMod2, le_refl]
        rw [show (if (t + 1) % sk.K ≤ t then (t + 1) % sk.K else (t + 1) % sk.K + 2) = (t + 2 + 1) % M from hMod3]
      · have hBeq : (t == capIdx) = false := beq_eq_false_iff_ne.mpr hC
        simp only [hC, ↓reduceIte, hBeq, Bool.false_eq_true]
        dsimp only [ordStepSymDescs]
        simp only [linkSymDescs, linkRunDescs,
          List.length_append, List.length_ofFn, List.length_map, List.length_zipIdx, List.length_zip,
          linkBefDesc_len, linkAftDesc_len, List.length_replicate, min_self, k301LocalAt_fst]
        rw [show (if (t + 1) % sk.K ≤ capIdx then (t + 1) % sk.K else (t + 1) % sk.K + 2) =
            ((if t ≤ capIdx then t else t + 2) + 1) % M from hModN t ht hC])
  have hEquivSum : ∀ (f : Fin M → Nat), (∑ j : Fin M, f j) =
      (∑ t : Fin K, f ⟨i2fC t.val, by dsimp [i2fC]; split_ifs <;> omega⟩) +
      f ⟨capIdx + 1, by omega⟩ + f ⟨capIdx + 2, by omega⟩ := fun f => by
    let toF : Fin M → Fin K ⊕ Fin 2 := fun j =>
      if j.val = capIdx + 1 then Sum.inr 0 else if j.val = capIdx + 2 then Sum.inr 1 else Sum.inl ⟨if j.val ≤ capIdx then j.val else j.val - 2, by have := j.isLt; split_ifs <;> omega⟩
    let invF : Fin K ⊕ Fin 2 → Fin M := fun s => match s with
      | Sum.inl t => ⟨i2fC t.val, by dsimp [i2fC]; split_ifs <;> omega⟩
      | Sum.inr 0 => ⟨capIdx + 1, by omega⟩
      | Sum.inr 1 => ⟨capIdx + 2, by omega⟩
    let e : Fin M ≃ Fin K ⊕ Fin 2 :=
      { toFun := toF, invFun := invF,
        left_inv := fun j => by
          have := j.isLt; dsimp only [toF, invF, i2fC]
          by_cases h1 : j.val = capIdx + 1
          · rw [ite_eq_left h1]; exact Fin.ext h1.symm
          · rw [ite_eq_right h1]; by_cases h2 : j.val = capIdx + 2
            · rw [ite_eq_left h2]; exact Fin.ext h2.symm
            · rw [ite_eq_right h2]; exact Fin.ext (by dsimp only; split_ifs <;> omega)
        right_inv := fun s => by
          cases s with
          | inl t =>
            have := t.isLt; dsimp only [toF, invF, i2fC]
            by_cases h : t.val ≤ capIdx
            · simp only [h, ↓reduceIte, show ¬(t.val = capIdx + 1) by omega, show ¬(t.val = capIdx + 2) by omega]
            · simp only [h, ↓reduceIte, show ¬(t.val + 2 = capIdx + 1) by omega, show ¬(t.val + 2 = capIdx + 2) by omega, show ¬(t.val + 2 ≤ capIdx) by omega]
              exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
          | inr r =>
            fin_cases r
            · dsimp only [toF, invF]; rw [ite_eq_left rfl]; rfl
            · dsimp only [toF, invF]; rw [ite_eq_right (by omega), ite_eq_left rfl]; rfl }
    rw [Fintype.sum_equiv e f (fun s => f (invF s)) (fun j => congrArg f (e.left_inv j).symm)]
    simp [Fintype.sum_sum_type, Fin.sum_univ_two, invF]; omega
  have hSumCGen : ∀ (c : Nat), (∑ t : Fin K, if t.val = capIdx then c else 0) = c := fun c => by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        show (Finset.univ.filter fun t : Fin K => t.val = capIdx) = {⟨capIdx, hCapLt⟩} by ext t; simp [Fin.ext_iff],
        Finset.card_singleton, one_smul]
  have hEdgeSumM : (∑ j : Fin M, stepBndEdgeCount (w.getD j.val 0) (w.getD ((j.val + 1) % M) 0)) = w.sum :=
    (list_range_sum_eq_finset_sum (fun j => stepBndEdgeCount (w.getD j 0) (w.getD ((j + 1) % M) 0)) M).symm.trans (step_edge_sum_eq hMPos w hWLen)
  have hFCard : fList.length = Fintype.card D.Face := by
    rw [d3_euler_clean_faces D hKFull hDeepC P3.hd (by rw [ddd_card_eq_size P3 dddFace hDDD_eq]; exact P3.hDDDLe),
      ddd_card_eq_size P3 dddFace hDDD_eq]
    dsimp [fList]; simp only [List.length_append, List.length_ofFn, flatMap_length_eq]
    have hKSum : ((List.range K).map fun t => (stepFC t).length).sum =
        (if sk.dddEdgeNbrs.size = 1 then 3 else 4) + K + M + w.sum + 2 := by
      have hS := step_sdd_sum_rot P3 0; simp only [Nat.zero_add] at hS
      have hLkSz (j : Fin M) : (lkF j).length = 1 + stepBndEdgeCount (w.getD j.val 0) (w.getD ((j.val + 1) % M) 0) := by
        dsimp [lkF]; simp [stepBndEdgeCount]; omega
      have hLkTot : (∑ j : Fin M, (lkF j).length) = M + w.sum := by
        rw [show (∑ j : Fin M, (lkF j).length) = ∑ j : Fin M, (1 + stepBndEdgeCount (w.getD j.val 0) (w.getD ((j.val + 1) % M) 0)) from Finset.sum_congr rfl fun j _ => hLkSz j,
            Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hEdgeSumM]
      have hSplit : ((List.range K).map fun t => (stepFC t).length).sum =
          ((List.range K).map fun t => (sk.sddEdgeNbrs.getD (t % K) #[]).size).sum + K + (∑ j : Fin M, (lkF j).length) + 2 := by
        rw [list_range_sum_eq_finset_sum, list_range_sum_eq_finset_sum, hEquivSum (fun j => (lkF j).length)]
        have hRearr : (∑ t : Fin K, (sk.sddEdgeNbrs.getD (t.val % K) #[]).size) + K +
              ((∑ t : Fin K, (lkF ⟨i2fC t.val, by dsimp [i2fC]; split_ifs <;> omega⟩).length) +
               ∑ t : Fin K, if t.val = capIdx then 2 + (lkF ⟨capIdx + 1, by omega⟩).length + (lkF ⟨capIdx + 2, by omega⟩).length else 0) =
            ∑ t : Fin K, ((sk.sddEdgeNbrs.getD (t.val % K) #[]).size + 1 +
              (lkF ⟨i2fC t.val, by dsimp [i2fC]; split_ifs <;> omega⟩).length +
              if t.val = capIdx then 2 + (lkF ⟨capIdx + 1, by omega⟩).length + (lkF ⟨capIdx + 2, by omega⟩).length else 0) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]; omega
        rw [show (∑ t : Fin K, (sk.sddEdgeNbrs.getD (t.val % K) #[]).size) + K +
              ((∑ t : Fin K, (lkF ⟨i2fC t.val, by dsimp [i2fC]; split_ifs <;> omega⟩).length) +
               (lkF ⟨capIdx + 1, by omega⟩).length + (lkF ⟨capIdx + 2, by omega⟩).length) + 2 =
            (∑ t : Fin K, (sk.sddEdgeNbrs.getD (t.val % K) #[]).size) + K +
              ((∑ t : Fin K, (lkF ⟨i2fC t.val, by dsimp [i2fC]; split_ifs <;> omega⟩).length) +
               (2 + (lkF ⟨capIdx + 1, by omega⟩).length + (lkF ⟨capIdx + 2, by omega⟩).length)) by omega,
            ← hSumCGen (2 + (lkF ⟨capIdx + 1, by omega⟩).length + (lkF ⟨capIdx + 2, by omega⟩).length), hRearr]
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp [stepFC]; rw [dite_eq_left t.isLt, Nat.mod_eq_of_lt t.isLt]
        by_cases hC : t.val = capIdx
        · simp [hC, i2fC]; omega
        · simp [hC, i2fC]; omega
      rw [hSplit, hS, hLkTot]; omega
    have hDddSz := P3.hDDDLe; rw [hKSum, hWSum]; split_ifs <;> omega
  have hKCard : kList.length = Fintype.card (Fin D.B) := by
    have hLkSz (j : Fin M) : (lkK j).length = stepBndEdgeCount (w.getD j.val 0) (w.getD ((j.val + 1) % M) 0) := by
      dsimp [lkK]; simp [stepBndEdgeCount]
    have hSumK : kList.length = ∑ j : Fin M, (lkK j).length := by
      dsimp [kList]; rw [flatMap_length_eq, list_range_sum_eq_finset_sum, hEquivSum (fun j => (lkK j).length),
          show (∑ t : Fin K, (lkK ⟨i2fC t.val, by dsimp [i2fC]; split_ifs <;> omega⟩).length) + (lkK ⟨capIdx + 1, by omega⟩).length + (lkK ⟨capIdx + 2, by omega⟩).length =
            (∑ t : Fin K, (lkK ⟨i2fC t.val, by dsimp [i2fC]; split_ifs <;> omega⟩).length) + ((lkK ⟨capIdx + 1, by omega⟩).length + (lkK ⟨capIdx + 2, by omega⟩).length) by omega,
          ← hSumCGen ((lkK ⟨capIdx + 1, by omega⟩).length + (lkK ⟨capIdx + 2, by omega⟩).length),
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp [stepKC]; rw [dite_eq_left t.isLt]
      by_cases hC : t.val = capIdx
      · simp [hC, i2fC]
      · simp [hC, i2fC]
    rw [hSumK, show (∑ j : Fin M, (lkK j).length) = ∑ j : Fin M, stepBndEdgeCount (w.getD j.val 0) (w.getD ((j.val + 1) % M) 0) from Finset.sum_congr rfl fun j _ => hLkSz j,
        hEdgeSumM, hWSum, Fintype.card_fin]
  have hLkND j : (lkF j).Nodup := by
    dsimp [lkF]; refine List.nodup_cons.mpr ⟨fun h => by rcases List.mem_append.mp h with h | h <;> (obtain ⟨_, he⟩ := List.mem_ofFn.mp h; have := congrArg (canonFaceType301 D) he; rw [hFanTy, hSsoTy] at this; omega),
      List.nodup_append.mpr ⟨List.nodup_ofFn.mpr fun a b h => Fin.ext (by
          have := (hFanInj _ _ _ _ h).2; dsimp at this
          by_cases h1 : w.getD j.val 0 = 1
          · have hbe : befEdgeCount (w.getD j.val 0) = 1 := by rw [h1]; rfl
            have ha : a.val < 1 := hbe ▸ a.isLt
            have hb : b.val < 1 := hbe ▸ b.isLt
            omega
          · simp only [h1, ↓reduceIte] at this; omega),
        List.nodup_ofFn.mpr fun a b _ => Fin.ext (by have ha := a.isLt; have hb := b.isLt; unfold aftEdgeCount at ha hb; split_ifs at ha hb <;> omega),
        fun _ ha _ hb h => by obtain ⟨_, rfl⟩ := List.mem_ofFn.mp ha; obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hb; have h1 := congrArg Fin.val (hFanInj _ _ _ _ h).1; dsimp at h1; by_cases c : j.val + 1 < M <;> [ (rw [Nat.mod_eq_of_lt c] at h1; omega) ; (rw [show j.val + 1 = M by omega, Nat.mod_self] at h1; omega) ]⟩⟩
  have hLkDisj j1 j2 (hne : j1 ≠ j2) x (hx1 : x ∈ lkF j1) (hx2 : x ∈ lkF j2) : False := by
    have hM j y (hy : y ∈ lkF j) : y = ssoF j ∨ ∃ (jf : Fin M) (r : Fin (w.getD jf.val 0)), y = fanF jf r ∧ ((jf = j ∧ ¬(w.getD j.val 0 ≥ 2 ∧ r.val = 0)) ∨ (jf = ⟨(j.val + 1) % M, Nat.mod_lt _ hMPos⟩ ∧ r.val = 0 ∧ w.getD jf.val 0 ≥ 2)) := by
      dsimp [lkF] at hy; rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inl rfl
      · rcases List.mem_append.mp hy with hy | hy
        · obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hy; exact Or.inr ⟨j, _, rfl, Or.inl ⟨rfl, fun ⟨hg, hr⟩ => by dsimp at hr; rw [ite_eq_right (by omega)] at hr; omega⟩⟩
        · obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hy; exact Or.inr ⟨_, ⟨0, aft_pos_of_lt q.isLt⟩, rfl, Or.inr ⟨rfl, rfl, by have hq := q.isLt; unfold aftEdgeCount at hq; split_ifs at hq <;> omega⟩⟩
    rcases hM j1 x hx1 with rfl | ⟨a1, r1, rfl, h1⟩ <;> rcases hM j2 _ hx2 with h | ⟨a2, r2, h, h2⟩
    · exact hne (hSsoInj h)
    · have := congrArg (canonFaceType301 D) h; rw [hSsoTy, hFanTy] at this; omega
    · have := congrArg (canonFaceType301 D) h; rw [hFanTy, hSsoTy] at this; omega
    · have ⟨hj, hr⟩ := hFanInj _ _ _ _ h
      rcases h1 with ⟨rfl, b1⟩ | ⟨rfl, b1, g1⟩ <;> rcases h2 with ⟨rfl, b2⟩ | ⟨rfl, b2, g2⟩
      · exact hne hj
      · exact b1 ⟨hj ▸ g2, hr.trans b2⟩
      · exact b2 ⟨hj.symm ▸ g1, hr.symm.trans b1⟩
      · exact hne (Fin.ext (succ_mod_cancel hMPos j1.isLt j2.isLt (congrArg Fin.val hj)))
  have hFNodup : fList.Nodup := by
    have hTyLk j y (hy : y ∈ lkF j) : canonFaceType301 D y = 4 ∨ canonFaceType301 D y = 5 := by
      dsimp [lkF] at hy; rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inr (hSsoTy _)
      · rcases List.mem_append.mp hy with hy | hy <;> (obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hy; exact Or.inl (hFanTy _ _))
    refine nodup_append_ty (canonFaceType301 D) (List.nodup_ofFn.mpr fun a b h => Fin.ext (congrArg Fin.val (hDDD_inj h)))
      (nodup_flatMap_range stepFC K (fun t ht => ?_) (fun t1 t2 h1 h2 hne x hx1 hx2 => ?_)) fun x hx y hy => ?_
    · dsimp [stepFC]; rw [dite_eq_left ht]
      have hSddN : (List.ofFn fun j : Fin (sk.sddEdgeNbrs.getD t #[]).size => sddFace ⟨t, ht⟩ j).Nodup :=
        List.nodup_ofFn.mpr fun a b h => Fin.ext (hSDD_inj _ _ _ _ h).2
      by_cases hC : t = capIdx
      · rw [ite_eq_left hC]
        have h12 : ([capFaceA, capFaceB] : List D.Face).Nodup := by simp [hCap_ne]
        have hSD : (List.ofFn (fun j : Fin (sk.sddEdgeNbrs.getD t #[]).size => sddFace ⟨t, ht⟩ j) ++ [dssFace ⟨t, ht⟩]).Nodup :=
          nodup_append_ty (canonFaceType301 D) hSddN (List.nodup_singleton _) fun _ a _ b => by
            obtain ⟨_, rfl⟩ := List.mem_ofFn.mp a; simp only [List.mem_singleton] at b; subst b; rw [hSddTy, hDssTy]; omega
        have hSDC : (List.ofFn (fun j : Fin (sk.sddEdgeNbrs.getD t #[]).size => sddFace ⟨t, ht⟩ j) ++ [dssFace ⟨t, ht⟩] ++ [capFaceA, capFaceB]).Nodup :=
          nodup_append_ty (canonFaceType301 D) hSD h12 fun x a y b => by
            have hb : canonFaceType301 D y = 6 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at b; rcases b with rfl | rfl <;> [exact hCapATy; exact hCapBTy]
            rcases List.mem_append.mp a with a | a
            · obtain ⟨_, rfl⟩ := List.mem_ofFn.mp a; rw [hSddTy, hb]; omega
            · simp only [List.mem_singleton] at a; subst a; rw [hDssTy, hb]; omega
        have hTySDC x (hx : x ∈ List.ofFn (fun j : Fin (sk.sddEdgeNbrs.getD t #[]).size => sddFace ⟨t, ht⟩ j) ++ [dssFace ⟨t, ht⟩] ++ [capFaceA, capFaceB]) :
            canonFaceType301 D x ≠ 4 ∧ canonFaceType301 D x ≠ 5 := by
          rcases List.mem_append.mp hx with hx | hx
          · rcases List.mem_append.mp hx with hx | hx
            · obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hx; rw [hSddTy]; omega
            · simp only [List.mem_singleton] at hx; subst hx; rw [hDssTy]; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
            · rw [hCapATy]; omega
            · rw [hCapBTy]; omega
        have h1' : (List.ofFn (fun j : Fin (sk.sddEdgeNbrs.getD t #[]).size => sddFace ⟨t, ht⟩ j) ++ [dssFace ⟨t, ht⟩] ++ [capFaceA, capFaceB] ++ lkF ⟨capIdx, by omega⟩).Nodup :=
          nodup_append_ty (canonFaceType301 D) hSDC (hLkND _) fun _ a _ b => by
            have ha := hTySDC _ a; rcases hTyLk _ _ b with h | h
            · exact fun he => ha.1 (he.trans h)
            · exact fun he => ha.2 (he.trans h)
        have h2' : (List.ofFn (fun j : Fin (sk.sddEdgeNbrs.getD t #[]).size => sddFace ⟨t, ht⟩ j) ++ [dssFace ⟨t, ht⟩] ++ [capFaceA, capFaceB] ++ lkF ⟨capIdx, by omega⟩ ++ lkF ⟨capIdx + 1, by omega⟩).Nodup :=
          List.nodup_append.mpr ⟨h1', hLkND _, fun _ a _ b e => by
            rcases List.mem_append.mp a with a | a
            · have ha := hTySDC _ a; have := congrArg (canonFaceType301 D) e; rcases hTyLk _ _ b with h | h <;> (rw [h] at this; omega)
            · exact hLkDisj _ _ (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega) _ a (e ▸ b)⟩
        exact List.nodup_append.mpr ⟨h2', hLkND _, fun _ a _ b e => by
          rcases List.mem_append.mp a with a | a
          · rcases List.mem_append.mp a with a | a
            · have ha := hTySDC _ a; have := congrArg (canonFaceType301 D) e; rcases hTyLk _ _ b with h | h <;> (rw [h] at this; omega)
            · exact hLkDisj _ _ (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega) _ a (e ▸ b)
          · exact hLkDisj _ _ (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega) _ a (e ▸ b)⟩
      · rw [ite_eq_right hC]
        have hSD : (List.ofFn (fun j : Fin (sk.sddEdgeNbrs.getD t #[]).size => sddFace ⟨t, ht⟩ j) ++ [dssFace ⟨t, ht⟩]).Nodup :=
          nodup_append_ty (canonFaceType301 D) hSddN (List.nodup_singleton _) fun _ a _ b => by
            obtain ⟨_, rfl⟩ := List.mem_ofFn.mp a; simp only [List.mem_singleton] at b; subst b; rw [hSddTy, hDssTy]; omega
        exact nodup_append_ty (canonFaceType301 D) hSD (hLkND _) fun _ a _ b => by
          rcases List.mem_append.mp a with a | a
          · obtain ⟨_, rfl⟩ := List.mem_ofFn.mp a; rcases hTyLk _ _ b with h | h <;> (rw [hSddTy, h]; omega)
          · simp only [List.mem_singleton] at a; subst a; rcases hTyLk _ _ b with h | h <;> (rw [hDssTy, h]; omega)
    · have hM t (ht : t < K) y (hy : y ∈ stepFC t) : (∃ j, y = sddFace ⟨t, ht⟩ j) ∨ y = dssFace ⟨t, ht⟩ ∨ (t = capIdx ∧ (y = capFaceA ∨ y = capFaceB)) ∨ ∃ j : Fin M, y ∈ lkF j ∧ (if t = capIdx then j.val = capIdx ∨ j.val = capIdx + 1 ∨ j.val = capIdx + 2 else j.val = i2fC t) := by
        dsimp [stepFC] at hy; rw [dite_eq_left ht] at hy; by_cases hC : t = capIdx
        · rw [ite_eq_left hC] at hy; rcases List.mem_append.mp hy with hy | hy; rcases List.mem_append.mp hy with hy | hy; rcases List.mem_append.mp hy with hy | hy; rcases List.mem_append.mp hy with hy | hy; rcases List.mem_append.mp hy with hy | hy; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy; exact Or.inl ⟨j, rfl⟩; simp at hy; exact Or.inr (Or.inl hy); simp at hy; exact Or.inr (Or.inr (Or.inl ⟨hC, hy⟩)); exact Or.inr (Or.inr (Or.inr ⟨_, hy, by simp [hC]⟩)); exact Or.inr (Or.inr (Or.inr ⟨_, hy, by simp [hC]⟩)); exact Or.inr (Or.inr (Or.inr ⟨_, hy, by simp [hC]⟩))
        · rw [ite_eq_right hC] at hy; rcases List.mem_append.mp hy with hy | hy; rcases List.mem_append.mp hy with hy | hy; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy; exact Or.inl ⟨j, rfl⟩; simp at hy; exact Or.inr (Or.inl hy); exact Or.inr (Or.inr (Or.inr ⟨_, hy, by simp [hC]⟩))
      have hTyC {t} {y} (hc : t = capIdx ∧ (y = capFaceA ∨ y = capFaceB)) : canonFaceType301 D y = 6 := by
        rcases hc.2 with rfl | rfl <;> [exact hCapATy; exact hCapBTy]
      rcases hM t1 h1 x hx1 with ⟨j1, rfl⟩ | rfl | c1 | ⟨j1, hm1, hc1⟩ <;> rcases hM t2 h2 _ hx2 with ⟨j2, h⟩ | h | c2 | ⟨j2, hm2, hc2⟩
      · exact hne (congrArg Fin.val (hSDD_inj _ _ _ _ h).1)
      · have := congrArg (canonFaceType301 D) h; rw [hSddTy, hDssTy] at this; omega
      · have := hTyC c2; rw [hSddTy] at this; omega
      · rcases hTyLk _ _ hm2 with ht | ht <;> (rw [hSddTy] at ht; omega)
      · have := congrArg (canonFaceType301 D) h; rw [hDssTy, hSddTy] at this; omega
      · exact hne (congrArg Fin.val (hDSS_inj h))
      · have := hTyC c2; rw [hDssTy] at this; omega
      · rcases hTyLk _ _ hm2 with ht | ht <;> (rw [hDssTy] at ht; omega)
      · have := congrArg (canonFaceType301 D) h; rw [hTyC c1, hSddTy] at this; omega
      · have := congrArg (canonFaceType301 D) h; rw [hTyC c1, hDssTy] at this; omega
      · exact hne (c1.1.trans c2.1.symm)
      · rcases hTyLk _ _ hm2 with ht | ht <;> (rw [hTyC c1] at ht; omega)
      · have := congrArg (canonFaceType301 D) h; rcases hTyLk _ _ hm1 with ht | ht <;> (rw [ht, hSddTy] at this; omega)
      · have := congrArg (canonFaceType301 D) h; rcases hTyLk _ _ hm1 with ht | ht <;> (rw [ht, hDssTy] at this; omega)
      · have := hTyC c2; rcases hTyLk _ _ hm1 with ht | ht <;> omega
      · exact hLkDisj j1 j2 (fun e => by have hv := congrArg Fin.val e; dsimp [i2fC] at hc1 hc2; split_ifs at hc1 hc2 <;> omega) _ hm1 hm2
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; rw [hDddTy]
      obtain ⟨t, ht, hyt⟩ := List.mem_flatMap.mp hy; dsimp [stepFC] at hyt; rw [dite_eq_left (List.mem_range.mp ht)] at hyt
      by_cases hC : t = capIdx <;> simp [hC] at hyt
      · rcases hyt with ⟨_, rfl⟩ | rfl | rfl | rfl | h | h | h <;> first | (rw [hSddTy]; omega) | (rw [hDssTy]; omega) | (rw [hCapATy]; omega) | (rw [hCapBTy]; omega) | (rcases hTyLk _ _ h with e | e <;> omega)
      · rcases hyt with ⟨_, rfl⟩ | rfl | h <;> first | (rw [hSddTy]; omega) | (rw [hDssTy]; omega) | (rcases hTyLk _ _ h with e | e <;> omega)
  have hKNodup : (kList.map Prod.fst).Nodup := by
    have hLkKN j : ((lkK j).map Prod.fst).Nodup := by
      dsimp [lkK]; rw [List.map_append]; refine List.nodup_append.mpr ⟨by rw [List.map_ofFn]; exact List.nodup_ofFn.mpr fun a b h => Fin.ext (by
          have := (hOAInj _ _ _ _ h).2; dsimp at this
          by_cases h1 : w.getD j.val 0 = 1
          · have hbe : befEdgeCount (w.getD j.val 0) = 1 := by rw [h1]; rfl
            have ha : a.val < 1 := hbe ▸ a.isLt
            have hb : b.val < 1 := hbe ▸ b.isLt
            omega
          · simp only [h1, ↓reduceIte] at this; omega),
        by rw [List.map_ofFn]; exact List.nodup_ofFn.mpr fun a b _ => Fin.ext (by have ha := a.isLt; have hb := b.isLt; unfold aftEdgeCount at ha hb; split_ifs at ha hb <;> omega),
        fun _ ha _ hb h => by rw [List.map_ofFn] at ha hb; obtain ⟨_, rfl⟩ := List.mem_ofFn.mp ha; obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hb; have h1 := congrArg Fin.val (hOAInj _ _ _ _ h).1; dsimp at h1; by_cases c : j.val + 1 < M <;> [ (rw [Nat.mod_eq_of_lt c] at h1; omega) ; (rw [show j.val + 1 = M by omega, Nat.mod_self] at h1; omega) ]⟩
    have hLkKDisj j1 j2 (hne : j1 ≠ j2) oa (h1 : oa ∈ (lkK j1).map Prod.fst) (h2 : oa ∈ (lkK j2).map Prod.fst) : False := by
      have hG j (hx : oa ∈ (lkK j).map Prod.fst) : ∃ jf r, oAAt jf r = oa ∧ ((jf = j ∧ ¬(w.getD j.val 0 ≥ 2 ∧ r.val = 0)) ∨ (jf = ⟨(j.val + 1) % M, Nat.mod_lt _ hMPos⟩ ∧ r.val = 0 ∧ w.getD jf.val 0 ≥ 2)) := by
        dsimp [lkK] at hx; rw [List.map_append, List.map_ofFn, List.map_ofFn] at hx; rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hx; exact ⟨j, _, rfl, Or.inl ⟨rfl, fun ⟨hg, hr⟩ => by dsimp at hr; rw [ite_eq_right (by omega)] at hr; omega⟩⟩
        · obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hx; exact ⟨_, ⟨0, aft_pos_of_lt q.isLt⟩, rfl, Or.inr ⟨rfl, rfl, by have hq := q.isLt; unfold aftEdgeCount at hq; split_ifs at hq <;> omega⟩⟩
      obtain ⟨a1, r1, ho1, hc1⟩ := hG j1 h1; obtain ⟨a2, r2, ho2, hc2⟩ := hG j2 h2; have ⟨hj, hr⟩ := hOAInj _ _ _ _ (ho1.trans ho2.symm)
      rcases hc1 with ⟨rfl, b1⟩ | ⟨rfl, b1, g1⟩ <;> rcases hc2 with ⟨rfl, b2⟩ | ⟨rfl, b2, g2⟩
      · exact hne hj
      · exact b1 ⟨hj ▸ g2, hr.trans b2⟩
      · exact b2 ⟨hj.symm ▸ g1, hr.symm.trans b1⟩
      · exact hne (Fin.ext (succ_mod_cancel hMPos j1.isLt j2.isLt (congrArg Fin.val hj)))
    dsimp [kList]; rw [List.map_flatMap]
    refine nodup_flatMap_range (fun t => (stepKC t).map Prod.fst) K (fun t ht => by
      dsimp [stepKC]; rw [dite_eq_left ht]; by_cases hC : t = capIdx
      · rw [ite_eq_left hC, List.map_append, List.map_append]; exact List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hLkKN _, hLkKN _, fun _ a _ b e => hLkKDisj _ _ (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega) _ a (e ▸ b)⟩, hLkKN _, fun _ a _ b e => by rcases List.mem_append.mp a with a | a <;> exact hLkKDisj _ _ (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega) _ a (e ▸ b)⟩
      · rw [ite_eq_right hC]; exact hLkKN _) (fun t1 t2 h1 h2 hne oa hx1 hx2 => by
      have hG t (ht : t < K) (hx : oa ∈ (stepKC t).map Prod.fst) : ∃ j : Fin M, oa ∈ (lkK j).map Prod.fst ∧ (if t = capIdx then j.val = capIdx ∨ j.val = capIdx + 1 ∨ j.val = capIdx + 2 else j.val = i2fC t) := by
        dsimp [stepKC] at hx; rw [dite_eq_left ht] at hx; by_cases hC : t = capIdx
        · rw [ite_eq_left hC, List.map_append, List.map_append] at hx; rcases List.mem_append.mp hx with hx | hx; rcases List.mem_append.mp hx with hx | hx; exact ⟨_, hx, by simp [hC]⟩; exact ⟨_, hx, by simp [hC]⟩; exact ⟨_, hx, by simp [hC]⟩
        · rw [ite_eq_right hC] at hx; exact ⟨_, hx, by simp [hC]⟩
      obtain ⟨j1, m1, c1⟩ := hG t1 h1 hx1; obtain ⟨j2, m2, c2⟩ := hG t2 h2 hx2
      exact hLkKDisj j1 j2 (fun e => by have hv := congrArg Fin.val e; dsimp [i2fC] at c1 c2; split_ifs at c1 c2 <;> omega) oa m1 m2)
  exact ⟨hFLenEq, hKLenEq, hFCard, hKCard, hFNodup, hKNodup⟩

end

end DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso
